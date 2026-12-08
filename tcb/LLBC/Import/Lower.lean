import LLBC.Syntax
import LLBC.Import.Destructure
import LLBC.Import.Oracle
import PolyMiniRust.Syntax
import PolyMiniRust.Monomorphize
import PolyMiniRust.HasRepr
import PolyMiniRust.LayoutCompute

/-!
# Polymorphic LLBC → `PolyBundle` Lowering & Oracle-Parameterized Monomorphization

Pure Lean lowering from Charon LLBC into `MiniRust.Poly`:
1. Destructures every structured LLBC function body (`Destructure.destructureBody`) into a flat
   polymorphic CFG (`CfgBody`).
2. Lowers declarations, traits, globals, casts, intrinsics, `core::mem::{size_of, align_of}`,
   and CFG blocks into `MiniRust.Poly.PolyBundle`.
3. Accepts either Charon's concrete `LayoutOracle` (extracted via `Oracle.buildConcreteOracle`)
   or **any** caller-supplied `LayoutOracle` (for arbitrary `HasRepr`-valid layouts).
-/

namespace MiniRust.LLBC

open Specr
open MiniRust (IntType CallingConvention BbKind IntUnOp IntBinOp IntBinOpWithOverflow RelOp Target)
open MiniRust.Poly (PolyTyId TraitRefId PolyConst PolyFunRef PolyGlobalRef PolyTyDef PolyTraitRefDef
  PolyCallee PolyPtrMetadata PolyUnpinRule PolyAdtKind PolyAdtDecl PolyTraitMethodSig PolyTraitDecl
  PolyTraitImpl PolyVTableSuperTarget PolyVTableSuperSlot PolyVTableDecl PolyGlobalReloc
  PolyGlobalDecl SafetyKind PolyCastOp PolyUnOp PolyBinOp PolyPlaceExpr PolyValueExpr PolyStatement
  PolyArgumentExpr PolyIntrinsicOp PolyTerminator PolyBasicBlock ConstInitKind PolyFunction
  LayoutOracle PolyBundle)

private structure LowerState where
  ti : TargetInfo
  polyTypes : Array PolyTyDef := #[]
  polyTypeIndex : Std.HashMap PolyTyDef PolyTyId := {}
  traitRefs : Array PolyTraitRefDef := #[]
  traitRefIndex : Std.HashMap PolyTraitRefDef TraitRefId := {}
  rawMemGlobals : Array PolyGlobalDecl := #[]
  nextRawMemGlobalId : Nat := 10000000
  noopDestructAdtIds : Array Nat := #[]
  noopDestructAdtSet : Std.HashSet Nat := {}
  dynExtraMarkers : Array (PolyTyId × Bool × Bool) := #[]

private abbrev LowerM := StateT LowerState (Except String)

private def internPolyTy (def_ : PolyTyDef) : LowerM PolyTyId := do
  let st ← get
  match st.polyTypeIndex[def_]? with
  | some idx => return idx
  | none =>
    let id := st.polyTypes.size
    set { st with
      polyTypes := st.polyTypes.push def_
      polyTypeIndex := st.polyTypeIndex.insert def_ id
    }
    return id

private def internDynPolyTy (def_ : PolyTyDef) (rawUnpin rawUnsafeUnpin : Bool) : LowerM PolyTyId := do
  if rawUnpin == rawUnsafeUnpin then
    internPolyTy def_
  else
    let st ← get
    match st.dynExtraMarkers.find? (fun (eid, u, uu) =>
        u == rawUnpin && uu == rawUnsafeUnpin && st.polyTypes[eid]? == some def_) with
    | some (eid, _, _) => return eid
    | none =>
      let id := st.polyTypes.size
      set { st with
        polyTypes := st.polyTypes.push def_
        dynExtraMarkers := st.dynExtraMarkers.push (id, rawUnpin, rawUnsafeUnpin)
      }
      return id

private def internTraitRefDef (def_ : PolyTraitRefDef) : LowerM TraitRefId := do
  let st ← get
  match st.traitRefIndex[def_]? with
  | some idx => return idx
  | none =>
    let id := st.traitRefs.size
    set { st with
      traitRefs := st.traitRefs.push def_
      traitRefIndex := st.traitRefIndex.insert def_ id
    }
    return id

private def recordNoopDestructTraitRef (krate : Crate) (tr : TraitRef) (fuel : Nat := 16) :
    LowerM Unit := do
  match fuel with
  | 0 => pure ()
  | fuel' + 1 =>
    match tr.kind with
    | .BuiltinOrAuto isNoop parents _ _ =>
      if isNoop then
        if let some selfTy := tr.traitGenerics.types[0]? then
          match normalizeMonoTy krate selfTy with
          | .Adt ref =>
            if ref.builtin.isNone && ref.generics.types.isEmpty && ref.generics.constGenerics.isEmpty then
              let st ← get
              if !st.noopDestructAdtSet.contains ref.id then
                set { st with
                  noopDestructAdtIds := st.noopDestructAdtIds.push ref.id
                  noopDestructAdtSet := st.noopDestructAdtSet.insert ref.id
                }
          | _ => pure ()
      for p in parents do
        recordNoopDestructTraitRef krate p fuel'
    | .TraitImpl iref =>
      for sub in iref.generics.traitRefs do
        recordNoopDestructTraitRef krate sub fuel'
    | .ParentClause base _ => recordNoopDestructTraitRef krate base fuel'
    | .ItemClause base _ _ gatArgs =>
      recordNoopDestructTraitRef krate base fuel'
      for sub in gatArgs.traitRefs do
        recordNoopDestructTraitRef krate sub fuel'
    | _ => pure ()

private def internRawMemGlobal (krate : Crate) (rawTy : Ty) (ty : PolyTyId)
    (bs : List (Option UInt8)) (rels : List GlobalReloc) : LowerM Nat := do
  let st ← get
  let gid := st.nextRawMemGlobalId
  let relocs : List PolyGlobalReloc := rels.map fun r =>
    { offset := r.offset, globalId := r.globalId, targetOffset := r.targetOffset }
  let rustcTy : Option MiniRust.Ty := (monoTy? krate st.ti rawTy).toOption
  let g : PolyGlobalDecl := {
    id := gid
    name := s!"__raw_mem_{gid}"
    ty
    bytes := some bs
    relocations := relocs
    align := Align.ONE
    rustcTy
    bytesFromRustc := true
  }
  set { st with
    rawMemGlobals := st.rawMemGlobals.push g
    nextRawMemGlobalId := gid + 1
  }
  return gid

private def unitPolyTy (krate : Crate) : LowerM PolyTyId :=
  match getTypeDecl? krate 0 with
  | some td =>
    match td.kind with
    | .Struct [] =>
      if td.generics.numTypes == 0 && td.generics.numConsts == 0 &&
         (td.itemMeta.isBuiltinTuple || td.itemMeta.name == "()" ||
          (!td.itemMeta.isLocal && td.itemMeta.shortName == "Tuple0")) &&
         !td.isBox && !td.isUnsafeWrapper then
        internPolyTy (.Adt 0 [] [])
      else internPolyTy .FnDef
    | _ => internPolyTy .FnDef
  | none => internPolyTy .FnDef

private def u8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
private def u32IntTy : IntType := { signed := .Unsigned, size := ⟨4⟩ }

private def operandTy : Operand → Ty
  | .Copy p | .Move p => p.ty
  | .Const c => c.ty

private def callingConv? (abi : String) (allowRustCall : Bool := false) :
    Except String CallingConvention :=
  match abi with
  | "Rust" => .ok .Rust
  | "RustCall" =>
    if allowRustCall then .ok .Rust
    else .error "out-of-scope: abi: unsupported calling convention `RustCall`"
  | "C" => .ok .C
  | _ => .error s!"out-of-scope: abi: unsupported calling convention `{abi}`"

private def isFnTraitFunDecl (krate : Crate) (fd : FunDecl) : Bool :=
  fd.isVTableShim || (fd.traitDeclId?.map (isFnTraitDecl krate) |>.getD false)

private def buildOwnerTargetFeatures (krate : Crate) :
    Std.HashMap (Bool × String) (List String) := Id.run do
  let mut m : Std.HashMap (Bool × String) (List String) := {}
  for fOpt in krate.funDecls do
    let some fd := fOpt | continue
    if !fd.itemMeta.targetFeatures.isEmpty then
      let key := (fd.itemMeta.isLocal, fd.itemMeta.name)
      let prev := m.getD key []
      let merged := fd.itemMeta.targetFeatures.foldl (fun acc f =>
        if acc.contains f then acc else acc ++ [f]) prev
      m := m.insert key merged
  return m

private def effectiveTargetFeatures (krate : Crate)
    (ownerTfMap : Std.HashMap (Bool × String) (List String)) (fd : FunDecl) : List String :=
  let base := fd.itemMeta.targetFeatures
  let ownerPath? : Option String :=
    fd.itemMeta.closureOwnerPath? <|>
    fd.traitImplId?.bind fun tid =>
      (getTraitImpl? krate tid).bind fun timpl =>
        match timpl.implTypeArgs.head? with
        | some (.Adt ref) => (getTypeDecl? krate ref.id).bind (·.itemMeta.closureOwnerPath?)
        | _ => none
  match ownerPath? with
  | none => base
  | some owner =>
    let inherited := ownerTfMap.getD (fd.itemMeta.isLocal, owner) []
    inherited.foldl (fun acc f => if acc.contains f then acc else acc ++ [f]) base

private def containsSubstr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

private def isPanicLangItem : Option String → Bool
  | some s => s.startsWith "Panic"
  | none => false

private def isNonNullRef (krate : Crate) (ref : TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map TypeDecl.isNonNull |>.getD false) &&
    ref.generics.types.head?.isSome

private def isNonNullTy (krate : Crate) : Ty → Bool
  | .Adt ref => isNonNullRef krate ref
  | _ => false

private def isDynMetadataRef (krate : Crate) (ref : TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map TypeDecl.isDynMetadata |>.getD false) &&
    ref.generics.types.head?.isSome

private def isDynMetadataTy (krate : Crate) : Ty → Bool
  | .Adt ref => isDynMetadataRef krate ref
  | _ => false

private def tyDefinitelyNoRetag (krate : Crate) (ty : Ty) (fuel : Nat := 12) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar _ | .FnDef _ | .FnPtr _ _ _ | .RawPtr _ _ | .Never | .PtrMetadata _ => true
    | .Array e _ | .Slice e | .Pattern e _ => tyDefinitelyNoRetag krate e fuel'
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else if ref.builtin == some .Box then false
      else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
        ref.generics.types.all fun t => tyDefinitelyNoRetag krate t fuel'
      else match getTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if td.isBox then false
          else if td.isPhantomData || td.isNonNull || td.isDynMetadata then true
          else if td.isUnsafeWrapper then
            match ref.generics.types.head? with
            | some inner => tyDefinitelyNoRetag krate inner fuel'
            | none => false
          else match td.kind with
            | .Struct fs => fs.all fun f => tyDefinitelyNoRetag krate (substTy ref.generics f.ty) fuel'
            | .Enum vs => vs.all fun v => v.fields.all fun f => tyDefinitelyNoRetag krate (substTy ref.generics f.ty) fuel'
            | .Union _ => true
            | .Alias inner => tyDefinitelyNoRetag krate (substTy ref.generics inner) fuel'
            | .Opaque | .Error _ => false
    | _ => false

private def rvalueNeedsRetag : Rvalue → Bool
  | .Use _ b => b
  | .UnaryOp (.Cast (.Transmute _)) _
  | .UnaryOp (.Cast (.Unsize ..)) _
  | .UnaryOp (.Cast (.Concretize ..)) _
  | .UnaryOp (.Cast (.Other "Subtype")) _
  | .Aggregate ..
  | .Repeat .. => true
  | _ => false

private def isLoweredBoxTy (krate : Crate) : Ty → Bool
  | .Adt ref =>
    let isBox := ref.builtin == some .Box ||
      ((getTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
    isBox && ref.generics.types.head?.isSome
  | _ => false

private def unwrapPatternTy : Ty → Ty
  | .Pattern inner _ => unwrapPatternTy inner
  | t => t

private def derefPointeeTy? (krate : Crate) : Ty → Option Ty
  | .Ref pt _ | .RawPtr pt _ => some pt
  | .Pattern inner _ => derefPointeeTy? krate inner
  | ty@(.Adt ref) =>
    if isLoweredBoxTy krate ty || isNonNullTy krate ty then ref.generics.types.head? else none
  | _ => none

/-! ## Lowering Types, TraitRefs, Constants, and Callees -/

mutual
  private partial def lowerPolyTy (krate : Crate) (ptrSize : Nat) (ty : Ty) : LowerM PolyTyId := do
    let mut dynExtra? : Option (Bool × Bool) := none
    let def_ : PolyTyDef ← match ty with
      | .Scalar (.Integer it) => pure (.Int (it.toMini ptrSize))
      | .Scalar .Bool => pure .Bool
      | .Scalar .Char => pure .Char
      | .Scalar (.Float f) => pure (.Unsupported s!"out-of-scope: float: {f}")
      | .Array elem len =>
        let e ← lowerPolyTy krate ptrSize elem
        let c ← lowerPolyConst krate ptrSize len
        pure (.Array e c)
      | .Slice elem => pure (.Slice (← lowerPolyTy krate ptrSize elem))
      | .Ref pointee rk =>
        if let some vtTid := vtablePointeeTraitId? krate pointee then
          pure (.VTablePtr vtTid)
        else
          pure (.Ref rk.toMini (← lowerPolyTy krate ptrSize pointee))
      | .RawPtr pointee _ =>
        if let some vtTid := vtablePointeeTraitId? krate pointee then
          pure (.VTablePtr vtTid)
        else
          pure (.RawPtr (← lowerPolyTy krate ptrSize pointee))
      | .FnDef _ => pure .FnDef
      | .FnPtr abi recvTy? isVariadic =>
        if isVariadic then
          pure (.Unsupported "out-of-scope: c-variadic: C-variadic function pointer")
        else if abi == "Rust" || abi == "C" ||
            (abi == "RustCall" && isFnTraitVTableFnPtr krate recvTy?) then
          pure .FnPtr
        else
          pure (.Unsupported s!"out-of-scope: abi: unsupported function pointer ABI `{abi}`")
      | .Never => pure .Never
      | .DynTrait none _ _ _ =>
        pure (.Unsupported "out-of-scope: dyn-auto-trait: DynTrait without principal trait")
      | .DynTrait (some tid) assocs clauseTids assocTraitArgs =>
        let mut polyAssocs : List (Nat × Nat × List Nat × Option PolyTyId) := []
        for (trTid, aid, sp, ty?) in assocs do
          match ty? with
          | some ty =>
            let st0 ← get
            match (lowerPolyTy krate ptrSize ty).run st0 with
            | .ok (pid, st1) =>
              set st1
              polyAssocs := polyAssocs ++ [(trTid, aid, sp, some pid)]
            | .error _ =>
              -- Preserve a `none` tombstone (`R19-H1`) so `lookupDynAssocWithArgs?` fails closed
              -- instead of falling back to a sibling generic supertrait instantiation.
              polyAssocs := polyAssocs ++ [(trTid, aid, sp, none)]
          | none =>
            polyAssocs := polyAssocs ++ [(trTid, aid, sp, none)]
        let mut polyAssocTraitArgs : List (Option (List PolyTyId × List PolyConst)) := []
        for entry? in assocTraitArgs do
          match entry? with
          | none => polyAssocTraitArgs := polyAssocTraitArgs ++ [none]
          | some (tys, cs) =>
            let st0 ← get
            let act : LowerM (List PolyTyId × List PolyConst) := do
              let ptys ← tys.mapM (lowerPolyTy krate ptrSize)
              let pcs ← cs.mapM (lowerPolyConst krate ptrSize)
              pure (ptys, pcs)
            match act.run st0 with
            | .ok (pair, st1) =>
              set st1
              polyAssocTraitArgs := polyAssocTraitArgs ++ [some pair]
            | .error _ =>
              polyAssocTraitArgs := polyAssocTraitArgs ++ [none]
        let (isFreeze, rawUnpin, rawUnsafeUnpin) := dynTraitMarkers krate clauseTids
        let isPointeeUnpin := rawUnpin && rawUnsafeUnpin
        if rawUnpin != rawUnsafeUnpin then
          dynExtra? := some (rawUnpin, rawUnsafeUnpin)
        pure (.DynTrait tid polyAssocs isFreeze isPointeeUnpin polyAssocTraitArgs)
      | .PtrMetadata pointee => pure (.PtrMetadata (← lowerPolyTy krate ptrSize pointee))
      | .Pattern base pat =>
        match computePrimPattern ptrSize base pat with
        | .ok pp =>
          let b ← lowerPolyTy krate ptrSize base
          pure (.Pattern b pp)
        | .error msg =>
          pure (.Unsupported s!"out-of-scope: pattern: {msg}")
      | .TypeVar v => pure (.TypeVar v.depth v.id)
      | .TraitType tr aid g =>
        let trId ← lowerTraitRef krate ptrSize tr
        let tArgs ← g.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← g.constGenerics.mapM (lowerPolyConst krate ptrSize)
        let trArgs ← g.traitRefs.mapM (lowerTraitRef krate ptrSize)
        pure (.TraitType trId aid tArgs cArgs trArgs)
      | .Error msg => pure (.Unsupported s!"type error: {msg}")
      | .Adt ref =>
        let isBox := ref.builtin == some .Box ||
          ((getTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
        match isBox, ref.generics.types.head? with
        | true, some pt =>
          let ptId ← lowerPolyTy krate ptrSize pt
          let allocId? ← match ref.generics.types[1]? with
            | some allocTy =>
              let isStdGlobal := match normalizeMonoTy krate allocTy with
                | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
                | _ => false
              if isStdGlobal then pure none
              else pure (some (← lowerPolyTy krate ptrSize allocTy))
            | none => pure none
          pure (.Box ptId allocId?)
        | _, _ =>
          if isNonNullRef krate ref then
            match ref.generics.types.head? with
            | some pt =>
              let rawPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize pt))
              pure (.Pattern rawPtrId (some .PatternedPtrNonNull))
            | none => pure (.Unsupported "NonNull missing type arg")
          else if isDynMetadataRef krate ref then
            match ref.generics.types.head? with
            | some pt => pure (.DynMetadata (← lowerPolyTy krate ptrSize pt))
            | none => pure (.Unsupported "DynMetadata missing type arg")
          else if ref.builtin == some .Str then
            let u8Id ← internPolyTy (.Int u8IntTy)
            pure (.Slice u8Id)
          else
            let tArgs ← ref.generics.types.mapM (lowerPolyTy krate ptrSize)
            let cArgs ← ref.generics.constGenerics.mapM (lowerPolyConst krate ptrSize)
            let trArgs ← ref.generics.traitRefs.mapM (lowerTraitRef krate ptrSize)
            pure (.Adt ref.id tArgs cArgs trArgs)
    match dynExtra? with
    | some (rawUnpin, rawUnsafeUnpin) => internDynPolyTy def_ rawUnpin rawUnsafeUnpin
    | none => internPolyTy def_

  private partial def lowerTraitRef (krate : Crate) (ptrSize : Nat) (tr : TraitRef) :
      LowerM TraitRefId := do
    let tid := tr.traitDeclId
    let def_ : PolyTraitRefDef ← match tr.kind with
      | .TraitImpl iref =>
        let tArgs ← iref.generics.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← iref.generics.constGenerics.mapM (lowerPolyConst krate ptrSize)
        let trArgs ← iref.generics.traitRefs.mapM (lowerTraitRef krate ptrSize)
        pure (.TraitImpl iref.id tid tArgs cArgs trArgs)
      | .Clause v => pure (.Clause v.depth v.id tid)
      | .ParentClause base cid =>
        let bId ← lowerTraitRef krate ptrSize base
        let tArgs ← tr.traitGenerics.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← tr.traitGenerics.constGenerics.mapM (lowerPolyConst krate ptrSize)
        pure (.ParentClause bId cid tid tArgs cArgs)
      | .SelfId => pure (.SelfId tid)
      | .BuiltinOrAuto isNoop parentRefs assocTypes isBuiltinClone =>
        if isNoop then
          recordNoopDestructTraitRef krate tr 1
        let pIds ← parentRefs.mapM (lowerTraitRef krate ptrSize)
        let aIds ← assocTypes.mapM fun (aid, ty) =>
          return (aid, ← lowerPolyTy krate ptrSize ty)
        let pointeeSelfTy? ←
          if aIds.isEmpty &&
             ((getTraitDecl? krate tid).map fun td =>
               td.itemMeta.langItem == some "Pointee" ||
               (!td.itemMeta.isLocal && td.itemMeta.name == "core::ptr::metadata::Pointee")) == some true then
            tr.traitGenerics.types[0]?.mapM (lowerPolyTy krate ptrSize)
          else
            pure none
        let isCopyClone := isBuiltinClone && match tr.traitGenerics.types.head? with
          | some selfTy => isProvablyBitwiseCloneTy krate selfTy
          | none => false
        pure (.BuiltinOrAuto tid isNoop pIds aIds pointeeSelfTy? isCopyClone)
      | .Dyn =>
        let tArgs ← tr.traitGenerics.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← tr.traitGenerics.constGenerics.mapM (lowerPolyConst krate ptrSize)
        pure (.Dyn tid tArgs cArgs)
      | .ItemClause base assocId cid gatArgs =>
        let bId ← lowerTraitRef krate ptrSize base
        let tArgs ← gatArgs.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← gatArgs.constGenerics.mapM (lowerPolyConst krate ptrSize)
        let trArgs ← gatArgs.traitRefs.mapM (lowerTraitRef krate ptrSize)
        let traitTArgs ← tr.traitGenerics.types.mapM (lowerPolyTy krate ptrSize)
        let traitCArgs ← tr.traitGenerics.constGenerics.mapM (lowerPolyConst krate ptrSize)
        pure (.ItemClause bId assocId cid tid tArgs cArgs trArgs traitTArgs traitCArgs)
      | .Unknown msg => pure (.Unsupported msg)
    internTraitRefDef def_

  private partial def lowerFnPtr (krate : Crate) (ptrSize : Nat) (fp : FnPtr) :
      LowerM PolyCallee := do
    let tArgs ← fp.generics.types.mapM (lowerPolyTy krate ptrSize)
    let cArgs ← fp.generics.constGenerics.mapM (lowerPolyConst krate ptrSize)
    let trArgs ← fp.generics.traitRefs.mapM (lowerTraitRef krate ptrSize)
    match fp.kind with
    | .Fun fid => pure (.Fun { funId := fid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs })
    | .Trait tr mid =>
      let trId ← lowerTraitRef krate ptrSize tr
      let selfTy? ← tr.traitGenerics.types[0]?.mapM (lowerPolyTy krate ptrSize)
      pure (.Trait trId mid tArgs cArgs trArgs selfTy?)
    | .Builtin b => throw s!"unsupported builtin callee {repr b}"

  private partial def lowerPolyConst (krate : Crate) (ptrSize : Nat) (c : ConstExpr) :
      LowerM PolyConst := do
    match c.kind with
    | .Bool b => return .Bool b
    | .Integer iv => return .Int iv.value (iv.ty.toMini ptrSize)
    | .Char ch => return .Int ch.val.toNat u32IntTy
    | .Var v => return .Var v.depth v.id
    | .SizeOf ty => return .SizeOf (← lowerPolyTy krate ptrSize ty)
    | .AlignOf ty => return .AlignOf (← lowerPolyTy krate ptrSize ty)
    | .TypeId ty => return .TypeId (← lowerPolyTy krate ptrSize ty)
    | .OffsetOf tref vid? fid =>
      return .OffsetOf (← lowerPolyTy krate ptrSize (.Adt tref)) vid? fid
    | .PtrNoProvenance addr => return .PtrNoProvenance addr
    | .FnDef fp | .FnPtr fp =>
      match ← lowerFnPtr krate ptrSize fp with
      | .Fun fr => return .FnPtr fr.funId fr.typeArgs fr.constArgs fr.traitRefs
      | .Trait trId mid tArgs cArgs trArgs selfTy? =>
        return .TraitFnPtr trId mid tArgs cArgs trArgs selfTy?
      | .TraitConstInit _ _ | .StaticInitAddr _ => return .Unsupported "non-fn callee in fn ptr"
    | .Global gid g =>
      let tArgs ← g.types.mapM (lowerPolyTy krate ptrSize)
      let cArgs ← g.constGenerics.mapM (lowerPolyConst krate ptrSize)
      return .GlobalRef gid tArgs cArgs
    | .Discriminant tref vid =>
      match getTypeDecl? krate tref.id with
      | some td =>
        match td.kind with
        | .Enum vs =>
          match vs[vid]? with
          | some v => return .Int v.discriminant.value (v.discriminant.ty.toMini ptrSize)
          | none => return .Unsupported s!"invalid variant {vid}"
        | _ => return .Unsupported "Discriminant on non-enum"
      | none => return .Unsupported s!"missing TypeDecl #{tref.id}"
    | .TraitConst tr cid =>
      return .TraitConst (← lowerTraitRef krate ptrSize tr) cid
    | .Adt (some vid) [] =>
      match c.ty with
      | .Adt tref =>
        match getTypeDecl? krate tref.id with
        | some td =>
          match td.kind with
          | .Enum vs =>
            match vs[vid]? with
            | some v => return .Int v.discriminant.value (v.discriminant.ty.toMini ptrSize)
            | none => return .Unsupported s!"invalid Adt variant {vid}"
          | _ => return .Unsupported "Adt variant const on non-enum"
        | none => return .Unsupported s!"missing TypeDecl #{tref.id}"
      | _ => return .Unsupported "Adt variant const on non-Adt ty"
    | other => return .Unsupported s!"const {repr other}"
end

/-! ## Lowering Places, Operands, Casts, and Rvalues -/

private def unwrapConstCast : ConstExpr → ConstExpr
  | { kind := .Cast inner, .. } => unwrapConstCast inner
  | c => c

private def constNatVal? (c : ConstExpr) : Option Nat :=
  match (unwrapConstCast c).kind with
  | .Integer iv => if iv.value ≥ 0 then some iv.value.toNat else none
  | _ => none

private def operandNatVal? : Operand → Option Nat
  | .Const c => constNatVal? c
  | _ => none

private def adtPackAlign? (krate : Crate) (triple : String) (ty : Ty) (fuel : Nat := 16) :
    Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match unwrapPatternTy ty with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => adtPackAlign? krate triple (substTy ref.generics inner) fuel'
        | _ =>
          let fromRepr : Option Nat := match (td.rawReprOptions triple).alignModif with
            | some (.Pack n) => some n
            | _ => none
          match fromRepr with
          | some n => some n
          | none =>
            let fromLays := td.layouts.findSome? fun (_, l) =>
              match l.repr.alignModif with | some (.Pack n) => some n | _ => none
            match fromLays with
            | some n => some n
            | none =>
              td.monoLayouts.findSome? fun (_, ls) =>
                ls.findSome? fun (_, l) =>
                  match l.repr.alignModif with | some (.Pack n) => some n | _ => none
      | none => none
    | _ => none

/-- Minimum `#[repr(packed(N))]` alignment among all packed structs whose fields are projected
    along `p` before any `.Deref` (returns `none` if `p` does not project through any packed
    struct field). -/
private partial def placePackedMinAlign? (krate : Crate) (triple : String) (p : Place) :
    Option Nat :=
  match p.kind with
  | .Local _ | .Global _ _ => none
  | .Projection base elem =>
    match elem with
    | .Deref => none
    | .Field _ _ =>
      let outer := placePackedMinAlign? krate triple base
      let here := adtPackAlign? krate triple base.ty
      match outer, here with
      | some a, some b => some (Nat.min a b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    | .Index _ _ | .Subslice _ _ _ | .Offset _ _ | .PtrMetadata =>
      placePackedMinAlign? krate triple base

private def tyIsKnownUnsized (krate : Crate) (ty : Ty) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match unwrapPatternTy ty with
    | .Slice _ | .DynTrait _ _ _ _ => true
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else match getTypeDecl? krate ref.id with
        | some td =>
          match td.kind with
          | .Alias inner => tyIsKnownUnsized krate (substTy ref.generics inner) fuel'
          | _ =>
            match td.ptrMetadata with
            | .None => false
            | .Length | .VTable _ => true
            | .InheritFrom inner => tyIsKnownUnsized krate (substTy ref.generics inner) fuel'
        | none => false
    | _ => false

/-- Detect a fixed-size array `Subslice` projection on a packed struct field (`R10-H3`).
    Returns `.ok (some (base, fromIdx, count))` when constant bounds are known, `.error` if
    a packed array subslice has non-constant bounds, and `.ok none` otherwise. -/
private def packedSubsliceInfo? (krate : Crate) (triple : String) (p : Place) :
    Except String (Option (Place × Nat × Nat)) := do
  match p.kind with
  | .Projection base (.Subslice fromOp _ _) =>
    if (placePackedMinAlign? krate triple base).isSome then
      match unwrapPatternTy p.ty with
      | .Array _ lenConst =>
        let some fromIdx := operandNatVal? fromOp
          | throw "out-of-scope: packed-subslice: non-constant Subslice start on packed array"
        let some count := constNatVal? lenConst
          | throw "out-of-scope: packed-subslice: non-constant Subslice length on packed array"
        return some (base, fromIdx, count)
      | _ => return none
    else return none
  | _ => return none

mutual
  private partial def lowerPlace (krate : Crate) (ptrSize : Nat) (p : Place) :
      LowerM PolyPlaceExpr := do
    match p.kind with
    | .Local id => return .Local id
    | .Global gid g =>
      let tArgs ← g.types.mapM (lowerPolyTy krate ptrSize)
      let cArgs ← g.constGenerics.mapM (lowerPolyConst krate ptrSize)
      return .Global gid tArgs cArgs
    | .Projection base elem =>
      let triple := (← get).ti.triple
      match base.kind, elem with
      | .Projection innerBase (.Subslice fromOp _ _), .Index idxOp false =>
        if (placePackedMinAlign? krate triple innerBase).isSome then
          let innerExpr ← lowerPlace krate ptrSize innerBase
          let fromVal ← lowerOperand krate ptrSize fromOp
          let idxVal ← lowerOperand krate ptrSize idxOp
          return .Index innerExpr (.BinOp (.Int .Add) fromVal idxVal)
      | _, _ => pure ()
      let baseExpr ← lowerPlace krate ptrSize base
      match elem with
      | .Deref =>
        let pointeeTy ← lowerPolyTy krate ptrSize p.ty
        return .Deref (.Load baseExpr) pointeeTy
      | .Field none fid =>
        if fid == 0 && isNonNullTy krate base.ty then
          return baseExpr
        else if (fid == 0 || fid == 1) && (isLoweredBoxTy krate base.ty || isDynMetadataTy krate base.ty) then
          let basePt ← lowerPolyTy krate ptrSize base.ty
          let basePtrTy ← internPolyTy (.RawPtr basePt)
          let fieldTy ← lowerPolyTy krate ptrSize p.ty
          let fieldPtrTy ← internPolyTy (.RawPtr fieldTy)
          return .Deref (.UnOp (.Cast (.Transmute fieldPtrTy)) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))) fieldTy
        else
          return .Field baseExpr fid
      | .Field (some vid) fid =>
        let adtId ← match base.ty with
          | .Adt ref => pure ref.id
          | other => throw s!"downcast projection on non-ADT place {repr other}"
        return .Field (.Downcast baseExpr adtId vid) fid
      | .Index off false =>
        return .Index baseExpr (← lowerOperand krate ptrSize off)
      | .Index off true =>
        let usizeId ← internPolyTy (.Int { signed := .Unsigned, size := ⟨ptrSize⟩ })
        let lenVal ← match base.ty with
          | .Array _ len =>
            pure (.Constant (← lowerPolyConst krate ptrSize len) usizeId)
          | _ =>
            let basePt ← lowerPolyTy krate ptrSize base.ty
            let basePtrTy ← internPolyTy (.RawPtr basePt)
            pure (.UnOp .GetMetadata (.AddrOf baseExpr basePtrTy))
        let offVal ← lowerOperand krate ptrSize off
        return .Index baseExpr (.BinOp (.Int .Sub) lenVal offVal)
      | .Subslice fromOp toOp fromEnd =>
        let elemTy ← match base.ty with
          | .Array e _ | .Slice e => pure e
          | other => throw s!"Subslice projection on non-array/slice type {repr other}"
        let usizeId ← internPolyTy (.Int { signed := .Unsigned, size := ⟨ptrSize⟩ })
        let elemPolyId ← lowerPolyTy krate ptrSize elemTy
        let fromVal ← lowerOperand krate ptrSize fromOp
        let toVal ← lowerOperand krate ptrSize toOp
        let basePt ← lowerPolyTy krate ptrSize base.ty
        let basePtrTy ← internPolyTy (.RawPtr basePt)
        let baseAddr : PolyValueExpr := .AddrOf baseExpr basePtrTy
        let baseThin : PolyValueExpr := .UnOp .GetThinPointer baseAddr
        let byteOff : PolyValueExpr := .BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)
        let newThin : PolyValueExpr := .BinOp (.PtrOffset true) baseThin byteOff
        let resPt ← lowerPolyTy krate ptrSize p.ty
        match p.ty with
        | .Slice _ =>
          let lenVal ← match base.ty with
            | .Array _ len =>
              pure (.Constant (← lowerPolyConst krate ptrSize len) usizeId)
            | _ => pure (.UnOp .GetMetadata baseAddr)
          let endIdx := if fromEnd then .BinOp (.Int .Sub) lenVal toVal else toVal
          let newLen : PolyValueExpr := .BinOp (.Int .Sub) endIdx fromVal
          let resPtrTy ← internPolyTy (.RawPtr resPt)
          return .Deref (.BinOp (.ConstructWidePointer resPtrTy) newThin newLen) resPt
        | _ =>
          return .Deref newThin resPt
      | .Offset bytes inBounds =>
        let basePt ← lowerPolyTy krate ptrSize base.ty
        let basePtrTy ← internPolyTy (.RawPtr basePt)
        let baseThin : PolyValueExpr := .UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy)
        let byteVal ← lowerOperand krate ptrSize bytes
        let newThin : PolyValueExpr := .BinOp (.PtrOffset inBounds) baseThin byteVal
        let resPt ← lowerPolyTy krate ptrSize p.ty
        return .Deref newThin resPt
      | .PtrMetadata => throw "unsupported PtrMetadata place projection"

  private partial def coerceMetadataPtr (krate : Crate) (ptrSize : Nat) (ty : Ty)
      (expr : PolyValueExpr) : LowerM PolyValueExpr := do
    match ty with
    | .Ref _ _ | .RawPtr _ _ => return expr
    | .Pattern _ _ =>
      let un := unwrapPatternTy ty
      let ptrTy ← match un with
        | .Ref _ _ | .RawPtr _ _ => lowerPolyTy krate ptrSize un
        | _ =>
          if isLoweredBoxTy krate un || isNonNullTy krate un then
            lowerPolyTy krate ptrSize un
          else
            let pt := (derefPointeeTy? krate un).getD un
            internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize pt))
      return .UnOp (.Cast (.Transmute ptrTy)) expr
    | _ =>
      if isLoweredBoxTy krate ty || isNonNullTy krate ty then
        return expr
      else
        match derefPointeeTy? krate ty with
        | some pt =>
          let ptrTy ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize pt))
          return .UnOp (.Cast (.Transmute ptrTy)) expr
        | none => return expr

  private partial def lowerOperand (krate : Crate) (ptrSize : Nat) (op : Operand) :
      LowerM PolyValueExpr := do
    match op with
    | .Copy p | .Move p =>
      let triple := (← get).ti.triple
      if let some (base, fromIdx, count) ← liftM (m := Except String) (packedSubsliceInfo? krate triple p) then
        let mBase ← lowerPlace krate ptrSize base
        let usizeInt : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }
        let usizeId ← internPolyTy (.Int usizeInt)
        let resPt ← lowerPolyTy krate ptrSize p.ty
        let elemLoads := (List.range count).map fun i =>
          PolyValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) usizeInt) usizeId))
        return .Tuple elemLoads resPt
      match p.kind with
      | .Projection base .PtrMetadata =>
        let baseVal := PolyValueExpr.Load (← lowerPlace krate ptrSize base)
        let ptrVal ← coerceMetadataPtr krate ptrSize base.ty baseVal
        let destPolyTy ← lowerPolyTy krate ptrSize p.ty
        return .UnOp (.GetUserMetadata destPolyTy) ptrVal
      | _ => return .Load (← lowerPlace krate ptrSize p)
    | .Const c =>
      match c.kind with
      | .Char _ =>
        let pc ← lowerPolyConst krate ptrSize c
        let tyId ← lowerPolyTy krate ptrSize c.ty
        let u32Id ← internPolyTy (.Int u32IntTy)
        return .UnOp (.Cast (.Transmute tyId)) (.Constant pc u32Id)
      | .FnDef _ =>
        return .Tuple [] (← unitPolyTy krate)
      | .Repeat val cnt =>
        let tyId ← lowerPolyTy krate ptrSize c.ty
        match cnt.kind with
        | .Integer iv =>
          if iv.value < 0 then throw "negative const Repeat count"
          let mv ← lowerOperand krate ptrSize (.Const val)
          return .Tuple (List.replicate iv.value.toNat mv) tyId
        | _ =>
          let mv ← lowerOperand krate ptrSize (.Const val)
          let mCnt ← lowerPolyConst krate ptrSize cnt
          return .Repeat mv mCnt tyId
      | .Adt (some vid) fields =>
        let tyId ← lowerPolyTy krate ptrSize c.ty
        let some ref := (match c.ty with | .Adt r => some r | _ => none)
          | throw s!"const Adt variant on non-Adt type {repr c.ty}"
        let vals ← fields.mapM fun f => lowerOperand krate ptrSize (.Const f)
        return .Variant ref.id vid (.Tuple vals tyId) tyId
      | .Adt none fields =>
        let tyId ← lowerPolyTy krate ptrSize c.ty
        let vals ← fields.mapM fun f => lowerOperand krate ptrSize (.Const f)
        if isNonNullTy krate c.ty then
          match vals with
          | [v] => return .UnOp (.Cast (.Transmute tyId)) v
          | _ => throw s!"NonNull const Adt expected 1 field, got {vals.length}"
        else if isLoweredBoxTy krate c.ty || isDynMetadataTy krate c.ty then
          match vals with
          | v :: _ => return .UnOp (.Cast (.Transmute tyId)) v
          | [] => throw "Box/DynMetadata const Adt expected at least 1 field, got 0"
        else
          return .Tuple vals tyId
      | .RawMemory bs rels =>
        let tyId ← lowerPolyTy krate ptrSize c.ty
        let gid ← internRawMemGlobal krate c.ty tyId bs rels
        return .Load (.Global gid [] [])
      | _ =>
        let pc ← lowerPolyConst krate ptrSize c
        let tyId ← lowerPolyTy krate ptrSize c.ty
        return .Constant pc tyId
end

private def followStructPath? (krate : Crate) : List Nat → Ty → Option Ty
  | [], ty => some ty
  | path, .Pattern inner _ => followStructPath? krate path inner
  | fIdx :: rest, .Adt ref =>
    match getTypeDecl? krate ref.id with
    | some td =>
      match td.kind with
      | .Struct fs =>
        match fs[fIdx]? with
        | some f => followStructPath? krate rest (substTy ref.generics f.ty)
        | none => none
      | _ => none
    | none => none
  | _, _ => none

private def pointeeVTableTraitId? (krate : Crate) (pt : Ty) (fuel : Nat := 32) : Option TraitDeclId :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pt with
    | .DynTrait tid? _ _ _ => tid?
    | .Pattern inner _ => pointeeVTableTraitId? krate inner fuel'
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.ptrMetadata with
        | .VTable vtId => (getTypeDecl? krate vtId).bind (·.vtableTraitId)
        | .InheritFrom inner => pointeeVTableTraitId? krate (substTy ref.generics inner) fuel'
        | _ => none
      | none => none
    | _ => none

private def nextSuperTraitId? (krate : Crate) (traitId : TraitDeclId) (slotIdx : Nat) :
    Option TraitDeclId :=
  (getTraitDecl? krate traitId).bind fun tr =>
    (tr.superTraitSlots.find? (·.1 == slotIdx)).map (·.2.2)

private def isLeafPtrTy (krate : Crate) : Ty → Bool
  | .Ref _ _ | .RawPtr _ _ => true
  | .Pattern inner _ => isLeafPtrTy krate inner
  | ty@(.Adt _) => isLoweredBoxTy krate ty || isNonNullTy krate ty
  | _ => false

/-- True when a leaf pointer type is lowered to `.PatternedPrim (.Ptr _) _` (`NonNull` / `Pattern`)
    and therefore needs a same-size `.RawPtr` transmute around `GetThinPointer`/`GetMetadata`/
    `ConstructWidePointer` (whereas `&T`, `&mut T`, `*const T`, `*mut T`, and `Box<T>` lower directly
    to `.Ptr _`). -/
private def needsRawPtrWrap (krate : Crate) : Ty → Bool
  | .Ref _ _ | .RawPtr _ _ => false
  | ty@(.Adt _) => !isLoweredBoxTy krate ty
  | _ => true

private def isPhantomDataTy (krate : Crate) : Ty → Bool
  | .Adt ref => ((getTypeDecl? krate ref.id).map TypeDecl.isPhantomData).getD false
  | _ => false

/-- Return the first `DynTrait` principal trait id mentioned anywhere inside `ty` (used to fail
    closed when an opaque or mismatched smart-pointer receiver cannot be structurally upcast in
    `CallIndirect`, `R10-H4`). -/
private def firstDynTraitId? (krate : Crate) (ty : Ty) (fuel : Nat := 16) : Option TraitDeclId :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ty with
    | .DynTrait tid? _ _ _ => tid?
    | .Ref p _ | .RawPtr p _ | .Slice p | .Array p _ | .Pattern p _ | .PtrMetadata p =>
      firstDynTraitId? krate p fuel'
    | .Adt ref =>
      match (getTypeDecl? krate ref.id).bind fun td =>
        match td.kind with | .Alias inner => some (substTy ref.generics inner) | _ => none with
      | some inner => firstDynTraitId? krate inner fuel'
      | none => ref.generics.types.findSome? (firstDynTraitId? krate · fuel')
    | _ => none

/-- Walk `srcTy` and `dstTy` in lockstep through concrete `Struct` ADTs to locate a leaf wide
    pointer whose pointee vtable trait changes from `srcTid` to `dstTid` (`srcTid != dstTid`),
    returning `(fieldPath, srcTid, dstTid)` (`R10-H4`). -/
private def findDynLeafPath? (krate : Crate) (srcTy dstTy : Ty) (fuel : Nat := 16) :
    Option (List Nat × TraitDeclId × TraitDeclId) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if isLeafPtrTy krate srcTy && isLeafPtrTy krate dstTy then
      match derefPointeeTy? krate srcTy, derefPointeeTy? krate dstTy with
      | some sPt, some dPt =>
        match pointeeVTableTraitId? krate sPt, pointeeVTableTraitId? krate dPt with
        | some srcTid, some dstTid =>
          if srcTid != dstTid then some ([], srcTid, dstTid) else none
        | _, _ => none
      | _, _ => none
    else match unwrapPatternTy srcTy, unwrapPatternTy dstTy with
      | .Adt sRef, .Adt dRef =>
        let sKind : Option TypeDeclKind := (getTypeDecl? krate sRef.id).map TypeDecl.kind
        let dKind : Option TypeDeclKind := (getTypeDecl? krate dRef.id).map TypeDecl.kind
        match sKind, dKind with
        | some (.Alias sInner), _ =>
          findDynLeafPath? krate (substTy sRef.generics sInner) dstTy fuel'
        | _, some (.Alias dInner) =>
          findDynLeafPath? krate srcTy (substTy dRef.generics dInner) fuel'
        | some (.Struct fs), some (.Struct _) =>
          if sRef.id != dRef.id then none
          else Id.run do
            for (f, i) in fs.zipIdx do
              let sFTy := substTy sRef.generics f.ty
              let dFTy := substTy dRef.generics f.ty
              if let some (rest, srcTid, dstTid) := findDynLeafPath? krate sFTy dFTy fuel' then
                return some (i :: rest, srcTid, dstTid)
            return none
        | _, _ => none
      | _, _ => none

/-- Walk `path` through concrete `Struct` ADTs until reaching a leaf pointer (`Ref`/`RawPtr`/`Box`/
    `NonNull`), returning `(leafPlace, leafSrcTy, leafDstTy)`. Returns `none` for opaque/non-struct
    wrappers so callers fail closed instead of blindly transmuting the wrapper struct (`R9-H2`). -/
private partial def findLeafPtrPlace? (krate : Crate) (curPlace : PolyPlaceExpr)
    (srcTy destTy : Ty) (path : List Nat) (fuel : Nat := 32) : Option (PolyPlaceExpr × Ty × Ty) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match path with
    | [] =>
      if isLeafPtrTy krate srcTy && isLeafPtrTy krate destTy then
        some (curPlace, srcTy, destTy)
      else none
    | fIdx :: rest =>
      if isLeafPtrTy krate destTy then
        if isLeafPtrTy krate srcTy then some (curPlace, srcTy, destTy) else none
      else match unwrapPatternTy srcTy, unwrapPatternTy destTy with
        | .Adt sRef, .Adt dRef =>
          let sKind : Option TypeDeclKind := (getTypeDecl? krate sRef.id).map TypeDecl.kind
          let dKind : Option TypeDeclKind := (getTypeDecl? krate dRef.id).map TypeDecl.kind
          match sKind, dKind with
          | some (.Alias sInner), _ =>
            findLeafPtrPlace? krate curPlace (substTy sRef.generics sInner) destTy path fuel'
          | _, some (.Alias dInner) =>
            findLeafPtrPlace? krate curPlace srcTy (substTy dRef.generics dInner) path fuel'
          | some (.Struct fs), some (.Struct _) =>
            if sRef.id != dRef.id then none
            else match fs[fIdx]? with
              | some f =>
                findLeafPtrPlace? krate (.Field curPlace fIdx)
                  (substTy sRef.generics f.ty) (substTy dRef.generics f.ty) rest fuel'
              | none => none
          | _, _ => none
        | _, _ => none

/-- Reconstruct a smart-pointer struct along `path` from `curPlace`, replacing only the leaf
    pointer reached by `path` with `coercedLeaf` and preserving every sibling field (`R9-H2`). -/
private partial def rebuildSmartPtrPath (krate : Crate) (ptrSize : Nat)
    (curPlace : PolyPlaceExpr) (srcTy destTy : Ty) (path : List Nat)
    (coercedLeaf : PolyValueExpr) : LowerM PolyValueExpr := do
  if path.isEmpty || isLeafPtrTy krate destTy then
    if !isLeafPtrTy krate srcTy || !isLeafPtrTy krate destTy then
      throw "out-of-scope: coerce-unsized-smart-ptr: mismatched leaf pointer coercion"
    return coercedLeaf
  match path, unwrapPatternTy srcTy, unwrapPatternTy destTy with
  | _, .Adt sRef, _ =>
    if let some { kind := .Alias sInner, .. } := getTypeDecl? krate sRef.id then
      return ← rebuildSmartPtrPath krate ptrSize curPlace (substTy sRef.generics sInner) destTy path coercedLeaf
    match path, unwrapPatternTy destTy with
    | _, .Adt dRef =>
      if let some { kind := .Alias dInner, .. } := getTypeDecl? krate dRef.id then
        return ← rebuildSmartPtrPath krate ptrSize curPlace srcTy (substTy dRef.generics dInner) path coercedLeaf
      match path with
      | fIdx :: rest =>
        if sRef.id != dRef.id then
          throw "out-of-scope: coerce-unsized-smart-ptr: mismatched smart pointer Adt"
        let some td := getTypeDecl? krate sRef.id
          | throw s!"out-of-scope: coerce-unsized-smart-ptr: missing Adt #{sRef.id}"
        let .Struct fs := td.kind
          | throw s!"out-of-scope: coerce-unsized-smart-ptr: opaque or non-struct smart pointer `{td.itemMeta.name}`"
        if fIdx >= fs.length then
          throw s!"out-of-scope: coerce-unsized-smart-ptr: field index {fIdx} out of bounds for `{td.itemMeta.name}`"
        let mut fieldVals : List PolyValueExpr := []
        for (f, i) in fs.zipIdx do
          let sFTy := substTy sRef.generics f.ty
          let dFTy := substTy dRef.generics f.ty
          if i == fIdx then
            let v ← rebuildSmartPtrPath krate ptrSize (.Field curPlace i) sFTy dFTy rest coercedLeaf
            fieldVals := fieldVals ++ [v]
          else
            let ld := PolyValueExpr.Load (.Field curPlace i)
            if beqTy sFTy dFTy then
              fieldVals := fieldVals ++ [ld]
            else if isPhantomDataTy krate sFTy && isPhantomDataTy krate dFTy then
              let dFPId ← lowerPolyTy krate ptrSize dFTy
              fieldVals := fieldVals ++ [.UnOp (.Cast (.Transmute dFPId)) ld]
            else
              throw s!"out-of-scope: coerce-unsized-smart-ptr: sibling field `{f.name}` changed type in `{td.itemMeta.name}`"
        let dstPolyId ← lowerPolyTy krate ptrSize destTy
        return .Tuple fieldVals dstPolyId
      | [] =>
        throw "out-of-scope: coerce-unsized-smart-ptr: mismatched leaf pointer coercion"
    | _, _ =>
      throw "out-of-scope: coerce-unsized-smart-ptr: unsupported smart pointer type"
  | _, _, _ =>
    throw "out-of-scope: coerce-unsized-smart-ptr: unsupported smart pointer type"

private def coerceLeafConcretize (krate : Crate) (ptrSize : Nat)
    (leafVal : PolyValueExpr) (leafSrcTy leafDstTy : Ty) : LowerM PolyValueExpr := do
  let tgt ← lowerPolyTy krate ptrSize leafDstTy
  let srcPtrOp ←
    if !needsRawPtrWrap krate leafSrcTy then pure leafVal
    else
      let some sPt := derefPointeeTy? krate leafSrcTy
        | throw "unsupported Concretize leaf pointer"
      let srcPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize sPt))
      pure (.UnOp (.Cast (.Transmute srcPtrId)) leafVal)
  return .UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer srcPtrOp)

private def coerceLeafUnsize (krate : Crate) (ptrSize : Nat) (metadata : UnsizingMetadata)
    (leafVal : PolyValueExpr) (leafSrcTy leafDstTy : Ty) : LowerM PolyValueExpr := do
  let tgt ← lowerPolyTy krate ptrSize leafDstTy
  if let .VTableUpcast upcastPath := metadata then
    if upcastPath.isEmpty then
      if let (some sPt, some dPt) := (derefPointeeTy? krate leafSrcTy, derefPointeeTy? krate leafDstTy) then
        if let (some sTid, some dTid) := (pointeeVTableTraitId? krate sPt, pointeeVTableTraitId? krate dPt) then
          if sTid != dTid then
            throw s!"supertrait VTableUpcast: empty path cannot upcast trait #{sTid} to #{dTid}"
      return .UnOp (.Cast (.Transmute tgt)) leafVal
    else
      throw "unsupported supertrait VTableUpcast"
  let srcPt? := derefPointeeTy? krate leafSrcTy
  let dstPt? := derefPointeeTy? krate leafDstTy
  let thin ←
    if !needsRawPtrWrap krate leafSrcTy then
      pure (PolyValueExpr.UnOp .GetThinPointer leafVal)
    else
      let some sPt := srcPt? | throw "unsupported Unsize leaf source pointee"
      let srcPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize sPt))
      pure (PolyValueExpr.UnOp .GetThinPointer (.UnOp (.Cast (.Transmute srcPtrId)) leafVal))
  let constructWide : PolyValueExpr → LowerM PolyValueExpr := fun metaVal => do
    if !needsRawPtrWrap krate leafDstTy then
      return .BinOp (.ConstructWidePointer tgt) thin metaVal
    else
      let some dPt := dstPt? | throw "unsupported Unsize leaf dest pointee"
      let dstPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize dPt))
      return .UnOp (.Cast (.Transmute tgt)) (.BinOp (.ConstructWidePointer dstPtrId) thin metaVal)
  let usizeId ← internPolyTy (.Int { signed := .Unsigned, size := ⟨ptrSize⟩ })
  let arrayUnsizeFallback (tag : String) : LowerM PolyValueExpr := do
    match srcPt? with
    | some (.Array _ len) =>
      constructWide (.Constant (← lowerPolyConst krate ptrSize len) usizeId)
    | _ =>
      throw s!"unsupported Unsize cast ({tag})"
  match metadata with
  | .Length len =>
    constructWide (.Constant (← lowerPolyConst krate ptrSize len) usizeId)
  | .VTable traitRef vtableConst =>
    let traitId := traitRef.traitDeclId
    let metaTyId ← internPolyTy (.VTablePtr traitId)
    match (unwrapConstCast vtableConst).kind with
    | .RefGlobal gid g =>
      let tArgs ← g.types.mapM (lowerPolyTy krate ptrSize)
      let cArgs ← g.constGenerics.mapM (lowerPolyConst krate ptrSize)
      let trArgs ← g.traitRefs.mapM (lowerTraitRef krate ptrSize)
      constructWide (.Constant (.VTablePtr gid traitId tArgs cArgs trArgs) metaTyId)
    | .VTableRef ptrTr =>
      let trId ← lowerTraitRef krate ptrSize ptrTr
      constructWide (.Constant (.TraitVTablePtr trId traitId) metaTyId)
    | _ =>
      let trId ← lowerTraitRef krate ptrSize traitRef
      constructWide (.Constant (.TraitVTablePtr trId traitId) metaTyId)
  | .VTableUpcast _ => throw "unreachable"
  | .UnsizeClause _ => arrayUnsizeFallback "UnsizeClause"
  | .CoerceUnsizedClause _ => arrayUnsizeFallback "CoerceUnsizedClause"
  | .Unknown => arrayUnsizeFallback "Unknown"

private def lowerCast (krate : Crate) (ptrSize : Nat) (cast : CastKind)
    (operand : PolyValueExpr) (srcTy destTy : Ty) : LowerM PolyValueExpr := do
  match cast with
  | .Scalar (.Integer it) =>
    let intOp ← match srcTy with
      | .Scalar .Char =>
        let u32Id ← internPolyTy (.Int u32IntTy)
        pure (.UnOp (.Cast (.Transmute u32Id)) operand)
      | .Scalar .Bool =>
        let u8Id ← internPolyTy (.Int u8IntTy)
        pure (.UnOp (.Cast (.Transmute u8Id)) operand)
      | _ => pure operand
    return .UnOp (.Cast (.IntToInt (it.toMini ptrSize))) intOp
  | .Scalar .Char =>
    let asU32 := PolyValueExpr.UnOp (.Cast (.IntToInt u32IntTy)) operand
    let charId ← internPolyTy .Char
    return .UnOp (.Cast (.Transmute charId)) asU32
  | .Scalar (.Float f) => throw s!"out-of-scope: float: scalar cast to {f}"
  | .Scalar other => throw s!"unsupported scalar CastKind {repr other}"
  | .RawPtr _ =>
    let tgt ← lowerPolyTy krate ptrSize destTy
    match srcTy with
    | .RawPtr srcPt _ | .Ref srcPt _ =>
      let srcPtId ← lowerPolyTy krate ptrSize srcPt
      return .UnOp (.Cast (.RawPtrCast srcPtId tgt)) operand
    | _ =>
      return .UnOp (.Cast (.Transmute tgt)) operand
  | .Concretize _ path =>
    if !path.isEmpty && !isLeafPtrTy krate destTy then
      throw "out-of-scope: coerce-unsized-smart-ptr: smart pointer Concretize outside Assign"
    if !isLeafPtrTy krate srcTy || !isLeafPtrTy krate destTy then
      throw "out-of-scope: coerce-unsized-smart-ptr: non-pointer Concretize"
    coerceLeafConcretize krate ptrSize operand srcTy destTy
  | .Transmute _ | .FnPtr _
  | .Other "Subtype" =>
    let tgt ← lowerPolyTy krate ptrSize destTy
    return .UnOp (.Cast (.Transmute tgt)) operand
  | .Other "BoxDerefTransmute" =>
    throw "BoxDerefTransmute outside top-level Assign (missing Validate)"
  | .Other "FnDefToFnPtr" =>
    let tgt ← lowerPolyTy krate ptrSize destTy
    match srcTy with
    | .FnDef fp =>
      match ← lowerFnPtr krate ptrSize fp with
      | .Fun fr => return .Constant (.FnPtr fr.funId fr.typeArgs fr.constArgs fr.traitRefs) tgt
      | .Trait tr mid tArgs cArgs trArgs selfTy? =>
        return .Constant (.TraitFnPtr tr mid tArgs cArgs trArgs selfTy?) tgt
      | .TraitConstInit _ _ | .StaticInitAddr _ => throw "unexpected non-fn callee in FnDefToFnPtr"
    | other => throw s!"unexpected source type for FnDefToFnPtr: {repr other}"
  | .Other "FnPtrToUnsafe" => return operand
  | .Unsize _ metadata path =>
    if !path.isEmpty && !isLeafPtrTy krate destTy then
      throw "out-of-scope: coerce-unsized-smart-ptr: smart pointer Unsize outside Assign"
    if !isLeafPtrTy krate srcTy || !isLeafPtrTy krate destTy then
      throw "out-of-scope: coerce-unsized-smart-ptr: non-pointer Unsize"
    coerceLeafUnsize krate ptrSize metadata operand srcTy destTy
  | .Other tag => throw s!"unsupported CastKind `{tag}`"

private def lowerRvalue (krate : Crate) (ptrSize : Nat) (rval : Rvalue) (destTy : Ty) :
    LowerM PolyValueExpr := do
  match rval with
  | .Use op _ => lowerOperand krate ptrSize op
  | .Ref place bk =>
    let target ← lowerPlace krate ptrSize place
    let mutbl : Mutability := match bk with
      | .Mut | .TwoPhaseMut | .UniqueImmutable => .Mutable
      | _ => .Immutable
    let pt ← lowerPolyTy krate ptrSize place.ty
    let ptrTy ← internPolyTy (.Ref mutbl pt)
    return .AddrOf target ptrTy
  | .RawPtr place _ =>
    let target ← lowerPlace krate ptrSize place
    let pt ← lowerPolyTy krate ptrSize place.ty
    let ptrTy ← internPolyTy (.RawPtr pt)
    return .AddrOf target ptrTy
  | .Discriminant place =>
    let placeTy ← lowerPolyTy krate ptrSize place.ty
    let disc := PolyValueExpr.GetDiscriminant (← lowerPlace krate ptrSize place) (some placeTy)
    let un := unwrapPatternTy destTy
    match un with
    | .Scalar (.Integer it) =>
      let castExpr := PolyValueExpr.UnOp (.Cast (.IntToInt (it.toMini ptrSize))) disc
      if destTy == un then
        return castExpr
      else
        let tgt ← lowerPolyTy krate ptrSize destTy
        return .UnOp (.Cast (.Transmute tgt)) castExpr
    | _ => return disc
  | .Aggregate kind ops =>
    let vals ← ops.mapM (lowerOperand krate ptrSize)
    let tyId ← lowerPolyTy krate ptrSize destTy
    match kind with
    | .Adt ref (some vid) _ =>
      return .Variant ref.id vid (.Tuple vals tyId) tyId
    | .Adt _ none (some fid) =>
      match vals.head? with
      | some v => return .Union fid v tyId
      | none => throw "empty union aggregate"
    | .Adt _ none none | .Array _ _ =>
      match kind with
      | .Adt ref none none =>
        if isNonNullRef krate ref then
          match vals with
          | [v] => return .UnOp (.Cast (.Transmute tyId)) v
          | _ => throw s!"NonNull Adt aggregate expected 1 field, got {vals.length}"
        else if isLoweredBoxTy krate destTy || isDynMetadataTy krate destTy then
          match vals with
          | v :: _ => return .UnOp (.Cast (.Transmute tyId)) v
          | [] => throw "Box/DynMetadata Adt aggregate expected at least 1 field, got 0"
        else
          return .Tuple vals tyId
      | _ => return .Tuple vals tyId
    | .RawPtr _ _ =>
      match vals with
      | [thin, metaVal] =>
        return .BinOp (.ConstructWidePointer tyId true) thin metaVal
      | _ => throw "RawPtr aggregate expects 2 operands"
  | .UnaryOp op operand =>
    let inner ← lowerOperand krate ptrSize operand
    match op with
    | .Not =>
      match operandTy operand with
      | .Scalar .Bool => return .UnOp .BoolNot inner
      | _ => return .UnOp (.Int .BitNot) inner
    | .Neg mode =>
      match mode with
      | .Wrap => return .UnOp (.Int .Neg) inner
      | .UB =>
        let un := unwrapPatternTy (operandTy operand)
        match un with
        | .Scalar (.Integer it) =>
          let mt := it.toMini ptrSize
          let ity ← internPolyTy (.Int mt)
          return .BinOp (.Int .SubUnchecked) (.Constant (.Int 0 mt) ity) inner
        | _ => throw "UnOp::Neg .UB on non-integer"
      | .Panic => throw "out-of-scope: overflow-panic: UnOp::Neg"
    | .Cast ck => lowerCast krate ptrSize ck inner (operandTy operand) destTy
    | .PtrMetadata =>
      let ptrVal ← coerceMetadataPtr krate ptrSize (operandTy operand) inner
      let destPolyTy ← lowerPolyTy krate ptrSize destTy
      return .UnOp (.GetUserMetadata destPolyTy) ptrVal
    | .VTableLookup tref fieldKey =>
      if !(fieldKey == "Drop" || fieldKey.startsWith "Method:") then
        throw s!"unsupported VTableLookup field `{fieldKey}`"
      let some td := getTypeDecl? krate tref.id
        | throw s!"VTableLookup: missing TypeDecl #{tref.id}"
      let some (_, idx) := td.vtableFields.find? (·.1 == fieldKey)
        | throw s!"VTableLookup: missing field `{fieldKey}` in vtable `{td.itemMeta.name}`"
      let isAlreadyVtPtr : Bool := match operandTy operand, td.vtableTraitId with
        | .Ref pt _, some vtTid | .RawPtr pt _, some vtTid =>
          vtablePointeeTraitId? krate pt == some vtTid
        | _, _ => false
      let vtExpr ← if isAlreadyVtPtr then pure inner else match td.vtableTraitId with
        | some vtTid =>
          let vtPtrTy ← internPolyTy (.VTablePtr vtTid)
          pure (.UnOp (.Cast (.Transmute vtPtrTy)) inner)
        | none => pure inner
      let lookup : PolyValueExpr := .UnOp (.VTableMethodLookup idx) vtExpr
      match destTy with
      | .FnPtr _ _ _ => return lookup
      | _ =>
        let tgt ← lowerPolyTy krate ptrSize destTy
        return .UnOp (.Cast (.Transmute tgt)) lookup
  | .BinaryOp op lhs rhs =>
    let lRaw ← lowerOperand krate ptrSize lhs
    let rRaw ← lowerOperand krate ptrSize rhs
    let ltyRaw := operandTy lhs
    let rtyRaw := operandTy rhs
    let lty := unwrapPatternTy ltyRaw
    let rty := unwrapPatternTy rtyRaw
    let l ← match ltyRaw with
      | .Pattern _ _ =>
        let uty ← lowerPolyTy krate ptrSize lty
        pure (.UnOp (.Cast (.Transmute uty)) lRaw)
      | _ => pure lRaw
    let r ← match rtyRaw with
      | .Pattern _ _ =>
        let uty ← lowerPolyTy krate ptrSize rty
        pure (.UnOp (.Cast (.Transmute uty)) rRaw)
      | _ => pure rRaw
    let isBool := lty == .Scalar .Bool
    let pop : PolyBinOp ← match op with
      | .Add .Wrap => pure (.Int .Add)
      | .Add .UB => pure (.Int .AddUnchecked)
      | .Add .Panic => throw "out-of-scope: overflow-panic: BinOp::Add"
      | .Sub .Wrap => pure (.Int .Sub)
      | .Sub .UB => pure (.Int .SubUnchecked)
      | .Sub .Panic => throw "out-of-scope: overflow-panic: BinOp::Sub"
      | .Mul .Wrap => pure (.Int .Mul)
      | .Mul .UB => pure (.Int .MulUnchecked)
      | .Mul .Panic => throw "out-of-scope: overflow-panic: BinOp::Mul"
      | .Div .Panic => throw "out-of-scope: overflow-panic: BinOp::Div"
      | .Div _ => pure (.Int .Div)
      | .Rem .Panic => throw "out-of-scope: overflow-panic: BinOp::Rem"
      | .Rem _ => pure (.Int .Rem)
      | .Shl .Wrap => pure (.Int .Shl)
      | .Shl .UB => pure (.Int .ShlUnchecked)
      | .Shl .Panic => throw "out-of-scope: overflow-panic: BinOp::Shl"
      | .Shr .Wrap => pure (.Int .Shr)
      | .Shr .UB => pure (.Int .ShrUnchecked)
      | .Shr .Panic => throw "out-of-scope: overflow-panic: BinOp::Shr"
      | .AddChecked => pure (.IntWithOverflow .Add)
      | .SubChecked => pure (.IntWithOverflow .Sub)
      | .MulChecked => pure (.IntWithOverflow .Mul)
      | .BitAnd => pure (if isBool then .BoolBitAnd else .Int .BitAnd)
      | .BitOr => pure (if isBool then .BoolBitOr else .Int .BitOr)
      | .BitXor => pure (if isBool then .BoolXor else .Int .BitXor)
      | .Eq => pure (.Rel .Eq)
      | .Ne => pure (.Rel .Ne)
      | .Lt => pure (.Rel .Lt)
      | .Le => pure (.Rel .Le)
      | .Gt => pure (.Rel .Gt)
      | .Ge => pure (.Rel .Ge)
      | .Cmp => pure (.Rel .Cmp)
      | .Offset => throw "unsupported BinOp::Offset (unscaled raw pointer offset)"
    let binExpr ←
      if lty == .Scalar .Char then
        match pop with
        | .Rel _ =>
          let u32Ty ← internPolyTy (.Int { signed := .Unsigned, size := Specr.Size.fromBytesConst 4 })
          let l' : PolyValueExpr := .UnOp (.Cast (.Transmute u32Ty)) l
          let r' : PolyValueExpr := .UnOp (.Cast (.Transmute u32Ty)) r
          pure (PolyValueExpr.BinOp pop l' r')
        | _ => pure (PolyValueExpr.BinOp pop l r)
      else
        pure (PolyValueExpr.BinOp pop l r)
    match pop, destTy with
    | .Rel .Cmp, .Scalar (.Integer _) => return binExpr
    | .Rel .Cmp, _ =>
      let ordTy ← lowerPolyTy krate ptrSize destTy
      return .UnOp (.Cast (.Transmute ordTy)) binExpr
    | _, _ => return binExpr
  | .NullaryOp nop ty =>
    match nop with
    | .SizeOf => return .SizeOf (← lowerPolyTy krate ptrSize ty)
    | .AlignOf => return .AlignOf (← lowerPolyTy krate ptrSize ty)
    | .UbChecks =>
      let bId ← internPolyTy .Bool
      return .Constant (.Bool krate.runtimeChecks.ubChecks) bId
    | .OverflowChecks =>
      let bId ← internPolyTy .Bool
      return .Constant (.Bool krate.runtimeChecks.overflowChecks) bId
    | .ContractChecks =>
      let bId ← internPolyTy .Bool
      return .Constant (.Bool krate.runtimeChecks.contractChecks) bId
    | .OffsetOf _ => throw "unsupported NullaryOp::OffsetOf"
  | .Len place _ sizeOpt =>
    match sizeOpt with
    | some c =>
      let usizeId ← internPolyTy (.Int { signed := .Unsigned, size := ⟨ptrSize⟩ })
      return .Constant (← lowerPolyConst krate ptrSize c) usizeId
    | none =>
      let p ← lowerPlace krate ptrSize place
      let pt ← lowerPolyTy krate ptrSize place.ty
      let ptrTy ← internPolyTy (.RawPtr pt)
      return .UnOp .GetMetadata (.AddrOf p ptrTy)
  | .Repeat val _ count =>
    let v ← lowerOperand krate ptrSize val
    let tyId ← lowerPolyTy krate ptrSize destTy
    match count.kind with
    | .Integer iv =>
      if iv.value < 0 then throw "negative Repeat count"
      return .Tuple (List.replicate iv.value.toNat v) tyId
    | _ =>
      let cnt ← lowerPolyConst krate ptrSize count
      return .Repeat v cnt tyId
  | .ShallowInitBox op _ =>
    let v ← lowerOperand krate ptrSize op
    let tyId ← lowerPolyTy krate ptrSize destTy
    return .UnOp (.Cast (.Transmute tyId)) v
  | .Unsupported tag =>
    if containsSubstr tag "Coroutine" then
      throw s!"out-of-scope: coroutine: Rvalue `{tag}`"
    else
      throw s!"unsupported Rvalue `{tag}`"

/-! ## Special / Intrinsic Function Synthesis & CFG Lowering -/

private inductive SynthKind where
  | unOp (op : PolyUnOp)
  | binOp (op : PolyBinOp)
  | arithOffset
  | ptrOffsetFrom (unsigned : Bool)
  | intrinsic (op : PolyIntrinsicOp)
  | abort
  | noopUnit
  | miriPromiseAligned
  | constFalse
  | sizeOfT
  | alignOfT
  | computeLayoutVal (isAlign : Bool)
  | allocZeroed
  | realloc
  | selectUnpredictable
  | intMinMax (isMax : Bool)
  | copyNonoverlapping
  | copy
  | compareBytes
  | writeBytes
  | typedSwap
  | rotate (isLeft : Bool)
  | ctlz (nonzero : Bool)
  | cttz (nonzero : Bool)
  | bitreverse
  | bswap
  | saturating (isAdd : Bool)
  | idArg0
  | specialOp (sop : String)
  | fallback (fbId : FunDeclId) (fbGens : GenericArgs)

private structure WidthOpSpec where
  byteSize : Nat
  bits : Nat
  intTy : IntType
  tyId : PolyTyId
  uMax : Int

private structure SynthCfgBuilder where
  locals : List (Nat × PolyTyId)
  nextLocal : Nat
  blocks : List (Nat × PolyBasicBlock) := []
  nextBb : Nat := 1

private def allocSynthLocal (b : SynthCfgBuilder) (tyId : PolyTyId) : Nat × SynthCfgBuilder :=
  let id := b.nextLocal
  (id, { b with locals := b.locals ++ [(id, tyId)], nextLocal := id + 1 })

private def allocSynthBb (b : SynthCfgBuilder) : Nat × SynthCfgBuilder :=
  let id := b.nextBb
  (id, { b with nextBb := id + 1 })

private def pushSynthBb (b : SynthCfgBuilder) (bbId : Nat) (blk : PolyBasicBlock) : SynthCfgBuilder :=
  { b with blocks := b.blocks ++ [(bbId, blk)] }

private def mkIntWidthSpecs : LowerM (List WidthOpSpec) := do
  let mut out : List WidthOpSpec := []
  for sz in [1, 2, 4, 8, 16] do
    let bits := 8 * sz
    let intTy : IntType := { signed := .Unsigned, size := ⟨sz⟩ }
    let tyId ← internPolyTy (.Int intTy)
    out := out ++ [{ byteSize := sz, bits, intTy, tyId, uMax := Int.ofNat ((1 <<< bits) - 1) }]
  return out

private def synthByIntWidth (ptrSize : Nat) (inpRawTy : Ty) (inpPolyTy : PolyTyId)
    (initLocals : List (Nat × PolyTyId)) (initNextLocal : Nat)
    (entryStmts : List PolyStatement)
    (emitBranch : WidthOpSpec → Nat → SynthCfgBuilder → LowerM (Nat × SynthCfgBuilder)) :
    LowerM (List (Nat × PolyTyId) × List (Nat × PolyBasicBlock)) := do
  let specs ← mkIntWidthSpecs
  let mut b : SynthCfgBuilder := { locals := initLocals, nextLocal := initNextLocal, nextBb := 1 }
  let (exitBb, b1) := allocSynthBb b
  b := pushSynthBb b1 exitBb { statements := [], terminator := .Return, kind := .Regular }
  match inpRawTy with
  | .Scalar (.Integer it) =>
    let targetBytes := (it.toMini ptrSize).size.bytes.toNat
    let some w := specs.find? (·.byteSize == targetBytes)
      | throw s!"unsupported integer width {targetBytes} in synthesized intrinsic"
    let (brStart, b2) ← emitBranch w exitBb b
    b := pushSynthBb b2 0 { statements := entryStmts, terminator := .Goto brStart, kind := .Regular }
    return (b.locals, b.blocks)
  | _ =>
    let (abortBb, bAbort) := allocSynthBb b
    b := pushSynthBb bAbort abortBb {
      statements := []
      terminator := .Intrinsic .Abort [] (.Local 0) none
      kind := .Regular
    }
    let mut cases : List (Int × Nat) := []
    for w in specs do
      let (brStart, bNext) ← emitBranch w exitBb b
      b := bNext
      cases := cases ++ [(Int.ofNat w.byteSize, brStart)]
    b := pushSynthBb b 0 {
      statements := entryStmts
      terminator := .Switch (.SizeOf inpPolyTy) cases abortBb
      kind := .Regular
    }
    return (b.locals, b.blocks)

private def crateHasCustomGlobalAllocator (krate : Crate) : Bool :=
  krate.funDecls.any fun fdOpt =>
    match fdOpt with
    | some fd =>
      (fd.itemMeta.hasRustcAllocatorAttr &&
        (fd.body.isSome || fd.itemMeta.isLocal || !fd.itemMeta.name.startsWith "alloc::alloc::__rust_")) ||
      (fd.isLinkedCustomExtern &&
        (fd.itemMeta.name == "alloc::alloc::__rust_alloc" ||
         fd.itemMeta.name == "alloc::alloc::__rust_dealloc" ||
         fd.itemMeta.name == "alloc::alloc::__rust_alloc_zeroed" ||
         fd.itemMeta.name == "alloc::alloc::__rust_realloc"))
    | none => false

private def crateHasCustomAllocErrorHandler (krate : Crate) : Bool :=
  krate.funDecls.any fun fdOpt =>
    match fdOpt with
    | some fd =>
      (fd.isLinkedCustomExtern &&
        fd.itemMeta.name == "alloc::alloc::__rust_alloc_error_handler") ||
      (fd.itemMeta.shortName == "__rust_alloc_error_handler" &&
        (fd.body.isSome || fd.itemMeta.isLocal || !fd.itemMeta.name.startsWith "alloc::alloc::"))
    | none => false

private def recognizeSynth (fd : FunDecl) (hasCustomGlobalAlloc : Bool := false)
    (hasCustomAllocErr : Bool := false)
    (allowHarnessIntrinsics : Bool := false) : Option SynthKind :=
  let isForeign := !fd.itemMeta.isLocal
  if isForeign && fd.itemMeta.name == "core::mem::size_of" then some .sizeOfT
  else if isForeign && fd.itemMeta.name == "core::mem::align_of" then some .alignOfT
  else if allowHarnessIntrinsics && fd.body.isNone && fd.itemMeta.shortName == "minirust_print" then some (.intrinsic .PrintStdout)
  else if allowHarnessIntrinsics && fd.body.isNone && fd.itemMeta.name.startsWith "intrinsics::" then
    match fd.itemMeta.shortName with
    | "print" => some (.intrinsic .PrintStdout)
    | "eprint" => some (.intrinsic .PrintStderr)
    | "exit" => some (.intrinsic .Exit)
    | "allocate" => some (.intrinsic .Allocate)
    | "deallocate" => some (.intrinsic .Deallocate)
    | "spawn" => some (.intrinsic .Spawn)
    | "join" => some (.intrinsic .Join)
    | "atomic_store" => some (.intrinsic .AtomicStore)
    | "atomic_load" => some (.intrinsic .AtomicLoad)
    | "compare_exchange" => some (.intrinsic .AtomicCompareExchange)
    | _ => none
  else if isPanicLangItem fd.itemMeta.langItem then some .abort
  else if isForeign && fd.itemMeta.name == "std::panicking::panicking" then some .constFalse
  else if isForeign && fd.itemMeta.name.startsWith "core::panicking::" &&
      fd.signature.output == .Never then
    some .abort
  else if isForeign && fd.body.isNone &&
      fd.itemMeta.name == "alloc::alloc::__rust_alloc_error_handler" then
    if hasCustomAllocErr then some (.specialOp "alloc-error-handler:unsupported")
    else some .abort
  else if isForeign && fd.body.isNone &&
      fd.itemMeta.name == "alloc::alloc::handle_alloc_error" then
    some .abort
  else if isForeign && fd.body.isNone &&
      (fd.itemMeta.name == "alloc::alloc::__rust_no_alloc_shim_is_unstable_v2" ||
       fd.itemMeta.name == "core::hint::spin_loop::miri_spin_loop") then
    some .noopUnit
  else if isForeign && fd.body.isNone &&
      fd.itemMeta.name == "core::intrinsics::miri_promise_symbolic_alignment::miri_promise_symbolic_alignment" then
    some .miriPromiseAligned
  else if isForeign && fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_alloc" then
    if hasCustomGlobalAlloc then some (.specialOp "global-allocator:unsupported")
    else some (.intrinsic .Allocate)
  else if isForeign && fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_dealloc" then
    if hasCustomGlobalAlloc then some (.specialOp "global-allocator:unsupported")
    else some (.intrinsic .Deallocate)
  else if isForeign && fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_alloc_zeroed" then
    if hasCustomGlobalAlloc then some (.specialOp "global-allocator:unsupported")
    else some .allocZeroed
  else if isForeign && fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_realloc" then
    if hasCustomGlobalAlloc then some (.specialOp "global-allocator:unsupported")
    else some .realloc
  else match fd.intrinsicName with
    | some "size_of" => some .sizeOfT
    | some "align_of" => some .alignOfT
    | some "size_of_val" => some (.computeLayoutVal false)
    | some "align_of_val" => some (.computeLayoutVal true)
    | some "abort_immediate" => some .abort
    | some "assume" => some (.intrinsic .Assume)
    | some "raw_eq" => some (.intrinsic .RawEq)
    | some "ctpop" => some (.unOp (.Int .CountOnes))
    | some "exact_div" => some (.binOp (.Int .DivExact))
    | some "unchecked_add" => some (.binOp (.Int .AddUnchecked))
    | some "unchecked_sub" => some (.binOp (.Int .SubUnchecked))
    | some "unchecked_mul" => some (.binOp (.Int .MulUnchecked))
    | some "unchecked_shl" => some (.binOp (.Int .ShlUnchecked))
    | some "unchecked_shr" => some (.binOp (.Int .ShrUnchecked))
    | some "add_with_overflow" => some (.binOp (.IntWithOverflow .Add))
    | some "sub_with_overflow" => some (.binOp (.IntWithOverflow .Sub))
    | some "mul_with_overflow" => some (.binOp (.IntWithOverflow .Mul))
    | some "arith_offset" => some .arithOffset
    | some "ptr_offset_from" => some (.ptrOffsetFrom false)
    | some "ptr_offset_from_unsigned" => some (.ptrOffsetFrom true)
    | some "is_val_statically_known" => some (.specialOp "is_val_statically_known")
    | some "needs_drop" => some (.specialOp "needs_drop")
    | some "assert_inhabited" => some (.specialOp "assert_inhabited")
    | some "assert_zero_valid" => some (.specialOp "assert_zero_valid")
    | some "cold_path" => some .noopUnit
    | some "select_unpredictable" => some .selectUnpredictable
    | some "integer_max" => some (.intMinMax true)
    | some "integer_min" => some (.intMinMax false)
    | some "copy_nonoverlapping" => some .copyNonoverlapping
    | some "copy" => some .copy
    | some "compare_bytes" => some .compareBytes
    | some "write_bytes" => some .writeBytes
    | some "typed_swap_nonoverlapping" => some .typedSwap
    | some "rotate_left" => some (.rotate true)
    | some "rotate_right" => some (.rotate false)
    | some "ctlz" => some (.ctlz false)
    | some "ctlz_nonzero" => some (.ctlz true)
    | some "cttz" => some (.cttz false)
    | some "cttz_nonzero" => some (.cttz true)
    | some "bitreverse" => some .bitreverse
    | some "bswap" => some .bswap
    | some "saturating_add" => some (.saturating true)
    | some "saturating_sub" => some (.saturating false)
    | some "atomic_load" => some (.specialOp "atomic:load")
    | some "atomic_store" => some (.specialOp "atomic:store")
    | some "atomic_xadd" => some (.specialOp "atomic:xadd")
    | some "atomic_xsub" => some (.specialOp "atomic:xsub")
    | some "atomic_xchg" => some (.specialOp "atomic:xchg")
    | some "atomic_or" => some (.specialOp "atomic:or")
    | some "atomic_and" => some (.specialOp "atomic:and")
    | some "atomic_xor" => some (.specialOp "atomic:xor")
    | some "atomic_fence" | some "atomic_singlethreadfence" => some (.specialOp "atomic:fence")
    | some "atomic_cxchg" => some (.specialOp "atomic:cxchg")
    | some "atomic_cxchgweak" => some (.specialOp "atomic:cxchgweak")
    | some "black_box" => some .idArg0
    | some "const_allocate" | some "const_deallocate" | some "const_make_global" =>
      some (.specialOp "const-heap:unsupported")
    | some "type_id" | some "type_name" => none
    | some _ =>
      if fd.intrinsicFallbackIsSpec then
        match fd.intrinsicFallback? with
        | some (fbId, fbGens) => some (.fallback fbId fbGens)
        | none => none
      else none
    | none => none

private def synthesizeFunction (krate : Crate) (ptrSize : Nat) (fd : FunDecl) (sk : SynthKind)
    (ownerTfMap : Std.HashMap (Bool × String) (List String) := {}) :
    LowerM PolyFunction := do
  let retTy ← lowerPolyTy krate ptrSize fd.signature.output
  let mut locals : List (Nat × PolyTyId) := [(0, retTy)]
  let mut args : List Nat := []
  for (inp, idx) in fd.signature.inputs.zipIdx do
    let lid := idx + 1
    locals := locals ++ [(lid, ← lowerPolyTy krate ptrSize inp)]
    args := args ++ [lid]
  let mut nextExtraLocal : Nat := args.length + 1
  let usizeIntTy : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }
  let usizeTy ← internPolyTy (.Int usizeIntTy)
  let u8Ty ← internPolyTy (.Int u8IntTy)
  let u8PtrTy ← internPolyTy (.RawPtr u8Ty)
  let coerceToUsize (lid : Nat) (ty : Ty) : PolyValueExpr :=
    match ty with
    | .Scalar (.Integer _) => .Load (.Local lid)
    | _ => .UnOp (.Cast (.Transmute usizeTy)) (.Load (.Local lid))
  let coerceToRawPtr (lid : Nat) (ty : Ty) : PolyValueExpr :=
    match ty with
    | .RawPtr _ _ => .Load (.Local lid)
    | _ => .UnOp (.Cast (.Transmute u8PtrTy)) (.Load (.Local lid))
  let isRawPtrTy : Ty → Bool
    | .RawPtr _ _ => true
    | _ => false
  let entryStmts : List PolyStatement := args.map fun lid => .Validate (.Local lid) true
  let mut blocks : List (Nat × PolyBasicBlock) := []
  let mut specialOp? : Option String := none
  let zeroU : PolyValueExpr := .Constant (.Int 0 usizeIntTy) usizeTy
  let oneU : PolyValueExpr := .Constant (.Int 1 usizeIntTy) usizeTy
  let isizeMaxVal : Int := Int.ofNat ((1 <<< (ptrSize * 8 - 1)) - 1)
  let isizeMaxU : PolyValueExpr := .Constant (.Int isizeMaxVal usizeIntTy) usizeTy
  let nullRawPtr : PolyValueExpr := .UnOp (.Cast (.Transmute u8PtrTy)) zeroU
  let ptrNonNull (pExpr : PolyValueExpr) : PolyValueExpr :=
    .BinOp (.Rel .Ne) pExpr nullRawPtr
  -- Zero-byte / ZST operations allow null pointers (`core::ub_checks::maybe_is_aligned_and_not_null`,
  -- Miri, and TCB `BasicMemory.checkPtr`), while alignment remains unconditional (`R26-M1`).
  let ptrNonNullIfNonZero (pExpr totalExpr : PolyValueExpr) : PolyValueExpr :=
    .BinOp .BoolBitOr (.BinOp (.Rel .Eq) totalExpr zeroU) (ptrNonNull pExpr)
  let ptrAddrAligned (pExpr : PolyValueExpr) (pointee : PolyTyId) : PolyValueExpr :=
    let pAddr := PolyValueExpr.UnOp (.Cast (.Transmute usizeTy)) pExpr
    let mask := PolyValueExpr.BinOp (.Int .Sub) (.Constant (.AlignOf pointee) usizeTy) oneU
    .BinOp (.Rel .Eq) (.BinOp (.Int .BitAnd) pAddr mask) zeroU
  let ptrsDisjoint (p1 p2 totalExpr : PolyValueExpr) : PolyValueExpr :=
    let a1 := PolyValueExpr.UnOp (.Cast (.Transmute usizeTy)) p1
    let a2 := PolyValueExpr.UnOp (.Cast (.Transmute usizeTy)) p2
    let b1 := PolyValueExpr.BinOp .BoolBitAnd (.BinOp (.Rel .Le) a1 a2)
      (.BinOp (.Rel .Ge) (.BinOp (.Int .Sub) a2 a1) totalExpr)
    let b2 := PolyValueExpr.BinOp .BoolBitAnd (.BinOp (.Rel .Le) a2 a1)
      (.BinOp (.Rel .Ge) (.BinOp (.Int .Sub) a1 a2) totalExpr)
    .BinOp .BoolBitOr b1 b2
  let rustAllocPrecond (sizeExpr alignExpr : PolyValueExpr) : PolyValueExpr :=
    let szPos := PolyValueExpr.BinOp (.Rel .Gt) sizeExpr zeroU
    let alNz := PolyValueExpr.BinOp (.Rel .Ne) alignExpr zeroU
    let alPow2 := PolyValueExpr.BinOp (.Rel .Eq)
      (.BinOp (.Int .BitAnd) alignExpr (.BinOp (.Int .Sub) alignExpr oneU)) zeroU
    let alMax := PolyValueExpr.BinOp (.Rel .Le) alignExpr isizeMaxU
    let szMax := PolyValueExpr.BinOp (.Rel .Le) sizeExpr
      (.BinOp (.Int .Sub) isizeMaxU (.BinOp (.Int .Sub) alignExpr oneU))
    [alNz, alPow2, alMax, szMax].foldl (fun acc c => .BinOp .BoolBitAnd acc c) szPos
  let isRustAllocFn := !fd.itemMeta.isLocal && fd.itemMeta.name.startsWith "alloc::alloc::__rust_"
  match sk with
    | .unOp op =>
      match args with
      | [a0] =>
        let raw := PolyValueExpr.UnOp op (.Load (.Local a0))
        let res := match op, fd.signature.output with
          | .Int .CountOnes, .Scalar (.Integer it) =>
            let mt := it.toMini ptrSize
            if mt == u32IntTy then raw else .UnOp (.Cast (.IntToInt mt)) raw
          | _, _ => raw
        let assign := PolyStatement.Assign (.Local 0) res
        blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
      | _ => throw s!"expected 1 arg for unary intrinsic `{fd.itemMeta.name}`"
    | .binOp op =>
      match args with
      | [a0, a1] =>
        let assign := PolyStatement.Assign (.Local 0) (.BinOp op (.Load (.Local a0)) (.Load (.Local a1)))
        blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
      | _ => throw s!"expected 2 args for binary intrinsic `{fd.itemMeta.name}`"
    | .arithOffset =>
      match fd.signature.inputs, args with
      | [ptrInp, offInp], [a0, a1] =>
        let pointee ← match ptrInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `arith_offset`, got {repr other}"
        let offTyId ← lowerPolyTy krate ptrSize offInp
        let sizeExpr := PolyValueExpr.Constant (.SizeOf pointee) offTyId
        let byteOff := PolyValueExpr.BinOp (.Int .Mul) (.Load (.Local a1)) sizeExpr
        let assign := PolyStatement.Assign (.Local 0) (.BinOp (.PtrOffset false) (.Load (.Local a0)) byteOff)
        blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
      | _, _ => throw s!"expected 2 args for `arith_offset`"
    | .ptrOffsetFrom unsigned =>
      match fd.signature.inputs, args with
      | [ptrInp, _], [a0, a1] =>
        let pointee ← match ptrInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let isizeIntTy : IntType := { signed := .Signed, size := ⟨ptrSize⟩ }
        let isizeTyId ← internPolyTy (.Int isizeIntTy)
        let sizeExpr := PolyValueExpr.Constant (.SizeOf pointee) isizeTyId
        let rawDist := PolyValueExpr.BinOp (.PtrOffsetFrom true unsigned) (.Load (.Local a0)) (.Load (.Local a1))
        let elemDist := PolyValueExpr.BinOp (.Int .DivExact) rawDist sizeExpr
        let result := if unsigned then .UnOp (.Cast (.IntToInt usizeIntTy)) elemDist else elemDist
        let assign := PolyStatement.Assign (.Local 0) result
        blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
      | _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .sizeOfT =>
      let tv0 ← internPolyTy (.TypeVar 0 0)
      let assign := PolyStatement.Assign (.Local 0) (.SizeOf tv0)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .alignOfT =>
      let tv0 ← internPolyTy (.TypeVar 0 0)
      let assign := PolyStatement.Assign (.Local 0) (.AlignOf tv0)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .computeLayoutVal isAlign =>
      match fd.signature.inputs, args with
      | [ptrInp], [a0] =>
        let pointee ← match ptrInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer arg for `{fd.itemMeta.name}`, got {repr other}"
        let metaExpr := PolyValueExpr.UnOp .GetMetadata (.Load (.Local a0))
        let sizeExpr := PolyValueExpr.UnOp (.ComputeSize pointee) metaExpr
        -- In Rust / Miri, `size_of_val(_raw)` and `align_of_val(_raw)` are UB whenever the
        -- total computed size exceeds `isize::MAX` (`R26B-H2`; also prevents `typedStoreLang`
        -- spec panic in TCB when `sz > usize::MAX`).
        let sizeOk := PolyValueExpr.BinOp (.Rel .Le) sizeExpr isizeMaxU
        let unitTyId ← unitPolyTy krate
        let unitLoc := nextExtraLocal
        nextExtraLocal := nextExtraLocal + 1
        locals := locals ++ [(unitLoc, unitTyId)]
        let op := if isAlign then PolyUnOp.ComputeAlign pointee else PolyUnOp.ComputeSize pointee
        let assign := PolyStatement.Assign (.Local 0) (.UnOp op metaExpr)
        blocks := [
          (0, {
            statements := entryStmts ++ [.StorageLive unitLoc]
            terminator := .Intrinsic .Assume [sizeOk] (.Local unitLoc) (some 1)
            kind := .Regular
          }),
          (1, {
            statements := [.StorageDead unitLoc, assign]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .noopUnit =>
      let assign := PolyStatement.Assign (.Local 0) (.Tuple [] retTy)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .constFalse =>
      let bId ← internPolyTy .Bool
      let assign := PolyStatement.Assign (.Local 0) (.Constant (.Bool false) bId)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .abort =>
      blocks := [(0, {
        statements := entryStmts
        terminator := .Intrinsic .Abort [] (.Local 0) none
        kind := .Regular
      })]
    | .intrinsic .Allocate =>
      match fd.signature.inputs, args with
      | [sizeInp, alignInp], [sizeLoc, alignLoc] =>
        let sizeExpr := coerceToUsize sizeLoc sizeInp
        let alignExpr := coerceToUsize alignLoc alignInp
        let unitTyId ← unitPolyTy krate
        let (allocDestLoc, extraInitStmts, extraFinStmts) ←
          if isRawPtrTy fd.signature.output then
            pure (0, ([] : List PolyStatement), ([] : List PolyStatement))
          else
            let rawPtrLoc := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals ++ [(rawPtrLoc, u8PtrTy)]
            let transmuteStmt := PolyStatement.Assign (.Local 0)
              (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local rawPtrLoc)))
            pure (rawPtrLoc, [.StorageLive rawPtrLoc], [transmuteStmt, .StorageDead rawPtrLoc])
        if isRustAllocFn then
          let unitLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          locals := locals ++ [(unitLoc, unitTyId)]
          blocks := [
            (0, {
              statements := entryStmts ++ extraInitStmts ++ [.StorageLive unitLoc]
              terminator := .Intrinsic .Assume [rustAllocPrecond sizeExpr alignExpr] (.Local unitLoc) (some 1)
              kind := .Regular
            }),
            (1, {
              statements := [.StorageDead unitLoc]
              terminator := .Intrinsic .Allocate [sizeExpr, alignExpr] (.Local allocDestLoc) (some 2)
              kind := .Regular
            }),
            (2, { statements := extraFinStmts, terminator := .Return, kind := .Regular })
          ]
        else
          blocks := [
            (0, {
              statements := entryStmts ++ extraInitStmts
              terminator := .Intrinsic .Allocate [sizeExpr, alignExpr] (.Local allocDestLoc) (some 1)
              kind := .Regular
            }),
            (1, { statements := extraFinStmts, terminator := .Return, kind := .Regular })
          ]
      | _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .intrinsic .Deallocate =>
      match fd.signature.inputs, args with
      | [ptrInp, sizeInp, alignInp], [ptrLoc, sizeLoc, alignLoc] =>
        let ptrExpr := coerceToRawPtr ptrLoc ptrInp
        let sizeExpr := coerceToUsize sizeLoc sizeInp
        let alignExpr := coerceToUsize alignLoc alignInp
        if isRustAllocFn then
          let unitTyId ← unitPolyTy krate
          let unitLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          locals := locals ++ [(unitLoc, unitTyId)]
          blocks := [
            (0, {
              statements := entryStmts ++ [.StorageLive unitLoc]
              terminator := .Intrinsic .Assume [rustAllocPrecond sizeExpr alignExpr] (.Local unitLoc) (some 1)
              kind := .Regular
            }),
            (1, {
              statements := [.StorageDead unitLoc]
              terminator := .Intrinsic .Deallocate [ptrExpr, sizeExpr, alignExpr] (.Local 0) (some 2)
              kind := .Regular
            }),
            (2, { statements := [], terminator := .Return, kind := .Regular })
          ]
        else
          blocks := [
            (0, {
              statements := entryStmts
              terminator := .Intrinsic .Deallocate [ptrExpr, sizeExpr, alignExpr] (.Local 0) (some 1)
              kind := .Regular
            }),
            (1, { statements := [], terminator := .Return, kind := .Regular })
          ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .intrinsic iop =>
      let iargs := args.map fun lid => PolyValueExpr.Load (.Local lid)
      blocks := [
        (0, {
          statements := entryStmts
          terminator := .Intrinsic iop iargs (.Local 0) (some 1)
          kind := .Regular
        }),
        (1, { statements := [], terminator := .Return, kind := .Regular })
      ]
    | .allocZeroed =>
      match fd.signature.inputs, args with
      | [sizeInp, alignInp], [sizeLoc, alignLoc] =>
        let sizeExpr := coerceToUsize sizeLoc sizeInp
        let alignExpr := coerceToUsize alignLoc alignInp
        let unitTyId ← unitPolyTy krate
        let iLoc := nextExtraLocal
        let unitLoc := nextExtraLocal + 1
        nextExtraLocal := nextExtraLocal + 2
        locals := locals ++ [(iLoc, usizeTy), (unitLoc, unitTyId)]
        let (allocDestLoc, extraInitStmts, extraFinStmts) ←
          if isRawPtrTy fd.signature.output then
            pure (0, ([] : List PolyStatement), ([] : List PolyStatement))
          else
            let rawPtrLoc := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals ++ [(rawPtrLoc, u8PtrTy)]
            let transmuteStmt := PolyStatement.Assign (.Local 0)
              (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local rawPtrLoc)))
            pure (rawPtrLoc, [.StorageLive rawPtrLoc], [transmuteStmt, .StorageDead rawPtrLoc])
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) sizeExpr)
        let ptrExpr := PolyValueExpr.BinOp (.PtrOffset true)
          (.Load (.Local allocDestLoc)) (.Load (.Local iLoc))
        let writeStmt := PolyStatement.Assign (.Deref ptrExpr u8Ty) (.Constant (.Int 0 u8IntTy) u8Ty)
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) oneU)
        blocks := [
          (0, {
            statements := entryStmts ++ extraInitStmts ++ [.StorageLive iLoc, .StorageLive unitLoc]
            terminator := .Intrinsic .Assume [rustAllocPrecond sizeExpr alignExpr] (.Local unitLoc) (some 1)
            kind := .Regular
          }),
          (1, {
            statements := [.StorageDead unitLoc, .Assign (.Local iLoc) zeroU]
            terminator := .Intrinsic .Allocate [sizeExpr, alignExpr] (.Local allocDestLoc) (some 2)
            kind := .Regular
          }),
          (2, { statements := [], terminator := .Switch cond [(1, 3)] 4, kind := .Regular }),
          (3, { statements := [writeStmt, incStmt], terminator := .Goto 2, kind := .Regular }),
          (4, { statements := extraFinStmts ++ [.StorageDead iLoc], terminator := .Return, kind := .Regular })
        ]
      | _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .realloc =>
      match fd.signature.inputs, args with
      | [ptrInp, oldSzInp, alignInp, newSzInp], [ptrLoc, oldSzLoc, alignLoc, newSzLoc] =>
        let oldPtrExpr := coerceToRawPtr ptrLoc ptrInp
        let oldSzExpr := coerceToUsize oldSzLoc oldSzInp
        let alignExpr := coerceToUsize alignLoc alignInp
        let newSzExpr := coerceToUsize newSzLoc newSzInp
        let unitTyId ← unitPolyTy krate
        let iLoc := nextExtraLocal
        let nLoc := nextExtraLocal + 1
        let unitLoc := nextExtraLocal + 2
        nextExtraLocal := nextExtraLocal + 3
        locals := locals ++ [(iLoc, usizeTy), (nLoc, usizeTy), (unitLoc, unitTyId)]
        let (allocDestLoc, extraInitStmts, extraFinStmts) ←
          if isRawPtrTy fd.signature.output then
            pure (0, ([] : List PolyStatement), ([] : List PolyStatement))
          else
            let rawPtrLoc := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals ++ [(rawPtrLoc, u8PtrTy)]
            let transmuteStmt := PolyStatement.Assign (.Local 0)
              (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local rawPtrLoc)))
            pure (rawPtrLoc, [.StorageLive rawPtrLoc], [transmuteStmt, .StorageDead rawPtrLoc])
        let reallocPrecond := PolyValueExpr.BinOp .BoolBitAnd
          (rustAllocPrecond oldSzExpr alignExpr) (rustAllocPrecond newSzExpr alignExpr)
        let cmpMin := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) oldSzExpr newSzExpr)
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local nLoc)))
        let dstPtr := PolyValueExpr.BinOp (.PtrOffset true)
          (.Load (.Local allocDestLoc)) (.Load (.Local iLoc))
        let srcPtr := PolyValueExpr.BinOp (.PtrOffset true)
          oldPtrExpr (.Load (.Local iLoc))
        let rawByteTy ← internPolyTy .RawByte
        let copyStmt := PolyStatement.Assign (.Deref dstPtr rawByteTy) (.Load (.Deref srcPtr rawByteTy))
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) oneU)
        blocks := [
          (0, {
            statements := entryStmts ++ extraInitStmts ++ [.StorageLive iLoc, .StorageLive nLoc, .StorageLive unitLoc]
            terminator := .Intrinsic .Assume [reallocPrecond] (.Local unitLoc) (some 1)
            kind := .Regular
          }),
          (1, {
            statements := [.Assign (.Local iLoc) zeroU]
            terminator := .Intrinsic .Allocate [newSzExpr, alignExpr] (.Local allocDestLoc) (some 2)
            kind := .Regular
          }),
          (2, { statements := [], terminator := .Switch cmpMin [(1, 3)] 4, kind := .Regular }),
          (3, { statements := [.Assign (.Local nLoc) oldSzExpr], terminator := .Goto 5, kind := .Regular }),
          (4, { statements := [.Assign (.Local nLoc) newSzExpr], terminator := .Goto 5, kind := .Regular }),
          (5, { statements := [], terminator := .Switch cond [(1, 6)] 7, kind := .Regular }),
          (6, { statements := [copyStmt, incStmt], terminator := .Goto 5, kind := .Regular }),
          (7, {
            statements := []
            terminator := .Intrinsic .Deallocate [oldPtrExpr, oldSzExpr, alignExpr] (.Local unitLoc) (some 8)
            kind := .Regular
          }),
          (8, {
            statements := extraFinStmts ++ [.StorageDead iLoc, .StorageDead nLoc, .StorageDead unitLoc]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 4 args for `{fd.itemMeta.name}`"
    | .selectUnpredictable =>
      match args with
      | [condLoc, aLoc, bLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let condU8 := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local condLoc))
        blocks := [
          (0, { statements := entryStmts, terminator := .Switch condU8 [(1, 1)] 2, kind := .Regular }),
          (1, { statements := [.Assign (.Local 0) (.Load (.Local aLoc))], terminator := .Return, kind := .Regular }),
          (2, { statements := [.Assign (.Local 0) (.Load (.Local bLoc))], terminator := .Return, kind := .Regular })
        ]
      | _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .intMinMax isMax =>
      match args with
      | [aLoc, bLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let rel := if isMax then RelOp.Gt else RelOp.Lt
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel rel) (.Load (.Local aLoc)) (.Load (.Local bLoc)))
        blocks := [
          (0, { statements := entryStmts, terminator := .Switch cond [(1, 1)] 2, kind := .Regular }),
          (1, { statements := [.Assign (.Local 0) (.Load (.Local aLoc))], terminator := .Return, kind := .Regular }),
          (2, { statements := [.Assign (.Local 0) (.Load (.Local bLoc))], terminator := .Return, kind := .Regular })
        ]
      | _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .copyNonoverlapping =>
      match fd.signature.inputs, args with
      | [srcInp, dstInp, _], [srcLoc, dstLoc, countLoc] =>
        let pointee ← match srcInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let rawByteTy ← internPolyTy .RawByte
        let unitTyId ← unitPolyTy krate
        let iLoc := nextExtraLocal
        let totalLoc := nextExtraLocal + 1
        let srcU8Loc := nextExtraLocal + 2
        let dstU8Loc := nextExtraLocal + 3
        let unitLoc := nextExtraLocal + 4
        nextExtraLocal := nextExtraLocal + 5
        locals := locals ++ [(iLoc, usizeTy), (totalLoc, usizeTy), (srcU8Loc, u8PtrTy), (dstU8Loc, u8PtrTy), (unitLoc, unitTyId)]
        let sizeExpr := PolyValueExpr.Constant (.SizeOf pointee) usizeTy
        let sizeIsZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Eq) sizeExpr zeroU)
        let cntBound := PolyValueExpr.BinOp (.Rel .Le) (.Load (.Local countLoc))
          (.BinOp (.Int .Div) isizeMaxU sizeExpr)
        let ptrChecks := [
          ptrNonNullIfNonZero (.Load (.Local srcU8Loc)) (.Load (.Local totalLoc)),
          ptrNonNullIfNonZero (.Load (.Local dstU8Loc)) (.Load (.Local totalLoc)),
          ptrAddrAligned (.Load (.Local srcU8Loc)) pointee,
          ptrAddrAligned (.Load (.Local dstU8Loc)) pointee,
          ptrsDisjoint (.Load (.Local srcU8Loc)) (.Load (.Local dstU8Loc)) (.Load (.Local totalLoc))
        ].foldl (fun acc c => PolyValueExpr.BinOp .BoolBitAnd acc c) (.Constant (.Bool true) (← internPolyTy .Bool))
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local totalLoc)))
        let dstByte := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local dstU8Loc)) (.Load (.Local iLoc))
        let srcByte := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local srcU8Loc)) (.Load (.Local iLoc))
        let copyStmt := PolyStatement.Assign (.Deref dstByte rawByteTy) (.Load (.Deref srcByte rawByteTy))
        let incStmt := PolyStatement.Assign (.Local iLoc) (.BinOp (.Int .Add) (.Load (.Local iLoc)) oneU)
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive iLoc, .StorageLive totalLoc, .StorageLive srcU8Loc, .StorageLive dstU8Loc, .StorageLive unitLoc,
              .Assign (.Local iLoc) zeroU,
              .Assign (.Local srcU8Loc) (coerceToRawPtr srcLoc srcInp),
              .Assign (.Local dstU8Loc) (coerceToRawPtr dstLoc dstInp)
            ]
            terminator := .Switch sizeIsZero [(1, 1)] 2
            kind := .Regular
          }),
          (1, { statements := [.Assign (.Local totalLoc) zeroU], terminator := .Goto 4, kind := .Regular }),
          (2, {
            statements := []
            terminator := .Intrinsic .Assume [cntBound] (.Local unitLoc) (some 3)
            kind := .Regular
          }),
          (3, {
            statements := [.Assign (.Local totalLoc) (.BinOp (.Int .Mul) (.Load (.Local countLoc)) sizeExpr)]
            terminator := .Goto 4
            kind := .Regular
          }),
          (4, {
            statements := []
            terminator := .Intrinsic .Assume [ptrChecks] (.Local unitLoc) (some 5)
            kind := .Regular
          }),
          (5, { statements := [], terminator := .Switch cond [(1, 6)] 7, kind := .Regular }),
          (6, { statements := [copyStmt, incStmt], terminator := .Goto 5, kind := .Regular }),
          (7, {
            statements := [
              .StorageDead iLoc, .StorageDead totalLoc, .StorageDead srcU8Loc, .StorageDead dstU8Loc, .StorageDead unitLoc,
              .Assign (.Local 0) (.Tuple [] retTy)
            ]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .copy =>
      match fd.signature.inputs, args with
      | [srcInp, dstInp, _], [srcLoc, dstLoc, countLoc] =>
        let pointee ← match srcInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let rawByteTy ← internPolyTy .RawByte
        let unitTyId ← unitPolyTy krate
        let iLoc := nextExtraLocal
        let totalLoc := nextExtraLocal + 1
        let srcU8Loc := nextExtraLocal + 2
        let dstU8Loc := nextExtraLocal + 3
        let unitLoc := nextExtraLocal + 4
        nextExtraLocal := nextExtraLocal + 5
        locals := locals ++ [(iLoc, usizeTy), (totalLoc, usizeTy), (srcU8Loc, u8PtrTy), (dstU8Loc, u8PtrTy), (unitLoc, unitTyId)]
        let sizeExpr := PolyValueExpr.Constant (.SizeOf pointee) usizeTy
        let sizeIsZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Eq) sizeExpr zeroU)
        let cntBound := PolyValueExpr.BinOp (.Rel .Le) (.Load (.Local countLoc))
          (.BinOp (.Int .Div) isizeMaxU sizeExpr)
        let ptrChecks := [
          ptrNonNullIfNonZero (.Load (.Local srcU8Loc)) (.Load (.Local totalLoc)),
          ptrNonNullIfNonZero (.Load (.Local dstU8Loc)) (.Load (.Local totalLoc)),
          ptrAddrAligned (.Load (.Local srcU8Loc)) pointee,
          ptrAddrAligned (.Load (.Local dstU8Loc)) pointee
        ].foldl (fun acc c => PolyValueExpr.BinOp .BoolBitAnd acc c) (.Constant (.Bool true) (← internPolyTy .Bool))
        let srcAddr := PolyValueExpr.UnOp (.Cast (.Transmute usizeTy)) (.Load (.Local srcU8Loc))
        let dstAddr := PolyValueExpr.UnOp (.Cast (.Transmute usizeTy)) (.Load (.Local dstU8Loc))
        let dstGtSrc := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Gt) dstAddr srcAddr)
        let fwdCond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local totalLoc)))
        let bwdCond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Gt) (.Load (.Local iLoc)) zeroU)
        let dstByte := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local dstU8Loc)) (.Load (.Local iLoc))
        let srcByte := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local srcU8Loc)) (.Load (.Local iLoc))
        let copyStmt := PolyStatement.Assign (.Deref dstByte rawByteTy) (.Load (.Deref srcByte rawByteTy))
        let incStmt := PolyStatement.Assign (.Local iLoc) (.BinOp (.Int .Add) (.Load (.Local iLoc)) oneU)
        let decStmt := PolyStatement.Assign (.Local iLoc) (.BinOp (.Int .Sub) (.Load (.Local iLoc)) oneU)
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive iLoc, .StorageLive totalLoc, .StorageLive srcU8Loc, .StorageLive dstU8Loc, .StorageLive unitLoc,
              .Assign (.Local srcU8Loc) (coerceToRawPtr srcLoc srcInp),
              .Assign (.Local dstU8Loc) (coerceToRawPtr dstLoc dstInp)
            ]
            terminator := .Switch sizeIsZero [(1, 1)] 2
            kind := .Regular
          }),
          (1, { statements := [.Assign (.Local totalLoc) zeroU], terminator := .Goto 4, kind := .Regular }),
          (2, {
            statements := []
            terminator := .Intrinsic .Assume [cntBound] (.Local unitLoc) (some 3)
            kind := .Regular
          }),
          (3, {
            statements := [.Assign (.Local totalLoc) (.BinOp (.Int .Mul) (.Load (.Local countLoc)) sizeExpr)]
            terminator := .Goto 4
            kind := .Regular
          }),
          (4, {
            statements := []
            terminator := .Intrinsic .Assume [ptrChecks] (.Local unitLoc) (some 5)
            kind := .Regular
          }),
          (5, { statements := [], terminator := .Switch dstGtSrc [(1, 8)] 6, kind := .Regular }),
          (6, { statements := [.Assign (.Local iLoc) zeroU], terminator := .Goto 7, kind := .Regular }),
          (7, { statements := [], terminator := .Switch fwdCond [(1, 11)] 12, kind := .Regular }),
          (8, { statements := [.Assign (.Local iLoc) (.Load (.Local totalLoc))], terminator := .Goto 9, kind := .Regular }),
          (9, { statements := [], terminator := .Switch bwdCond [(1, 10)] 12, kind := .Regular }),
          (10, { statements := [decStmt, copyStmt], terminator := .Goto 9, kind := .Regular }),
          (11, { statements := [copyStmt, incStmt], terminator := .Goto 7, kind := .Regular }),
          (12, {
            statements := [
              .StorageDead iLoc, .StorageDead totalLoc, .StorageDead srcU8Loc, .StorageDead dstU8Loc, .StorageDead unitLoc,
              .Assign (.Local 0) (.Tuple [] retTy)
            ]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .compareBytes =>
      match fd.signature.inputs, args, fd.signature.output with
      | [leftInp, rightInp, _], [leftLoc, rightLoc, bytesLoc], .Scalar (.Integer retIt) =>
        let retIntTy := retIt.toMini ptrSize
        let unitTyId ← unitPolyTy krate
        let iLoc := nextExtraLocal
        let lPtrLoc := nextExtraLocal + 1
        let rPtrLoc := nextExtraLocal + 2
        let resLoc := nextExtraLocal + 3
        let lbLoc := nextExtraLocal + 4
        let rbLoc := nextExtraLocal + 5
        let unitLoc := nextExtraLocal + 6
        nextExtraLocal := nextExtraLocal + 7
        locals := locals ++ [
          (iLoc, usizeTy), (lPtrLoc, u8PtrTy), (rPtrLoc, u8PtrTy),
          (resLoc, retTy), (lbLoc, u8Ty), (rbLoc, u8Ty), (unitLoc, unitTyId)
        ]
        let zeroRet : PolyValueExpr := .Constant (.Int 0 retIntTy) retTy
        let negOneRet : PolyValueExpr := .Constant (.Int (-1) retIntTy) retTy
        let posOneRet : PolyValueExpr := .Constant (.Int 1 retIntTy) retTy
        let preconds := [
          ptrNonNullIfNonZero (.Load (.Local lPtrLoc)) (.Load (.Local bytesLoc)),
          ptrNonNullIfNonZero (.Load (.Local rPtrLoc)) (.Load (.Local bytesLoc)),
          PolyValueExpr.BinOp (.Rel .Le) (.Load (.Local bytesLoc)) isizeMaxU
        ].foldl (fun acc c => PolyValueExpr.BinOp .BoolBitAnd acc c) (.Constant (.Bool true) (← internPolyTy .Bool))
        let loopCond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local bytesLoc)))
        let resIsZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Eq) (.Load (.Local resLoc)) zeroRet)
        let lbLtRb := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local lbLoc)) (.Load (.Local rbLoc)))
        let lbGtRb := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Gt) (.Load (.Local lbLoc)) (.Load (.Local rbLoc)))
        let lBytePtr := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local lPtrLoc)) (.Load (.Local iLoc))
        let rBytePtr := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local rPtrLoc)) (.Load (.Local iLoc))
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive iLoc, .StorageLive lPtrLoc, .StorageLive rPtrLoc,
              .StorageLive resLoc, .StorageLive lbLoc, .StorageLive rbLoc, .StorageLive unitLoc,
              .Assign (.Local iLoc) zeroU,
              .Assign (.Local resLoc) zeroRet,
              .Assign (.Local lPtrLoc) (coerceToRawPtr leftLoc leftInp),
              .Assign (.Local rPtrLoc) (coerceToRawPtr rightLoc rightInp)
            ]
            terminator := .Intrinsic .Assume [preconds] (.Local unitLoc) (some 1)
            kind := .Regular
          }),
          (1, { statements := [], terminator := .Switch loopCond [(1, 2)] 8, kind := .Regular }),
          (2, {
            statements := [
              .Assign (.Local lbLoc) (.Load (.Deref lBytePtr u8Ty)),
              .Assign (.Local rbLoc) (.Load (.Deref rBytePtr u8Ty))
            ]
            terminator := .Switch resIsZero [(1, 3)] 7
            kind := .Regular
          }),
          (3, { statements := [], terminator := .Switch lbLtRb [(1, 4)] 5, kind := .Regular }),
          (4, { statements := [.Assign (.Local resLoc) negOneRet], terminator := .Goto 7, kind := .Regular }),
          (5, { statements := [], terminator := .Switch lbGtRb [(1, 6)] 7, kind := .Regular }),
          (6, { statements := [.Assign (.Local resLoc) posOneRet], terminator := .Goto 7, kind := .Regular }),
          (7, {
            statements := [.Assign (.Local iLoc) (.BinOp (.Int .Add) (.Load (.Local iLoc)) oneU)]
            terminator := .Goto 1
            kind := .Regular
          }),
          (8, {
            statements := [
              .Assign (.Local 0) (.Load (.Local resLoc)),
              .StorageDead iLoc, .StorageDead lPtrLoc, .StorageDead rPtrLoc,
              .StorageDead resLoc, .StorageDead lbLoc, .StorageDead rbLoc, .StorageDead unitLoc
            ]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _, _ => throw s!"expected 3 args and integer return for `{fd.itemMeta.name}`"
    | .writeBytes =>
      match fd.signature.inputs, args with
      | [dstInp, _, _], [dstLoc, valLoc, countLoc] =>
        let pointee ← match dstInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let unitTyId ← unitPolyTy krate
        let iLoc := nextExtraLocal
        let totalLoc := nextExtraLocal + 1
        let dstU8Loc := nextExtraLocal + 2
        let unitLoc := nextExtraLocal + 3
        nextExtraLocal := nextExtraLocal + 4
        locals := locals ++ [(iLoc, usizeTy), (totalLoc, usizeTy), (dstU8Loc, u8PtrTy), (unitLoc, unitTyId)]
        let sizeExpr := PolyValueExpr.Constant (.SizeOf pointee) usizeTy
        let sizeIsZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Eq) sizeExpr zeroU)
        let cntBound := PolyValueExpr.BinOp (.Rel .Le) (.Load (.Local countLoc))
          (.BinOp (.Int .Div) isizeMaxU sizeExpr)
        let ptrChecks := PolyValueExpr.BinOp .BoolBitAnd
          (ptrNonNullIfNonZero (.Load (.Local dstU8Loc)) (.Load (.Local totalLoc)))
          (ptrAddrAligned (.Load (.Local dstU8Loc)) pointee)
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local totalLoc)))
        let ptrExpr := PolyValueExpr.BinOp (.PtrOffset true) (.Load (.Local dstU8Loc)) (.Load (.Local iLoc))
        let writeStmt := PolyStatement.Assign (.Deref ptrExpr u8Ty) (.Load (.Local valLoc))
        let incStmt := PolyStatement.Assign (.Local iLoc) (.BinOp (.Int .Add) (.Load (.Local iLoc)) oneU)
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive iLoc, .StorageLive totalLoc, .StorageLive dstU8Loc, .StorageLive unitLoc,
              .Assign (.Local iLoc) zeroU,
              .Assign (.Local dstU8Loc) (coerceToRawPtr dstLoc dstInp)
            ]
            terminator := .Switch sizeIsZero [(1, 1)] 2
            kind := .Regular
          }),
          (1, { statements := [.Assign (.Local totalLoc) zeroU], terminator := .Goto 4, kind := .Regular }),
          (2, {
            statements := []
            terminator := .Intrinsic .Assume [cntBound] (.Local unitLoc) (some 3)
            kind := .Regular
          }),
          (3, {
            statements := [.Assign (.Local totalLoc) (.BinOp (.Int .Mul) (.Load (.Local countLoc)) sizeExpr)]
            terminator := .Goto 4
            kind := .Regular
          }),
          (4, {
            statements := []
            terminator := .Intrinsic .Assume [ptrChecks] (.Local unitLoc) (some 5)
            kind := .Regular
          }),
          (5, { statements := [], terminator := .Switch cond [(1, 6)] 7, kind := .Regular }),
          (6, { statements := [writeStmt, incStmt], terminator := .Goto 5, kind := .Regular }),
          (7, {
            statements := [
              .StorageDead iLoc, .StorageDead totalLoc, .StorageDead dstU8Loc, .StorageDead unitLoc,
              .Assign (.Local 0) (.Tuple [] retTy)
            ]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .typedSwap =>
      match fd.signature.inputs, args with
      | [xInp, yInp], [xLoc, yLoc] =>
        let pointee ← match xInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let unitTyId ← unitPolyTy krate
        let xU8Loc := nextExtraLocal
        let yU8Loc := nextExtraLocal + 1
        let tmpLoc := nextExtraLocal + 2
        let unitLoc := nextExtraLocal + 3
        nextExtraLocal := nextExtraLocal + 4
        locals := locals ++ [(xU8Loc, u8PtrTy), (yU8Loc, u8PtrTy), (tmpLoc, pointee), (unitLoc, unitTyId)]
        let sizeExpr := PolyValueExpr.Constant (.SizeOf pointee) usizeTy
        let ptrChecks := [
          ptrNonNullIfNonZero (.Load (.Local xU8Loc)) sizeExpr,
          ptrNonNullIfNonZero (.Load (.Local yU8Loc)) sizeExpr,
          ptrAddrAligned (.Load (.Local xU8Loc)) pointee,
          ptrAddrAligned (.Load (.Local yU8Loc)) pointee,
          ptrsDisjoint (.Load (.Local xU8Loc)) (.Load (.Local yU8Loc)) sizeExpr
        ].foldl (fun acc c => PolyValueExpr.BinOp .BoolBitAnd acc c) (.BinOp (.Rel .Le) sizeExpr isizeMaxU)
        let xPlace := PolyPlaceExpr.Deref (.Load (.Local xU8Loc)) pointee
        let yPlace := PolyPlaceExpr.Deref (.Load (.Local yU8Loc)) pointee
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive xU8Loc, .StorageLive yU8Loc, .StorageLive unitLoc,
              .Assign (.Local xU8Loc) (coerceToRawPtr xLoc xInp),
              .Assign (.Local yU8Loc) (coerceToRawPtr yLoc yInp)
            ]
            terminator := .Intrinsic .Assume [ptrChecks] (.Local unitLoc) (some 1)
            kind := .Regular
          }),
          (1, {
            statements := [
              .StorageLive tmpLoc,
              .Assign (.Local tmpLoc) (.Load xPlace),
              .Assign xPlace (.Load yPlace),
              .Assign yPlace (.Load (.Local tmpLoc)),
              .StorageDead tmpLoc, .StorageDead xU8Loc, .StorageDead yU8Loc, .StorageDead unitLoc,
              .Assign (.Local 0) (.Tuple [] retTy)
            ]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .miriPromiseAligned =>
      match fd.signature.inputs, args with
      | [ptrInp, _], [ptrLoc, alignLoc] =>
        let unitTyId ← unitPolyTy krate
        let unitLoc := nextExtraLocal
        nextExtraLocal := nextExtraLocal + 1
        locals := locals ++ [(unitLoc, unitTyId)]
        let ptrAddr := coerceToUsize ptrLoc ptrInp
        let alignExpr := PolyValueExpr.Load (.Local alignLoc)
        let mask := PolyValueExpr.BinOp (.Int .Sub) alignExpr oneU
        let alNz := PolyValueExpr.BinOp (.Rel .Ne) alignExpr zeroU
        let alPow2 := PolyValueExpr.BinOp (.Rel .Eq) (.BinOp (.Int .BitAnd) alignExpr mask) zeroU
        let isAligned := PolyValueExpr.BinOp (.Rel .Eq) (.BinOp (.Int .BitAnd) ptrAddr mask) zeroU
        let ok := PolyValueExpr.BinOp .BoolBitAnd (PolyValueExpr.BinOp .BoolBitAnd alNz alPow2) isAligned
        blocks := [
          (0, {
            statements := entryStmts ++ [.StorageLive unitLoc]
            terminator := .Intrinsic .Assume [ok] (.Local unitLoc) (some 1)
            kind := .Regular
          }),
          (1, {
            statements := [.StorageDead unitLoc, .Assign (.Local 0) (.Tuple [] retTy)]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .rotate isLeft =>
      match fd.signature.inputs, locals, args with
      | [inpRawTy, _], _ :: (_, inpPolyTy) :: _, [xLoc, shiftLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let (ls, bs) ← synthByIntWidth ptrSize inpRawTy inpPolyTy locals nextExtraLocal entryStmts fun w exitBb b => do
          let (uxLoc, b1) := allocSynthLocal b w.tyId
          let (kLoc, b2) := allocSynthLocal b1 w.tyId
          let (startBb, b3) := allocSynthBb b2
          let (zeroBb, b4) := allocSynthBb b3
          let (shiftBb, b5) := allocSynthBb b4
          let shiftRaw := PolyValueExpr.UnOp (.Cast (.IntToInt w.intTy)) (.Load (.Local shiftLoc))
          let kVal := PolyValueExpr.BinOp (.Int .BitAnd) shiftRaw (.Constant (.Int (Int.ofNat (w.bits - 1)) w.intTy) w.tyId)
          let condZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
            (.BinOp (.Rel .Eq) (.Load (.Local kLoc)) (.Constant (.Int 0 w.intTy) w.tyId))
          let rem := PolyValueExpr.BinOp (.Int .Sub) (.Constant (.Int (Int.ofNat w.bits) w.intTy) w.tyId) (.Load (.Local kLoc))
          let resU :=
            if isLeft then
              PolyValueExpr.BinOp (.Int .BitOr)
                (.BinOp (.Int .Shl) (.Load (.Local uxLoc)) (.Load (.Local kLoc)))
                (.BinOp (.Int .Shr) (.Load (.Local uxLoc)) rem)
            else
              PolyValueExpr.BinOp (.Int .BitOr)
                (.BinOp (.Int .Shr) (.Load (.Local uxLoc)) (.Load (.Local kLoc)))
                (.BinOp (.Int .Shl) (.Load (.Local uxLoc)) rem)
          let b6 := pushSynthBb b5 startBb {
            statements := [
              .StorageLive uxLoc,
              .StorageLive kLoc,
              .Assign (.Local uxLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local xLoc))),
              .Assign (.Local kLoc) kVal
            ]
            terminator := .Switch condZero [(1, zeroBb)] shiftBb
            kind := .Regular
          }
          let b7 := pushSynthBb b6 zeroBb {
            statements := [
              .Assign (.Local 0) (.Load (.Local xLoc)),
              .StorageDead uxLoc,
              .StorageDead kLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          let b8 := pushSynthBb b7 shiftBb {
            statements := [
              .Assign (.Local 0) (.UnOp (.Cast (.Transmute retTy)) resU),
              .StorageDead uxLoc,
              .StorageDead kLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          return (startBb, b8)
        locals := ls
        blocks := bs
      | _, _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .ctlz nonzero =>
      match fd.signature.inputs, locals, args with
      | [inpRawTy], _ :: (_, inpPolyTy) :: _, [xLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let u32Ty ← internPolyTy (.Int u32IntTy)
        let (ls, bs) ← synthByIntWidth ptrSize inpRawTy inpPolyTy locals nextExtraLocal entryStmts fun w exitBb b => do
          let (vLoc, b1) := allocSynthLocal b w.tyId
          let (nLoc, b2) := allocSynthLocal b1 u32Ty
          let (startBb, b3) := allocSynthBb b2
          let (hdrBb, b4) := allocSynthBb b3
          let (bodyBb, b5) := allocSynthBb b4
          let (doneBb, b6) := allocSynthBb b5
          let (zeroBb, b6z) := allocSynthBb b6
          let isZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
            (.BinOp (.Rel .Eq) (.Load (.Local vLoc)) (.Constant (.Int 0 w.intTy) w.tyId))
          let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
            (.BinOp (.Rel .Ne) (.Load (.Local vLoc)) (.Constant (.Int 0 w.intTy) w.tyId))
          let nExpr := PolyValueExpr.Load (.Local nLoc)
          let resExpr : PolyValueExpr := match fd.signature.output with
            | .Scalar (.Integer outIt) =>
              let mt := outIt.toMini ptrSize
              if mt == u32IntTy then nExpr else .UnOp (.Cast (.IntToInt mt)) nExpr
            | _ =>
              let inW := if w.intTy == u32IntTy then nExpr else .UnOp (.Cast (.IntToInt w.intTy)) nExpr
              .UnOp (.Cast (.Transmute retTy)) inW
          let b7 := pushSynthBb b6z startBb {
            statements := [
              .StorageLive vLoc,
              .StorageLive nLoc,
              .Assign (.Local vLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local xLoc))),
              .Assign (.Local nLoc) (.Constant (.Int (Int.ofNat w.bits) u32IntTy) u32Ty)
            ]
            terminator := if nonzero then .Switch isZero [(1, zeroBb)] hdrBb else .Goto hdrBb
            kind := .Regular
          }
          let b7z := if nonzero then
            pushSynthBb b7 zeroBb {
              statements := []
              terminator := .Unreachable
              kind := .Regular
            }
          else b7
          let b8 := pushSynthBb b7z hdrBb {
            statements := []
            terminator := .Switch cond [(1, bodyBb)] doneBb
            kind := .Regular
          }
          let b9 := pushSynthBb b8 bodyBb {
            statements := [
              .Assign (.Local vLoc) (.BinOp (.Int .Shr) (.Load (.Local vLoc)) (.Constant (.Int 1 w.intTy) w.tyId)),
              .Assign (.Local nLoc) (.BinOp (.Int .Sub) (.Load (.Local nLoc)) (.Constant (.Int 1 u32IntTy) u32Ty))
            ]
            terminator := .Goto hdrBb
            kind := .Regular
          }
          let b10 := pushSynthBb b9 doneBb {
            statements := [
              .Assign (.Local 0) resExpr,
              .StorageDead vLoc,
              .StorageDead nLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          return (startBb, b10)
        locals := ls
        blocks := bs
      | _, _, _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .cttz nonzero =>
      match fd.signature.inputs, locals, args with
      | [inpRawTy], _ :: (_, inpPolyTy) :: _, [xLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let u32Ty ← internPolyTy (.Int u32IntTy)
        let (ls, bs) ← synthByIntWidth ptrSize inpRawTy inpPolyTy locals nextExtraLocal entryStmts fun w exitBb b => do
          let (vLoc, b1) := allocSynthLocal b w.tyId
          let (nLoc, b2) := allocSynthLocal b1 u32Ty
          let (startBb, b3) := allocSynthBb b2
          let (zeroBb, b4) := allocSynthBb b3
          let (hdrBb, b5) := allocSynthBb b4
          let (bodyBb, b6) := allocSynthBb b5
          let (doneBb, b7) := allocSynthBb b6
          let isZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
            (.BinOp (.Rel .Eq) (.Load (.Local vLoc)) (.Constant (.Int 0 w.intTy) w.tyId))
          let lsbZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
            (.BinOp (.Rel .Eq)
              (.BinOp (.Int .BitAnd) (.Load (.Local vLoc)) (.Constant (.Int 1 w.intTy) w.tyId))
              (.Constant (.Int 0 w.intTy) w.tyId))
          let nExpr := PolyValueExpr.Load (.Local nLoc)
          let resExpr : PolyValueExpr := match fd.signature.output with
            | .Scalar (.Integer outIt) =>
              let mt := outIt.toMini ptrSize
              if mt == u32IntTy then nExpr else .UnOp (.Cast (.IntToInt mt)) nExpr
            | _ =>
              let inW := if w.intTy == u32IntTy then nExpr else .UnOp (.Cast (.IntToInt w.intTy)) nExpr
              .UnOp (.Cast (.Transmute retTy)) inW
          let b8 := pushSynthBb b7 startBb {
            statements := [
              .StorageLive vLoc,
              .StorageLive nLoc,
              .Assign (.Local vLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local xLoc))),
              .Assign (.Local nLoc) (.Constant (.Int 0 u32IntTy) u32Ty)
            ]
            terminator := .Switch isZero [(1, zeroBb)] hdrBb
            kind := .Regular
          }
          let b9 := pushSynthBb b8 zeroBb (if nonzero then
            { statements := [], terminator := .Unreachable, kind := .Regular }
          else
            { statements := [.Assign (.Local nLoc) (.Constant (.Int (Int.ofNat w.bits) u32IntTy) u32Ty)]
              terminator := .Goto doneBb
              kind := .Regular })
          let b10 := pushSynthBb b9 hdrBb {
            statements := []
            terminator := .Switch lsbZero [(1, bodyBb)] doneBb
            kind := .Regular
          }
          let b11 := pushSynthBb b10 bodyBb {
            statements := [
              .Assign (.Local vLoc) (.BinOp (.Int .Shr) (.Load (.Local vLoc)) (.Constant (.Int 1 w.intTy) w.tyId)),
              .Assign (.Local nLoc) (.BinOp (.Int .Add) (.Load (.Local nLoc)) (.Constant (.Int 1 u32IntTy) u32Ty))
            ]
            terminator := .Goto hdrBb
            kind := .Regular
          }
          let b12 := pushSynthBb b11 doneBb {
            statements := [
              .Assign (.Local 0) resExpr,
              .StorageDead vLoc,
              .StorageDead nLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          return (startBb, b12)
        locals := ls
        blocks := bs
      | _, _, _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .bitreverse =>
      match fd.signature.inputs, locals, args with
      | [inpRawTy], _ :: (_, inpPolyTy) :: _, [xLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let u32Ty ← internPolyTy (.Int u32IntTy)
        let (ls, bs) ← synthByIntWidth ptrSize inpRawTy inpPolyTy locals nextExtraLocal entryStmts fun w exitBb b => do
          let (vLoc, b1) := allocSynthLocal b w.tyId
          let (accLoc, b2) := allocSynthLocal b1 w.tyId
          let (iLoc, b3) := allocSynthLocal b2 u32Ty
          let (startBb, b4) := allocSynthBb b3
          let (hdrBb, b5) := allocSynthBb b4
          let (bodyBb, b6) := allocSynthBb b5
          let (doneBb, b7) := allocSynthBb b6
          let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
            (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Constant (.Int (Int.ofNat w.bits) u32IntTy) u32Ty))
          let bitExpr := PolyValueExpr.BinOp (.Int .BitAnd) (.Load (.Local vLoc)) (.Constant (.Int 1 w.intTy) w.tyId)
          let accNext := PolyValueExpr.BinOp (.Int .BitOr)
            (.BinOp (.Int .Shl) (.Load (.Local accLoc)) (.Constant (.Int 1 w.intTy) w.tyId)) bitExpr
          let b8 := pushSynthBb b7 startBb {
            statements := [
              .StorageLive vLoc,
              .StorageLive accLoc,
              .StorageLive iLoc,
              .Assign (.Local vLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local xLoc))),
              .Assign (.Local accLoc) (.Constant (.Int 0 w.intTy) w.tyId),
              .Assign (.Local iLoc) (.Constant (.Int 0 u32IntTy) u32Ty)
            ]
            terminator := .Goto hdrBb
            kind := .Regular
          }
          let b9 := pushSynthBb b8 hdrBb {
            statements := []
            terminator := .Switch cond [(1, bodyBb)] doneBb
            kind := .Regular
          }
          let b10 := pushSynthBb b9 bodyBb {
            statements := [
              .Assign (.Local accLoc) accNext,
              .Assign (.Local vLoc) (.BinOp (.Int .Shr) (.Load (.Local vLoc)) (.Constant (.Int 1 w.intTy) w.tyId)),
              .Assign (.Local iLoc) (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 u32IntTy) u32Ty))
            ]
            terminator := .Goto hdrBb
            kind := .Regular
          }
          let b11 := pushSynthBb b10 doneBb {
            statements := [
              .Assign (.Local 0) (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local accLoc))),
              .StorageDead vLoc,
              .StorageDead accLoc,
              .StorageDead iLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          return (startBb, b11)
        locals := ls
        blocks := bs
      | _, _, _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .bswap =>
      match fd.signature.inputs, locals, args with
      | [inpRawTy], _ :: (_, inpPolyTy) :: _, [xLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let u32Ty ← internPolyTy (.Int u32IntTy)
        let (ls, bs) ← synthByIntWidth ptrSize inpRawTy inpPolyTy locals nextExtraLocal entryStmts fun w exitBb b => do
          if w.byteSize == 1 then
            let (startBb, b1) := allocSynthBb b
            let b2 := pushSynthBb b1 startBb {
              statements := [.Assign (.Local 0) (.Load (.Local xLoc))]
              terminator := .Goto exitBb
              kind := .Regular
            }
            return (startBb, b2)
          else
            let (vLoc, b1) := allocSynthLocal b w.tyId
            let (accLoc, b2) := allocSynthLocal b1 w.tyId
            let (iLoc, b3) := allocSynthLocal b2 u32Ty
            let (startBb, b4) := allocSynthBb b3
            let (hdrBb, b5) := allocSynthBb b4
            let (bodyBb, b6) := allocSynthBb b5
            let (doneBb, b7) := allocSynthBb b6
            let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
              (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Constant (.Int (Int.ofNat w.byteSize) u32IntTy) u32Ty))
            let byteExpr := PolyValueExpr.BinOp (.Int .BitAnd) (.Load (.Local vLoc)) (.Constant (.Int 255 w.intTy) w.tyId)
            let accNext := PolyValueExpr.BinOp (.Int .BitOr)
              (.BinOp (.Int .Shl) (.Load (.Local accLoc)) (.Constant (.Int 8 w.intTy) w.tyId)) byteExpr
            let b8 := pushSynthBb b7 startBb {
              statements := [
                .StorageLive vLoc,
                .StorageLive accLoc,
                .StorageLive iLoc,
                .Assign (.Local vLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local xLoc))),
                .Assign (.Local accLoc) (.Constant (.Int 0 w.intTy) w.tyId),
                .Assign (.Local iLoc) (.Constant (.Int 0 u32IntTy) u32Ty)
              ]
              terminator := .Goto hdrBb
              kind := .Regular
            }
            let b9 := pushSynthBb b8 hdrBb {
              statements := []
              terminator := .Switch cond [(1, bodyBb)] doneBb
              kind := .Regular
            }
            let b10 := pushSynthBb b9 bodyBb {
              statements := [
                .Assign (.Local accLoc) accNext,
                .Assign (.Local vLoc) (.BinOp (.Int .Shr) (.Load (.Local vLoc)) (.Constant (.Int 8 w.intTy) w.tyId)),
                .Assign (.Local iLoc) (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 u32IntTy) u32Ty))
              ]
              terminator := .Goto hdrBb
              kind := .Regular
            }
            let b11 := pushSynthBb b10 doneBb {
              statements := [
                .Assign (.Local 0) (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local accLoc))),
                .StorageDead vLoc,
                .StorageDead accLoc,
                .StorageDead iLoc
              ]
              terminator := .Goto exitBb
              kind := .Regular
            }
            return (startBb, b11)
        locals := ls
        blocks := bs
      | _, _, _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .saturating isAdd =>
      match fd.signature.inputs, locals, args with
      | [inpRawTy, _], _ :: (_, inpPolyTy) :: _, [aLoc, bLoc] =>
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let (ls, bs) ← synthByIntWidth ptrSize inpRawTy inpPolyTy locals nextExtraLocal entryStmts fun w exitBb b => do
          let (uaLoc, b1) := allocSynthLocal b w.tyId
          let (ubLoc, b2) := allocSynthLocal b1 w.tyId
          let (uresLoc, b3) := allocSynthLocal b2 w.tyId
          let (startBb, b4) := allocSynthBb b3
          let (unsignedBb, b5) := allocSynthBb b4
          let (uClampBb, b6) := allocSynthBb b5
          let (uDoneBb, b7) := allocSynthBb b6
          let (signedBb, b8) := allocSynthBb b7
          let (sAPosBb, b9) := allocSynthBb b8
          let (sANegBb, b10) := allocSynthBb b9
          let (sCheckPosOvBb, b11) := allocSynthBb b10
          let (sCheckNegOvBb, b12) := allocSynthBb b11
          let (sClampMaxBb, b13) := allocSynthBb b12
          let (sClampMinBb, b14) := allocSynthBb b13
          let (sDoneBb, b15) := allocSynthBb b14

          let zeroT := PolyValueExpr.UnOp (.Cast (.Transmute retTy)) (.Constant (.Int 0 w.intTy) w.tyId)
          let uMaxT := PolyValueExpr.UnOp (.Cast (.Transmute retTy)) (.Constant (.Int w.uMax w.intTy) w.tyId)
          let iMaxT := PolyValueExpr.UnOp (.Cast (.Transmute retTy))
            (.Constant (.Int (Int.ofNat ((1 <<< (w.bits - 1)) - 1)) w.intTy) w.tyId)
          let iMinT := PolyValueExpr.UnOp (.Cast (.Transmute retTy))
            (.Constant (.Int (Int.ofNat (1 <<< (w.bits - 1))) w.intTy) w.tyId)
          let isSigned := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Lt) uMaxT zeroT)

          let mut curB := pushSynthBb b15 startBb {
            statements := [
              .StorageLive uaLoc,
              .StorageLive ubLoc,
              .StorageLive uresLoc,
              .Assign (.Local uaLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local aLoc))),
              .Assign (.Local ubLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local bLoc)))
            ]
            terminator := .Switch isSigned [(1, signedBb)] unsignedBb
            kind := .Regular
          }

          let uOpExpr :=
            if isAdd then PolyValueExpr.BinOp (.Int .Add) (.Load (.Local uaLoc)) (.Load (.Local ubLoc))
            else PolyValueExpr.BinOp (.Int .Sub) (.Load (.Local uaLoc)) (.Load (.Local ubLoc))
          let uOvCond :=
            if isAdd then
              PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Lt) (.Load (.Local uresLoc)) (.Load (.Local uaLoc)))
            else
              PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Lt) (.Load (.Local uaLoc)) (.Load (.Local ubLoc)))
          curB := pushSynthBb curB unsignedBb {
            statements := [.Assign (.Local uresLoc) uOpExpr]
            terminator := .Switch uOvCond [(1, uClampBb)] uDoneBb
            kind := .Regular
          }
          curB := pushSynthBb curB uClampBb {
            statements := [
              .Assign (.Local 0) (if isAdd then uMaxT else zeroT),
              .StorageDead uaLoc,
              .StorageDead ubLoc,
              .StorageDead uresLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          curB := pushSynthBb curB uDoneBb {
            statements := [
              .Assign (.Local 0) (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local uresLoc))),
              .StorageDead uaLoc,
              .StorageDead ubLoc,
              .StorageDead uresLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }

          let sOpExpr :=
            if isAdd then PolyValueExpr.BinOp (.Int .Add) (.Load (.Local aLoc)) (.Load (.Local bLoc))
            else PolyValueExpr.BinOp (.Int .Sub) (.Load (.Local aLoc)) (.Load (.Local bLoc))
          let aNeg := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Lt) (.Load (.Local aLoc)) zeroT)
          let bNeg := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Lt) (.Load (.Local bLoc)) zeroT)
          let rNeg := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty)) (.BinOp (.Rel .Lt) (.Load (.Local 0)) zeroT)
          curB := pushSynthBb curB signedBb {
            statements := [.Assign (.Local 0) sOpExpr]
            terminator := .Switch aNeg [(1, sANegBb)] sAPosBb
            kind := .Regular
          }
          -- For add: ov+ when a>=0, b>=0, r<0; ov- when a<0, b<0, r>=0.
          -- For sub: ov+ when a>=0, b<0, r<0;  ov- when a<0, b>=0, r>=0.
          curB := pushSynthBb curB sAPosBb {
            statements := []
            terminator := if isAdd then .Switch bNeg [(1, sDoneBb)] sCheckPosOvBb else .Switch bNeg [(1, sCheckPosOvBb)] sDoneBb
            kind := .Regular
          }
          curB := pushSynthBb curB sANegBb {
            statements := []
            terminator := if isAdd then .Switch bNeg [(1, sCheckNegOvBb)] sDoneBb else .Switch bNeg [(1, sDoneBb)] sCheckNegOvBb
            kind := .Regular
          }
          curB := pushSynthBb curB sCheckPosOvBb {
            statements := []
            terminator := .Switch rNeg [(1, sClampMaxBb)] sDoneBb
            kind := .Regular
          }
          curB := pushSynthBb curB sCheckNegOvBb {
            statements := []
            terminator := .Switch rNeg [(1, sDoneBb)] sClampMinBb
            kind := .Regular
          }
          curB := pushSynthBb curB sClampMaxBb {
            statements := [
              .Assign (.Local 0) iMaxT,
              .StorageDead uaLoc,
              .StorageDead ubLoc,
              .StorageDead uresLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          curB := pushSynthBb curB sClampMinBb {
            statements := [
              .Assign (.Local 0) iMinT,
              .StorageDead uaLoc,
              .StorageDead ubLoc,
              .StorageDead uresLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          curB := pushSynthBb curB sDoneBb {
            statements := [
              .StorageDead uaLoc,
              .StorageDead ubLoc,
              .StorageDead uresLoc
            ]
            terminator := .Goto exitBb
            kind := .Regular
          }
          return (startBb, curB)
        locals := ls
        blocks := bs
      | _, _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .idArg0 =>
      match args with
      | [a0] =>
        blocks := [(0, { statements := entryStmts ++ [.Assign (.Local 0) (.Load (.Local a0))], terminator := .Return, kind := .Regular })]
      | _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .specialOp sop =>
      let effSop :=
        if sop == "needs_drop" then
          match fd.traitClauseIds.findIdx? (fun tid =>
              isMarkerTraitId krate tid "Destruct" "core::marker::Destruct" "std::marker::Destruct") with
          | some idx => s!"needs_drop:{idx}"
          | none => sop
        else sop
      specialOp? := some effSop
      blocks := [(0, { statements := entryStmts, terminator := .Return, kind := .Regular })]
    | .fallback fbId fbGens =>
      let tArgs ← fbGens.types.mapM (lowerPolyTy krate ptrSize)
      let cArgs ← fbGens.constGenerics.mapM (lowerPolyConst krate ptrSize)
      let trArgs ← fbGens.traitRefs.mapM (lowerTraitRef krate ptrSize)
      let pfref : PolyFunRef := { funId := fbId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }
      let callArgs := args.map fun lid => PolyArgumentExpr.ByValue (.Load (.Local lid))
      let cc ← match getFunDecl? krate fbId with
        | some f => liftM (m := Except String) (callingConv? f.signature.abi (allowRustCall := isFnTraitFunDecl krate f))
        | none => pure .Rust
      blocks := [
        (0, {
          statements := entryStmts
          terminator := .Call (.Fun pfref) cc callArgs (.Local 0) (some 1) none
          kind := .Regular
        }),
        (1, { statements := [], terminator := .Return, kind := .Regular })
      ]
  let cc ← liftM (m := Except String) (callingConv? fd.signature.abi (allowRustCall := isFnTraitFunDecl krate fd))
  return {
    id := fd.id
    name := fd.itemMeta.name
    safety := if fd.signature.isUnsafe then .Unsafe else .Safe
    numTypeVars := fd.generics.numTypes
    numConstVars := fd.generics.numConsts
    numTraitClauses := fd.generics.numTraitClauses
    locals
    args
    ret := 0
    callingConvention := cc
    implicitWrites := !fd.itemMeta.noWritable
    blocks
    start := 0
    specialOp?
    targetFeatures := effectiveTargetFeatures krate ownerTfMap fd
  }

private def constSwitchInt? (krate : Crate) (c : ConstExpr) : Except String Int :=
  match c.kind with
  | .Integer iv => return iv.value
  | .Bool b => return if b then 1 else 0
  | .Char ch => return ch.val.toNat
  | .Discriminant tref vid =>
    match getTypeDecl? krate tref.id with
    | some td =>
      match td.kind with
      | .Enum vs =>
        match vs[vid]? with
        | some v => return v.discriminant.value
        | none => throw s!"invalid variant {vid} in Switch Discriminant on `{td.itemMeta.name}`"
      | _ => throw s!"Switch Discriminant on non-enum `{td.itemMeta.name}`"
    | none => throw s!"missing TypeDecl #{tref.id} in Switch Discriminant"
  | other => throw s!"non-integral Switch case constant {repr other}"

private def staticInitAddrCall? (krate : Crate) (gid : GlobalDeclId) (g : GenericArgs) :
    Option (PolyCallee × CallingConvention) :=
  match (krate.globalDecls[gid]?).join with
  | some gd =>
    if gd.isStatic && !gd.isThreadLocal && gd.bytes.isNone && gd.initFun?.isSome &&
       g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty then
      some (.StaticInitAddr gid, .Rust)
    else none
  | none => none

private def constGlobalInitCallFromRef? (krate : Crate) (ptrSize : Nat)
    (gid : GlobalDeclId) (g : GenericArgs) :
    LowerM (Option (PolyCallee × CallingConvention)) := do
  match (krate.globalDecls[gid]?).join with
  | some gd =>
    if !gd.isStatic && gd.bytes.isNone then
      match gd.initFun? with
      | some initFid =>
        let callGens := match gd.initGenerics? with
          | some fg => substGenericArgs g fg
          | none => g
        let fp : FnPtr := { kind := .Fun initFid, generics := callGens }
        let callee ← lowerFnPtr krate ptrSize fp
        let cc ← match getFunDecl? krate initFid with
          | some f => liftM (m := Except String) (callingConv? f.signature.abi (allowRustCall := isFnTraitFunDecl krate f))
          | none => pure .Rust
        return some (callee, cc)
      | none => return none
    else
      return none
  | none => return none

private def constGlobalInitCall? (krate : Crate) (ptrSize : Nat) (c : ConstExpr) :
    LowerM (Option (PolyCallee × CallingConvention)) := do
  match (unwrapConstCast c).kind with
  | .Global gid g => constGlobalInitCallFromRef? krate ptrSize gid g
  | .TraitConst tr cid =>
    let isSizedProp :=
      ((getTraitDecl? krate tr.traitDeclId).map fun td =>
        !td.itemMeta.isLocal && td.itemMeta.name == "core::mem::SizedTypeProperties") == some true
    let isScalarTy := match c.ty with
      | .Scalar .Bool | .Scalar (.Integer _) => true
      | _ => false
    if isSizedProp && isScalarTy then
      return none
    if let .TraitImpl iref := tr.kind then
      if let some timpl := getTraitImpl? krate iref.id then
        if let some (_, gid, _) := timpl.consts.find? (fun p => p.1 == cid) then
          if let some gd := (krate.globalDecls[gid]?).join then
            if gd.bytes.isSome then
              return none
    let trId ← lowerTraitRef krate ptrSize tr
    return some (.TraitConstInit trId cid, .Rust)
  | _ => return none

private def emitConstInitTemp (krate : Crate) (ptrSize : Nat) (kind : BbKind)
    (callee : PolyCallee) (cc : CallingConvention) (ty : Ty)
    (locals : Array (Nat × PolyTyId)) (nextExtraLocal : Nat) (nextExtraBb : Nat)
    (outBlocks : Array (Nat × PolyBasicBlock)) (curBbId : Nat) (stmts : Array PolyStatement) :
    LowerM (Nat × Array (Nat × PolyTyId) × Nat × Nat × Array (Nat × PolyBasicBlock) × Nat × Array PolyStatement) := do
  let tmpLoc := nextExtraLocal
  let nextExtraLocal := nextExtraLocal + 1
  let cTy ← lowerPolyTy krate ptrSize ty
  let locals := locals.push (tmpLoc, cTy)
  let stmts := stmts.push (.StorageLive tmpLoc)
  let nextBb := nextExtraBb
  let nextExtraBb := nextExtraBb + 1
  let outBlocks := outBlocks.push (curBbId, {
    statements := stmts.toList
    terminator := .Call callee cc [] (.Local tmpLoc) (some nextBb) none
    kind
  })
  return (tmpLoc, locals, nextExtraLocal, nextExtraBb, outBlocks, nextBb, #[])

mutual
  private partial def hoistPlaceConstGlobal (krate : Crate) (ptrSize : Nat) (kind : BbKind) (p : Place)
      (locals : Array (Nat × PolyTyId)) (nextExtraLocal : Nat) (nextExtraBb : Nat)
      (outBlocks : Array (Nat × PolyBasicBlock)) (curBbId : Nat) (stmts : Array PolyStatement) :
      LowerM (Place × Array Nat × Array (Nat × PolyTyId) × Nat × Nat × Array (Nat × PolyBasicBlock) × Nat × Array PolyStatement) := do
    match p.kind with
    | .Global gid g =>
      if let some (callee, cc) := staticInitAddrCall? krate gid g then
        let ptrTy := Ty.RawPtr p.ty .Mut
        let (tmpPtr, ls, nl, nb, ob, cb, ss) ←
          emitConstInitTemp krate ptrSize kind callee cc ptrTy locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        let derefPlace : Place := {
          kind := .Projection { kind := .Local tmpPtr, ty := ptrTy } .Deref
          ty := p.ty
        }
        return (derefPlace, #[tmpPtr], ls, nl, nb, ob, cb, ss)
      else if let some (callee, cc) ← constGlobalInitCallFromRef? krate ptrSize gid g then
        let (tmpLoc, ls, nl, nb, ob, cb, ss) ←
          emitConstInitTemp krate ptrSize kind callee cc p.ty locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        return ({ kind := .Local tmpLoc, ty := p.ty }, #[tmpLoc], ls, nl, nb, ob, cb, ss)
      else
        return (p, #[], locals, nextExtraLocal, nextExtraBb, outBlocks, curBbId, stmts)
    | .Projection base elem =>
      let (base', d0, ls, nl, nb, ob, cb, ss) ←
        hoistPlaceConstGlobal krate ptrSize kind base locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
      let (elem', d1, ls, nl, nb, ob, cb, ss) ← match elem with
        | .Index off fromEnd =>
          let (off', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind off ls nl nb ob cb ss
          pure (.Index off' fromEnd, ds, ls, nl, nb, ob, cb, ss)
        | .Subslice fIdx tIdx fromEnd =>
          let (fIdx', dA, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind fIdx ls nl nb ob cb ss
          let (tIdx', dB, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind tIdx ls nl nb ob cb ss
          pure (.Subslice fIdx' tIdx' fromEnd, dA ++ dB, ls, nl, nb, ob, cb, ss)
        | .Offset bytes inB =>
          let (bytes', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind bytes ls nl nb ob cb ss
          pure (.Offset bytes' inB, ds, ls, nl, nb, ob, cb, ss)
        | other => pure (other, #[], ls, nl, nb, ob, cb, ss)
      return ({ kind := .Projection base' elem', ty := p.ty }, d0 ++ d1, ls, nl, nb, ob, cb, ss)
    | .Local _ =>
      return (p, #[], locals, nextExtraLocal, nextExtraBb, outBlocks, curBbId, stmts)

  private partial def hoistConstOp (krate : Crate) (ptrSize : Nat) (kind : BbKind) (op : Operand)
      (locals : Array (Nat × PolyTyId)) (nextExtraLocal : Nat) (nextExtraBb : Nat)
      (outBlocks : Array (Nat × PolyBasicBlock)) (curBbId : Nat) (stmts : Array PolyStatement) :
      LowerM (Operand × Array Nat × Array (Nat × PolyTyId) × Nat × Nat × Array (Nat × PolyBasicBlock) × Nat × Array PolyStatement) := do
    match op with
    | .Const c =>
      let staticHit? : Option (Bool × GlobalDeclId × GenericArgs) :=
        match (unwrapConstCast c).kind with
        | .Global gid g =>
          if (staticInitAddrCall? krate gid g).isSome then some (false, gid, g) else none
        | .RefGlobal gid g =>
          if (staticInitAddrCall? krate gid g).isSome then some (true, gid, g) else none
        | _ => none
      if let some (isRef, gid, g) := staticHit? then
        let some (callee, cc) := staticInitAddrCall? krate gid g | throw "unreachable"
        if !isRef then
          let ptrTy := Ty.RawPtr c.ty .Mut
          let (tmpPtr, ls, nl, nb, ob, cb, ss) ←
            emitConstInitTemp krate ptrSize kind callee cc ptrTy locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          let derefPlace : Place := {
            kind := .Projection { kind := .Local tmpPtr, ty := ptrTy } .Deref
            ty := c.ty
          }
          return (Operand.Copy derefPlace, #[tmpPtr], ls, nl, nb, ob, cb, ss)
        else if let some pt := derefPointeeTy? krate c.ty then
          let ptrTy := Ty.RawPtr pt .Mut
          let (tmpPtr, ls, nl, nb, ob, cb, ss) ←
            emitConstInitTemp krate ptrSize kind callee cc ptrTy locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          let tmpRef := nl
          let nl := nl + 1
          let refPolyTy ← lowerPolyTy krate ptrSize c.ty
          let ptPolyTy ← lowerPolyTy krate ptrSize pt
          let ls := ls.push (tmpRef, refPolyTy)
          let ss := ss.push (.StorageLive tmpRef)
          let ss := ss.push (.Assign (.Local tmpRef)
            (.AddrOf (.Deref (.Load (.Local tmpPtr)) ptPolyTy) refPolyTy))
          let ss := ss.push (.StorageDead tmpPtr)
          return (Operand.Copy { kind := .Local tmpRef, ty := c.ty }, #[tmpRef], ls, nl, nb, ob, cb, ss)
        else
          return (op, #[], locals, nextExtraLocal, nextExtraBb, outBlocks, curBbId, stmts)
      else if let some (callee, cc) ← constGlobalInitCall? krate ptrSize c then
        let (tmpLoc, ls, nl, nb, ob, cb, ss) ←
          emitConstInitTemp krate ptrSize kind callee cc c.ty locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        let op' := Operand.Copy { kind := .Local tmpLoc, ty := c.ty }
        return (op', #[tmpLoc], ls, nl, nb, ob, cb, ss)
      else
        match c.kind with
        | .Repeat val cnt =>
          let (valOp', ds, ls, nl, nb, ob, cb, ss) ←
            hoistConstOp krate ptrSize kind (.Const val) locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          if ds.isEmpty then
            return (op, #[], ls, nl, nb, ob, cb, ss)
          else
            let tmpLoc := nl
            let nl := nl + 1
            let cTy ← lowerPolyTy krate ptrSize c.ty
            let ls := ls.push (tmpLoc, cTy)
            let mut ss := ss.push (.StorageLive tmpLoc)
            let mv ← lowerOperand krate ptrSize valOp'
            let rhs ← match cnt.kind with
              | .Integer iv =>
                if iv.value < 0 then throw "negative const Repeat count"
                pure (PolyValueExpr.Tuple (List.replicate iv.value.toNat mv) cTy)
              | _ =>
                let mCnt ← lowerPolyConst krate ptrSize cnt
                pure (PolyValueExpr.Repeat mv mCnt cTy)
            ss := ss.push (.Assign (.Local tmpLoc) rhs)
            for d in ds do
              ss := ss.push (.StorageDead d)
            return (Operand.Copy { kind := .Local tmpLoc, ty := c.ty }, #[tmpLoc], ls, nl, nb, ob, cb, ss)
        | .Adt vid? fields =>
          let (fieldOps', ds, ls, nl, nb, ob, cb, ss) ←
            hoistConstOpsList krate ptrSize kind (fields.map Operand.Const) locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          if ds.isEmpty then
            return (op, #[], ls, nl, nb, ob, cb, ss)
          else
            let tmpLoc := nl
            let nl := nl + 1
            let cTy ← lowerPolyTy krate ptrSize c.ty
            let ls := ls.push (tmpLoc, cTy)
            let mut ss := ss.push (.StorageLive tmpLoc)
            let vals ← fieldOps'.mapM (lowerOperand krate ptrSize)
            let rhs ← match vid? with
              | some vid =>
                let some ref := (match c.ty with | .Adt r => some r | _ => none)
                  | throw s!"const Adt variant on non-Adt type {repr c.ty}"
                pure (PolyValueExpr.Variant ref.id vid (.Tuple vals cTy) cTy)
              | none =>
                if isNonNullTy krate c.ty then
                  match vals with
                  | [v] => pure (PolyValueExpr.UnOp (.Cast (.Transmute cTy)) v)
                  | _ => throw s!"NonNull const Adt expected 1 field, got {vals.length}"
                else if isLoweredBoxTy krate c.ty || isDynMetadataTy krate c.ty then
                  match vals with
                  | v :: _ => pure (PolyValueExpr.UnOp (.Cast (.Transmute cTy)) v)
                  | [] => throw "Box/DynMetadata const Adt expected at least 1 field, got 0"
                else
                  pure (PolyValueExpr.Tuple vals cTy)
            ss := ss.push (.Assign (.Local tmpLoc) rhs)
            for d in ds do
              ss := ss.push (.StorageDead d)
            return (Operand.Copy { kind := .Local tmpLoc, ty := c.ty }, #[tmpLoc], ls, nl, nb, ob, cb, ss)
        | _ =>
          return (op, #[], locals, nextExtraLocal, nextExtraBb, outBlocks, curBbId, stmts)
    | .Copy p =>
      let (p', ds, ls, nl, nb, ob, cb, ss) ←
        hoistPlaceConstGlobal krate ptrSize kind p locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
      return (.Copy p', ds, ls, nl, nb, ob, cb, ss)
    | .Move p =>
      let (p', ds, ls, nl, nb, ob, cb, ss) ←
        hoistPlaceConstGlobal krate ptrSize kind p locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
      return (.Move p', ds, ls, nl, nb, ob, cb, ss)

  private partial def hoistConstOpsList (krate : Crate) (ptrSize : Nat) (kind : BbKind) (ops : List Operand)
      (locals : Array (Nat × PolyTyId)) (nextExtraLocal : Nat) (nextExtraBb : Nat)
      (outBlocks : Array (Nat × PolyBasicBlock)) (curBbId : Nat) (stmts : Array PolyStatement) :
      LowerM (List Operand × Array Nat × Array (Nat × PolyTyId) × Nat × Nat × Array (Nat × PolyBasicBlock) × Nat × Array PolyStatement) := do
    let mut outOps : List Operand := []
    let mut deads : Array Nat := #[]
    let mut ls := locals
    let mut nl := nextExtraLocal
    let mut nb := nextExtraBb
    let mut ob := outBlocks
    let mut cb := curBbId
    let mut ss := stmts
    for op in ops do
      let (op', ds, ls', nl', nb', ob', cb', ss') ← hoistConstOp krate ptrSize kind op ls nl nb ob cb ss
      ls := ls'; nl := nl'; nb := nb'; ob := ob'; cb := cb'; ss := ss'
      outOps := outOps ++ [op']
      deads := deads ++ ds
    return (outOps, deads, ls, nl, nb, ob, cb, ss)
end

private def hoistRvalConsts (krate : Crate) (ptrSize : Nat) (kind : BbKind) (rval : Rvalue)
    (locals : Array (Nat × PolyTyId)) (nextExtraLocal : Nat) (nextExtraBb : Nat)
    (outBlocks : Array (Nat × PolyBasicBlock)) (curBbId : Nat) (stmts : Array PolyStatement) :
    LowerM (Rvalue × Array Nat × Array (Nat × PolyTyId) × Nat × Nat × Array (Nat × PolyBasicBlock) × Nat × Array PolyStatement) := do
  match rval with
  | .Use (.Const { kind := .Repeat val cnt, ty }) withRetag =>
    let (valOp', ds, ls, nl, nb, ob, cb, ss) ←
      hoistConstOp krate ptrSize kind (.Const val) locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    if ds.isEmpty then
      return (.Use (.Const { kind := .Repeat val cnt, ty }) withRetag, #[], ls, nl, nb, ob, cb, ss)
    else
      return (.Repeat valOp' val.ty cnt, ds, ls, nl, nb, ob, cb, ss)
  | .Use op withRetag =>
    let (op', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Use op' withRetag, ds, ls, nl, nb, ob, cb, ss)
  | .Ref p bk =>
    -- Keep the hoisted temporary live across the statement so any later deref of the resulting
    -- reference remains valid until function teardown.
    let (p', _, ls, nl, nb, ob, cb, ss) ← hoistPlaceConstGlobal krate ptrSize kind p locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Ref p' bk, #[], ls, nl, nb, ob, cb, ss)
  | .RawPtr p rk =>
    let (p', _, ls, nl, nb, ob, cb, ss) ← hoistPlaceConstGlobal krate ptrSize kind p locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.RawPtr p' rk, #[], ls, nl, nb, ob, cb, ss)
  | .Discriminant p =>
    let (p', ds, ls, nl, nb, ob, cb, ss) ← hoistPlaceConstGlobal krate ptrSize kind p locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Discriminant p', ds, ls, nl, nb, ob, cb, ss)
  | .Len p ty sz? =>
    let (p', ds, ls, nl, nb, ob, cb, ss) ← hoistPlaceConstGlobal krate ptrSize kind p locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Len p' ty sz?, ds, ls, nl, nb, ob, cb, ss)
  | .UnaryOp uop op =>
    let (op', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.UnaryOp uop op', ds, ls, nl, nb, ob, cb, ss)
  | .BinaryOp bop l r =>
    let (ops', deads, ls, nl, nb, ob, cb, ss) ← hoistConstOpsList krate ptrSize kind [l, r] locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    match ops' with
    | [l', r'] => return (.BinaryOp bop l' r', deads, ls, nl, nb, ob, cb, ss)
    | _ => return (rval, deads, ls, nl, nb, ob, cb, ss)
  | .Aggregate ak ops =>
    let (ops', deads, ls, nl, nb, ob, cb, ss) ← hoistConstOpsList krate ptrSize kind ops locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Aggregate ak ops', deads, ls, nl, nb, ob, cb, ss)
  | .Repeat v rty cnt =>
    let (v', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind v locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Repeat v' rty cnt, ds, ls, nl, nb, ob, cb, ss)
  | .ShallowInitBox op bty =>
    let (op', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.ShallowInitBox op' bty, ds, ls, nl, nb, ob, cb, ss)
  | other => return (other, #[], locals, nextExtraLocal, nextExtraBb, outBlocks, curBbId, stmts)

private def polyPlaceRootLocal? : PolyPlaceExpr → Option Nat
  | .Local id => some id
  | .Field base _ => polyPlaceRootLocal? base
  | .Index base _ => polyPlaceRootLocal? base
  | .Downcast base _ _ => polyPlaceRootLocal? base
  | .Deref _ _ => none
  | .Global _ _ _ => none

mutual
  private def collectAddrLocalsPlace (argCount : Nat) (p : PolyPlaceExpr) (acc : Array Nat) : Array Nat :=
    match p with
    | .Local _ | .Global _ _ _ => acc
    | .Deref v _ => collectAddrLocalsValue argCount v acc
    | .Field base _ => collectAddrLocalsPlace argCount base acc
    | .Index base idx =>
      let acc1 := collectAddrLocalsPlace argCount base acc
      collectAddrLocalsValue argCount idx acc1
    | .Downcast base _ _ => collectAddrLocalsPlace argCount base acc

  private def collectAddrLocalsValues (argCount : Nat) (vs : List PolyValueExpr) (acc : Array Nat) : Array Nat :=
    match vs with
    | [] => acc
    | v :: rest => collectAddrLocalsValues argCount rest (collectAddrLocalsValue argCount v acc)

  private def collectAddrLocalsValue (argCount : Nat) (v : PolyValueExpr) (acc : Array Nat) : Array Nat :=
    match v with
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => acc
    | .Tuple elems _ => collectAddrLocalsValues argCount elems acc
    | .Repeat val _ _ => collectAddrLocalsValue argCount val acc
    | .Union _ expr _ => collectAddrLocalsValue argCount expr acc
    | .Variant _ _ data _ => collectAddrLocalsValue argCount data acc
    | .GetDiscriminant p _ | .Load p => collectAddrLocalsPlace argCount p acc
    | .AddrOf target _ =>
      let acc1 := match polyPlaceRootLocal? target with
        | some lid =>
          if lid != 0 && lid > argCount && !acc.contains lid then acc.push lid else acc
        | none => acc
      collectAddrLocalsPlace argCount target acc1
    | .UnOp _ op => collectAddrLocalsValue argCount op acc
    | .BinOp _ l r =>
      let acc1 := collectAddrLocalsValue argCount l acc
      collectAddrLocalsValue argCount r acc1
end

private def collectAddrLocalsBlocks (argCount : Nat) (blocks : Array (Nat × PolyBasicBlock)) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  for (_, blk) in blocks do
    for st in blk.statements do
      match st with
      | .Assign d s =>
        acc := collectAddrLocalsPlace argCount d acc
        acc := collectAddrLocalsValue argCount s acc
      | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
        acc := collectAddrLocalsPlace argCount p acc
      | .StorageLive _ | .StorageDead _ => pure ()
    match blk.terminator with
    | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => pure ()
    | .Switch v _ _ | .StartUnwind v _ =>
      acc := collectAddrLocalsValue argCount v acc
    | .Intrinsic _ args ret _ =>
      acc := collectAddrLocalsValues argCount args acc
      acc := collectAddrLocalsPlace argCount ret acc
    | .Call _ _ args ret _ _ =>
      for a in args do
        match a with
        | .ByValue v => acc := collectAddrLocalsValue argCount v acc
        | .InPlace p => acc := collectAddrLocalsPlace argCount p acc
      acc := collectAddrLocalsPlace argCount ret acc
    | .CallIndirect fnVal _ args ret _ _ =>
      acc := collectAddrLocalsValue argCount fnVal acc
      for a in args do
        match a with
        | .ByValue v => acc := collectAddrLocalsValue argCount v acc
        | .InPlace p => acc := collectAddrLocalsPlace argCount p acc
      acc := collectAddrLocalsPlace argCount ret acc
  return acc

/-- Find the UNIQUE supertrait vtable slot path from `startTid` to `targetTid`,
    failing closed (`none`) if multiple distinct slot paths exist (`R18-H1`). -/
private def findSuperTraitSlotPathLLBC? (krate : Crate) (startTid targetTid : TraitDeclId) :
    Option (List (Nat × TraitDeclId)) := Id.run do
  if startTid == targetTid then return some []
  let mut queue : List (TraitDeclId × List (Nat × TraitDeclId) × List TraitDeclId) :=
    [(startTid, [], [startTid])]
  let mut found : List (List (Nat × TraitDeclId)) := []
  let maxSteps := max 64 (krate.traitDecls.size * 8)
  for _ in [0:maxSteps] do
    match queue with
    | [] => break
    | (curTid, path, seen) :: rest =>
      queue := rest
      if let some td := getTraitDecl? krate curTid then
        for (slotIdx, _, supTid) in td.superTraitSlots do
          let nextPath := path ++ [(slotIdx, supTid)]
          if supTid == targetTid then
            if !found.contains nextPath then
              found := nextPath :: found
              if found.length >= 2 then return none
          else if !seen.contains supTid then
            queue := queue ++ [(supTid, nextPath, supTid :: seen)]
  match found with
  | [only] => some only
  | _ => none

private def lowerFunction (krate : Crate) (ptrSize : Nat) (fd : FunDecl)
    (hasCustomGlobalAlloc : Bool := false)
    (hasCustomAllocErr : Bool := false)
    (ownerTfMap : Std.HashMap (Bool × String) (List String) := {}) :
    LowerM (Option PolyFunction) := do
  let isStaticInit : Bool := krate.globalDecls.any fun gOpt =>
    match gOpt with
    | some g => g.isStatic && g.initFun? == some fd.id
    | none => false
  if !isStaticInit && !fd.isGlobalInitializer then
    if let some a := fd.itemMeta.rustcAlign? then
      if a > 1 then
        throw s!"out-of-scope: fn-align: function `{fd.itemMeta.name}` specifies alignment {a}"
  if let some sk := recognizeSynth fd hasCustomGlobalAlloc hasCustomAllocErr then
    return some (← synthesizeFunction krate ptrSize fd sk ownerTfMap)
  let some sb := fd.body | return none
  let effTargetFeatures := effectiveTargetFeatures krate ownerTfMap fd
  if fd.signature.isVariadic then
    let unitTyId ← unitPolyTy krate
    return some {
      id := fd.id
      name := fd.itemMeta.name
      safety := if fd.signature.isUnsafe then .Unsafe else .Safe
      numTypeVars := fd.generics.numTypes
      numConstVars := fd.generics.numConsts
      numTraitClauses := fd.generics.numTraitClauses
      locals := [(0, unitTyId)]
      args := []
      ret := 0
      callingConvention := .Rust
      implicitWrites := !fd.itemMeta.noWritable && !fd.isVTableShim
      blocks := [(0, { statements := [], terminator := .Return, kind := .Regular })]
      start := 0
      specialOp? := some "c-variadic:unsupported"
      targetFeatures := effTargetFeatures
    }
  let fnCc ← match callingConv? fd.signature.abi (allowRustCall := isFnTraitFunDecl krate fd) with
    | .ok cc => pure cc
    | .error _ =>
      let unitTyId ← unitPolyTy krate
      return some {
        id := fd.id
        name := fd.itemMeta.name
        safety := if fd.signature.isUnsafe then .Unsafe else .Safe
        numTypeVars := fd.generics.numTypes
        numConstVars := fd.generics.numConsts
        numTraitClauses := fd.generics.numTraitClauses
        locals := [(0, unitTyId)]
        args := []
        ret := 0
        callingConvention := .Rust
        implicitWrites := !fd.itemMeta.noWritable && !fd.isVTableShim
        blocks := [(0, { statements := [], terminator := .Return, kind := .Regular })]
        start := 0
        specialOp? := some s!"abi:unsupported:{fd.signature.abi}"
        targetFeatures := effTargetFeatures
      }
  let cfg ← liftM (m := Except String) (destructureBody sb)
  let vtableFnTraitLocals : Std.HashSet LocalId := Id.run do
    let mut good : Std.HashSet LocalId := {}
    let mut bad : Std.HashSet LocalId := {}
    let markBad (p : Place) (b : Std.HashSet LocalId) : Std.HashSet LocalId :=
      match p.kind with
      | .Local lid => b.insert lid
      | _ => b
    for blk in cfg.blocks do
      for st in blk.stmts do
        match st with
        | .Assign dest (.UnaryOp (.VTableLookup tref fieldKey) _) =>
          match dest.kind with
          | .Local lid =>
            let isFnVt := fieldKey.startsWith "Method:" &&
              ((getTypeDecl? krate tref.id).bind (·.vtableTraitId) |>.map (isFnTraitDecl krate) |>.getD false)
            if isFnVt && lid > cfg.argCount then
              good := good.insert lid
            else
              bad := bad.insert lid
          | _ => pure ()
        | .Assign dest rval =>
          bad := markBad dest bad
          match rval with
          | .Ref p _ | .RawPtr p _ => bad := markBad p bad
          | _ => pure ()
        | _ => pure ()
      match blk.term with
      | .Call _ dest _ _ =>
        bad := markBad dest bad
      | _ => pure ()
    let mut res : Std.HashSet LocalId := {}
    for lid in good do
      if !bad.contains lid then
        res := res.insert lid
    return res
  let mut bodySpecialOp? : Option String := none
  let constInitKind : ConstInitKind :=
    if isStaticInit then .StaticInit
    else if fd.itemMeta.isPromotedConst || fd.isGlobalInitializer then .ConstOrPromoted
    else .None
  let mut locals : Array (Nat × PolyTyId) :=
    (← cfg.locals.mapM fun ld => return (ld.index, ← lowerPolyTy krate ptrSize ld.ty)).toArray
  let mut nextExtraLocal : Nat := locals.foldl (fun acc (idx, _) => max acc (idx + 1)) 0
  let usizeIntTy : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }
  let args : List Nat := (List.range cfg.argCount).map (· + 1)
  let normalNexts : CfgTerminator → List Nat
    | .Goto n | .Assert _ n _ | .Call _ _ n _ | .Drop _ _ _ n _ => [n]
    | .Switch _ cs fb => fb :: cs.map Prod.snd
    | _ => []
  let unwindOpt : CfgTerminator → Option Nat
    | .Call _ _ _ u | .Drop _ _ _ _ u | .Panic _ u | .Assert _ _ u => u
    | _ => none

  let bbKindIdx : BbKind → Nat
    | .Regular => 0
    | .Cleanup => 1
    | .Catch => 2
    | .Terminate => 3
  let uwKind : BbKind → BbKind
    | .Regular => .Cleanup
    | _ => .Terminate
  let mut nodeMap : Std.HashMap (Nat × Nat) Nat := {}
  let mut nodes : Array (Nat × BbKind × Nat) := #[]
  if cfg.start < cfg.blocks.size then
    nodeMap := nodeMap.insert (cfg.start, bbKindIdx .Regular) 0
    nodes := nodes.push (cfg.start, .Regular, 0)
  let mut qIdx : Nat := 0
  while qIdx < nodes.size do
    let some (bbId, kind, _) := nodes[qIdx]? | break
    qIdx := qIdx + 1
    let some blk := cfg.blocks[bbId]? | continue
    for n in normalNexts blk.term do
      if n < cfg.blocks.size then
        let key := (n, bbKindIdx kind)
        if !nodeMap.contains key then
          let oid := nodes.size
          nodeMap := nodeMap.insert key oid
          nodes := nodes.push (n, kind, oid)
    if let some u := unwindOpt blk.term then
      if u < cfg.blocks.size then
        let uk := uwKind kind
        let key := (u, bbKindIdx uk)
        if !nodeMap.contains key then
          let oid := nodes.size
          nodeMap := nodeMap.insert key oid
          nodes := nodes.push (u, uk, oid)
  let outId (origBb : Nat) (k : BbKind) : Nat :=
    nodeMap.getD (origBb, bbKindIdx k) 0
  let mut nextExtraBb : Nat := nodes.size
  let mut outBlocks : Array (Nat × PolyBasicBlock) := #[]
  for (origBbId, kind, initOutBbId) in nodes do
    let some blk := cfg.blocks[origBbId]? | continue
    let mut curBbId : Nat := initOutBbId
    let mut stmts : Array PolyStatement :=
      if initOutBbId == 0 then (args.map fun lid => .Validate (.Local lid) true).toArray
      else #[]
    for st in blk.stmts do
      match st with
      | .Assign dest (.UnaryOp (.Cast (.Other "PtrExposeProvenance")) op) =>
        let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
        let (op', deads, ls, nl, nb, ob, cb, ss) ←
          hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
        let nextBb := nextExtraBb
        nextExtraBb := nextExtraBb + 1
        let arg ← lowerOperand krate ptrSize op'
        let ret ← lowerPlace krate ptrSize dest'
        match dest.ty with
        | .Scalar (.Integer (.Unsigned .Usize)) =>
          outBlocks := outBlocks.push (curBbId, {
            statements := stmts.toList
            terminator := .Intrinsic .PointerExposeProvenance [arg] ret (some nextBb)
            kind
          })
          curBbId := nextBb
          stmts := (deads ++ destDeads).map .StorageDead
        | .Scalar (.Integer dstIt) =>
          let tmpLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          let usizeId ← internPolyTy (.Int usizeIntTy)
          locals := locals.push (tmpLoc, usizeId)
          stmts := stmts.push (.StorageLive tmpLoc)
          outBlocks := outBlocks.push (curBbId, {
            statements := stmts.toList
            terminator := .Intrinsic .PointerExposeProvenance [arg] (.Local tmpLoc) (some nextBb)
            kind
          })
          curBbId := nextBb
          stmts := #[
            .Assign ret (.UnOp (.Cast (.IntToInt (dstIt.toMini ptrSize))) (.Load (.Local tmpLoc))),
            .StorageDead tmpLoc
          ] ++ (deads ++ destDeads).map .StorageDead
        | other => throw s!"PtrExposeProvenance to non-integer type {repr other}"
      | .Assign dest (.UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) op) =>
        let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
        let (op', deads, ls, nl, nb, ob, cb, ss) ←
          hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
        let nextBb := nextExtraBb
        nextExtraBb := nextExtraBb + 1
        let rawArg ← lowerOperand krate ptrSize op'
        let arg ← match operandTy op' with
          | .Scalar (.Integer (.Unsigned .Usize)) => pure rawArg
          | .Scalar (.Integer _) =>
            pure (.UnOp (.Cast (.IntToInt usizeIntTy)) rawArg)
          | other => throw s!"PtrWithExposedProvenance from non-integer type {repr other}"
        let ret ← lowerPlace krate ptrSize dest'
        outBlocks := outBlocks.push (curBbId, {
          statements := stmts.toList
          terminator := .Intrinsic .PointerWithExposedProvenance [arg] ret (some nextBb)
          kind
        })
        curBbId := nextBb
        stmts := (deads ++ destDeads).map .StorageDead
      | .Assign dest (.UnaryOp (.VTableLookup tref fieldKey) op) =>
        if fieldKey.startsWith "SuperTrait:" then
          let some td := getTypeDecl? krate tref.id
            | throw s!"VTableLookup: missing TypeDecl #{tref.id}"
          let some (_, slotIdx) := td.vtableFields.find? (·.1 == fieldKey)
            | throw s!"VTableLookup: missing field `{fieldKey}` in vtable `{td.itemMeta.name}`"
          let some startTraitId := td.vtableTraitId
            | throw s!"VTableLookup: missing vtableTraitId on TypeDecl #{tref.id}"
          let some nextTraitId := nextSuperTraitId? krate startTraitId slotIdx
            | throw s!"VTableLookup: missing supertrait slot {slotIdx} on trait #{startTraitId}"
          let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
            hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
          let (op', deads, ls, nl, nb, ob, cb, ss) ←
            hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let innerRaw ← lowerOperand krate ptrSize op'
          let isSrcVtPtr : Bool := match operandTy op' with
            | .Ref pt _ | .RawPtr pt _ => vtablePointeeTraitId? krate pt == some startTraitId
            | _ => false
          let inner ←
            if isSrcVtPtr then pure innerRaw
            else
              let srcVtTy ← internPolyTy (.VTablePtr startTraitId)
              pure (.UnOp (.Cast (.Transmute srcVtTy)) innerRaw)
          let tmpLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          let vtPolyId ← internPolyTy (.VTablePtr nextTraitId)
          locals := locals.push (tmpLoc, vtPolyId)
          stmts := stmts.push (.StorageLive tmpLoc)
          let nextBb := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          outBlocks := outBlocks.push (curBbId, {
            statements := stmts.toList
            terminator := .CallIndirect (.UnOp (.VTableMethodLookup slotIdx) inner) .Rust [] (.Local tmpLoc) (some nextBb) none
            kind
          })
          curBbId := nextBb
          let d ← lowerPlace krate ptrSize dest'
          let isDstVtPtr : Bool := match dest.ty with
            | .Ref pt _ | .RawPtr pt _ => vtablePointeeTraitId? krate pt == some nextTraitId
            | _ => false
          let resExpr : PolyValueExpr ←
            if isDstVtPtr then pure (.Load (.Local tmpLoc))
            else pure (.UnOp (.Cast (.Transmute (← lowerPolyTy krate ptrSize dest.ty))) (.Load (.Local tmpLoc)))
          stmts := (#[.Assign d resExpr, .StorageDead tmpLoc]) ++ (deads ++ destDeads).map .StorageDead
        else
          let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
            hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
          let d ← lowerPlace krate ptrSize dest'
          let rval := Rvalue.UnaryOp (.VTableLookup tref fieldKey) op
          let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
            hoistRvalConsts krate ptrSize kind rval locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
          for t in deadLocs ++ destDeads do
            stmts := stmts.push (.StorageDead t)
      | .Assign dest (.UnaryOp (.Cast (.Unsize tgtCastTy metadata path)) op) =>
        let srcTy := operandTy op
        let isDirectLeaf := path.isEmpty || isLeafPtrTy krate dest.ty
        let isNonEmptyUpcast := match metadata with
          | .VTableUpcast up => !up.isEmpty
          | _ => false
        if isNonEmptyUpcast || !isDirectLeaf then
          let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
            hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
          let (op', deads, ls, nl, nb, ob, cb, ss) ←
            hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let operand ← lowerOperand krate ptrSize op'
          -- For non-direct smart pointers (`!isDirectLeaf`), spill `operand` into a temporary local
          -- so we can structurally project the pointer leaf along `path` and preserve sibling fields (`R9-H2`).
          let mut extraDeads : Array Nat := #[]
          let (srcBasePlace?, leafVal, leafSrcTy, leafDstTy) ←
            if isDirectLeaf then
              if !isLeafPtrTy krate srcTy || !isLeafPtrTy krate dest.ty then
                throw "out-of-scope: coerce-unsized-smart-ptr: non-pointer direct Unsize"
              pure (none, operand, srcTy, dest.ty)
            else
              let srcTmp := nextExtraLocal
              nextExtraLocal := nextExtraLocal + 1
              let srcTyId ← lowerPolyTy krate ptrSize srcTy
              locals := locals.push (srcTmp, srcTyId)
              stmts := stmts.push (.StorageLive srcTmp)
              stmts := stmts.push (.Assign (.Local srcTmp) operand)
              extraDeads := extraDeads.push srcTmp
              let some (leafPlace, lSrcTy, lDstTy) :=
                  findLeafPtrPlace? krate (.Local srcTmp) srcTy dest.ty path
                | throw "out-of-scope: coerce-unsized-smart-ptr: opaque or non-struct smart pointer in Unsize"
              pure (some (PolyPlaceExpr.Local srcTmp), PolyValueExpr.Load leafPlace, lSrcTy, lDstTy)
          let mut vtTemps : Array Nat := #[]
          let coercedLeaf ← match metadata with
            | .VTableUpcast upcastPath =>
              if upcastPath.isEmpty then
                coerceLeafUnsize krate ptrSize metadata leafVal leafSrcTy leafDstTy
              else
                let some sPt := derefPointeeTy? krate leafSrcTy
                  | throw "unsupported supertrait VTableUpcast source pointee"
                let some startTraitId := pointeeVTableTraitId? krate sPt
                  | throw s!"unsupported supertrait VTableUpcast: missing trait id on {repr sPt}"
                let some dPt := derefPointeeTy? krate leafDstTy
                  | throw "unsupported supertrait VTableUpcast dest pointee"
                let some dstTraitId := pointeeVTableTraitId? krate dPt
                  | throw s!"unsupported supertrait VTableUpcast: missing dest trait id on {repr dPt}"
                let srcPtrOp ←
                  if !needsRawPtrWrap krate leafSrcTy then pure leafVal
                  else
                    let srcPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize sPt))
                    pure (PolyValueExpr.UnOp (.Cast (.Transmute srcPtrId)) leafVal)
                let thin := PolyValueExpr.UnOp .GetThinPointer srcPtrOp
                let mut curTraitId := startTraitId
                let mut curVtExpr : PolyValueExpr := .UnOp .GetMetadata srcPtrOp
                -- Charon emits `UnsizingMetadata::VTableUpcast(field_path)` in leaf-to-root order
                -- (`translate_bodies.rs:345-367`: walks `ParentClause` from target supertrait up to
                -- source without reversing). Walk `upcastPath.reverse` root-to-leaf and validate
                -- that the final trait matches `dstTraitId` (`R19-H3`).
                for slotIdx in upcastPath.reverse do
                  let some nextTraitId := nextSuperTraitId? krate curTraitId slotIdx
                    | throw s!"supertrait VTableUpcast: missing slot {slotIdx} on trait #{curTraitId}"
                  let tmpLoc := nextExtraLocal
                  nextExtraLocal := nextExtraLocal + 1
                  let vtPolyId ← internPolyTy (.VTablePtr nextTraitId)
                  locals := locals.push (tmpLoc, vtPolyId)
                  stmts := stmts.push (.StorageLive tmpLoc)
                  let nextBb := nextExtraBb
                  nextExtraBb := nextExtraBb + 1
                  outBlocks := outBlocks.push (curBbId, {
                    statements := stmts.toList
                    terminator := .CallIndirect (.UnOp (.VTableMethodLookup slotIdx) curVtExpr) .Rust [] (.Local tmpLoc) (some nextBb) none
                    kind
                  })
                  curBbId := nextBb
                  stmts := #[]
                  vtTemps := vtTemps.push tmpLoc
                  curVtExpr := .Load (.Local tmpLoc)
                  curTraitId := nextTraitId
                if curTraitId != dstTraitId then
                  throw s!"supertrait VTableUpcast: walked path landed on trait #{curTraitId}, expected #{dstTraitId}"
                let leafDstPolyId ← lowerPolyTy krate ptrSize leafDstTy
                if !needsRawPtrWrap krate leafDstTy then
                  pure (PolyValueExpr.BinOp (.ConstructWidePointer leafDstPolyId) thin curVtExpr)
                else
                  let dstPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize dPt))
                  pure (PolyValueExpr.UnOp (.Cast (.Transmute leafDstPolyId))
                    (.BinOp (.ConstructWidePointer dstPtrId) thin curVtExpr))
            | _ =>
              coerceLeafUnsize krate ptrSize metadata leafVal leafSrcTy leafDstTy
          let finalVal ← match srcBasePlace? with
            | none => pure coercedLeaf
            | some baseP => rebuildSmartPtrPath krate ptrSize baseP srcTy dest.ty path coercedLeaf
          let d ← lowerPlace krate ptrSize dest'
          stmts := stmts.push (.Assign d finalVal)
          if !tyDefinitelyNoRetag krate dest.ty then
            stmts := stmts.push (.Validate d false)
          for t in vtTemps ++ extraDeads do
            stmts := stmts.push (.StorageDead t)
          for t in deads ++ destDeads do
            stmts := stmts.push (.StorageDead t)
        else
          let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
            hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
          let d ← lowerPlace krate ptrSize dest'
          let rval := Rvalue.UnaryOp (.Cast (.Unsize tgtCastTy metadata path)) op
          let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
            hoistRvalConsts krate ptrSize kind rval locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
          if !tyDefinitelyNoRetag krate dest.ty then
            stmts := stmts.push (.Validate d false)
          for t in deadLocs ++ destDeads do
            stmts := stmts.push (.StorageDead t)
      | .Assign dest (.UnaryOp (.Cast (.Concretize tgtCastTy path)) op) =>
        let srcTy := operandTy op
        if !path.isEmpty && !isLeafPtrTy krate dest.ty then
          let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
            hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
          let (op', deads, ls, nl, nb, ob, cb, ss) ←
            hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let operand ← lowerOperand krate ptrSize op'
          let srcTmp := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          let srcTyId ← lowerPolyTy krate ptrSize srcTy
          locals := locals.push (srcTmp, srcTyId)
          stmts := stmts.push (.StorageLive srcTmp)
          stmts := stmts.push (.Assign (.Local srcTmp) operand)
          let some (leafPlace, lSrcTy, lDstTy) :=
              findLeafPtrPlace? krate (.Local srcTmp) srcTy dest.ty path
            | throw "out-of-scope: coerce-unsized-smart-ptr: opaque or non-struct smart pointer in Concretize"
          let coercedLeaf ← coerceLeafConcretize krate ptrSize (.Load leafPlace) lSrcTy lDstTy
          let finalVal ← rebuildSmartPtrPath krate ptrSize (.Local srcTmp) srcTy dest.ty path coercedLeaf
          let d ← lowerPlace krate ptrSize dest'
          stmts := stmts.push (.Assign d finalVal)
          if !tyDefinitelyNoRetag krate dest.ty then
            stmts := stmts.push (.Validate d false)
          stmts := stmts.push (.StorageDead srcTmp)
          for t in deads ++ destDeads do
            stmts := stmts.push (.StorageDead t)
        else
          let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
            hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
          let d ← lowerPlace krate ptrSize dest'
          let rval := Rvalue.UnaryOp (.Cast (.Concretize tgtCastTy path)) op
          let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
            hoistRvalConsts krate ptrSize kind rval locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
          if !tyDefinitelyNoRetag krate dest.ty then
            stmts := stmts.push (.Validate d false)
          for t in deadLocs ++ destDeads do
            stmts := stmts.push (.StorageDead t)
      | .Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) =>
        let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
        let d ← lowerPlace krate ptrSize dest'
        match op with
        | .Copy srcPlace@({ kind := .Projection _ _, .. })
        | .Move srcPlace@({ kind := .Projection _ _, .. }) =>
          let isMove := match op with | .Move _ => true | _ => false
          let (srcPlace', srcDeads, ls1, nl1, nb1, ob1, cb1, ss1) ←
            hoistPlaceConstGlobal krate ptrSize kind srcPlace locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls1; nextExtraLocal := nl1; nextExtraBb := nb1; outBlocks := ob1; curBbId := cb1; stmts := ss1
          let { kind := .Projection boxPlace' elem', .. } := srcPlace'
            | throw "BoxDerefTransmute lost Projection after hoisting"
          let op' := if isMove then Operand.Move srcPlace' else Operand.Copy srcPlace'
          let bp ← lowerPlace krate ptrSize boxPlace'
          let tgt ← lowerPolyTy krate ptrSize dest.ty
          let srcVal ← match elem' with
            | .Field none 0 =>
              if isLoweredBoxTy krate boxPlace'.ty then
                pure (.UnOp (.Cast (.Transmute tgt)) (.Load bp))
              else
                pure (.UnOp (.Cast (.Transmute tgt)) (← lowerOperand krate ptrSize op'))
            | _ =>
              pure (.UnOp (.Cast (.Transmute tgt)) (← lowerOperand krate ptrSize op'))
          -- Do NOT emit `.Validate bp false` here (`R25-H1`): `BoxDerefTransmute` is a read-only
          -- pointer extraction for `*b` (not a write/retag of the `Box` local), and `.Load bp`
          -- already runs `decodeLang` + `checkPtrDerefLang` (non-null, align, inhabited,
          -- dereferenceable) without invalidating active disjoint field borrows or violating
          -- `&Box<UnsafeCell<T>>` read-only permissions.
          stmts := stmts.push (.Assign d srcVal)
          for t in srcDeads ++ destDeads do
            stmts := stmts.push (.StorageDead t)
        | _ =>
          throw "BoxDerefTransmute expected Copy/Move of Box projection"
      | .Assign dest (.Use (.Const c) withRetag) =>
        let doRetag := withRetag && !tyDefinitelyNoRetag krate dest.ty
        let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
        let d ← lowerPlace krate ptrSize dest'
        if let some (callee, cc) ← constGlobalInitCall? krate ptrSize c then
          let triple := (← get).ti.triple
          let nextBb := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          if (placePackedMinAlign? krate triple dest').isSome then
            let destPolyTy ← lowerPolyTy krate ptrSize dest'.ty
            let retTmp := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals.push (retTmp, destPolyTy)
            stmts := stmts.push (.StorageLive retTmp)
            outBlocks := outBlocks.push (curBbId, {
              statements := stmts.toList
              terminator := .Call callee cc [] (.Local retTmp) (some nextBb) none
              kind
            })
            curBbId := nextBb
            stmts := #[.Assign d (.Load (.Local retTmp))] ++
              (if doRetag then #[.Validate d false] else #[]) ++
              #[.StorageDead retTmp] ++ destDeads.map .StorageDead
          else
            outBlocks := outBlocks.push (curBbId, {
              statements := stmts.toList
              terminator := .Call callee cc [] d (some nextBb) none
              kind
            })
            curBbId := nextBb
            stmts := (if doRetag then #[.Validate d false] else #[]) ++ destDeads.map .StorageDead
        else
          let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
            hoistRvalConsts krate ptrSize kind (.Use (.Const c) withRetag) locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls
          nextExtraLocal := nl
          nextExtraBb := nb
          outBlocks := ob
          curBbId := cb
          stmts := ss
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
          if doRetag then
            stmts := stmts.push (.Validate d false)
          for t in deadLocs ++ destDeads do
            stmts := stmts.push (.StorageDead t)
      | .Assign dest rval@(.Use (.Copy { kind := .Global gid g, .. }) withRetag)
      | .Assign dest rval@(.Use (.Move { kind := .Global gid g, .. }) withRetag) =>
        let doRetag := withRetag && !tyDefinitelyNoRetag krate dest.ty
        let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
        let d ← lowerPlace krate ptrSize dest'
        if let some (callee, cc) ← constGlobalInitCallFromRef? krate ptrSize gid g then
          let triple := (← get).ti.triple
          let nextBb := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          if (placePackedMinAlign? krate triple dest').isSome then
            let destPolyTy ← lowerPolyTy krate ptrSize dest'.ty
            let retTmp := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals.push (retTmp, destPolyTy)
            stmts := stmts.push (.StorageLive retTmp)
            outBlocks := outBlocks.push (curBbId, {
              statements := stmts.toList
              terminator := .Call callee cc [] (.Local retTmp) (some nextBb) none
              kind
            })
            curBbId := nextBb
            stmts := #[.Assign d (.Load (.Local retTmp))] ++
              (if doRetag then #[.Validate d false] else #[]) ++
              #[.StorageDead retTmp] ++ destDeads.map .StorageDead
          else
            outBlocks := outBlocks.push (curBbId, {
              statements := stmts.toList
              terminator := .Call callee cc [] d (some nextBb) none
              kind
            })
            curBbId := nextBb
            stmts := (if doRetag then #[.Validate d false] else #[]) ++ destDeads.map .StorageDead
        else
          let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
            hoistRvalConsts krate ptrSize kind rval locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls
          nextExtraLocal := nl
          nextExtraBb := nb
          outBlocks := ob
          curBbId := cb
          stmts := ss
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
          if doRetag then
            stmts := stmts.push (.Validate d false)
          for t in deadLocs ++ destDeads do
            stmts := stmts.push (.StorageDead t)
      | .Assign dest rval =>
        let withRetag := rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty
        let (dest', destDeads, ls0, nl0, nb0, ob0, cb0, ss0) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls0; nextExtraLocal := nl0; nextExtraBb := nb0; outBlocks := ob0; curBbId := cb0; stmts := ss0
        let d ← lowerPlace krate ptrSize dest'
        let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
          hoistRvalConsts krate ptrSize kind rval locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls
        nextExtraLocal := nl
        nextExtraBb := nb
        outBlocks := ob
        curBbId := cb
        stmts := ss
        match rval' with
        | .Aggregate (.Adt _ none none) ops =>
          if isLoweredBoxTy krate dest.ty then
            let ptrOp :: extraOps := ops | throw "Box Adt aggregate expected at least 1 field, got 0"
            let ptrTyId ← lowerPolyTy krate ptrSize (operandTy ptrOp)
            let ptrTmp := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals.push (ptrTmp, ptrTyId)
            stmts := stmts.push (.StorageLive ptrTmp)
            stmts := stmts.push (.Assign (.Local ptrTmp) (← lowerOperand krate ptrSize ptrOp))
            let mut extraDead : List Nat := [ptrTmp]
            for exOp in extraOps do
              let exTy ← lowerPolyTy krate ptrSize (operandTy exOp)
              let tmpLoc := nextExtraLocal
              nextExtraLocal := nextExtraLocal + 1
              locals := locals.push (tmpLoc, exTy)
              stmts := stmts.push (.StorageLive tmpLoc)
              stmts := stmts.push (.Assign (.Local tmpLoc) (← lowerOperand krate ptrSize exOp))
              extraDead := extraDead ++ [tmpLoc]
            let destTyId ← lowerPolyTy krate ptrSize dest.ty
            stmts := stmts.push (.Assign d (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp))))
            for t in extraDead do
              stmts := stmts.push (.StorageDead t)
          else
            let r ← lowerRvalue krate ptrSize rval' dest.ty
            stmts := stmts.push (.Assign d r)
        | _ =>
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
        if withRetag then
          stmts := stmts.push (.Validate d false)
        for t in deadLocs ++ destDeads do
          stmts := stmts.push (.StorageDead t)
      | .SetDiscriminant dest vid =>
        let adtId ← match dest.ty with
          | .Adt ref => pure ref.id
          | other => throw s!"SetDiscriminant on non-ADT {repr other}"
        let (dest', destDeads, ls, nl, nb, ob, cb, ss) ←
          hoistPlaceConstGlobal krate ptrSize kind dest locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
        stmts := stmts.push (.SetDiscriminant (← lowerPlace krate ptrSize dest') adtId vid)
        for t in destDeads do
          stmts := stmts.push (.StorageDead t)
      | .StorageLive loc =>
        if !(loc == 0 || loc ≤ cfg.argCount) then
          stmts := stmts.push (.StorageLive loc)
      | .StorageDead loc =>
        if !(loc == 0 || loc ≤ cfg.argCount) then
          stmts := stmts.push (.StorageDead loc)
      | .PlaceMention place =>
        let (place', deadLocs, ls, nl, nb, ob, cb, ss) ←
          hoistPlaceConstGlobal krate ptrSize kind place locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls
        nextExtraLocal := nl
        nextExtraBb := nb
        outBlocks := ob
        curBbId := cb
        stmts := ss
        stmts := stmts.push (.PlaceMention (← lowerPlace krate ptrSize place'))
        for t in deadLocs do
          stmts := stmts.push (.StorageDead t)
      | .Unsupported tag =>
        if tag == "InlineAsm" then
          throw s!"out-of-scope: inline-asm: InlineAsm in `{fd.itemMeta.name}`"
        else if tag == "DropEmptyBox" || containsSubstr tag "Coroutine" then
          throw s!"out-of-scope: coroutine: `{tag}` in `{fd.itemMeta.name}`"
        else
          throw s!"unsupported LLBC statement `{tag}` in `{fd.itemMeta.name}`"
    let term : PolyTerminator ← match blk.term with
      | .Goto tgt => pure (.Goto (outId tgt kind))
      | .Return =>
        if kind == .Regular then
          pure .Return
        else
          pure (.Intrinsic .Abort [] (.Local 0) none)
      | .UndefinedBehavior => pure .Unreachable
      | .UnwindResume =>
        if kind == .Cleanup then
          pure .ResumeUnwind
        else
          pure (.Intrinsic .Abort [] (.Local 0) none)
      | .UnwindTerminate _ => pure (.Intrinsic .Abort [] (.Local 0) none)
      | .Switch scrutinee cases fallback =>
        let (scrutinee', deadLocs, ls, nl, nb, ob, cb, ss) ←
          hoistConstOp krate ptrSize kind scrutinee locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls
        nextExtraLocal := nl
        nextExtraBb := nb
        outBlocks := ob
        curBbId := cb
        stmts := ss
        let isEnumPlace : Option Place := match scrutinee' with
          | .Copy p | .Move p =>
            match p.ty with
            | .Adt ref =>
              match getTypeDecl? krate ref.id with
              | some td =>
                match td.kind with
                | .Enum _ => some p
                | _ => none
              | none => none
            | _ => none
          | .Const _ => none
        let switchVal ← match isEnumPlace with
          | some p => pure (.GetDiscriminant (← lowerPlace krate ptrSize p))
          | none =>
            let rawVal ← lowerOperand krate ptrSize scrutinee'
            match operandTy scrutinee' with
            | .Scalar .Bool =>
              let u8Id ← internPolyTy (.Int u8IntTy)
              pure (.UnOp (.Cast (.Transmute u8Id)) rawVal)
            | .Scalar .Char =>
              let u32Id ← internPolyTy (.Int u32IntTy)
              pure (.UnOp (.Cast (.Transmute u32Id)) rawVal)
            | _ => pure rawVal
        let mCasesRaw ← cases.mapM fun (c, tgt) => do
          let iv ← liftM (m := Except String) (constSwitchInt? krate c)
          return (iv, outId tgt kind)
        let fbOut := outId fallback kind
        if deadLocs.isEmpty then
          pure (.Switch switchVal mCasesRaw fbOut)
        else
          let deadStmts := (deadLocs.map PolyStatement.StorageDead).toList
          let mut mCases : List (Int × Nat) := []
          for (iv, tgt) in mCasesRaw do
            let wBb := nextExtraBb
            nextExtraBb := nextExtraBb + 1
            outBlocks := outBlocks.push (wBb, {
              statements := deadStmts
              terminator := .Goto tgt
              kind
            })
            mCases := mCases ++ [(iv, wBb)]
          let fbWrap := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          outBlocks := outBlocks.push (fbWrap, {
            statements := deadStmts
            terminator := .Goto fbOut
            kind
          })
          pure (.Switch switchVal mCases fbWrap)
      | .Assert data next _ =>
        let (cond', deadLocs, ls, nl, nb, ob, cb, ss) ←
          hoistConstOp krate ptrSize kind data.cond locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls
        nextExtraLocal := nl
        nextExtraBb := nb
        outBlocks := ob
        curBbId := cb
        stmts := ss
        let condVal ← lowerOperand krate ptrSize cond'
        let u8Id ← internPolyTy (.Int u8IntTy)
        let condU8 := PolyValueExpr.UnOp (.Cast (.Transmute u8Id)) condVal
        let deadStmts := (deadLocs.map PolyStatement.StorageDead).toList
        let abortBb := nextExtraBb
        nextExtraBb := nextExtraBb + 1
        outBlocks := outBlocks.push (abortBb, {
          statements := deadStmts
          terminator := .Intrinsic .Abort [] (.Local 0) none
          kind
        })
        let nextOut := outId next kind
        let nextTgt ←
          if deadLocs.isEmpty then pure nextOut
          else
            let wBb := nextExtraBb
            nextExtraBb := nextExtraBb + 1
            outBlocks := outBlocks.push (wBb, {
              statements := deadStmts
              terminator := .Goto nextOut
              kind
            })
            pure wBb
        let okTag : Int := if data.expected then 1 else 0
        pure (.Switch condU8 [(okTag, nextTgt)] abortBb)
      | .Call call dest next onUnwind =>
        let (fnFunc', fnDeads, ls0, nl0, nb0, ob0, cb0, ss0) ← match call.func with
          | .Regular fp => pure (FnOperand.Regular fp, #[], locals, nextExtraLocal, nextExtraBb, outBlocks, curBbId, stmts)
          | .Move place =>
            let (p', ds, ls, nl, nb, ob, cb, ss) ←
              hoistPlaceConstGlobal krate ptrSize kind place locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
            pure (FnOperand.Move p', ds, ls, nl, nb, ob, cb, ss)
          | .Const c =>
            let (ops', ds, ls, nl, nb, ob, cb, ss) ←
              hoistConstOpsList krate ptrSize kind [.Const c] locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
            let func' := match ops' with
              | [.Move p'] | [.Copy p'] => FnOperand.Move p'
              | [.Const c'] => FnOperand.Const c'
              | _ => FnOperand.Const c
            pure (func', ds, ls, nl, nb, ob, cb, ss)
        let (newArgs, argDeads, ls1, nl1, nb1, ob1, cb1, ss1) ←
          hoistConstOpsList krate ptrSize kind call.args ls0 nl0 nb0 ob0 cb0 ss0
        let (dest', destDeads, ls, nl, nb, ob, cb, ss) ←
          hoistPlaceConstGlobal krate ptrSize kind dest ls1 nl1 nb1 ob1 cb1 ss1
        let mut deadLocs := fnDeads ++ argDeads ++ destDeads
        locals := ls
        nextExtraLocal := nl
        nextExtraBb := nb
        outBlocks := ob
        curBbId := cb
        stmts := ss
        let triple := (← get).ti.triple
        let mut spilledPackedArg0? : Option Nat := none
        let mut cargs : List PolyArgumentExpr := []
        for (a, argIdx) in newArgs.zipIdx do
          match a with
          | .Move p =>
            match p.kind with
            | .Projection _ .PtrMetadata =>
              cargs := cargs ++ [.ByValue (← lowerOperand krate ptrSize a)]
            | _ =>
              if let some (base, fromIdx, count) ← liftM (m := Except String) (packedSubsliceInfo? krate triple p) then
                let mBase ← lowerPlace krate ptrSize base
                let usizeInt : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }
                let usizeId ← internPolyTy (.Int usizeInt)
                let argTyId ← lowerPolyTy krate ptrSize p.ty
                let elemLoads := (List.range count).map fun i =>
                  PolyValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) usizeInt) usizeId))
                let argTmp := nextExtraLocal
                nextExtraLocal := nextExtraLocal + 1
                locals := locals.push (argTmp, argTyId)
                stmts := stmts.push (.StorageLive argTmp)
                stmts := stmts.push (.Assign (.Local argTmp) (.Tuple elemLoads argTyId))
                for i in List.range count do
                  stmts := stmts.push (.Deinit (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) usizeInt) usizeId)))
                deadLocs := deadLocs.push argTmp
                if argIdx == 0 then spilledPackedArg0? := some argTmp
                cargs := cargs ++ [.InPlace (.Local argTmp)]
              else if (placePackedMinAlign? krate triple p).isSome then
                let mp ← lowerPlace krate ptrSize p
                let argTyId ← lowerPolyTy krate ptrSize p.ty
                let argTmp := nextExtraLocal
                nextExtraLocal := nextExtraLocal + 1
                locals := locals.push (argTmp, argTyId)
                stmts := stmts.push (.StorageLive argTmp)
                stmts := stmts.push (.Assign (.Local argTmp) (.Load mp))
                stmts := stmts.push (.Deinit mp)
                deadLocs := deadLocs.push argTmp
                if argIdx == 0 then spilledPackedArg0? := some argTmp
                cargs := cargs ++ [.InPlace (.Local argTmp)]
              else
                cargs := cargs ++ [.InPlace (← lowerPlace krate ptrSize p)]
          | _ =>
            cargs := cargs ++ [.ByValue (← lowerOperand krate ptrSize a)]
        -- R7-H8 Part B + R10-H4: if calling a supertrait method indirectly via a vtable FnPtr
        -- whose receiver expects `dyn dstTid` (directly or wrapped in a concrete smart pointer
        -- such as `Pin<&mut dyn T>`, `Pin<Box<dyn T>>`, `Rc<dyn T>`, or custom `DispatchFromDyn`
        -- structs), while arg 0 carries `dyn srcTid` (`srcTid != dstTid`), upcast the leaf wide
        -- pointer's vtable metadata to `dstTid` and rebuild any surrounding smart pointer.
        if let (.Move fnPlace, arg0 :: _) := (fnFunc', newArgs) then
          if let .FnPtr _ (some dstRecvTy) _ := fnPlace.ty then
            let arg0Ty := operandTy arg0
            match findDynLeafPath? krate arg0Ty dstRecvTy with
            | some (path, srcTid, dstTid) =>
              let some spath := findSuperTraitSlotPathLLBC? krate srcTid dstTid
                | throw s!"CallIndirect supertrait dispatch: no vtable path from trait #{srcTid} to #{dstTid}"
              let arg0Val ← match spilledPackedArg0? with
                | some tLoc => pure (PolyValueExpr.Load (.Local tLoc))
                | none => lowerOperand krate ptrSize arg0
              let upcastDynLeaf (lSrcTy lDstTy : Ty) : Ty :=
                if !path.isEmpty then lDstTy
                else match lSrcTy, lDstTy with
                  | .Ref (.DynTrait _ _ scs _) _, .Ref (.DynTrait (some _) assocs _ aargs) rk =>
                    .Ref (.DynTrait (some dstTid) assocs (dstTid :: scs) aargs) rk
                  | .Adt sBoxRef, .Adt dBoxRef =>
                    if isLoweredBoxTy krate lSrcTy && isLoweredBoxTy krate lDstTy then
                      match sBoxRef.generics.types.head?, dBoxRef.generics.types.head? with
                      | some (.DynTrait _ _ scs _), some (.DynTrait (some _) assocs _ aargs) =>
                        .Adt { dBoxRef with generics := { dBoxRef.generics with
                          types := .DynTrait (some dstTid) assocs (dstTid :: scs) aargs :: dBoxRef.generics.types.drop 1 } }
                      | _, _ => lDstTy
                    else lDstTy
                  | _, _ => lDstTy
              let mut extraDeads : Array Nat := #[]
              let (srcBasePlace?, leafVal, leafSrcTy, leafDstTy, finalDstTy) ←
                if path.isEmpty then
                  let uTy := upcastDynLeaf arg0Ty dstRecvTy
                  pure (none, arg0Val, arg0Ty, uTy, uTy)
                else
                  let srcTmp := nextExtraLocal
                  nextExtraLocal := nextExtraLocal + 1
                  let srcTyId ← lowerPolyTy krate ptrSize arg0Ty
                  locals := locals.push (srcTmp, srcTyId)
                  stmts := stmts.push (.StorageLive srcTmp)
                  stmts := stmts.push (.Assign (.Local srcTmp) arg0Val)
                  extraDeads := extraDeads.push srcTmp
                  let some (leafPlace, lSrcTy, lDstTy) :=
                      findLeafPtrPlace? krate (.Local srcTmp) arg0Ty dstRecvTy path
                    | throw s!"out-of-scope: dyn-supertrait-smart-ptr-call: opaque or non-struct smart pointer receiver from trait #{srcTid} to #{dstTid}"
                  pure (some (PolyPlaceExpr.Local srcTmp), PolyValueExpr.Load leafPlace, lSrcTy, lDstTy, dstRecvTy)
              let srcPtrOp ←
                if !needsRawPtrWrap krate leafSrcTy then pure leafVal
                else
                  let some sPt := derefPointeeTy? krate leafSrcTy
                    | throw "CallIndirect supertrait dispatch: missing source pointee"
                  let srcPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize sPt))
                  pure (PolyValueExpr.UnOp (.Cast (.Transmute srcPtrId)) leafVal)
              let mut vtTemps : Array Nat := #[]
              let leafDstPolyId ← lowerPolyTy krate ptrSize leafDstTy
              let coercedLeaf : PolyValueExpr ←
                if spath.isEmpty then
                  pure (.UnOp (.Cast (.Transmute leafDstPolyId)) leafVal)
                else
                  let thin := PolyValueExpr.UnOp .GetThinPointer srcPtrOp
                  let mut curVtExpr : PolyValueExpr := .UnOp .GetMetadata srcPtrOp
                  for (slotIdx, nextTraitId) in spath do
                    let tmpLoc := nextExtraLocal
                    nextExtraLocal := nextExtraLocal + 1
                    let vtPolyId ← internPolyTy (.VTablePtr nextTraitId)
                    locals := locals.push (tmpLoc, vtPolyId)
                    stmts := stmts.push (.StorageLive tmpLoc)
                    let nextBb := nextExtraBb
                    nextExtraBb := nextExtraBb + 1
                    outBlocks := outBlocks.push (curBbId, {
                      statements := stmts.toList
                      terminator := .CallIndirect (.UnOp (.VTableMethodLookup slotIdx) curVtExpr) .Rust [] (.Local tmpLoc) (some nextBb) none
                      kind
                    })
                    curBbId := nextBb
                    stmts := #[]
                    vtTemps := vtTemps.push tmpLoc
                    curVtExpr := .Load (.Local tmpLoc)
                  if !needsRawPtrWrap krate leafDstTy then
                    pure (.BinOp (.ConstructWidePointer leafDstPolyId) thin curVtExpr)
                  else
                    let some dPt := derefPointeeTy? krate leafDstTy
                      | throw "CallIndirect supertrait dispatch: missing dest pointee"
                    let dstPtrId ← internPolyTy (.RawPtr (← lowerPolyTy krate ptrSize dPt))
                    pure (.UnOp (.Cast (.Transmute leafDstPolyId))
                      (.BinOp (.ConstructWidePointer dstPtrId) thin curVtExpr))
              let finalVal ← match srcBasePlace? with
                | none => pure coercedLeaf
                | some baseP => rebuildSmartPtrPath krate ptrSize baseP arg0Ty dstRecvTy path coercedLeaf
              let upcastPolyTy ← lowerPolyTy krate ptrSize finalDstTy
              let upcastTmp := nextExtraLocal
              nextExtraLocal := nextExtraLocal + 1
              locals := locals.push (upcastTmp, upcastPolyTy)
              stmts := stmts.push (.StorageLive upcastTmp)
              stmts := stmts.push (.Assign (.Local upcastTmp) finalVal)
              for t in vtTemps ++ extraDeads do
                stmts := stmts.push (.StorageDead t)
              let newArg0 : PolyArgumentExpr ← match arg0 with
                | .Move p =>
                  match p.kind with
                  | .Projection _ .PtrMetadata => pure (.ByValue (.Load (.Local upcastTmp)))
                  | _ =>
                    if spilledPackedArg0?.isNone then
                      stmts := stmts.push (.Deinit (← lowerPlace krate ptrSize p))
                    pure (.InPlace (.Local upcastTmp))
                | _ => pure (.ByValue (.Load (.Local upcastTmp)))
              deadLocs := deadLocs.push upcastTmp
              cargs := newArg0 :: cargs.drop 1
            | none =>
              if let (some srcTid, some dstTid) := (firstDynTraitId? krate arg0Ty, firstDynTraitId? krate dstRecvTy) then
                if srcTid != dstTid then
                  throw s!"out-of-scope: dyn-supertrait-smart-ptr-call: cannot upcast opaque or mismatched smart-pointer receiver from trait #{srcTid} to #{dstTid}"
        let d ← lowerPlace krate ptrSize dest'
        let packedDestTmp? ←
          if (placePackedMinAlign? krate triple dest').isSome then
            let destPolyTy ← lowerPolyTy krate ptrSize dest'.ty
            let retTmp := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals.push (retTmp, destPolyTy)
            stmts := stmts.push (.StorageLive retTmp)
            pure (some retTmp)
          else pure none
        let callDest : PolyPlaceExpr := match packedDestTmp? with
          | some retTmp => .Local retTmp
          | none => d
        let nextOut := outId next kind
        let unwindOut := onUnwind.map fun u => outId u (uwKind kind)
        let needRetag := !tyDefinitelyNoRetag krate dest'.ty
        let (nextTgt, unwindTgt) ←
          if deadLocs.isEmpty && packedDestTmp?.isNone && !needRetag then
            pure (nextOut, unwindOut)
          else
            let baseDeads : List PolyStatement := (deadLocs.map PolyStatement.StorageDead).toList
            let (nextStmts, unwindStmts) : List PolyStatement × List PolyStatement := match packedDestTmp? with
              | some retTmp =>
                let valPre : List PolyStatement := if needRetag then [.Validate (.Local retTmp) false] else []
                (valPre ++ (.Assign d (.Load (.Local retTmp)) :: .StorageDead retTmp :: baseDeads),
                 .StorageDead retTmp :: baseDeads)
              | none =>
                let valPre : List PolyStatement := if needRetag then [.Validate d false] else []
                (valPre ++ baseDeads, baseDeads)
            let nextW := nextExtraBb
            nextExtraBb := nextExtraBb + 1
            outBlocks := outBlocks.push (nextW, {
              statements := nextStmts
              terminator := .Goto nextOut
              kind
            })
            let unwindW ← match unwindOut with
              | none => pure none
              | some uOut =>
                if unwindStmts.isEmpty then pure (some uOut)
                else
                  let uw := nextExtraBb
                  nextExtraBb := nextExtraBb + 1
                  outBlocks := outBlocks.push (uw, {
                    statements := unwindStmts
                    terminator := .Goto uOut
                    kind := uwKind kind
                  })
                  pure (some uw)
            pure (nextW, unwindW)
        match fnFunc' with
        | .Regular fp =>
          let callee ← lowerFnPtr krate ptrSize fp
          let cc ← match fp.kind with
            | .Fun fid =>
              match getFunDecl? krate fid with
              | some f =>
                if f.signature.isVariadic then
                  if bodySpecialOp?.isNone then bodySpecialOp? := some "c-variadic:unsupported"
                  pure .Rust
                else
                  match callingConv? f.signature.abi (allowRustCall := isFnTraitFunDecl krate f) with
                  | .ok cc => pure cc
                  | .error _ =>
                    if bodySpecialOp?.isNone then
                      bodySpecialOp? := some s!"abi:unsupported:{f.signature.abi}"
                    pure .Rust
              | none => pure .Rust
            | .Trait tr mid =>
              match (getTraitDecl? krate tr.traitDeclId).bind (fun td => (td.methodSigs[mid]?).join) with
              | some msig =>
                if msig.isVariadic then
                  if bodySpecialOp?.isNone then bodySpecialOp? := some "c-variadic:unsupported"
                  pure .Rust
                else
                  match callingConv? msig.abi (allowRustCall := isFnTraitDecl krate tr.traitDeclId) with
                  | .ok cc => pure cc
                  | .error _ =>
                    if bodySpecialOp?.isNone then
                      bodySpecialOp? := some s!"abi:unsupported:{msig.abi}"
                    pure .Rust
              | none => pure .Rust
            | _ => pure .Rust
          pure (.Call callee cc cargs callDest (some nextTgt) unwindTgt)
        | .Move place =>
          let fnVal : PolyValueExpr := .Load (← lowerPlace krate ptrSize place)
          let allowRc := match place.kind with
            | .Local lid => vtableFnTraitLocals.contains lid
            | _ => false
          let cc ← match place.ty with
            | .FnPtr abi _ isVar =>
              if isVar then
                if bodySpecialOp?.isNone then bodySpecialOp? := some "c-variadic:unsupported"
                pure .Rust
              else
                match callingConv? abi (allowRustCall := allowRc) with
                | .ok cc => pure cc
                | .error _ =>
                  if bodySpecialOp?.isNone then
                    bodySpecialOp? := some s!"abi:unsupported:{abi}"
                  pure .Rust
            | _ => pure .Rust
          pure (.CallIndirect fnVal cc cargs callDest (some nextTgt) unwindTgt)
        | .Const c =>
          let fnVal ← lowerOperand krate ptrSize (.Const c)
          let cc ← match c.ty with
            | .FnPtr abi _ isVar =>
              if isVar then
                if bodySpecialOp?.isNone then bodySpecialOp? := some "c-variadic:unsupported"
                pure .Rust
              else
                match callingConv? abi (allowRustCall := false) with
                | .ok cc => pure cc
                | .error _ =>
                  if bodySpecialOp?.isNone then
                    bodySpecialOp? := some s!"abi:unsupported:{abi}"
                  pure .Rust
            | _ => pure .Rust
          pure (.CallIndirect fnVal cc cargs callDest (some nextTgt) unwindTgt)
      | .Panic _ _ =>
        pure (.Intrinsic .Abort [] (.Local 0) none)
      | .Drop place fnPtr dropKind next onUnwind =>
        let nextOut := outId next kind
        match dropKind with
        | .Conditional =>
          match fnPtr.kind with
          | .Trait { kind := .BuiltinOrAuto true _ _ _, .. } _ => pure (.Goto nextOut)
          | _ =>
            throw s!"unsupported unelaborated Conditional drop in `{fd.itemMeta.name}` (re-extract with --precise-drops)"
        | .Precise =>
          let (place', placeDeads, ls, nl, nb, ob, cb, ss) ←
            hoistPlaceConstGlobal krate ptrSize kind place locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls; nextExtraLocal := nl; nextExtraBb := nb; outBlocks := ob; curBbId := cb; stmts := ss
          let triple := (← get).ti.triple
          let pt ← lowerPolyTy krate ptrSize place.ty
          let ptrTy ← internPolyTy (.RawPtr pt)
          let callee ← lowerFnPtr krate ptrSize fnPtr
          let retLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          let unitTyId ← unitPolyTy krate
          locals := locals.push (retLoc, unitTyId)
          let placeDeadStmts : List PolyStatement := (placeDeads.map .StorageDead).toList
          let uwTarget? := onUnwind.map fun u => outId u (uwKind kind)
          match placePackedMinAlign? krate triple place' with
          | some packN =>
            -- R10-H2: dropping a field of a `#[repr(packed(N))]` struct whose alignment exceeds
            -- `packN` must move the field to an aligned temporary before invoking `drop_in_place`
            -- (matching `rustc`), while fields with `align_of::<T>() <= packN` drop in place so
            -- their address is preserved.
            if tyIsKnownUnsized krate place.ty then
              throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            let packedSub? ← liftM (m := Except String) (packedSubsliceInfo? krate triple place')
            let tmpLoc := nextExtraLocal
            nextExtraLocal := nextExtraLocal + 1
            locals := locals.push (tmpLoc, pt)
            let directBb := nextExtraBb
            let stagedBb := nextExtraBb + 1
            let afterDirectBb := nextExtraBb + 2
            let afterStagedBb := nextExtraBb + 3
            nextExtraBb := nextExtraBb + 4
            let directDeadStmts : List PolyStatement := .StorageDead retLoc :: placeDeadStmts
            let stagedDeadStmts : List PolyStatement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
            outBlocks := outBlocks.push (afterDirectBb, {
              statements := directDeadStmts
              terminator := .Goto nextOut
              kind
            })
            outBlocks := outBlocks.push (afterStagedBb, {
              statements := stagedDeadStmts
              terminator := .Goto nextOut
              kind
            })
            let unwindDirectOut ← match uwTarget? with
              | none => pure none
              | some uOut =>
                let uw := nextExtraBb
                nextExtraBb := nextExtraBb + 1
                outBlocks := outBlocks.push (uw, {
                  statements := directDeadStmts
                  terminator := .Goto uOut
                  kind := uwKind kind
                })
                pure (some uw)
            let unwindStagedOut ← match uwTarget? with
              | none => pure none
              | some uOut =>
                let uw := nextExtraBb
                nextExtraBb := nextExtraBb + 1
                outBlocks := outBlocks.push (uw, {
                  statements := stagedDeadStmts
                  terminator := .Goto uOut
                  kind := uwKind kind
                })
                pure (some uw)
            let (stageLoadExpr, stageDeinitStmts, directArg) ← match packedSub? with
              | some (base, fromIdx, count) =>
                let mBase ← lowerPlace krate ptrSize base
                let usizeInt : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }
                let usizeId ← internPolyTy (.Int usizeInt)
                let elemLoads := (List.range count).map fun i =>
                  PolyValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) usizeInt) usizeId))
                let elemDeinits := (List.range count).map fun i =>
                  PolyStatement.Deinit (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i)) usizeInt) usizeId))
                let pDirect ← lowerPlace krate ptrSize place'
                pure (PolyValueExpr.Tuple elemLoads pt, elemDeinits, PolyArgumentExpr.ByValue (.AddrOf pDirect ptrTy))
              | none =>
                let p ← lowerPlace krate ptrSize place'
                pure (PolyValueExpr.Load p, [PolyStatement.Deinit p], PolyArgumentExpr.ByValue (.AddrOf p ptrTy))
            outBlocks := outBlocks.push (directBb, {
              statements := [.StorageLive retLoc]
              terminator := .Call callee .Rust [directArg] (.Local retLoc) (some afterDirectBb) unwindDirectOut
              kind
            })
            outBlocks := outBlocks.push (stagedBb, {
              statements := [.StorageLive tmpLoc, .Assign (.Local tmpLoc) stageLoadExpr] ++ stageDeinitStmts ++ [.StorageLive retLoc]
              terminator := .Call callee .Rust [.ByValue (.AddrOf (.Local tmpLoc) ptrTy)] (.Local retLoc) (some afterStagedBb) unwindStagedOut
              kind
            })
            let usizeInt : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }
            let usizeId ← internPolyTy (.Int usizeInt)
            let u8Id ← internPolyTy (.Int u8IntTy)
            let needStageCond : PolyValueExpr :=
              .UnOp (.Cast (.Transmute u8Id))
                (.BinOp (.Rel .Gt)
                  (.AlignOf pt)
                  (.Constant (.Int (Int.ofNat packN) usizeInt) usizeId))
            pure (.Switch needStageCond [(1, stagedBb)] directBb)
          | none =>
            let p ← lowerPlace krate ptrSize place'
            let arg := PolyArgumentExpr.ByValue (.AddrOf p ptrTy)
            let afterBb := nextExtraBb
            nextExtraBb := nextExtraBb + 1
            stmts := stmts.push (.StorageLive retLoc)
            let deadStmts : List PolyStatement := .StorageDead retLoc :: placeDeadStmts
            outBlocks := outBlocks.push (afterBb, {
              statements := deadStmts
              terminator := .Goto nextOut
              kind
            })
            let unwindOut ← match uwTarget? with
              | none => pure none
              | some uOut =>
                if placeDeads.isEmpty then pure (some uOut)
                else
                  let uw := nextExtraBb
                  nextExtraBb := nextExtraBb + 1
                  outBlocks := outBlocks.push (uw, {
                    statements := deadStmts
                    terminator := .Goto uOut
                    kind := uwKind kind
                  })
                  pure (some uw)
            pure (.Call callee .Rust [arg] (.Local retLoc) (some afterBb) unwindOut)
    outBlocks := outBlocks.push (curBbId, { statements := stmts.toList, terminator := term, kind })
  if let some sop := bodySpecialOp? then
    return some {
      id := fd.id
      name := fd.itemMeta.name
      safety := if fd.signature.isUnsafe then .Unsafe else .Safe
      numTypeVars := fd.generics.numTypes
      numConstVars := fd.generics.numConsts
      numTraitClauses := fd.generics.numTraitClauses
      locals := locals.toList
      args
      ret := 0
      callingConvention := fnCc
      implicitWrites := !fd.itemMeta.noWritable && !fd.isVTableShim
      blocks := [(0, { statements := [], terminator := .Return, kind := .Regular })]
      start := 0
      specialOp? := some sop
      targetFeatures := effTargetFeatures
    }
  let promotedLocals : List (Nat × PolyTyId) :=
    if constInitKind != .None then
      let addrLocs := collectAddrLocalsBlocks cfg.argCount outBlocks
      addrLocs.toList.filterMap fun lid =>
        locals.find? (·.1 == lid)
    else []
  return some {
    id := fd.id
    name := fd.itemMeta.name
    safety := if fd.signature.isUnsafe then .Unsafe else .Safe
    numTypeVars := fd.generics.numTypes
    numConstVars := fd.generics.numConsts
    numTraitClauses := fd.generics.numTraitClauses
    locals := locals.toList
    args
    ret := 0
    callingConvention := fnCc
    implicitWrites := !fd.itemMeta.noWritable && !fd.isVTableShim
    blocks := outBlocks.toList
    start := 0
    constInitKind
    promotedLocals
    targetFeatures := effTargetFeatures
  }

/-! ## Top-Level Crate Lowering & Monomorphization Entry Points -/

private def computePolyMarkerRuleFromImpls (krate : Crate) (td : TypeDecl)
    (customImpls : List TraitImpl) (langName coreName stdName : String) : PolyUnpinRule := Id.run do
  let mut matching : List TraitImpl := []
  for timpl in customImpls do
    if timpl.isBuiltin then continue
    match timpl.implTypeArgs with
    | [.Adt implRef] =>
      if implRef.id == td.id then
        matching := timpl :: matching
    | [.TypeVar _] => return .Unknown
    | _ => pure ()
  match matching with
  | [] => return .Structural
  | [timpl] =>
    if timpl.hasRegionOrTypeConstraint then
      return .Unknown
    match timpl.implTypeArgs with
    | [.Adt implRef] =>
      let tysIdentity :=
        implRef.generics.types.length == td.generics.numTypes &&
        (implRef.generics.types.zipIdx).all fun (t, i) =>
          match t with
          | .TypeVar v => !v.isFree && v.depth == 0 && v.id == i
          | _ => false
      let constsIdentity :=
        implRef.generics.constGenerics.length == td.generics.numConsts &&
        (implRef.generics.constGenerics.zipIdx).all fun (c, i) =>
          match c.kind with
          | .Var v => !v.isFree && v.depth == 0 && v.id == i
          | _ => false
      if !tysIdentity || !constsIdentity then
        return .Unknown
      let mut markerVars : List Nat := []
      let mut sizedVars : List Nat := []
      for cl in timpl.traitClauses do
        if isMarkerTraitId krate cl.id "Destruct" "core::marker::Destruct" "std::marker::Destruct" ||
            isMarkerTraitId krate cl.id "PointeeSized" "core::marker::PointeeSized" "std::marker::PointeeSized" ||
            isMarkerTraitId krate cl.id "MetaSized" "core::marker::MetaSized" "std::marker::MetaSized" then
          pure ()
        else if isMarkerTraitId krate cl.id "Sized" "core::marker::Sized" "std::marker::Sized" then
          match cl.generics.types with
          | [.TypeVar v] =>
            if !v.isFree && v.depth == 0 then sizedVars := v.id :: sizedVars
            else return .Unknown
          | _ => return .Unknown
        else if isMarkerTraitId krate cl.id langName coreName stdName then
          match cl.generics.types with
          | [.TypeVar v] =>
            if !v.isFree && v.depth == 0 then markerVars := v.id :: markerVars
            else return .Unknown
          | _ => return .Unknown
        else
          return .Unknown
      if markerVars.isEmpty && sizedVars.isEmpty then
        return .Always (!timpl.isNegative)
      else
        return .IfTypeVars markerVars sizedVars timpl.isNegative
    | _ => return .Unknown
  | _ => return .Unknown

/-- Compute the Tier 2/3 `PolyUnpinRule` for `core::marker::Unpin` on `td` from its concrete
    `markerTraits` and any non-builtin `core::marker::Unpin` (and `Freeze`) `TraitImpl`s targeting `td`. -/
private def computePolyUnpinRule (krate : Crate) (td : TypeDecl) : PolyUnpinRule := Id.run do
  if td.isPhantomPinned || td.isUnsafePinned then
    return .Always false
  if td.hasUnconditionalStdUnpin then
    return .Always true
  if td.isPhantomData then
    return .IfTypeVars [0] [] false
  -- If any custom (non-builtin) Freeze impl targets `td` and isn't handled explicitly
  -- (`UnsafeCell`/`UnsafePinned`), fail closed in Tier 2/3 rather than silently ignoring it (`R21-M1`).
  if !td.isUnsafeWrapper && krate.customFreezeImpls.any (fun ti => !ti.isBuiltin && implTargetsAdt ti td.id) then
    return .Unknown
  -- Only trust Charon's `'static`-evaluated `td.markerTraits` when `td` has NO parameters at all
  -- (including no region parameters, `R9-H1`).
  if !td.hasNonLtParams && td.generics.numRegions == 0 then
    if let some mt := td.markerTraits then
      return .Always mt.isUnpin
  return computePolyMarkerRuleFromImpls krate td krate.customUnpinImpls
    "Unpin" "core::marker::Unpin" "std::marker::Unpin"

/-- Compute the Tier 2/3 `PolyUnpinRule` for `core::marker::UnsafeUnpin` on `td` (RFC 3467 `R28-H1`).
    Does NOT shortcut via Charon's `td.markerTraits`, which omits `UnsafeUnpin`. -/
private def computePolyUnsafeUnpinRule (krate : Crate) (td : TypeDecl) : PolyUnpinRule := Id.run do
  if td.isPhantomPinned || td.isUnsafePinned then
    return .Always false
  if td.isPhantomData then
    return .Always true
  if !td.isUnsafeWrapper && krate.customFreezeImpls.any (fun ti => !ti.isBuiltin && implTargetsAdt ti td.id) then
    return .Unknown
  return computePolyMarkerRuleFromImpls krate td krate.customUnsafeUnpinImpls
    "UnsafeUnpin" "core::marker::UnsafeUnpin" "std::marker::UnsafeUnpin"

private def lowerTraitDecl (krate : Crate) (ptrSize : Nat) (tr : TraitDecl) :
    LowerM PolyTraitDecl := do
  let mut curSt ← get
  let mut mSigs : List (Option PolyTraitMethodSig) := []
  for msigOpt in tr.methodSigs do
    match msigOpt with
    | none => mSigs := mSigs ++ [none]
    | some msig =>
      let act : LowerM PolyTraitMethodSig := do
        if msig.isVariadic then
          throw "out-of-scope: c-variadic: C-variadic trait method"
        let inputs ← msig.inputs.mapM (lowerPolyTy krate ptrSize)
        let output ← lowerPolyTy krate ptrSize msig.output
        let abi ← liftM (m := Except String) (callingConv? msig.abi (allowRustCall := isFnTraitDecl krate tr.id))
        return { inputs, output, abi }
      match act.run curSt with
      | .ok (psig, nxtSt) =>
        curSt := nxtSt
        mSigs := mSigs ++ [some psig]
      | .error _ =>
        mSigs := mSigs ++ [none]
  set curSt
  let isDestructTrait (tid : TraitDeclId) : Bool :=
    match getTraitDecl? krate tid with
    | some dtd =>
      dtd.itemMeta.langItem == some "Destruct" ||
      (!dtd.itemMeta.isLocal &&
       (dtd.itemMeta.name == "core::marker::Destruct" ||
        dtd.itemMeta.name == "std::marker::Destruct"))
    | none => false
  let selfDestructClauseIdx? :=
    (tr.impliedSelfClauses.find? fun (_, tid) => isDestructTrait tid).map Prod.fst
  let (impliedFreeze, impliedUnpin) := dynTraitFreezeUnpin krate [tr.id]
  return {
    id := tr.id
    name := tr.itemMeta.name
    methods := tr.methods
    vtableMethodSlots := tr.vtableMethodSlots
    methodSigs := mSigs
    vtableMethodMap := tr.vtableMethodMap
    superTraitSlots := tr.superTraitSlots
    dropSlot? := tr.dropSlot?
    selfDestructClauseIdx?
    impliedSelfClauseIds := some (tr.impliedSelfClauses.map Prod.fst)
    impliedFreeze
    impliedUnpin
    isLocal := tr.itemMeta.isLocal
    langItem := tr.itemMeta.langItem
  }

private def lowerTraitImpl (krate : Crate) (ptrSize : Nat) (impl : TraitImpl) :
    LowerM PolyTraitImpl := do
  let implTypeArgs ← impl.implTypeArgs.mapM (lowerPolyTy krate ptrSize)
  let impliedTraitRefs ← impl.impliedTraitRefs.mapM (lowerTraitRef krate ptrSize)
  let types ← impl.types.mapM fun (aid, ty) =>
    return (aid, ← lowerPolyTy krate ptrSize ty)
  let typeClauses ← impl.typeClauses.mapM fun (aid, crs) => do
    let cids ← crs.mapM (lowerTraitRef krate ptrSize)
    return (aid, cids)
  let consts ← impl.consts.mapM fun (cid, gid, cg) => do
    let tArgs ← cg.types.mapM (lowerPolyTy krate ptrSize)
    let cArgs ← cg.constGenerics.mapM (lowerPolyConst krate ptrSize)
    let trArgs ← cg.traitRefs.mapM (lowerTraitRef krate ptrSize)
    return (cid, ({ declId := gid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs } : PolyGlobalRef))
  let methods ← impl.methods.mapM fun (mid, fp) => do
    match ← lowerFnPtr krate ptrSize fp with
    | .Fun fr => return (mid, fr)
    | _ => throw s!"non-Fun method ref in TraitImpl `{impl.itemMeta.name}`"
  let pointeeSelfKind? : Option MiniRust.Poly.PointeeSelfKind :=
    if !impl.isNegative && impl.generics.numTypes == 0 && impl.generics.numConsts == 0 &&
       impl.generics.numTraitClauses == 0 && impl.implTypeArgs.length == 1 then
      match impl.implTypeArgs[0]? with
      | some selfTy =>
        match normalizeMonoTy krate selfTy with
        | .Scalar (.Integer (.Unsigned .Usize)) => some .usize
        | .Adt ref =>
          if ref.generics.types.isEmpty && ref.generics.constGenerics.isEmpty then
            match getTypeDecl? krate ref.id with
            | some td => if td.itemMeta.isBuiltinTuple && td.generics.numTypes == 0 then some .unit else none
            | none => none
          else none
        | _ => none
      | none => none
    else none
  return {
    id := impl.id
    name := impl.itemMeta.name
    traitId := impl.traitId
    numTypeVars := impl.generics.numTypes
    numConstVars := impl.generics.numConsts
    numTraitClauses := impl.generics.numTraitClauses
    implTypeArgs
    impliedTraitRefs
    types
    typeClauses
    consts
    methods
    vtableGlobalId := impl.vtableGlobalId
    isNegative := impl.isNegative
    pointeeSelfKind?
  }

private def lowerPolyGlobalDecl (krate : Crate) (ti : TargetInfo) (g : GlobalDecl) :
    LowerM PolyGlobalDecl := do
  let gty ← lowerPolyTy krate ti.ptrSize g.ty
  let al ← match g.align with
    | some a =>
      match Align.fromBytes a with
      | some al => pure al
      | none => throw s!"invalid global alignment {a} for `{g.itemMeta.name}`"
    | none => pure Align.ONE
  if g.isThreadLocal then
    return {
      id := g.id
      name := g.itemMeta.name
      ty := gty
      bytes := none
      relocations := []
      align := al
      rustcTy := none
      bytesFromRustc := false
      isStatic := g.isStatic
      isThreadLocal := true
      ptrMetadata? := none
      initFun? := none
      initTypeArgs := []
      initConstArgs := []
      initTraitRefs := []
    }
  let ptrMetadata? : Option PolyConst ← match g.ptrMetadata with
    | none => pure none
    | some pm =>
      match (unwrapConstCast pm).kind with
      | .Adt none [] => pure none
      | .RefGlobal vgid vg =>
        match ((krate.globalDecls[vgid]?).join).bind (·.vtableTraitDeclId)
            |>.orElse (fun _ => pointeeVTableTraitId? krate g.ty) with
        | some traitId =>
          let tArgs ← vg.types.mapM (lowerPolyTy krate ti.ptrSize)
          let cArgs ← vg.constGenerics.mapM (lowerPolyConst krate ti.ptrSize)
          let trArgs ← vg.traitRefs.mapM (lowerTraitRef krate ti.ptrSize)
          pure (some (.VTablePtr vgid traitId tArgs cArgs trArgs))
        | none =>
          pure (some (.Unsupported s!"unsized global `{g.itemMeta.name}` RefGlobal ptr_metadata missing vtable trait id"))
      | .VTableRef ptrTr =>
        let trId ← lowerTraitRef krate ti.ptrSize ptrTr
        pure (some (.TraitVTablePtr trId ptrTr.traitDeclId))
      | _ =>
        pure (some (← lowerPolyConst krate ti.ptrSize pm))
  let relocs : List PolyGlobalReloc := g.relocations.map fun r =>
    { offset := r.offset, globalId := r.globalId, targetOffset := r.targetOffset }
  let rustcTy : Option MiniRust.Ty :=
    if g.bytes.isSome then (monoTy? krate ti g.ty).toOption else none
  let (initFun?, initTypeArgs, initConstArgs, initTraitRefs) ←
    if g.bytes.isNone then
      match g.initFun? with
      | some fid =>
        match g.initGenerics? with
        | some fg =>
          let ts ← fg.types.mapM (lowerPolyTy krate ti.ptrSize)
          let cs ← fg.constGenerics.mapM (lowerPolyConst krate ti.ptrSize)
          let trs ← fg.traitRefs.mapM (lowerTraitRef krate ti.ptrSize)
          pure (some fid, ts, cs, trs)
        | none => pure (some fid, [], [], [])
      | none => pure (none, [], [], [])
    else
      pure (none, [], [], [])
  return {
    id := g.id
    name := g.itemMeta.name
    ty := gty
    bytes := g.bytes
    relocations := relocs
    align := al
    rustcTy
    bytesFromRustc := g.bytes.isSome
    isStatic := g.isStatic
    isThreadLocal := false
    ptrMetadata?
    initFun?
    initTypeArgs
    initConstArgs
    initTraitRefs
    isLocal := g.itemMeta.isLocal
  }

private def lowerVTableDecl (krate : Crate) (ptrSize : Nat) (g : GlobalDecl)
    (selfTyRaw : Ty) : LowerM PolyVTableDecl := do
  let selfTy ← lowerPolyTy krate ptrSize selfTyRaw
  let traitId := g.vtableTraitDeclId.getD 0
  let mut methods : Array (Nat × PolyFunRef) := #[]
  for (slotIdx, fp) in g.vtableMethods do
    match ← lowerFnPtr krate ptrSize fp with
    | .Fun fr => methods := methods.push (slotIdx, fr)
    | _ => pure ()
  let mut superSlots : Array PolyVTableSuperSlot := #[]
  for (slotIdx, stId, target) in g.vtableSuperTraits do
    let pTarget : PolyVTableSuperTarget ← match target with
      | .Global gid ga =>
        let tArgs ← ga.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← ga.constGenerics.mapM (lowerPolyConst krate ptrSize)
        let trArgs ← ga.traitRefs.mapM (lowerTraitRef krate ptrSize)
        pure (.Global gid tArgs cArgs trArgs)
      | .TraitRef tr =>
        pure (.TraitRef (← lowerTraitRef krate ptrSize tr))
    superSlots := superSlots.push { slotIdx, superTraitId := stId, target := pTarget }
  return {
    id := g.id
    name := g.itemMeta.name
    traitId
    numTypeVars := g.generics.numTypes
    numConstVars := g.generics.numConsts
    numTraitClauses := g.generics.numTraitClauses
    selfTy
    methods := methods.toList
    superSlots := superSlots.toList
  }

private def selectTarget (krate : Crate) (override? : Option String) : Except String TargetInfo :=
  match override? with
  | some t =>
    match krate.targets.find? (·.triple == t) with
    | some ti => return ti
    | none => throw s!"target `{t}` not found in LLBC crate `{krate.crateName}`"
  | none =>
    match krate.targets.head? with
    | some ti => return ti
    | none => throw s!"LLBC crate `{krate.crateName}` has no target_information"

private def validateTargetInfo (T : Type) [Target T] (krate : Crate) (ti : TargetInfo) :
    Except String Unit := do
  let expPtr := (Target.ptrSize T).bytes.toNat
  let expLE := Target.endianness T == .LittleEndian
  if ti.ptrSize != expPtr then
    throw s!"LLBC crate `{krate.crateName}` target `{ti.triple}` ptrSize={ti.ptrSize} != Target ptrSize={expPtr}"
  if ti.isLittleEndian != expLE then
    throw s!"LLBC crate `{krate.crateName}` target `{ti.triple}` isLittleEndian={ti.isLittleEndian} != Target isLittleEndian={expLE}"
  if let some headTi := krate.targets.head? then
    if headTi.ptrSize != ti.ptrSize || headTi.isLittleEndian != ti.isLittleEndian then
      throw s!"LLBC crate `{krate.crateName}` selected target `{ti.triple}` (ptrSize={ti.ptrSize}, le={ti.isLittleEndian}) disagrees with primary parsed target `{headTi.triple}`"

/-- Lower a polymorphic Charon `LLBC.Crate` into a `MiniRust.Poly.PolyBundle`.
    Pass `oracleOverride? := some customOracle` to monomorphize against an arbitrary
    caller-supplied `LayoutOracle` instead of Charon's `rustc`-chosen layouts. -/
def lowerCrateToPoly (krate : Crate) (targetTriple? : Option String := none)
    (oracleOverride? : Option LayoutOracle := none) : Except String PolyBundle := do
  let ti ← selectTarget krate targetTriple?
  let action : LowerM PolyBundle := do
    let mut adts : Array PolyAdtDecl := #[]
    for tdOpt in krate.typeDecls do
      let some td := tdOpt | continue
      let kind : PolyAdtKind ← match td.kind with
        | .Struct fs => pure (.Struct (← fs.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty))
        | .Union fs => pure (.Union (← fs.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty))
        | .Enum vs =>
          let mvs ← vs.mapM fun v => do
            let mfs ← v.fields.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty
            return (v.name, v.discriminant.value, mfs)
          pure (.Enum mvs)
        | .Alias inner => pure (.Alias (← lowerPolyTy krate ti.ptrSize inner))
        | .Opaque | .Error _ => pure .Opaque
      let enumDiscrTy : Option IntType := match td.kind with
        | .Enum (v :: _) => some (v.discriminant.ty.toMini ti.ptrSize)
        | _ => none
      let ptrMetadata : Option PolyPtrMetadata ← match td.ptrMetadata with
        | .None => pure (some .None)
        | .Length => pure (some .Length)
        | .VTable vtId =>
          match (getTypeDecl? krate vtId).bind (·.vtableTraitId) with
          | some tid => pure (some (.VTable tid))
          | none => pure none
        | .InheritFrom inner =>
          pure (some (.InheritFrom (← lowerPolyTy krate ti.ptrSize inner)))
      adts := adts.push {
        id := td.id
        name := td.itemMeta.name
        numTypeVars := td.generics.numTypes
        numConstVars := td.generics.numConsts
        numTraitClauses := td.generics.numTraitClauses
        isUnsafeCell := td.isUnsafeCell
        isBox := td.isBox && td.generics.numTypes > 0
        isGlobalAlloc := td.isGlobalAlloc
        isTuple := td.itemMeta.isBuiltinTuple
        isPhantomPinned := td.isPhantomPinned
        isUnsafePinned := td.isUnsafePinned
        isPhantomData := td.isPhantomData
        unpinRule := computePolyUnpinRule krate td
        unsafeUnpinRule := computePolyUnsafeUnpinRule krate td
        paramByVal? := some ((List.range td.generics.numTypes).map (llbcAdtUsesTypeVarByValue krate td))
        ptrMetadata
        repr := td.reprOptions ti.triple ti.ptrSize
        enumDiscrTy
        kind
      }
    let mut traits : Array PolyTraitDecl := #[]
    for (trOpt, idx) in krate.traitDecls.toList.zipIdx do
      match trOpt with
      | some tr => traits := traits.push (← lowerTraitDecl krate ti.ptrSize tr)
      | none => traits := traits.push { id := idx, name := s!"<opaque_trait#{idx}>", methods := [] }
    let mut traitImpls : Array PolyTraitImpl := #[]
    for tiOpt in krate.traitImpls do
      let some impl := tiOpt | continue
      traitImpls := traitImpls.push (← lowerTraitImpl krate ti.ptrSize impl)
    let mut globals : Array PolyGlobalDecl := #[]
    let mut vtables : Array PolyVTableDecl := #[]
    for gOpt in krate.globalDecls do
      let some g := gOpt | continue
      globals := globals.push (← lowerPolyGlobalDecl krate ti g)
      if g.isVTable then
        if let some sty := g.vtableSelfTy then
          vtables := vtables.push (← lowerVTableDecl krate ti.ptrSize g sty)
    let hasCustomGlobalAlloc := crateHasCustomGlobalAllocator krate
    let hasCustomAllocErr := crateHasCustomAllocErrorHandler krate
    let ownerTfMap := buildOwnerTargetFeatures krate
    let mut functions : Array PolyFunction := #[]
    let mut startFn : Option Nat := none
    for fOpt in krate.funDecls do
      let some fd := fOpt | continue
      if fd.itemMeta.name == s!"{krate.crateName}::main" && startFn.isNone then
        startFn := some fd.id
      match ← lowerFunction krate ti.ptrSize fd hasCustomGlobalAlloc hasCustomAllocErr ownerTfMap with
      | some pf => functions := functions.push pf
      | none => pure ()
    -- Collect rustc-certified `NoopDestruct` witnesses from `monoLayouts` trait refs
    -- independently of `oracleOverride?` so `--drop-rustc-layouts` sees the same drop facts (`R17-L1`).
    for tdOpt in krate.typeDecls do
      let some td := tdOpt | continue
      for (g, _) in td.monoLayouts do
        for tr in g.traitRefs do
          recordNoopDestructTraitRef krate tr
    let oracle ← match oracleOverride? with
      | some o => pure o
      | none => buildConcreteOracle krate ti (lowerTraitRef krate ti.ptrSize)
    let st ← get
    let reprCEnumClosure := MiniRust.Poly.computeReprCEnumClosure st.polyTypes adts
    let hasReprCEnum := !reprCEnumClosure.isEmpty
    let pointeeOnlyClosure := MiniRust.Poly.computePointeeOnlyClosure st.polyTypes adts oracle
    let hasPointeeOnly := !pointeeOnlyClosure.isEmpty
    return {
      crateName := krate.crateName
      targetTriple := ti.triple
      targetPtrBytes := ti.ptrSize
      cEnumMinBytes := ti.cEnumSmallestBytes
      polyTypes := st.polyTypes
      monoTypes := #[]
      traitRefs := st.traitRefs
      oracle
      adts
      traits
      traitImpls
      globals := globals ++ st.rawMemGlobals
      vtables
      functions
      startFn
      hasReprCEnum
      reprCEnumClosure
      hasPointeeOnly
      pointeeOnlyClosure
      noopDestructAdtIds := st.noopDestructAdtIds
      dynExtraMarkers := st.dynExtraMarkers.toList
    }
  let (bundle, _) ← action.run { ti }
  return bundle

/-- Import a Charon `LLBC.Crate` into a `PolyBundle` and immediately verify that every
    `rustc`-fixed layout in its oracle satisfies its `ReprOptions` / `HasRepr` rules. -/
def importLlbc? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) : Except String PolyBundle := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? none
  match MiniRust.Poly.completeOracleEntries? T bundle with
  | .ok completed => return completed
  | .error msg => throw s!"import layout verification failed: {msg}"

/-- Verify every `rustc`-fixed layout in a Charon `LLBC.Crate` without lowering function bodies
    (useful for auditing layouts on library crates or crates containing unsupported statements). -/
def verifyCrateLayoutsOnly? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) : Except String PolyBundle := do
  let bodyless : Crate := { krate with funDecls := #[] }
  importLlbc? T bodyless targetTriple?

/-- Lower and monomorphize a Charon `LLBC.Crate` using the 3-tier policy:
    1. Keep `rustc`-fixed layouts (verified at import time; preserved on the returned first bundle).
    2. Compute exact layouts for missing deterministic `#[repr(...)]` types.
    3. Use `clientOracle` (checked with `HasRepr`) or canonical `HasRepr`-valid synthesis for
       missing `repr(Rust)` types. -/
def monomorphizeLlbc? (T : Type) [Target T] (krate : Crate)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none) :
    Except String (PolyBundle × MiniRust.Program) := do
  let rustcBundle ← importLlbc? T krate targetTriple?
  MiniRust.Poly.monomorphize3Tier? T rustcBundle clientOracle

/-- Lower and monomorphize a Charon `LLBC.Crate` with an explicit oracle replacing `rustc`'s
    recorded layouts (still verified with `verifyFixedOracle` and completed via Tiers 2 & 3). -/
def monomorphizeLlbcWithOracle? (T : Type) [Target T] (krate : Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none) :
    Except String (PolyBundle × MiniRust.Program) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? (some oracle)
  MiniRust.Poly.monomorphize3Tier? T bundle clientOracle

structure CrateAuditReport where
  crateName : String
  targetTriple : String
  hasStartFn : Bool
  totalTypeDecls : Nat
  localTypeDecls : Nat
  adtOk : Nat
  localAdtOk : Nat
  adtErrors : Array AuditEvent
  totalTraitDecls : Nat
  totalTraitImpls : Nat
  localTraitImpls : Nat
  traitImplOk : Nat
  localTraitImplOk : Nat
  traitImplErrors : Array AuditEvent
  totalGlobalDecls : Nat
  localGlobalDecls : Nat
  globalOk : Nat
  localGlobalOk : Nat
  globalErrors : Array AuditEvent
  totalFunDecls : Nat
  localFunDecls : Nat
  funBodyless : Nat
  localFunBodyless : Nat
  funSynthesized : Nat
  localFunSynthesized : Nat
  funOk : Nat
  localFunOk : Nat
  funOkSafe : Nat
  funOkUnsafe : Nat
  funOkHasUnsupportedLocalTy : Nat
  localFunOkHasUnsupportedLocalTy : Nat
  funErrors : Array AuditEvent
  totalPolyTys : Nat
  unsupportedPolyTys : Array String
  totalTraitRefs : Nat
  unsupportedTraitRefs : Array String
  oracleStats : OracleAuditStats
  oracleEntryCount : Nat
  synthesizedOracleEntries : Nat := 0
  oracleConflictError : Option String
  hasReprOk : Nat
  localHasReprOk : Nat
  hasReprFrontierOk : Nat
  localHasReprFrontierOk : Nat
  hasReprErrors : Array AuditEvent
  monoAudit : MiniRust.Poly.MonoRootAuditReport
  layoutsOnlyOk : Bool
  fullImportOk : Bool
  deriving Repr

private def runIsolated {α : Type} (st : LowerState) (act : LowerM α) :
    Except String (α × LowerState) :=
  act.run st

private def computeUnsupportedTyFlags (polyTypes : Array PolyTyDef) : Array Bool :=
  Id.run do
    let mut flags : Array Bool := Array.mkEmpty polyTypes.size
    let getFlag (fl : Array Bool) (id : PolyTyId) : Bool := fl.getD id false
    let constUnsup (fl : Array Bool) : PolyConst → Bool
      | .SizeOf p | .AlignOf p => getFlag fl p
      | .Unsupported _ => true
      | _ => false
    for d in polyTypes do
      let u := match d with
        | .Unsupported _ => true
        | .Array e c => getFlag flags e || constUnsup flags c
        | .Slice e | .Ref _ e | .RawPtr e | .PtrMetadata e | .DynMetadata e | .Pattern e _ => getFlag flags e
        | .Box e alloc? => getFlag flags e || (alloc?.map (getFlag flags) |>.getD false)
        | .Adt _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | .TraitType _ _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | _ => false
      flags := flags.push u
    return flags

/-- Non-fail-fast corpus audit of a parsed Charon `LLBC.Crate`: lowers every ADT, trait impl,
    global, and function independently, builds the concrete oracle tracking skipped/frontier
    instantiations, and checks `HasRepr` on every emitted oracle entry. -/
def auditLlbcCrateWithBundle (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) (runMonoAudit : Bool := true) :
    Except String (CrateAuditReport × PolyBundle × Std.HashSet Nat) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let mut st : LowerState := { ti }
  let mut adts : Array PolyAdtDecl := #[]
  let mut totalTypeDecls : Nat := 0
  let mut localTypeDecls : Nat := 0
  let mut adtOk : Nat := 0
  let mut localAdtOk : Nat := 0
  let mut adtErrors : Array AuditEvent := #[]
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isLoc := td.itemMeta.isLocal
    totalTypeDecls := totalTypeDecls + 1
    if isLoc then localTypeDecls := localTypeDecls + 1
    let act : LowerM PolyAdtDecl := do
      let kind : PolyAdtKind ← match td.kind with
        | .Struct fs => pure (.Struct (← fs.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty))
        | .Union fs => pure (.Union (← fs.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty))
        | .Enum vs =>
          let mvs ← vs.mapM fun v => do
            let mfs ← v.fields.mapM fun f => lowerPolyTy krate ti.ptrSize f.ty
            return (v.name, v.discriminant.value, mfs)
          pure (.Enum mvs)
        | .Alias inner => pure (.Alias (← lowerPolyTy krate ti.ptrSize inner))
        | .Opaque | .Error _ => pure .Opaque
      let enumDiscrTy : Option IntType := match td.kind with
        | .Enum (v :: _) => some (v.discriminant.ty.toMini ti.ptrSize)
        | _ => none
      let ptrMetadata : Option PolyPtrMetadata ← match td.ptrMetadata with
        | .None => pure (some .None)
        | .Length => pure (some .Length)
        | .VTable vtId =>
          match (getTypeDecl? krate vtId).bind (·.vtableTraitId) with
          | some tid => pure (some (.VTable tid))
          | none => pure none
        | .InheritFrom inner =>
          pure (some (.InheritFrom (← lowerPolyTy krate ti.ptrSize inner)))
      return {
        id := td.id
        name := td.itemMeta.name
        numTypeVars := td.generics.numTypes
        numConstVars := td.generics.numConsts
        numTraitClauses := td.generics.numTraitClauses
        isUnsafeCell := td.isUnsafeCell
        isBox := td.isBox && td.generics.numTypes > 0
        isGlobalAlloc := td.isGlobalAlloc
        isTuple := td.itemMeta.isBuiltinTuple
        isPhantomPinned := td.isPhantomPinned
        isUnsafePinned := td.isUnsafePinned
        isPhantomData := td.isPhantomData
        unpinRule := computePolyUnpinRule krate td
        unsafeUnpinRule := computePolyUnsafeUnpinRule krate td
        paramByVal? := some ((List.range td.generics.numTypes).map (llbcAdtUsesTypeVarByValue krate td))
        ptrMetadata
        repr := td.reprOptions ti.triple ti.ptrSize
        enumDiscrTy
        kind
      }
    match runIsolated st act with
    | .ok (decl, st') =>
      st := st'
      adts := adts.push decl
      adtOk := adtOk + 1
      if isLoc then localAdtOk := localAdtOk + 1
    | .error err =>
      adtErrors := adtErrors.push { isLocal := isLoc, itemName := td.itemMeta.name, message := err }

  let mut traits : Array PolyTraitDecl := #[]
  for (trOpt, idx) in krate.traitDecls.toList.zipIdx do
    match trOpt with
    | some tr =>
      let (ptd, st') ← match runIsolated st (lowerTraitDecl krate ti.ptrSize tr) with
        | .ok res => pure res
        | .error err => throw err
      st := st'
      traits := traits.push ptd
    | none => traits := traits.push { id := idx, name := s!"<opaque_trait#{idx}>", methods := [] }

  let mut traitImpls : Array PolyTraitImpl := #[]
  let mut totalTraitImpls : Nat := 0
  let mut localTraitImpls : Nat := 0
  let mut traitImplOk : Nat := 0
  let mut localTraitImplOk : Nat := 0
  let mut traitImplErrors : Array AuditEvent := #[]
  for tiOpt in krate.traitImpls do
    let some impl := tiOpt | continue
    let isLoc := impl.itemMeta.isLocal
    totalTraitImpls := totalTraitImpls + 1
    if isLoc then localTraitImpls := localTraitImpls + 1
    match runIsolated st (lowerTraitImpl krate ti.ptrSize impl) with
    | .ok (decl, st') =>
      st := st'
      traitImpls := traitImpls.push decl
      traitImplOk := traitImplOk + 1
      if isLoc then localTraitImplOk := localTraitImplOk + 1
    | .error err =>
      traitImplErrors := traitImplErrors.push { isLocal := isLoc, itemName := impl.itemMeta.name, message := err }

  let mut globals : Array PolyGlobalDecl := #[]
  let mut vtables : Array PolyVTableDecl := #[]
  let mut totalGlobalDecls : Nat := 0
  let mut localGlobalDecls : Nat := 0
  let mut globalOk : Nat := 0
  let mut localGlobalOk : Nat := 0
  let mut globalErrors : Array AuditEvent := #[]
  for gOpt in krate.globalDecls do
    let some g := gOpt | continue
    let isLoc := g.itemMeta.isLocal
    totalGlobalDecls := totalGlobalDecls + 1
    if isLoc then localGlobalDecls := localGlobalDecls + 1
    let act : LowerM PolyGlobalDecl := lowerPolyGlobalDecl krate ti g
    match runIsolated st act with
    | .ok (decl, st') =>
      st := st'
      globals := globals.push decl
      globalOk := globalOk + 1
      if isLoc then localGlobalOk := localGlobalOk + 1
    | .error err =>
      globalErrors := globalErrors.push { isLocal := isLoc, itemName := g.itemMeta.name, message := err }
    if g.isVTable then
      if let some sty := g.vtableSelfTy then
        match runIsolated st (lowerVTableDecl krate ti.ptrSize g sty) with
        | .ok (vt, st') =>
          st := st'
          vtables := vtables.push vt
        | .error _ => pure ()

  let mut functions : Array (Bool × PolyFunction) := #[]
  let mut skippedFns : Array (Nat × String × Bool × String) := #[]
  let mut startFn : Option Nat := none
  let mut totalFunDecls : Nat := 0
  let mut localFunDecls : Nat := 0
  let mut funBodyless : Nat := 0
  let mut localFunBodyless : Nat := 0
  let mut funSynthesized : Nat := 0
  let mut localFunSynthesized : Nat := 0
  let mut funOk : Nat := 0
  let mut localFunOk : Nat := 0
  let mut funOkSafe : Nat := 0
  let mut funOkUnsafe : Nat := 0
  let mut funErrors : Array AuditEvent := #[]
  let hasCustomGlobalAlloc := crateHasCustomGlobalAllocator krate
  let hasCustomAllocErr := crateHasCustomAllocErrorHandler krate
  let ownerTfMap := buildOwnerTargetFeatures krate
  for fOpt in krate.funDecls do
    let some fd := fOpt | continue
    let isLoc := fd.itemMeta.isLocal
    totalFunDecls := totalFunDecls + 1
    if isLoc then localFunDecls := localFunDecls + 1
    if fd.itemMeta.name == s!"{krate.crateName}::main" && startFn.isNone then
      startFn := some fd.id
    let isSynth := (recognizeSynth fd hasCustomGlobalAlloc hasCustomAllocErr).isSome
    match runIsolated st (lowerFunction krate ti.ptrSize fd hasCustomGlobalAlloc hasCustomAllocErr ownerTfMap) with
    | .ok (some pf, st') =>
      st := st'
      functions := functions.push (isLoc, pf)
      if isSynth then
        funSynthesized := funSynthesized + 1
        if isLoc then localFunSynthesized := localFunSynthesized + 1
      funOk := funOk + 1
      if isLoc then localFunOk := localFunOk + 1
      if pf.safety == .Safe then funOkSafe := funOkSafe + 1
      else funOkUnsafe := funOkUnsafe + 1
    | .ok (none, st') =>
      st := st'
      funBodyless := funBodyless + 1
      if isLoc then localFunBodyless := localFunBodyless + 1
      let reason :=
        if fd.itemMeta.isExtern then
          s!"out-of-scope: ffi-extern: extern `{fd.itemMeta.name}`"
        else if fd.itemMeta.name.startsWith "core::core_arch::" then
          s!"out-of-scope: core-arch: `{fd.itemMeta.name}`"
        else if let some iname := fd.intrinsicName then
          if iname.startsWith "simd_" then
            s!"out-of-scope: simd: bodyless SIMD intrinsic `{iname}`"
          else if iname.startsWith "atomic_" then
            s!"out-of-scope: atomic-unsupported: bodyless atomic intrinsic `{iname}`"
          else if iname == "type_id" || iname == "type_name" then
            s!"out-of-scope: type-id: bodyless intrinsic `{iname}`"
          else if iname.startsWith "volatile_" then
            s!"out-of-scope: volatile: bodyless volatile intrinsic `{iname}`"
          else
            s!"out-of-scope: unmodelled-intrinsic: bodyless intrinsic `{iname}`"
        else if fd.itemMeta.name == "core::any::type_name" ||
            fd.itemMeta.name.startsWith "core::any::TypeId::" then
          s!"out-of-scope: type-id: `{fd.itemMeta.name}`"
        else if fd.itemMeta.name.startsWith "std::sys::" ||
            fd.itemMeta.name.startsWith "std::os::" ||
            fd.itemMeta.name.startsWith "std::rt::" ||
            fd.itemMeta.name.startsWith "std::thread::" ||
            fd.itemMeta.name.startsWith "std::process::" ||
            fd.itemMeta.name.startsWith "std::net::" ||
            fd.itemMeta.name.startsWith "std::fs::" ||
            fd.itemMeta.name.startsWith "std::io::stdio::" ||
            fd.itemMeta.name.startsWith "std::time::" ||
            fd.itemMeta.name.startsWith "std::panicking::" ||
            fd.itemMeta.name.startsWith "std::panic::" ||
            fd.itemMeta.shortName == "__rust_start_panic" ||
            fd.itemMeta.shortName == "__rust_panic_cleanup" ||
            fd.itemMeta.shortName == "catch_unwind" then
          s!"out-of-scope: std-runtime: `{fd.itemMeta.name}`"
        else
          "no MIR body (missing Charon extraction)"
      skippedFns := skippedFns.push (fd.id, fd.itemMeta.name, true, reason)
    | .error err =>
      funErrors := funErrors.push { isLocal := isLoc, itemName := fd.itemMeta.name, message := err }
      skippedFns := skippedFns.push (fd.id, fd.itemMeta.name, false, err)

  -- Mirror `lowerCrateToPoly`: collect rustc-certified `NoopDestruct` witnesses from
  -- `TypeDecl.monoLayouts` before oracle filtering (`R18-L1`).
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    for (g, _) in td.monoLayouts do
      for tr in g.traitRefs do
        match (recordNoopDestructTraitRef krate tr).run st with
        | .ok (_, nxt) => st := nxt
        | .error _ => pure ()
  let ((oracle, oracleStats), st') :=
    (buildConcreteOracleAudit (m := StateM LowerState) krate ti fun tr => do
      let cur ← get
      match (lowerTraitRef krate ti.ptrSize tr).run cur with
      | .ok (id, nxt) =>
        set nxt
        return .ok id
      | .error err => return .error err).run st
  st := st'

  let unsupFlags := computeUnsupportedTyFlags st.polyTypes
  let mut funOkHasUnsupportedLocalTy : Nat := 0
  let mut localFunOkHasUnsupportedLocalTy : Nat := 0
  for (isLoc, pf) in functions do
    if pf.locals.any (fun (_, tid) => unsupFlags.getD tid false) then
      funOkHasUnsupportedLocalTy := funOkHasUnsupportedLocalTy + 1
      if isLoc then localFunOkHasUnsupportedLocalTy := localFunOkHasUnsupportedLocalTy + 1

  let mut unsupportedPolyTys : Array String := #[]
  for d in st.polyTypes do
    if let .Unsupported msg := d then
      unsupportedPolyTys := unsupportedPolyTys.push msg
  let mut unsupportedTraitRefs : Array String := #[]
  for d in st.traitRefs do
    if let .Unsupported msg := d then
      unsupportedTraitRefs := unsupportedTraitRefs.push msg

  let reprCEnumClosure := MiniRust.Poly.computeReprCEnumClosure st.polyTypes adts
  let hasReprCEnum := !reprCEnumClosure.isEmpty
  let pointeeOnlyClosure := MiniRust.Poly.computePointeeOnlyClosure st.polyTypes adts oracle
  let hasPointeeOnly := !pointeeOnlyClosure.isEmpty
  let bundle : PolyBundle := {
    crateName := krate.crateName
    targetTriple := ti.triple
    targetPtrBytes := ti.ptrSize
    cEnumMinBytes := ti.cEnumSmallestBytes
    polyTypes := st.polyTypes
    monoTypes := #[]
    traitRefs := st.traitRefs
    oracle
    adts
    traits
    traitImpls
    globals := globals ++ st.rawMemGlobals
    vtables
    functions := functions.map Prod.snd
    skippedFns
    startFn
    hasReprCEnum
    reprCEnumClosure
    hasPointeeOnly
    pointeeOnlyClosure
    noopDestructAdtIds := st.noopDestructAdtIds
    dynExtraMarkers := st.dynExtraMarkers.toList
  }
  let stubProg := MiniRust.Poly.traitsStubProgram bundle
  let origEntries := bundle.oracle.entries
  let mut curBundle := bundle
  let mut synthesizedOracleEntries : Nat := 0
  let mut hasReprOk : Nat := 0
  let mut localHasReprOk : Nat := 0
  let mut hasReprFrontierOk : Nat := 0
  let mut localHasReprFrontierOk : Nat := 0
  let mut hasReprErrors : Array AuditEvent := #[]
  for e in origEntries do
    let isLoc := ((getTypeDecl? krate e.declId).map (·.itemMeta.isLocal)).getD false
    match MiniRust.Poly.checkOracleEntryHasRepr T stubProg curBundle e with
    | .ok () =>
      if e.pointeeOnly then
        hasReprFrontierOk := hasReprFrontierOk + 1
        if isLoc then localHasReprFrontierOk := localHasReprFrontierOk + 1
      else
        hasReprOk := hasReprOk + 1
        if isLoc then localHasReprOk := localHasReprOk + 1
    | .error msg =>
      if msg.startsWith "LayoutOracle missing entry for Adt " then
        match MiniRust.Poly.completeMissingDepsForEntry? T stubProg curBundle e with
        | .ok (b', added) =>
          match MiniRust.Poly.checkOracleEntryHasRepr T stubProg b' e with
          | .ok () =>
            curBundle := b'
            synthesizedOracleEntries := synthesizedOracleEntries + added
            if e.pointeeOnly then
              hasReprFrontierOk := hasReprFrontierOk + 1
              if isLoc then localHasReprFrontierOk := localHasReprFrontierOk + 1
            else
              hasReprOk := hasReprOk + 1
              if isLoc then localHasReprOk := localHasReprOk + 1
          | .error msg2 =>
            hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := msg2 }
        | .error synthErr =>
          hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := s!"{msg} (synthesis failed: {synthErr})" }
      else
        hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := e.name, message := msg }
  for se in curBundle.oracle.entries.drop origEntries.length do
    let isLoc := ((getTypeDecl? krate se.declId).map (·.itemMeta.isLocal)).getD false
    match MiniRust.Poly.checkOracleEntryHasRepr T stubProg curBundle se with
    | .ok () =>
      if se.pointeeOnly then
        hasReprFrontierOk := hasReprFrontierOk + 1
        if isLoc then localHasReprFrontierOk := localHasReprFrontierOk + 1
      else
        hasReprOk := hasReprOk + 1
        if isLoc then localHasReprOk := localHasReprOk + 1
    | .error msg =>
      hasReprErrors := hasReprErrors.push { isLocal := isLoc, itemName := se.name, message := msg }
  let oracleConflictError : Option String :=
    match MiniRust.Poly.checkNoConflictingOracleEntries curBundle.oracle.entries with
    | .ok () => none
    | .error msg => some msg

  let mut localFunIds : Std.HashSet Nat := {}
  for (isLoc, pf) in functions do
    if isLoc then
      localFunIds := localFunIds.insert pf.id
  let monoAudit : MiniRust.Poly.MonoRootAuditReport :=
    if runMonoAudit then
      MiniRust.Poly.auditMonoRoots T curBundle localFunIds
        (completeOracle? := fun b rootId =>
          match MiniRust.Poly.completeBundleOracle? T { b with startFn := some rootId }
              (fuel := 8000) (skipInitialVerify := true) (bestEffort := true) with
          | .ok b' => some { b' with startFn := b.startFn }
          | .error _ => none)
        (completeAtKey? := fun b key => MiniRust.Poly.completeFunKeyOracle? T b key)
    else {}

  let layoutsOnlyOk :=
    adtErrors.isEmpty && traitImplErrors.isEmpty && globalErrors.isEmpty &&
    oracleStats.errors.isEmpty && oracleConflictError.isNone && hasReprErrors.isEmpty
  let fullImportOk := layoutsOnlyOk && funErrors.isEmpty
  let report : CrateAuditReport := {
    crateName := krate.crateName
    targetTriple := ti.triple
    hasStartFn := startFn.isSome
    totalTypeDecls
    localTypeDecls
    adtOk
    localAdtOk
    adtErrors
    totalTraitDecls := traits.size
    totalTraitImpls
    localTraitImpls
    traitImplOk
    localTraitImplOk
    traitImplErrors
    totalGlobalDecls
    localGlobalDecls
    globalOk
    localGlobalOk
    globalErrors
    totalFunDecls
    localFunDecls
    funBodyless
    localFunBodyless
    funSynthesized
    localFunSynthesized
    funOk
    localFunOk
    funOkSafe
    funOkUnsafe
    funOkHasUnsupportedLocalTy
    localFunOkHasUnsupportedLocalTy
    funErrors
    totalPolyTys := st.polyTypes.size
    unsupportedPolyTys
    totalTraitRefs := st.traitRefs.size
    unsupportedTraitRefs
    oracleStats
    oracleEntryCount := curBundle.oracle.entries.length
    synthesizedOracleEntries
    oracleConflictError
    hasReprOk
    localHasReprOk
    hasReprFrontierOk
    localHasReprFrontierOk
    hasReprErrors
    monoAudit
    layoutsOnlyOk
    fullImportOk
  }
  return (report, curBundle, localFunIds)

/-- Non-fail-fast corpus audit of a parsed Charon `LLBC.Crate`: lowers every ADT, trait impl,
    global, and function independently, builds the concrete oracle tracking skipped/frontier
    instantiations, and checks `HasRepr` on every emitted oracle entry. -/
def auditLlbcCrate (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) : Except String CrateAuditReport := do
  let (report, _, _) ← auditLlbcCrateWithBundle T krate targetTriple? true
  return report

end MiniRust.LLBC
