import MiniRust.LLBC.Syntax
import MiniRust.LLBC.Destructure
import MiniRust.LLBC.Oracle
import MiniRust.Poly.Syntax
import MiniRust.Poly.Monomorphize
import MiniRust.Poly.HasRepr
import MiniRust.Poly.LayoutCompute

/-!
# Polymorphic LLBC → `PolyBundle` Lowering & Oracle-Parameterized Monomorphization

Pure Lean replacement for `charon-lean-exporter`:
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
  PolyCallee PolyPtrMetadata PolyAdtKind PolyAdtDecl PolyTraitMethodSig PolyTraitDecl PolyTraitImpl
  PolyVTableDecl PolyGlobalReloc PolyGlobalDecl
  SafetyKind PolyCastOp PolyUnOp PolyBinOp PolyPlaceExpr PolyValueExpr PolyStatement
  PolyArgumentExpr PolyIntrinsicOp PolyTerminator PolyBasicBlock PolyFunction
  LayoutOracle PolyBundle)

private structure LowerState where
  polyTypes : Array PolyTyDef := #[]
  polyTypeIndex : Std.HashMap PolyTyDef PolyTyId := {}
  traitRefs : Array PolyTraitRefDef := #[]
  traitRefIndex : Std.HashMap PolyTraitRefDef TraitRefId := {}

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

private def unitPolyTy (krate : Crate) : LowerM PolyTyId :=
  match getTypeDecl? krate 0 with
  | some td =>
    match td.kind with
    | .Struct [] =>
      if td.generics.numTypes == 0 && td.generics.numConsts == 0 &&
         (td.itemMeta.name == "()" || td.itemMeta.shortName == "Tuple0") &&
         !td.isBox && !td.isUnsafeCell then
        internPolyTy (.Adt 0 [] [])
      else internPolyTy .FnDef
    | _ => internPolyTy .FnDef
  | none => internPolyTy .FnDef

private def u8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
private def u32IntTy : IntType := { signed := .Unsigned, size := ⟨4⟩ }

private def operandTy : Operand → Ty
  | .Copy p | .Move p => p.ty
  | .Const c => c.ty

private def callingConv (abi : String) : CallingConvention :=
  if abi == "C" then .C else .Rust

private def isPanicLangItem : Option String → Bool
  | some s => s.startsWith "Panic"
  | none => false

private def isNonNullRef (krate : Crate) (ref : TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map TypeDecl.isNonNull |>.getD false) &&
    ref.generics.types.head?.isSome

private def isNonNullTy (krate : Crate) : Ty → Bool
  | .Adt ref => isNonNullRef krate ref
  | _ => false

private def isLoweredBoxTy (krate : Crate) : Ty → Bool
  | .Adt ref =>
    let isBox := ref.builtin == some .Box ||
      ((getTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
    isBox && ref.generics.types.head?.isSome
  | _ => false

/-! ## Lowering Types, TraitRefs, Constants, and Callees -/

mutual
  private partial def lowerPolyTy (krate : Crate) (ptrSize : Nat) (ty : Ty) : LowerM PolyTyId := do
    let def_ : PolyTyDef ← match ty with
      | .Scalar (.Integer it) => pure (.Int (it.toMini ptrSize))
      | .Scalar .Bool => pure .Bool
      | .Scalar .Char => pure .Char
      | .Scalar (.Float f) => pure (.Unsupported s!"float {f}")
      | .Array elem len =>
        let e ← lowerPolyTy krate ptrSize elem
        let c ← lowerPolyConst krate ptrSize len
        pure (.Array e c)
      | .Slice elem => pure (.Slice (← lowerPolyTy krate ptrSize elem))
      | .Ref pointee rk => pure (.Ref rk.toMini (← lowerPolyTy krate ptrSize pointee))
      | .RawPtr pointee _ => pure (.RawPtr (← lowerPolyTy krate ptrSize pointee))
      | .FnDef _ => pure .FnDef
      | .FnPtr _ => pure .FnPtr
      | .Never => pure .Never
      | .DynTrait tid? => pure (.DynTrait (tid?.getD 0))
      | .PtrMetadata pointee => pure (.PtrMetadata (← lowerPolyTy krate ptrSize pointee))
      | .Pattern base pat =>
        let pp := computePrimPattern ptrSize base pat
        let b ← lowerPolyTy krate ptrSize base
        pure (.Pattern b pp)
      | .TypeVar v => pure (.TypeVar v.depth v.id)
      | .TraitType tr aid g =>
        let trId ← lowerTraitRef krate ptrSize tr
        let tArgs ← g.types.mapM (lowerPolyTy krate ptrSize)
        pure (.TraitType trId aid tArgs)
      | .Error msg => pure (.Unsupported s!"type error: {msg}")
      | .Adt ref =>
        let isBox := ref.builtin == some .Box ||
          ((getTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
        match isBox, ref.generics.types.head? with
        | true, some pt =>
          let ptId ← lowerPolyTy krate ptrSize pt
          let allocId? ← match ref.generics.types[1]? with
            | some allocTy =>
              let isStdGlobal := match allocTy with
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
          else if ref.builtin == some .Str then
            let u8Id ← internPolyTy (.Int u8IntTy)
            pure (.Slice u8Id)
          else
            let tArgs ← ref.generics.types.mapM (lowerPolyTy krate ptrSize)
            let cArgs ← ref.generics.constGenerics.mapM (lowerPolyConst krate ptrSize)
            let trArgs ← ref.generics.traitRefs.mapM (lowerTraitRef krate ptrSize)
            pure (.Adt ref.id tArgs cArgs trArgs)
    internPolyTy def_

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
        pure (.ParentClause bId cid tid)
      | .SelfId => pure (.SelfId tid)
      | .BuiltinOrAuto isNoop parentRefs assocTypes =>
        let pIds ← parentRefs.mapM (lowerTraitRef krate ptrSize)
        let aIds ← assocTypes.mapM fun (aid, ty) =>
          return (aid, ← lowerPolyTy krate ptrSize ty)
        let pointeeSelfTy? ←
          if aIds.isEmpty &&
             ((getTraitDecl? krate tid).map (·.itemMeta.name)) == some "core::ptr::metadata::Pointee" then
            tr.traitGenerics.types[0]?.mapM (lowerPolyTy krate ptrSize)
          else
            pure none
        pure (.BuiltinOrAuto tid isNoop pIds aIds pointeeSelfTy?)
      | .Dyn =>
        let tArgs ← tr.traitGenerics.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← tr.traitGenerics.constGenerics.mapM (lowerPolyConst krate ptrSize)
        pure (.Dyn tid tArgs cArgs)
      | .ItemClause base assocId cid =>
        let bId ← lowerTraitRef krate ptrSize base
        pure (.ItemClause bId assocId cid tid)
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
      pure (.Trait trId mid tArgs cArgs trArgs)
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
    | .PtrNoProvenance addr => return .PtrNoProvenance addr
    | .FnDef fp | .FnPtr fp =>
      match ← lowerFnPtr krate ptrSize fp with
      | .Fun fr => return .FnPtr fr.funId fr.typeArgs fr.constArgs fr.traitRefs
      | .Trait trId mid tArgs cArgs trArgs =>
        return .TraitFnPtr trId mid tArgs cArgs trArgs
      | .TraitConstInit _ _ => return .Unsupported "TraitConstInit fn ptr"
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
      let baseExpr ← lowerPlace krate ptrSize base
      match elem with
      | .Deref =>
        let pointeeTy ← lowerPolyTy krate ptrSize p.ty
        return .Deref (.Load baseExpr) pointeeTy
      | .Field none fid =>
        if fid == 0 && isNonNullTy krate base.ty then
          return baseExpr
        else if (fid == 0 || fid == 1) && isLoweredBoxTy krate base.ty then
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

  private partial def lowerOperand (krate : Crate) (ptrSize : Nat) (op : Operand) :
      LowerM PolyValueExpr := do
    match op with
    | .Copy p | .Move p =>
      match p.kind with
      | .Projection base .PtrMetadata =>
        return .UnOp .GetMetadata (.Load (← lowerPlace krate ptrSize base))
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
        else
          return .Tuple vals tyId
      | _ =>
        let pc ← lowerPolyConst krate ptrSize c
        let tyId ← lowerPolyTy krate ptrSize c.ty
        return .Constant pc tyId
end

private def unwrapConstCast : ConstExpr → ConstExpr
  | { kind := .Cast inner, .. } => unwrapConstCast inner
  | c => c

private def derefPointeeTy? (krate : Crate) : Ty → Option Ty
  | .Ref pt _ | .RawPtr pt _ => some pt
  | ty@(.Adt ref) =>
    if isLoweredBoxTy krate ty then ref.generics.types.head? else none
  | _ => none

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
    if !path.isEmpty && !(isLoweredBoxTy krate destTy) then
      throw "unsupported Concretize cast through smart pointer"
    let tgt ← lowerPolyTy krate ptrSize destTy
    return .UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer operand)
  | .Transmute _ | .FnPtr _
  | .Other "Subtype" | .Other "BoxDerefTransmute" =>
    let tgt ← lowerPolyTy krate ptrSize destTy
    return .UnOp (.Cast (.Transmute tgt)) operand
  | .Other "FnDefToFnPtr" =>
    let tgt ← lowerPolyTy krate ptrSize destTy
    match srcTy with
    | .FnDef fp =>
      match ← lowerFnPtr krate ptrSize fp with
      | .Fun fr => return .Constant (.FnPtr fr.funId fr.typeArgs fr.constArgs fr.traitRefs) tgt
      | .Trait tr mid tArgs cArgs trArgs =>
        return .Constant (.TraitFnPtr tr mid tArgs cArgs trArgs) tgt
      | .TraitConstInit _ _ => throw "unexpected TraitConstInit in FnDefToFnPtr"
    | other => throw s!"unexpected source type for FnDefToFnPtr: {repr other}"
  | .Other "FnPtrToUnsafe" => return operand
  | .Unsize _ metadata path =>
    if !path.isEmpty && !(isLoweredBoxTy krate destTy) then
      throw "unsupported Unsize cast through smart pointer"
    let tgt ← lowerPolyTy krate ptrSize destTy
    let thin := PolyValueExpr.UnOp .GetThinPointer operand
    let usizeId ← internPolyTy (.Int { signed := .Unsigned, size := ⟨ptrSize⟩ })
    let arrayUnsizeFallback (tag : String) : LowerM PolyValueExpr :=
      match derefPointeeTy? krate srcTy with
      | some (.Array _ len) =>
        return .BinOp (.ConstructWidePointer tgt) thin
          (.Constant (← lowerPolyConst krate ptrSize len) usizeId)
      | _ =>
        throw s!"unsupported Unsize cast ({tag})"
    match metadata with
    | .Length len =>
      return .BinOp (.ConstructWidePointer tgt) thin
        (.Constant (← lowerPolyConst krate ptrSize len) usizeId)
    | .VTable traitRef vtableConst =>
      let destPointee := (derefPointeeTy? krate destTy).getD (.DynTrait (some traitRef.traitDeclId))
      let metaTyId ← internPolyTy (.PtrMetadata (← lowerPolyTy krate ptrSize destPointee))
      let traitId := traitRef.traitDeclId
      match (unwrapConstCast vtableConst).kind with
      | .RefGlobal gid g =>
        let tArgs ← g.types.mapM (lowerPolyTy krate ptrSize)
        let cArgs ← g.constGenerics.mapM (lowerPolyConst krate ptrSize)
        let trArgs ← g.traitRefs.mapM (lowerTraitRef krate ptrSize)
        return .BinOp (.ConstructWidePointer tgt) thin
          (.Constant (.VTablePtr gid traitId tArgs cArgs trArgs) metaTyId)
      | .VTableRef ptrTr =>
        let trId ← lowerTraitRef krate ptrSize ptrTr
        return .BinOp (.ConstructWidePointer tgt) thin
          (.Constant (.TraitVTablePtr trId traitId) metaTyId)
      | _ =>
        let trId ← lowerTraitRef krate ptrSize traitRef
        return .BinOp (.ConstructWidePointer tgt) thin
          (.Constant (.TraitVTablePtr trId traitId) metaTyId)
    | .VTableUpcast upcastPath =>
      if upcastPath.isEmpty then
        return .UnOp (.Cast (.Transmute tgt)) operand
      else
        throw "unsupported supertrait VTableUpcast"
    | .UnsizeClause _ => arrayUnsizeFallback "UnsizeClause"
    | .CoerceUnsizedClause _ => arrayUnsizeFallback "CoerceUnsizedClause"
    | .Unknown => arrayUnsizeFallback "Unknown"
  | .Other tag => throw s!"unsupported CastKind `{tag}`"

private def lowerRvalue (krate : Crate) (ptrSize : Nat) (rval : Rvalue) (destTy : Ty) :
    LowerM PolyValueExpr := do
  match rval with
  | .Use op => lowerOperand krate ptrSize op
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
    return .GetDiscriminant (← lowerPlace krate ptrSize place)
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
        else
          return .Tuple vals tyId
      | _ => return .Tuple vals tyId
    | .RawPtr _ _ =>
      match vals with
      | [thin, metaVal] => return .BinOp (.ConstructWidePointer tyId) thin metaVal
      | _ => throw "RawPtr aggregate expects 2 operands"
  | .UnaryOp op operand =>
    let inner ← lowerOperand krate ptrSize operand
    match op with
    | .Not =>
      match operandTy operand with
      | .Scalar .Bool => return .UnOp .BoolNot inner
      | _ => return .UnOp (.Int .BitNot) inner
    | .Neg _ => return .UnOp (.Int .Neg) inner
    | .Cast ck => lowerCast krate ptrSize ck inner (operandTy operand) destTy
    | .PtrMetadata => return .UnOp .GetMetadata inner
    | .VTableLookup tref fieldKey =>
      if !(fieldKey == "Drop" || fieldKey.startsWith "Method:") then
        throw s!"unsupported VTableLookup field `{fieldKey}`"
      let some td := getTypeDecl? krate tref.id
        | throw s!"VTableLookup: missing TypeDecl #{tref.id}"
      let some (_, idx) := td.vtableFields.find? (·.1 == fieldKey)
        | throw s!"VTableLookup: missing field `{fieldKey}` in vtable `{td.itemMeta.name}`"
      let lookup : PolyValueExpr := .UnOp (.VTableMethodLookup idx) inner
      if destTy == .FnPtr then
        return lookup
      else
        let tgt ← lowerPolyTy krate ptrSize destTy
        return .UnOp (.Cast (.Transmute tgt)) lookup
  | .BinaryOp op lhs rhs =>
    let l ← lowerOperand krate ptrSize lhs
    let r ← lowerOperand krate ptrSize rhs
    let lty := operandTy lhs
    let isBool := lty == .Scalar .Bool
    let pop : PolyBinOp ← match op with
      | .Add .Wrap => pure (.Int .Add)
      | .Add .UB => pure (.Int .AddUnchecked)
      | .Add .Panic => pure (.Int .Add)
      | .Sub .Wrap => pure (.Int .Sub)
      | .Sub .UB => pure (.Int .SubUnchecked)
      | .Sub .Panic => pure (.Int .Sub)
      | .Mul .Wrap => pure (.Int .Mul)
      | .Mul .UB => pure (.Int .MulUnchecked)
      | .Mul .Panic => pure (.Int .Mul)
      | .Div _ => pure (.Int .Div)
      | .Rem _ => pure (.Int .Rem)
      | .Shl .Wrap | .Shl .Panic => pure (.Int .Shl)
      | .Shl .UB => pure (.Int .ShlUnchecked)
      | .Shr .Wrap | .Shr .Panic => pure (.Int .Shr)
      | .Shr .UB => pure (.Int .ShrUnchecked)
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
    | .UbChecks | .ContractChecks | .OverflowChecks =>
      let bId ← internPolyTy .Bool
      return .Constant (.Bool true) bId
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
  | .ShallowInitBox op _ => lowerOperand krate ptrSize op
  | .Unsupported tag => throw s!"unsupported Rvalue `{tag}`"

/-! ## Special / Intrinsic Function Synthesis & CFG Lowering -/

private inductive SynthKind where
  | unOp (op : PolyUnOp)
  | binOp (op : PolyBinOp)
  | arithOffset
  | ptrOffsetFrom (unsigned : Bool)
  | intrinsic (op : PolyIntrinsicOp)
  | abort
  | noopUnit
  | constFalse
  | constTrue
  | sizeOfT
  | alignOfT
  | computeLayoutVal (isAlign : Bool)
  | allocZeroed
  | realloc
  | selectUnpredictable
  | intMinMax (isMax : Bool)
  | copyNonoverlapping
  | copyOverlapping
  | writeBytes
  | typedSwap
  | rotate (isLeft : Bool)
  | ctlz
  | cttz
  | bitreverse
  | bswap
  | saturating (isAdd : Bool)
  | emptyStr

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

private def recognizeSynth (fd : FunDecl) : Option SynthKind :=
  if fd.itemMeta.name == "core::mem::size_of" then some .sizeOfT
  else if fd.itemMeta.name == "core::mem::align_of" then some .alignOfT
  else if fd.itemMeta.shortName == "minirust_print" then some (.intrinsic .PrintStdout)
  else if fd.itemMeta.name.startsWith "intrinsics::" then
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
  else if fd.itemMeta.name == "std::panicking::panicking" then some .constFalse
  else if fd.body.isNone && fd.itemMeta.name.startsWith "core::panicking::" &&
      fd.signature.output == .Never then
    some .abort
  else if fd.body.isNone &&
      (fd.itemMeta.name == "alloc::alloc::__rust_alloc_error_handler" ||
       fd.itemMeta.name == "alloc::alloc::handle_alloc_error") then
    some .abort
  else if fd.itemMeta.name == "core::intrinsics::reflection::type_name" ||
      fd.itemMeta.name == "core::intrinsics::type_name" then
    some .emptyStr
  else if fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_no_alloc_shim_is_unstable_v2" then
    some .noopUnit
  else if fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_alloc" then
    some (.intrinsic .Allocate)
  else if fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_dealloc" then
    some (.intrinsic .Deallocate)
  else if fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_alloc_zeroed" then
    some .allocZeroed
  else if fd.body.isNone && fd.itemMeta.name == "alloc::alloc::__rust_realloc" then
    some .realloc
  else if fd.body.isNone &&
      (fd.itemMeta.shortName == "miri_promise_symbolic_alignment" ||
       fd.itemMeta.name.endsWith "::miri_promise_symbolic_alignment") then
    some .noopUnit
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
    | some "disjoint_bitor" => some (.binOp (.Int .BitOr))
    | some "add_with_overflow" => some (.binOp (.IntWithOverflow .Add))
    | some "sub_with_overflow" => some (.binOp (.IntWithOverflow .Sub))
    | some "mul_with_overflow" => some (.binOp (.IntWithOverflow .Mul))
    | some "arith_offset" => some .arithOffset
    | some "ptr_offset_from" => some (.ptrOffsetFrom false)
    | some "ptr_offset_from_unsigned" => some (.ptrOffsetFrom true)
    | some "is_val_statically_known" => some .constFalse
    | some "needs_drop" => some .constTrue
    | some "cold_path" | some "assert_inhabited" | some "assert_zero_valid"
    | some "assert_mem_uninitialized_valid" => some .noopUnit
    | some "select_unpredictable" => some .selectUnpredictable
    | some "integer_max" => some (.intMinMax true)
    | some "integer_min" => some (.intMinMax false)
    | some "copy_nonoverlapping" => some .copyNonoverlapping
    | some "copy" => some .copyOverlapping
    | some "write_bytes" => some .writeBytes
    | some "typed_swap_nonoverlapping" => some .typedSwap
    | some "rotate_left" => some (.rotate true)
    | some "rotate_right" => some (.rotate false)
    | some "ctlz" | some "ctlz_nonzero" => some .ctlz
    | some "cttz" | some "cttz_nonzero" => some .cttz
    | some "bitreverse" => some .bitreverse
    | some "bswap" => some .bswap
    | some "saturating_add" => some (.saturating true)
    | some "saturating_sub" => some (.saturating false)
    | some "type_name" => some .emptyStr
    | some "atomic_load" => some (.intrinsic .AtomicLoad)
    | some "atomic_store" => some (.intrinsic .AtomicStore)
    | some "atomic_xadd" => some (.intrinsic (.AtomicFetchAndOp .Add))
    | some "atomic_xsub" => some (.intrinsic (.AtomicFetchAndOp .Sub))
    | some "atomic_fence" | some "atomic_singlethreadfence" => some .noopUnit
    | _ => none

private def synthesizeFunction (krate : Crate) (ptrSize : Nat) (fd : FunDecl) (sk : SynthKind) :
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
        let rawDist := PolyValueExpr.BinOp (.PtrOffsetFrom false unsigned) (.Load (.Local a0)) (.Load (.Local a1))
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
        let op := if isAlign then PolyUnOp.ComputeAlign pointee else PolyUnOp.ComputeSize pointee
        let assign := PolyStatement.Assign (.Local 0) (.UnOp op metaExpr)
        blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
      | _, _ => throw s!"expected 1 arg for `{fd.itemMeta.name}`"
    | .noopUnit =>
      let assign := PolyStatement.Assign (.Local 0) (.Tuple [] retTy)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .constFalse =>
      let bId ← internPolyTy .Bool
      let assign := PolyStatement.Assign (.Local 0) (.Constant (.Bool false) bId)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .constTrue =>
      let bId ← internPolyTy .Bool
      let assign := PolyStatement.Assign (.Local 0) (.Constant (.Bool true) bId)
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .abort =>
      blocks := [(0, {
        statements := entryStmts
        terminator := .Intrinsic .Abort [] (.Local 0) none
        kind := .Regular
      })]
    | .emptyStr =>
      let rawUnitPtrTy ← internPolyTy (.RawPtr (← unitPolyTy krate))
      let thinPtr := PolyValueExpr.Constant (.PtrNoProvenance 1) rawUnitPtrTy
      let emptyStr := PolyValueExpr.BinOp (.ConstructWidePointer retTy)
        thinPtr (.Constant (.Int 0 usizeIntTy) usizeTy)
      let assign := PolyStatement.Assign (.Local 0) emptyStr
      blocks := [(0, { statements := entryStmts ++ [assign], terminator := .Return, kind := .Regular })]
    | .intrinsic .Allocate =>
      match fd.signature.inputs, args with
      | [sizeInp, alignInp], [sizeLoc, alignLoc] =>
        let sizeExpr := coerceToUsize sizeLoc sizeInp
        let alignExpr := coerceToUsize alignLoc alignInp
        if isRawPtrTy fd.signature.output then
          blocks := [
            (0, {
              statements := entryStmts
              terminator := .Intrinsic .Allocate [sizeExpr, alignExpr] (.Local 0) (some 1)
              kind := .Regular
            }),
            (1, { statements := [], terminator := .Return, kind := .Regular })
          ]
        else
          let rawPtrLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          locals := locals ++ [(rawPtrLoc, u8PtrTy)]
          let transmuteStmt := PolyStatement.Assign (.Local 0)
            (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local rawPtrLoc)))
          blocks := [
            (0, {
              statements := entryStmts ++ [.StorageLive rawPtrLoc]
              terminator := .Intrinsic .Allocate [sizeExpr, alignExpr] (.Local rawPtrLoc) (some 1)
              kind := .Regular
            }),
            (1, {
              statements := [transmuteStmt, .StorageDead rawPtrLoc]
              terminator := .Return
              kind := .Regular
            })
          ]
      | _, _ => throw s!"expected 2 args for `{fd.itemMeta.name}`"
    | .intrinsic .Deallocate =>
      match fd.signature.inputs, args with
      | [ptrInp, sizeInp, alignInp], [ptrLoc, sizeLoc, alignLoc] =>
        let ptrExpr := coerceToRawPtr ptrLoc ptrInp
        let sizeExpr := coerceToUsize sizeLoc sizeInp
        let alignExpr := coerceToUsize alignLoc alignInp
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
        let iLoc := nextExtraLocal
        nextExtraLocal := nextExtraLocal + 1
        locals := locals ++ [(iLoc, usizeTy)]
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
        let ptrExpr := PolyValueExpr.BinOp (.PtrOffset false)
          (.Load (.Local allocDestLoc)) (.Load (.Local iLoc))
        let writeStmt := PolyStatement.Assign (.Deref ptrExpr u8Ty) (.Constant (.Int 0 u8IntTy) u8Ty)
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 usizeIntTy) usizeTy))
        blocks := [
          (0, {
            statements := entryStmts ++ extraInitStmts ++ [
              .StorageLive iLoc,
              .Assign (.Local iLoc) (.Constant (.Int 0 usizeIntTy) usizeTy)
            ]
            terminator := .Intrinsic .Allocate [sizeExpr, alignExpr] (.Local allocDestLoc) (some 1)
            kind := .Regular
          }),
          (1, { statements := [], terminator := .Switch cond [(1, 2)] 3, kind := .Regular }),
          (2, { statements := [writeStmt, incStmt], terminator := .Goto 1, kind := .Regular }),
          (3, { statements := extraFinStmts ++ [.StorageDead iLoc], terminator := .Return, kind := .Regular })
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
        let cmpMin := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) oldSzExpr newSzExpr)
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local nLoc)))
        let dstPtr := PolyValueExpr.BinOp (.PtrOffset false)
          (.Load (.Local allocDestLoc)) (.Load (.Local iLoc))
        let srcPtr := PolyValueExpr.BinOp (.PtrOffset false)
          oldPtrExpr (.Load (.Local iLoc))
        let rawByteTy ← internPolyTy .RawByte
        let copyStmt := PolyStatement.Assign (.Deref dstPtr rawByteTy) (.Load (.Deref srcPtr rawByteTy))
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 usizeIntTy) usizeTy))
        blocks := [
          (0, {
            statements := entryStmts ++ extraInitStmts ++ [
              .StorageLive iLoc,
              .StorageLive nLoc,
              .StorageLive unitLoc,
              .Assign (.Local iLoc) (.Constant (.Int 0 usizeIntTy) usizeTy)
            ]
            terminator := .Intrinsic .Allocate [newSzExpr, alignExpr] (.Local allocDestLoc) (some 1)
            kind := .Regular
          }),
          (1, { statements := [], terminator := .Switch cmpMin [(1, 2)] 3, kind := .Regular }),
          (2, { statements := [.Assign (.Local nLoc) oldSzExpr], terminator := .Goto 4, kind := .Regular }),
          (3, { statements := [.Assign (.Local nLoc) newSzExpr], terminator := .Goto 4, kind := .Regular }),
          (4, { statements := [], terminator := .Switch cond [(1, 5)] 6, kind := .Regular }),
          (5, { statements := [copyStmt, incStmt], terminator := .Goto 4, kind := .Regular }),
          (6, {
            statements := []
            terminator := .Intrinsic .Deallocate
              [oldPtrExpr, oldSzExpr, alignExpr]
              (.Local unitLoc) (some 7)
            kind := .Regular
          }),
          (7, {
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
      | [srcInp, _, _], [srcLoc, dstLoc, countLoc] =>
        let pointee ← match srcInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let usizeTy ← internPolyTy (.Int usizeIntTy)
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let iLoc := nextExtraLocal
        nextExtraLocal := nextExtraLocal + 1
        locals := locals ++ [(iLoc, usizeTy)]
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local countLoc)))
        let byteOff := PolyValueExpr.BinOp (.Int .Mul) (.Load (.Local iLoc)) (.Constant (.SizeOf pointee) usizeTy)
        let dstPtr := PolyValueExpr.BinOp (.PtrOffset false) (.Load (.Local dstLoc)) byteOff
        let srcPtr := PolyValueExpr.BinOp (.PtrOffset false) (.Load (.Local srcLoc)) byteOff
        let copyStmt := PolyStatement.Assign (.Deref dstPtr pointee) (.Load (.Deref srcPtr pointee))
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 usizeIntTy) usizeTy))
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive iLoc,
              .Assign (.Local iLoc) (.Constant (.Int 0 usizeIntTy) usizeTy)
            ]
            terminator := .Goto 1
            kind := .Regular
          }),
          (1, { statements := [], terminator := .Switch cond [(1, 2)] 3, kind := .Regular }),
          (2, { statements := [copyStmt, incStmt], terminator := .Goto 1, kind := .Regular }),
          (3, {
            statements := [.StorageDead iLoc, .Assign (.Local 0) (.Tuple [] retTy)]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .copyOverlapping =>
      match fd.signature.inputs, args with
      | [srcInp, _, _], [srcLoc, dstLoc, countLoc] =>
        let pointee ← match srcInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let usizeTy ← internPolyTy (.Int usizeIntTy)
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let pointeePtrTy ← internPolyTy (.RawPtr pointee)
        let totalLoc := nextExtraLocal
        let tmpLoc := nextExtraLocal + 1
        let iLoc := nextExtraLocal + 2
        nextExtraLocal := nextExtraLocal + 3
        locals := locals ++ [(totalLoc, usizeTy), (tmpLoc, pointeePtrTy), (iLoc, usizeTy)]
        let totalExpr := PolyValueExpr.BinOp (.Int .Mul) (.Load (.Local countLoc)) (.Constant (.SizeOf pointee) usizeTy)
        let condNonZero := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Ne) (.Load (.Local totalLoc)) (.Constant (.Int 0 usizeIntTy) usizeTy))
        let condLoop := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local countLoc)))
        let byteOff := PolyValueExpr.BinOp (.Int .Mul) (.Load (.Local iLoc)) (.Constant (.SizeOf pointee) usizeTy)
        let srcPtr := PolyValueExpr.BinOp (.PtrOffset false) (.Load (.Local srcLoc)) byteOff
        let tmpPtr := PolyValueExpr.BinOp (.PtrOffset false) (.Load (.Local tmpLoc)) byteOff
        let dstPtr := PolyValueExpr.BinOp (.PtrOffset false) (.Load (.Local dstLoc)) byteOff
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 usizeIntTy) usizeTy))
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive totalLoc,
              .StorageLive tmpLoc,
              .StorageLive iLoc,
              .Assign (.Local totalLoc) totalExpr
            ]
            terminator := .Switch condNonZero [(1, 1)] 9
            kind := .Regular
          }),
          (1, {
            statements := []
            terminator := .Intrinsic .Allocate
              [.Load (.Local totalLoc), .Constant (.AlignOf pointee) usizeTy]
              (.Local tmpLoc) (some 2)
            kind := .Regular
          }),
          (2, {
            statements := [.Assign (.Local iLoc) (.Constant (.Int 0 usizeIntTy) usizeTy)]
            terminator := .Goto 3
            kind := .Regular
          }),
          (3, { statements := [], terminator := .Switch condLoop [(1, 4)] 5, kind := .Regular }),
          (4, {
            statements := [.Assign (.Deref tmpPtr pointee) (.Load (.Deref srcPtr pointee)), incStmt]
            terminator := .Goto 3
            kind := .Regular
          }),
          (5, {
            statements := [.Assign (.Local iLoc) (.Constant (.Int 0 usizeIntTy) usizeTy)]
            terminator := .Goto 6
            kind := .Regular
          }),
          (6, { statements := [], terminator := .Switch condLoop [(1, 7)] 8, kind := .Regular }),
          (7, {
            statements := [.Assign (.Deref dstPtr pointee) (.Load (.Deref tmpPtr pointee)), incStmt]
            terminator := .Goto 6
            kind := .Regular
          }),
          (8, {
            statements := []
            terminator := .Intrinsic .Deallocate
              [.Load (.Local tmpLoc), .Load (.Local totalLoc), .Constant (.AlignOf pointee) usizeTy]
              (.Local 0) (some 9)
            kind := .Regular
          }),
          (9, {
            statements := [.StorageDead iLoc, .StorageDead tmpLoc, .StorageDead totalLoc,
              .Assign (.Local 0) (.Tuple [] retTy)]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .writeBytes =>
      match fd.signature.inputs, args with
      | [dstInp, _, _], [dstLoc, valLoc, countLoc] =>
        let pointee ← match dstInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let usizeTy ← internPolyTy (.Int usizeIntTy)
        let u8Ty ← internPolyTy (.Int u8IntTy)
        let u8PtrTy ← internPolyTy (.RawPtr u8Ty)
        let iLoc := nextExtraLocal
        let totalLoc := nextExtraLocal + 1
        let dstU8Loc := nextExtraLocal + 2
        nextExtraLocal := nextExtraLocal + 3
        locals := locals ++ [(iLoc, usizeTy), (totalLoc, usizeTy), (dstU8Loc, u8PtrTy)]
        let totalExpr := PolyValueExpr.BinOp (.Int .Mul) (.Load (.Local countLoc)) (.Constant (.SizeOf pointee) usizeTy)
        let dstU8Expr := PolyValueExpr.UnOp (.Cast (.RawPtrCast pointee u8PtrTy)) (.Load (.Local dstLoc))
        let cond := PolyValueExpr.UnOp (.Cast (.Transmute u8Ty))
          (.BinOp (.Rel .Lt) (.Load (.Local iLoc)) (.Load (.Local totalLoc)))
        let ptrExpr := PolyValueExpr.BinOp (.PtrOffset false) (.Load (.Local dstU8Loc)) (.Load (.Local iLoc))
        let writeStmt := PolyStatement.Assign (.Deref ptrExpr u8Ty) (.Load (.Local valLoc))
        let incStmt := PolyStatement.Assign (.Local iLoc)
          (.BinOp (.Int .Add) (.Load (.Local iLoc)) (.Constant (.Int 1 usizeIntTy) usizeTy))
        blocks := [
          (0, {
            statements := entryStmts ++ [
              .StorageLive iLoc,
              .StorageLive totalLoc,
              .StorageLive dstU8Loc,
              .Assign (.Local iLoc) (.Constant (.Int 0 usizeIntTy) usizeTy),
              .Assign (.Local totalLoc) totalExpr,
              .Assign (.Local dstU8Loc) dstU8Expr
            ]
            terminator := .Goto 1
            kind := .Regular
          }),
          (1, { statements := [], terminator := .Switch cond [(1, 2)] 3, kind := .Regular }),
          (2, { statements := [writeStmt, incStmt], terminator := .Goto 1, kind := .Regular }),
          (3, {
            statements := [.StorageDead iLoc, .StorageDead totalLoc, .StorageDead dstU8Loc,
              .Assign (.Local 0) (.Tuple [] retTy)]
            terminator := .Return
            kind := .Regular
          })
        ]
      | _, _ => throw s!"expected 3 args for `{fd.itemMeta.name}`"
    | .typedSwap =>
      match fd.signature.inputs, args with
      | [xInp, _], [xLoc, yLoc] =>
        let pointee ← match xInp with
          | .RawPtr pt _ | .Ref pt _ => lowerPolyTy krate ptrSize pt
          | other => throw s!"expected pointer first arg for `{fd.itemMeta.name}`, got {repr other}"
        let tmpLoc := nextExtraLocal
        nextExtraLocal := nextExtraLocal + 1
        locals := locals ++ [(tmpLoc, pointee)]
        let xDeref := PolyPlaceExpr.Deref (.Load (.Local xLoc)) pointee
        let yDeref := PolyPlaceExpr.Deref (.Load (.Local yLoc)) pointee
        blocks := [(0, {
          statements := entryStmts ++ [
            .StorageLive tmpLoc,
            .Assign (.Local tmpLoc) (.Load xDeref),
            .Assign xDeref (.Load yDeref),
            .Assign yDeref (.Load (.Local tmpLoc)),
            .StorageDead tmpLoc,
            .Assign (.Local 0) (.Tuple [] retTy)
          ]
          terminator := .Return
          kind := .Regular
        })]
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
    | .ctlz =>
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
          let b7 := pushSynthBb b6 startBb {
            statements := [
              .StorageLive vLoc,
              .StorageLive nLoc,
              .Assign (.Local vLoc) (.UnOp (.Cast (.Transmute w.tyId)) (.Load (.Local xLoc))),
              .Assign (.Local nLoc) (.Constant (.Int (Int.ofNat w.bits) u32IntTy) u32Ty)
            ]
            terminator := .Goto hdrBb
            kind := .Regular
          }
          let b8 := pushSynthBb b7 hdrBb {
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
    | .cttz =>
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
          let b9 := pushSynthBb b8 zeroBb {
            statements := [.Assign (.Local nLoc) (.Constant (.Int (Int.ofNat w.bits) u32IntTy) u32Ty)]
            terminator := .Goto doneBb
            kind := .Regular
          }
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
    callingConvention := callingConv fd.signature.abi
    implicitWrites := !fd.itemMeta.noWritable
    blocks
    start := 0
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

private def constGlobalInitCallFromRef? (krate : Crate) (ptrSize : Nat)
    (gid : GlobalDeclId) (g : GenericArgs) :
    LowerM (Option (PolyCallee × CallingConvention)) := do
  match (krate.globalDecls[gid]?).join with
  | some gd =>
    if gd.bytes.isNone then
      match gd.initFun? with
      | some initFid =>
        let callGens := match gd.initGenerics? with
          | some fg => substGenericArgs g fg
          | none => g
        let fp : FnPtr := { kind := .Fun initFid, generics := callGens }
        let callee ← lowerFnPtr krate ptrSize fp
        let cc := ((getFunDecl? krate initFid).map (fun f => callingConv f.signature.abi)).getD .Rust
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
      ((getTraitDecl? krate tr.traitDeclId).map (·.itemMeta.name)) == some "core::mem::SizedTypeProperties"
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
      if let some (callee, cc) ← constGlobalInitCallFromRef? krate ptrSize gid g then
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
      if let some (callee, cc) ← constGlobalInitCall? krate ptrSize c then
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
  | .Use (.Const { kind := .Repeat val cnt, ty }) =>
    let (valOp', ds, ls, nl, nb, ob, cb, ss) ←
      hoistConstOp krate ptrSize kind (.Const val) locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    if ds.isEmpty then
      return (.Use (.Const { kind := .Repeat val cnt, ty }), #[], ls, nl, nb, ob, cb, ss)
    else
      return (.Repeat valOp' val.ty cnt, ds, ls, nl, nb, ob, cb, ss)
  | .Use op =>
    let (op', ds, ls, nl, nb, ob, cb, ss) ← hoistConstOp krate ptrSize kind op locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
    return (.Use op', ds, ls, nl, nb, ob, cb, ss)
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

private def lowerFunction (krate : Crate) (ptrSize : Nat) (fd : FunDecl) :
    LowerM (Option PolyFunction) := do
  if let some sk := recognizeSynth fd then
    return some (← synthesizeFunction krate ptrSize fd sk)
  let some sb := fd.body | return none
  let cfg ← liftM (m := Except String) (destructureBody sb)
  let mut promotedLocal? : Option (Nat × PolyTyId) := none
  match fd.signature.inputs, fd.signature.output with
  | [], .Ref _ .Shared =>
    let mut refLocs : List Nat := []
    let mut badAssign : Bool := false
    for blk in cfg.blocks do
      for st in blk.stmts do
        match st with
        | .Assign { kind := .Local 0, .. } (.Ref { kind := .Local k, .. } _) =>
          if k == 0 then badAssign := true
          else refLocs := refLocs ++ [k]
        | .Assign { kind := .Local 0, .. } _ =>
          badAssign := true
        | _ => pure ()
    if !badAssign && refLocs.length == 1 then
      let targetLoc := refLocs.head!
      if let some ld := cfg.locals.find? (·.index == targetLoc) then
        let ptPolyId ← lowerPolyTy krate ptrSize ld.ty
        promotedLocal? := some (targetLoc, ptPolyId)
  | _, _ => pure ()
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
        let nextBb := nextExtraBb
        nextExtraBb := nextExtraBb + 1
        let arg ← lowerOperand krate ptrSize op
        let ret ← lowerPlace krate ptrSize dest
        match dest.ty with
        | .Scalar (.Integer (.Unsigned .Usize)) =>
          outBlocks := outBlocks.push (curBbId, {
            statements := stmts.toList
            terminator := .Intrinsic .PointerExposeProvenance [arg] ret (some nextBb)
            kind
          })
          curBbId := nextBb
          stmts := #[]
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
          ]
        | other => throw s!"PtrExposeProvenance to non-integer type {repr other}"
      | .Assign dest (.UnaryOp (.Cast (.Other "PtrWithExposedProvenance")) op) =>
        let nextBb := nextExtraBb
        nextExtraBb := nextExtraBb + 1
        let rawArg ← lowerOperand krate ptrSize op
        let arg ← match operandTy op with
          | .Scalar (.Integer (.Unsigned .Usize)) => pure rawArg
          | .Scalar (.Integer _) =>
            pure (.UnOp (.Cast (.IntToInt usizeIntTy)) rawArg)
          | other => throw s!"PtrWithExposedProvenance from non-integer type {repr other}"
        let ret ← lowerPlace krate ptrSize dest
        outBlocks := outBlocks.push (curBbId, {
          statements := stmts.toList
          terminator := .Intrinsic .PointerWithExposedProvenance [arg] ret (some nextBb)
          kind
        })
        curBbId := nextBb
        stmts := #[]
      | .Assign dest rval@(.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) =>
        let d ← lowerPlace krate ptrSize dest
        match op with
        | .Copy { kind := .Projection boxPlace elem, .. }
        | .Move { kind := .Projection boxPlace elem, .. } =>
          let bp ← lowerPlace krate ptrSize boxPlace
          let srcVal ← match elem with
            | .Field none 0 =>
              if isLoweredBoxTy krate boxPlace.ty then
                let tgt ← lowerPolyTy krate ptrSize dest.ty
                pure (.UnOp (.Cast (.Transmute tgt)) (.Load bp))
              else
                lowerRvalue krate ptrSize rval dest.ty
            | _ => lowerRvalue krate ptrSize rval dest.ty
          stmts := stmts.push (.Assign d srcVal)
        | _ =>
          let r ← lowerRvalue krate ptrSize rval dest.ty
          stmts := stmts.push (.Assign d r)
      | .Assign dest (.Use (.Const c)) =>
        let d ← lowerPlace krate ptrSize dest
        if let some (callee, cc) ← constGlobalInitCall? krate ptrSize c then
          let nextBb := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          outBlocks := outBlocks.push (curBbId, {
            statements := stmts.toList
            terminator := .Call callee cc [] d (some nextBb) none
            kind
          })
          curBbId := nextBb
          stmts := #[]
        else
          let (rval', deadLocs, ls, nl, nb, ob, cb, ss) ←
            hoistRvalConsts krate ptrSize kind (.Use (.Const c)) locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
          locals := ls
          nextExtraLocal := nl
          nextExtraBb := nb
          outBlocks := ob
          curBbId := cb
          stmts := ss
          let r ← lowerRvalue krate ptrSize rval' dest.ty
          stmts := stmts.push (.Assign d r)
          for t in deadLocs do
            stmts := stmts.push (.StorageDead t)
      | .Assign dest rval@(.Use (.Copy { kind := .Global gid g, .. }))
      | .Assign dest rval@(.Use (.Move { kind := .Global gid g, .. })) =>
        let d ← lowerPlace krate ptrSize dest
        if let some (callee, cc) ← constGlobalInitCallFromRef? krate ptrSize gid g then
          let nextBb := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          outBlocks := outBlocks.push (curBbId, {
            statements := stmts.toList
            terminator := .Call callee cc [] d (some nextBb) none
            kind
          })
          curBbId := nextBb
          stmts := #[]
        else
          let r ← lowerRvalue krate ptrSize rval dest.ty
          stmts := stmts.push (.Assign d r)
      | .Assign dest rval =>
        let d ← lowerPlace krate ptrSize dest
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
        for t in deadLocs do
          stmts := stmts.push (.StorageDead t)
      | .SetDiscriminant dest vid =>
        let adtId ← match dest.ty with
          | .Adt ref => pure ref.id
          | other => throw s!"SetDiscriminant on non-ADT {repr other}"
        stmts := stmts.push (.SetDiscriminant (← lowerPlace krate ptrSize dest) adtId vid)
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
      | .Unsupported tag => throw s!"unsupported LLBC statement `{tag}` in `{fd.itemMeta.name}`"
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
        let (newArgs, deadLocs, ls, nl, nb, ob, cb, ss) ←
          hoistConstOpsList krate ptrSize kind call.args locals nextExtraLocal nextExtraBb outBlocks curBbId stmts
        locals := ls
        nextExtraLocal := nl
        nextExtraBb := nb
        outBlocks := ob
        curBbId := cb
        stmts := ss
        let cargs ← newArgs.mapM fun a =>
          return PolyArgumentExpr.ByValue (← lowerOperand krate ptrSize a)
        let d ← lowerPlace krate ptrSize dest
        let nextOut := outId next kind
        let unwindOut := onUnwind.map fun u => outId u (uwKind kind)
        let (nextTgt, unwindTgt) ←
          if deadLocs.isEmpty then
            pure (nextOut, unwindOut)
          else
            let deadStmts := (deadLocs.map PolyStatement.StorageDead).toList
            let nextW := nextExtraBb
            nextExtraBb := nextExtraBb + 1
            outBlocks := outBlocks.push (nextW, {
              statements := deadStmts
              terminator := .Goto nextOut
              kind
            })
            let unwindW ← match unwindOut with
              | none => pure none
              | some uOut =>
                let uw := nextExtraBb
                nextExtraBb := nextExtraBb + 1
                outBlocks := outBlocks.push (uw, {
                  statements := deadStmts
                  terminator := .Goto uOut
                  kind := uwKind kind
                })
                pure (some uw)
            pure (nextW, unwindW)
        match call.func with
        | .Regular fp =>
          let callee ← lowerFnPtr krate ptrSize fp
          let cc := match fp.kind with
            | .Fun fid =>
              ((getFunDecl? krate fid).map (fun f => callingConv f.signature.abi)).getD .Rust
            | _ => .Rust
          pure (.Call callee cc cargs d (some nextTgt) unwindTgt)
        | .Move place =>
          let fnVal : PolyValueExpr := .Load (← lowerPlace krate ptrSize place)
          let cc := match place.ty with
            | .FnPtr abi => callingConv abi
            | _ => .Rust
          pure (.CallIndirect fnVal cc cargs d (some nextTgt) unwindTgt)
      | .Panic _ _ =>
        pure (.Intrinsic .Abort [] (.Local 0) none)
      | .Drop place fnPtr dropKind next onUnwind =>
        let nextOut := outId next kind
        match dropKind with
        | .Conditional =>
          match fnPtr.kind with
          | .Trait { kind := .BuiltinOrAuto true _ _, .. } _ => pure (.Goto nextOut)
          | _ =>
            throw s!"unsupported unelaborated Conditional drop in `{fd.itemMeta.name}` (re-extract with --precise-drops)"
        | .Precise =>
          let p ← lowerPlace krate ptrSize place
          let pt ← lowerPolyTy krate ptrSize place.ty
          let ptrTy ← internPolyTy (.RawPtr pt)
          let arg := PolyArgumentExpr.ByValue (.AddrOf p ptrTy)
          let callee ← lowerFnPtr krate ptrSize fnPtr
          let retLoc := nextExtraLocal
          nextExtraLocal := nextExtraLocal + 1
          let unitTyId ← unitPolyTy krate
          locals := locals.push (retLoc, unitTyId)
          let afterBb := nextExtraBb
          nextExtraBb := nextExtraBb + 1
          stmts := stmts.push (.StorageLive retLoc)
          outBlocks := outBlocks.push (afterBb, {
            statements := [.StorageDead retLoc]
            terminator := .Goto nextOut
            kind
          })
          let unwindOut := onUnwind.map fun u => outId u (uwKind kind)
          pure (.Call callee .Rust [arg] (.Local retLoc) (some afterBb) unwindOut)
    outBlocks := outBlocks.push (curBbId, { statements := stmts.toList, terminator := term, kind })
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
    callingConvention := callingConv fd.signature.abi
    implicitWrites := !fd.itemMeta.noWritable
    blocks := outBlocks.toList
    start := 0
    promotedLocal?
  }

/-! ## Top-Level Crate Lowering & Monomorphization Entry Points -/

private def lowerTraitDecl (krate : Crate) (ptrSize : Nat) (tr : TraitDecl) :
    LowerM PolyTraitDecl := do
  let mut curSt ← get
  let mut mSigs : List (Option PolyTraitMethodSig) := []
  for msigOpt in tr.methodSigs do
    match msigOpt with
    | none => mSigs := mSigs ++ [none]
    | some msig =>
      let act : LowerM PolyTraitMethodSig := do
        let inputs ← msig.inputs.mapM (lowerPolyTy krate ptrSize)
        let output ← lowerPolyTy krate ptrSize msig.output
        return { inputs, output, abi := callingConv msig.abi }
      match act.run curSt with
      | .ok (psig, nxtSt) =>
        curSt := nxtSt
        mSigs := mSigs ++ [some psig]
      | .error _ =>
        mSigs := mSigs ++ [none]
  set curSt
  return {
    id := tr.id
    name := tr.itemMeta.name
    methods := tr.methods
    vtableMethodSlots := tr.vtableMethodSlots
    methodSigs := mSigs
    vtableMethodMap := tr.vtableMethodMap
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
  }

private def lowerPolyGlobalDecl (krate : Crate) (ti : TargetInfo) (g : GlobalDecl) :
    LowerM PolyGlobalDecl := do
  let gty ← lowerPolyTy krate ti.ptrSize g.ty
  let al := (g.align.bind (fun a => Align.fromBytes a)).getD Align.ONE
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
    initFun?
    initTypeArgs
    initConstArgs
    initTraitRefs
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
  return {
    id := g.id
    name := g.itemMeta.name
    traitId
    numTypeVars := g.generics.numTypes
    numConstVars := g.generics.numConsts
    numTraitClauses := g.generics.numTraitClauses
    selfTy
    methods := methods.toList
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
        isPhantomPinned := td.isPhantomPinned
        ptrMetadata
        repr := td.reprOptions ti.triple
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
    let mut functions : Array PolyFunction := #[]
    let mut startFn : Option Nat := none
    for fOpt in krate.funDecls do
      let some fd := fOpt | continue
      if fd.itemMeta.name == s!"{krate.crateName}::main" && startFn.isNone then
        startFn := some fd.id
      match ← lowerFunction krate ti.ptrSize fd with
      | some pf => functions := functions.push pf
      | none => pure ()
    let oracle ← match oracleOverride? with
      | some o => pure o
      | none => buildConcreteOracle krate ti (lowerTraitRef krate ti.ptrSize)
    let st ← get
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
      globals
      vtables
      functions
      startFn
    }
  let (bundle, _) ← action.run {}
  return bundle

/-- Import a Charon `LLBC.Crate` into a `PolyBundle` and immediately verify that every
    `rustc`-fixed layout in its oracle satisfies its `ReprOptions` / `HasRepr` rules. -/
def importLlbc? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none) : Except String PolyBundle := do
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
        | .Slice e | .Ref _ e | .RawPtr e | .PtrMetadata e | .Pattern e _ => getFlag flags e
        | .Box e alloc? => getFlag flags e || (alloc?.map (getFlag flags) |>.getD false)
        | .Adt _ ts cs _ => ts.any (getFlag flags) || cs.any (constUnsup flags)
        | .TraitType _ _ ts => ts.any (getFlag flags)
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
  let mut st : LowerState := {}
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
        isPhantomPinned := td.isPhantomPinned
        ptrMetadata
        repr := td.reprOptions ti.triple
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
  for fOpt in krate.funDecls do
    let some fd := fOpt | continue
    let isLoc := fd.itemMeta.isLocal
    totalFunDecls := totalFunDecls + 1
    if isLoc then localFunDecls := localFunDecls + 1
    if fd.itemMeta.name == s!"{krate.crateName}::main" && startFn.isNone then
      startFn := some fd.id
    let isSynth := (recognizeSynth fd).isSome
    match runIsolated st (lowerFunction krate ti.ptrSize fd) with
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
    | .error err =>
      funErrors := funErrors.push { isLocal := isLoc, itemName := fd.itemMeta.name, message := err }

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
    globals
    vtables
    functions := functions.map Prod.snd
    startFn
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
          match MiniRust.Poly.completeBundleOracle? T { b with startFn := some rootId } with
          | .ok b' => some { b' with startFn := b.startFn }
          | .error _ => none)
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
