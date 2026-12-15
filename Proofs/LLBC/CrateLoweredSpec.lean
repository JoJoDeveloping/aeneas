import LLBC.Syntax
import PolyMiniRust.Syntax
import PolyMiniRust.HasRepr
import PolyMiniRust.Resolve

/-!
# Declarative `CrateLowered` Specification (`CrateLoweredSpec`)

Pure, total, declarative relational specification of LLBC-to-`PolyMiniRust` crate lowering,
importing only TCB syntax, `Resolve`, and `HasRepr` modules (zero unbounded recursion and zero
imperative hash tables).

Defines the lowering judgments:
- `PolyTyLowers`, `PolyTraitRefLowers`, `PolyConstLowers`, `PolyCalleeLowers`
- `PlaceLowers`, `OperandLowers`, `CastLowers`, `RvalueLowers`, `SwitchScrutLowers`, `CallArgsLowers`
- `AstStmtsLower`, `FunDeclLowers` (structured LLBC bodies + explicit `Abort` & harness intrinsics)
- `AdtDeclLowers`, `TraitDeclLowers`, `TraitImplLowers`, `GlobalDeclLowers`, `VTableDeclLowers`
- `OracleValid` and top-level `CrateLowered`
-/

namespace LLBC

open Specr
open MiniRust (CallingConvention BbKind IntType IntUnOp IntBinOp IntBinOpWithOverflow
  RelOp PrimPattern Target)
open MiniRust.Poly

abbrev Crate := MiniRust.LLBC.Crate

/-- Binary list lifting predicate (`Forall2 R xs ys`). -/
inductive Forall2 {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

/-! ## Section 1: Total Pure LLBC & `PolyBundle` Helpers -/

section PureHelpers

@[reducible] def getTypeDecl? (krate : Crate) (id : MiniRust.LLBC.TypeDeclId) :
    Option MiniRust.LLBC.TypeDecl :=
  (krate.typeDecls[id]?).join

@[reducible] def getFunDecl? (krate : Crate) (id : MiniRust.LLBC.FunDeclId) :
    Option MiniRust.LLBC.FunDecl :=
  (krate.funDecls[id]?).join

@[reducible] def getTraitDecl? (krate : Crate) (id : MiniRust.LLBC.TraitDeclId) :
    Option MiniRust.LLBC.TraitDecl :=
  (krate.traitDecls[id]?).join

@[reducible] def getTraitImpl? (krate : Crate) (id : MiniRust.LLBC.TraitImplId) :
    Option MiniRust.LLBC.TraitImpl :=
  (krate.traitImpls[id]?).join

@[reducible] def getGlobalDecl? (krate : Crate) (id : MiniRust.LLBC.GlobalDeclId) :
    Option MiniRust.LLBC.GlobalDecl :=
  (krate.globalDecls[id]?).join

abbrev PolyBlockMap := List (Nat × PolyBasicBlock)

def lookupBlock? (blocks : PolyBlockMap) (id : Nat) : Option PolyBasicBlock :=
  (blocks.find? (fun p => p.1 == id)).map Prod.snd

def lookupLocal? (locals : List (Nat × PolyTyId)) (id : Nat) : Option PolyTyId :=
  (locals.find? (fun p => p.1 == id)).map Prod.snd

def polyBlockStmtAtKind? (blocks : PolyBlockMap) (bb idx : Nat) (expectedKind : BbKind) :
    Option PolyStatement :=
  (lookupBlock? blocks bb).bind fun blk =>
    if blk.kind == expectedKind then blk.statements[idx]? else none

structure PolyStructuredExits where
  normal : Option Nat
  ret    : Option Nat
  abort  : Option Nat
  brk    : List Nat
  cont   : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

@[reducible] def PolyStructuredExits.empty : PolyStructuredExits :=
  { normal := none, ret := none, abort := none, brk := [], cont := [] }

@[reducible] def PolyStructuredExits.withNormal (ex : PolyStructuredExits)
    (bb : Option Nat) : PolyStructuredExits :=
  { ex with normal := bb }

@[reducible] def PolyStructuredExits.enterLoop (ex : PolyStructuredExits)
    (brkBb contBb : Nat) : PolyStructuredExits :=
  { ex with normal := some contBb, brk := brkBb :: ex.brk, cont := contBb :: ex.cont }

mutual
  def polyPlaceLocalIds : PolyPlaceExpr → List Nat
    | .Local id => [id]
    | .Global _ _ _ => []
    | .Deref operand _ => polyExprLocalIds operand
    | .Field root _ | .Downcast root _ _ => polyPlaceLocalIds root
    | .Index root idx => polyPlaceLocalIds root ++ polyExprLocalIds idx

  def polyExprLocalIds : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .Tuple elems _ => polyExprListLocalIds elems
    | .Repeat val _ _ | .Union _ val _ | .Variant _ _ val _ | .UnOp _ val => polyExprLocalIds val
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => polyPlaceLocalIds p
    | .BinOp _ l r => polyExprLocalIds l ++ polyExprLocalIds r

  def polyExprListLocalIds : List PolyValueExpr → List Nat
    | [] => []
    | e :: rest => polyExprLocalIds e ++ polyExprListLocalIds rest
end

def polyArgListLocalIds : List PolyArgumentExpr → List Nat
  | [] => []
  | .ByValue v :: rest => polyExprLocalIds v ++ polyArgListLocalIds rest
  | .InPlace p :: rest => polyPlaceLocalIds p ++ polyArgListLocalIds rest

def polyStmtListLocalIds : List PolyStatement → List Nat
  | [] => []
  | s :: rest =>
    let cur := match s with
      | .Assign d src => polyPlaceLocalIds d ++ polyExprLocalIds src
      | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => polyPlaceLocalIds p
      | .StorageLive loc | .StorageDead loc => [loc]
    cur ++ polyStmtListLocalIds rest

def polyTermLocalIds : PolyTerminator → List Nat
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => []
  | .Switch scrut _ _ | .StartUnwind scrut _ => polyExprLocalIds scrut
  | .Intrinsic _ args ret _ => polyExprListLocalIds args ++ polyPlaceLocalIds ret
  | .Call _ _ args ret _ _ => polyArgListLocalIds args ++ polyPlaceLocalIds ret
  | .CallIndirect fnVal _ args ret _ _ =>
    polyExprLocalIds fnVal ++ polyArgListLocalIds args ++ polyPlaceLocalIds ret
  | .Drop place _ _ _ _ _ packedSub? placeDeads =>
    polyPlaceLocalIds place ++
      (match packedSub? with | some (b, _, _) => polyPlaceLocalIds b | none => []) ++ placeDeads

def polyBlocksLocalIds : PolyBlockMap → List Nat
  | [] => []
  | (_, blk) :: rest =>
    polyStmtListLocalIds blk.statements ++ polyTermLocalIds blk.terminator ++ polyBlocksLocalIds rest

def integerTyToMini (ptrSize : Nat) (it : MiniRust.LLBC.IntegerTy) : IntType :=
  let signed : Signedness := match it with | .Signed _ => .Signed | .Unsigned _ => .Unsigned
  { signed, size := ⟨it.byteSize ptrSize⟩ }

def refKindToMini : MiniRust.LLBC.RefKind → Mutability
  | .Mut => .Mutable
  | .Shared => .Immutable

def astU8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
def u32IntTy : IntType := { signed := .Unsigned, size := ⟨4⟩ }
def usizeIntTy (ptrSize : Nat) : IntType := { signed := .Unsigned, size := ⟨ptrSize⟩ }

@[reducible] def uwKind : BbKind → BbKind
  | .Regular => .Cleanup
  | _ => .Terminate

def lowerAbiToCallingConv? (abi : String) (allowRustCall : Bool := false) :
    Option CallingConvention :=
  match abi with
  | "Rust" => some .Rust
  | "RustCall" => if allowRustCall then some .Rust else none
  | "C" => some .C
  | _ => none

def isMarkerTraitIdPure (krate : Crate) (tid : MiniRust.LLBC.TraitDeclId) (langName : String) : Bool :=
  match getTraitDecl? krate tid with
  | some td => td.itemMeta.langItem == some langName
  | none => false

def isFnTraitDeclPure (krate : Crate) (tid : MiniRust.LLBC.TraitDeclId) : Bool :=
  isMarkerTraitIdPure krate tid "Fn" ||
  isMarkerTraitIdPure krate tid "FnMut" ||
  isMarkerTraitIdPure krate tid "FnOnce"

def isFnTraitFunDeclPure (krate : Crate) (fd : MiniRust.LLBC.FunDecl) : Bool :=
  fd.isVTableShim || (fd.traitDeclId?.map (isFnTraitDeclPure krate) |>.getD false)

def isFnTraitVTableFnPtrPure (krate : Crate) (recvTy? : Option MiniRust.LLBC.Ty) : Bool :=
  match recvTy? with
  | some (.Ref (.DynTrait (some tid) _ _ _) _)
  | some (.RawPtr (.DynTrait (some tid) _ _ _) _) => isFnTraitDeclPure krate tid
  | _ => false

def isBoxTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "OwnedBox"
def isNonNullTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "NonNull"
def isDynMetadataTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "DynMetadata"
def isPhantomDataTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "PhantomData"
def isGlobalAllocTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "GlobalAlloc"
def isUnsafeCellTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "UnsafeCell"
def isUnsafePinnedTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool := td.itemMeta.langItem == some "UnsafePinned"
def isUnsafeWrapperTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  isUnsafeCellTypeDecl td || isUnsafePinnedTypeDecl td

def isPhantomPinnedTypeDecl (td : MiniRust.LLBC.TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomPinned" ||
  (!td.itemMeta.isLocal && td.itemMeta.diagnosticItem? == some "PhantomPinned" &&
    td.itemMeta.name == "core::marker::PhantomPinned")

def effectiveTypeDeclGenericsPure (td : MiniRust.LLBC.TypeDecl)
    (g : MiniRust.LLBC.GenericArgs) : MiniRust.LLBC.GenericArgs :=
  if !g.types.isEmpty || !g.constGenerics.isEmpty || !g.traitRefs.isEmpty ||
      td.generics.numTypes > 0 || td.generics.numConsts > 0 then g
  else td.instantiatedGenerics?.getD g

def effRefGenericsPure (krate : Crate) (ref : MiniRust.LLBC.TypeDeclRef) :
    MiniRust.LLBC.GenericArgs :=
  match getTypeDecl? krate ref.id with
  | some td => effectiveTypeDeclGenericsPure td ref.generics
  | none => ref.generics

def isNonNullRef (krate : Crate) (ref : MiniRust.LLBC.TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map isNonNullTypeDecl |>.getD false) &&
    (effRefGenericsPure krate ref).types.head?.isSome

def isNonNullTy (krate : Crate) : MiniRust.LLBC.Ty → Bool
  | .Adt ref => isNonNullRef krate ref
  | _ => false

def isDynMetadataRef (krate : Crate) (ref : MiniRust.LLBC.TypeDeclRef) : Bool :=
  ((getTypeDecl? krate ref.id).map isDynMetadataTypeDecl |>.getD false) &&
    (effRefGenericsPure krate ref).types.head?.isSome

def isDynMetadataTy (krate : Crate) : MiniRust.LLBC.Ty → Bool
  | .Adt ref => isDynMetadataRef krate ref
  | _ => false

def isLoweredBoxRef (krate : Crate) (ref : MiniRust.LLBC.TypeDeclRef) : Bool :=
  let isBox := ref.builtin == some .Box ||
    ((getTypeDecl? krate ref.id).map isBoxTypeDecl |>.getD false)
  isBox && (effRefGenericsPure krate ref).types.head?.isSome

def isLoweredBoxTy (krate : Crate) : MiniRust.LLBC.Ty → Bool
  | .Adt ref => isLoweredBoxRef krate ref
  | _ => false

def unwrapPatternTy : MiniRust.LLBC.Ty → MiniRust.LLBC.Ty
  | .Pattern inner _ => unwrapPatternTy inner
  | t => t

def derefPointeeTy? (krate : Crate) : MiniRust.LLBC.Ty → Option MiniRust.LLBC.Ty
  | .Ref pt _ | .RawPtr pt _ => some pt
  | .Pattern inner _ => derefPointeeTy? krate inner
  | ty@(.Adt ref) =>
    if isLoweredBoxTy krate ty || isNonNullTy krate ty then
      (effRefGenericsPure krate ref).types.head?
    else none
  | _ => none

def operandTy : MiniRust.LLBC.Operand → MiniRust.LLBC.Ty
  | .Copy p | .Move p => p.ty
  | .Const c => c.ty

def isLeafPtrTy (krate : Crate) : MiniRust.LLBC.Ty → Bool
  | .Ref _ _ | .RawPtr _ _ => true
  | .Pattern inner _ => isLeafPtrTy krate inner
  | ty@(.Adt _) => isLoweredBoxTy krate ty || isNonNullTy krate ty
  | _ => false

def needsRawPtrWrap (krate : Crate) : MiniRust.LLBC.Ty → Bool
  | .Ref _ _ | .RawPtr _ _ => false
  | ty@(.Adt _) => !isLoweredBoxTy krate ty
  | _ => true

def vtablePointeeTraitId? (krate : Crate) : MiniRust.LLBC.Ty → Option MiniRust.LLBC.TraitDeclId
  | .Adt ref => (getTypeDecl? krate ref.id).bind (·.vtableTraitId)
  | _ => none

def substTyTotal (env : MiniRust.LLBC.GenericArgs) (ty : MiniRust.LLBC.Ty)
    (fuel : Nat := 32) : MiniRust.LLBC.Ty :=
  match fuel with
  | 0 => ty
  | fuel' + 1 =>
    match ty with
    | .Scalar s => .Scalar s
    | .Array e l => .Array (substTyTotal env e fuel') l
    | .Slice e => .Slice (substTyTotal env e fuel')
    | .Adt r =>
      .Adt { r with generics := { r.generics with types := r.generics.types.map (substTyTotal env · fuel') } }
    | .Ref p k => .Ref (substTyTotal env p fuel') k
    | .RawPtr p k => .RawPtr (substTyTotal env p fuel') k
    | .FnDef fp => .FnDef fp
    | .FnPtr abi r v ins out? br =>
      .FnPtr abi (r.map (substTyTotal env · fuel')) v
        (ins.map (substTyTotal env · fuel')) (out?.map (substTyTotal env · fuel')) br
    | .DynTrait tid assocs cs aargs => .DynTrait tid assocs cs aargs
    | .Pattern b p => .Pattern (substTyTotal env b fuel') p
    | .Never => .Never
    | .TypeVar v => if v.depth == 0 then (env.types[v.id]?).getD (.TypeVar v) else .TypeVar v
    | .TraitType tr aid g =>
      .TraitType tr aid { g with types := g.types.map (substTyTotal env · fuel') }
    | .PtrMetadata p => .PtrMetadata (substTyTotal env p fuel')
    | .Error m => .Error m
termination_by structural fuel

/-- Total De Bruijn depth-unshifting (`depth > 0 ↦ depth - 1`) for `TraitDecl.impliedClauses`. -/
mutual
  def unshiftTyAux (t : MiniRust.LLBC.Ty) (fuel : Nat) : MiniRust.LLBC.Ty :=
    match fuel with
    | 0 => t
    | fuel' + 1 =>
      match t with
      | .Scalar s => .Scalar s
      | .Array e l => .Array (unshiftTyAux e fuel') (unshiftConstAux l fuel')
      | .Slice e => .Slice (unshiftTyAux e fuel')
      | .Adt r => .Adt { r with generics := unshiftGenericArgsAux r.generics fuel' }
      | .Ref p k => .Ref (unshiftTyAux p fuel') k
      | .RawPtr p k => .RawPtr (unshiftTyAux p fuel') k
      | .FnDef fp => .FnDef (unshiftFnPtrAux fp fuel')
      | .FnPtr abi r v ins out? br =>
        .FnPtr abi (r.map (unshiftTyAux · fuel')) v
          (ins.map (unshiftTyAux · fuel')) (out?.map (unshiftTyAux · fuel')) br
      | .DynTrait tid assocs cs aargs =>
        .DynTrait tid (assocs.map fun (tr, a, sp, y?) => (tr, a, sp, y?.map (unshiftTyAux · fuel'))) cs
          (aargs.map fun p? => p?.map fun (ts, ks) =>
            (ts.map (unshiftTyAux · fuel'), ks.map (unshiftConstAux · fuel')))
      | .Pattern b p => .Pattern (unshiftTyAux b fuel') (unshiftPatternAux p fuel')
      | .Never => .Never
      | .TypeVar v => .TypeVar v.unshift
      | .TraitType tr aid g =>
        .TraitType (unshiftTraitRefAux tr fuel') aid (unshiftGenericArgsAux g fuel')
      | .PtrMetadata p => .PtrMetadata (unshiftTyAux p fuel')
      | .Error m => .Error m
  termination_by structural fuel

  def unshiftGenericArgsAux (g : MiniRust.LLBC.GenericArgs) (fuel : Nat) :
      MiniRust.LLBC.GenericArgs :=
    match fuel with
    | 0 => g
    | fuel' + 1 =>
      { types := g.types.map (unshiftTyAux · fuel')
        constGenerics := g.constGenerics.map (unshiftConstAux · fuel')
        traitRefs := g.traitRefs.map (unshiftTraitRefAux · fuel') }
  termination_by structural fuel

  def unshiftPatternAux (p : MiniRust.LLBC.TypePattern) (fuel : Nat) :
      MiniRust.LLBC.TypePattern :=
    match fuel with
    | 0 => p
    | fuel' + 1 =>
      match p with
      | .NotNull => .NotNull
      | .Range lo hi => .Range (lo.map (unshiftConstAux · fuel')) (hi.map (unshiftConstAux · fuel'))
      | .OrPattern ps => .OrPattern (ps.map (unshiftPatternAux · fuel'))
      | .Other tag => .Other tag
  termination_by structural fuel

  def unshiftTraitRefAux (tr : MiniRust.LLBC.TraitRef) (fuel : Nat) :
      MiniRust.LLBC.TraitRef :=
    match fuel with
    | 0 => tr
    | fuel' + 1 =>
      let k := match tr.kind with
        | .TraitImpl r => .TraitImpl { r with generics := unshiftGenericArgsAux r.generics fuel' }
        | .Clause v => .Clause v.unshift
        | .ParentClause b cid => .ParentClause (unshiftTraitRefAux b fuel') cid
        | .ItemClause b aid cid g =>
          .ItemClause (unshiftTraitRefAux b fuel') aid cid (unshiftGenericArgsAux g fuel')
        | .SelfId => .SelfId
        | .BuiltinOrAuto b ps ts c =>
          .BuiltinOrAuto b (ps.map (unshiftTraitRefAux · fuel'))
            (ts.map fun (aid, ty) => (aid, unshiftTyAux ty fuel')) c
        | .Dyn => .Dyn
        | .Unknown m => .Unknown m
      { tr with kind := k, traitGenerics := unshiftGenericArgsAux tr.traitGenerics fuel' }
  termination_by structural fuel

  def unshiftFnPtrAux (fp : MiniRust.LLBC.FnPtr) (fuel : Nat) : MiniRust.LLBC.FnPtr :=
    match fuel with
    | 0 => fp
    | fuel' + 1 =>
      let k := match fp.kind with
        | .Fun fid => .Fun fid
        | .Trait tr mid => .Trait (unshiftTraitRefAux tr fuel') mid
        | .Builtin b => .Builtin b
      { kind := k, generics := unshiftGenericArgsAux fp.generics fuel' }
  termination_by structural fuel

  def unshiftConstAux (c : MiniRust.LLBC.ConstExpr) (fuel : Nat) : MiniRust.LLBC.ConstExpr :=
    match fuel with
    | 0 => c
    | fuel' + 1 =>
      let k := match c.kind with
        | .FnDef fp => .FnDef (unshiftFnPtrAux fp fuel')
        | .FnPtr fp => .FnPtr (unshiftFnPtrAux fp fuel')
        | .Var v => .Var v.unshift
        | .Global id g => .Global id (unshiftGenericArgsAux g fuel')
        | .SizeOf ty => .SizeOf (unshiftTyAux ty fuel')
        | .AlignOf ty => .AlignOf (unshiftTyAux ty fuel')
        | .OffsetOf r v f =>
          .OffsetOf { r with generics := unshiftGenericArgsAux r.generics fuel' } v f
        | .Discriminant r v =>
          .Discriminant { r with generics := unshiftGenericArgsAux r.generics fuel' } v
        | .RefGlobal id g => .RefGlobal id (unshiftGenericArgsAux g fuel')
        | .VTableRef tr => .VTableRef (unshiftTraitRefAux tr fuel')
        | .Adt vid fs => .Adt vid (fs.map (unshiftConstAux · fuel'))
        | .Repeat v cnt => .Repeat (unshiftConstAux v fuel') (unshiftConstAux cnt fuel')
        | .Call fp args => .Call (unshiftFnPtrAux fp fuel') (args.map (unshiftConstAux · fuel'))
        | .TraitConst tr cid => .TraitConst (unshiftTraitRefAux tr fuel') cid
        | .Cast inner => .Cast (unshiftConstAux inner fuel')
        | .TypeId ty => .TypeId (unshiftTyAux ty fuel')
        | other => other
      { kind := k, ty := unshiftTyAux c.ty fuel' }
  termination_by structural fuel
end

def unshiftTyTotal (t : MiniRust.LLBC.Ty) : MiniRust.LLBC.Ty := unshiftTyAux t 32
def unshiftConstTotal (c : MiniRust.LLBC.ConstExpr) : MiniRust.LLBC.ConstExpr := unshiftConstAux c 32

def pointeeVTableTraitId? (krate : Crate) (pt : MiniRust.LLBC.Ty) (fuel : Nat := 32) :
    Option MiniRust.LLBC.TraitDeclId :=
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
        | .InheritFrom inner => pointeeVTableTraitId? krate (substTyTotal ref.generics inner) fuel'
        | _ => none
      | none => none
    | _ => none

def tyDefinitelyNoRetag (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 12) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar _ | .FnDef _ | .FnPtr _ _ _ _ _ _ | .RawPtr _ _ | .Never | .PtrMetadata _ => true
    | .Array e _ | .Slice e | .Pattern e _ => tyDefinitelyNoRetag krate e fuel'
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else if ref.builtin == some .Box then false
      else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
        ref.generics.types.all (tyDefinitelyNoRetag krate · fuel')
      else match getTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if isBoxTypeDecl td then false
          else if isPhantomDataTypeDecl td || isNonNullTypeDecl td || isDynMetadataTypeDecl td then true
          else if isUnsafeWrapperTypeDecl td then
            match (effectiveTypeDeclGenericsPure td ref.generics).types.head? with
            | some inner => tyDefinitelyNoRetag krate inner fuel'
            | none => false
          else match td.kind with
            | .Struct fs => fs.all fun f => tyDefinitelyNoRetag krate (substTyTotal ref.generics f.ty) fuel'
            | .Enum vs => vs.all fun v => v.fields.all fun f => tyDefinitelyNoRetag krate (substTyTotal ref.generics f.ty) fuel'
            | .Union _ => true
            | .Alias inner => tyDefinitelyNoRetag krate (substTyTotal ref.generics inner) fuel'
            | .Opaque | .Error _ => false
    | _ => false
termination_by structural fuel

def rvalueNeedsRetag : MiniRust.LLBC.Rvalue → Bool
  | .Use _ b => b
  | .UnaryOp (.Cast (.Transmute _)) _
  | .UnaryOp (.Cast (.Unsize ..)) _
  | .UnaryOp (.Cast (.Concretize ..)) _
  | .UnaryOp (.Cast (.Other "Subtype")) _
  | .Aggregate ..
  | .Repeat .. => true
  | _ => false

def unwrapConstCast (c : MiniRust.LLBC.ConstExpr) (fuel : Nat := 16) : MiniRust.LLBC.ConstExpr :=
  match fuel with
  | 0 => c
  | fuel' + 1 => match c with | { kind := .Cast inner, .. } => unwrapConstCast inner fuel' | _ => c

def constNatVal? (c : MiniRust.LLBC.ConstExpr) : Option Nat :=
  match (unwrapConstCast c).kind with
  | .Integer iv => if iv.value ≥ 0 then some iv.value.toNat else none
  | _ => none

def operandNatVal? : MiniRust.LLBC.Operand → Option Nat
  | .Const c => constNatVal? c
  | _ => none

def constSwitchInt? (krate : Crate) (c : MiniRust.LLBC.ConstExpr) : Option Int :=
  match c.kind with
  | .Integer iv => some iv.value
  | .Bool b => some (if b then 1 else 0)
  | .Char ch => some ch.val.toNat
  | .Discriminant tref vid =>
    match getTypeDecl? krate tref.id with
    | some td => match td.kind with | .Enum vs => (vs[vid]?).map (·.discriminant.value) | _ => none
    | none => none
  | _ => none

def tyIsKnownUnsizedPure (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 16) : Bool :=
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
          | .Alias inner => tyIsKnownUnsizedPure krate (substTyTotal ref.generics inner) fuel'
          | _ =>
            match td.ptrMetadata with
            | .None => false
            | .Length | .VTable _ => true
            | .InheritFrom inner => tyIsKnownUnsizedPure krate (substTyTotal ref.generics inner) fuel'
        | none => false
    | _ => false

def rawReprOptionsPure (td : MiniRust.LLBC.TypeDecl) (triple : String) :
    MiniRust.LLBC.RawReprOptions :=
  match td.layouts.find? (fun p => p.1 == triple) with
  | some (_, lay) => lay.repr
  | none =>
    match td.layouts.head? with
    | some (_, lay) => lay.repr
    | none =>
      match td.monoLayouts.head? with
      | some (_, ls) => (ls.head?.map (fun p => p.2.repr)).getD {}
      | none => {}

def reprOptionsPure (td : MiniRust.LLBC.TypeDecl) (triple : String) (ptrSize : Nat) :
    ReprOptions :=
  let raw := rawReprOptionsPure td triple
  { reprAlgo := match raw.reprAlgo with | .Rust => .Rust | .C => .C | .Simd => .Simd
    alignModif := raw.alignModif.map fun m => match m with | .Align n => .Align n | .Pack n => .Pack n
    transparent := raw.transparent
    explicitDiscrType := raw.explicitDiscrType.map (integerTyToMini ptrSize) }

def adtPackAlignAny? (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 16) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match unwrapPatternTy ty with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => adtPackAlignAny? krate (substTyTotal ref.generics inner) fuel'
        | _ =>
          let fromLays := td.layouts.findSome? fun (_, l) =>
            match l.repr.alignModif with | some (.Pack n) => some n | _ => none
          fromLays <|> td.monoLayouts.findSome? fun (_, ls) =>
            ls.findSome? fun (_, l) =>
              match l.repr.alignModif with | some (.Pack n) => some n | _ => none
      | none => none
    | _ => none

def placePackedMinAlignAny? (krate : Crate) (p : MiniRust.LLBC.Place) (fuel : Nat := 64) :
    Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p.kind with
    | .Local _ | .Global _ _ => none
    | .Projection base elem =>
      match elem with
      | .Deref => none
      | .Field _ _ =>
        match placePackedMinAlignAny? krate base fuel', adtPackAlignAny? krate base.ty with
        | some a, some b => some (Nat.min a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none
      | .Index _ _ | .Subslice _ _ _ | .Offset _ _ | .PtrMetadata =>
        placePackedMinAlignAny? krate base fuel'

def packedSubsliceInfoAny? (krate : Crate) (p : MiniRust.LLBC.Place) :
    Option (MiniRust.LLBC.Place × Nat × Nat) :=
  match p.kind with
  | .Projection base (.Subslice fromOp _ _) =>
    if (placePackedMinAlignAny? krate base).isSome then
      match unwrapPatternTy p.ty with
      | .Array _ lenConst =>
        match operandNatVal? fromOp, constNatVal? lenConst with
        | some fromIdx, some count => some (base, fromIdx, count)
        | _, _ => none
      | _ => none
    else none
  | _ => none

def sortDedupNatsPure (xs : List Nat) : List Nat :=
  let rec insertSorted (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSorted x ys
  xs.foldl (fun acc x => insertSorted x acc) []

def dynTraitMarkersPure (krate : Crate)
    (clauseTids : List MiniRust.LLBC.TraitDeclId) : Bool × Bool × Bool :=
  let rec enqueueUnique (seen q : List MiniRust.LLBC.TraitDeclId) :
      List MiniRust.LLBC.TraitDeclId →
      List MiniRust.LLBC.TraitDeclId × List MiniRust.LLBC.TraitDeclId
    | [] => (seen, q)
    | cid :: rest =>
      if seen.contains cid then enqueueUnique seen q rest
      else enqueueUnique (cid :: seen) (cid :: q) rest
  let (seen0, q0) := enqueueUnique [] [] clauseTids
  let maxSteps := krate.traitDecls.size + clauseTids.length + 1
  let rec go : Nat → List MiniRust.LLBC.TraitDeclId → List MiniRust.LLBC.TraitDeclId →
      Bool → Bool → Bool → Bool × Bool × Bool
    | 0, _, _, isF, isU, isUU => (isF, isU, isUU)
    | _ + 1, _, [], isF, isU, isUU => (isF, isU, isUU)
    | fuel' + 1, seen, cid :: rest, isF, isU, isUU =>
      match getTraitDecl? krate cid with
      | none => go fuel' seen rest isF isU isUU
      | some td =>
        let isF' := isF || td.itemMeta.langItem == some "Freeze"
        let isU' := isU || td.itemMeta.langItem == some "Unpin"
        let isUU' := isUU || td.itemMeta.langItem == some "UnsafeUnpin"
        let (seen', q') := enqueueUnique seen rest (td.impliedSelfClauses.map Prod.snd)
        go fuel' seen' q' isF' isU' isUU'
  go maxSteps seen0 q0 false false false

def insertRangeSortedPure (r : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [r]
  | x :: xs =>
    if r.1 < x.1 || (r.1 == x.1 && r.2 ≤ x.2) then r :: x :: xs
    else x :: insertRangeSortedPure r xs

def collectValidIntRangesPure (minV maxV : Int) (pat : MiniRust.LLBC.TypePattern)
    (fuel : Nat := 32) : Option (List (Int × Int)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match pat with
    | .Range lo hi => do
      let l ← match lo with
        | none => some minV
        | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
      let h ← match hi with
        | none => some maxV
        | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
      return [(l, h)]
    | .OrPattern ps =>
      ps.foldlM (fun acc p => do
        let r ← collectValidIntRangesPure minV maxV p fuel'
        return acc ++ r) []
    | _ => none
termination_by structural fuel

def scanPatternRangesPure (maxV upper cur : Int) (niches : List (Int × Int)) :
    List (Int × Int) → List (Int × Int)
  | [] => niches ++ [(cur, upper)]
  | (lo, hi) :: rest =>
    let niches' := if lo > cur then niches ++ [(cur, lo)] else niches
    if hi ≥ maxV then niches'
    else
      let cur' := if hi + 1 > cur then hi + 1 else cur
      scanPatternRangesPure maxV upper cur' niches' rest

def computePrimPatternPure (ptrSize : Nat) (base : MiniRust.LLBC.Ty)
    (pat : MiniRust.LLBC.TypePattern) : Option (Option PrimPattern) :=
  match pat with
  | .NotNull =>
    match base with
    | .Ref _ _ | .RawPtr _ _ | .FnPtr _ _ _ _ _ _ => some (some .PatternedPtrNonNull)
    | _ => none
  | .Range _ _ | .OrPattern _ =>
    match base with
    | .Scalar (.Integer it) =>
      let bits := it.byteSize ptrSize * 8
      let (minV, maxV) : Int × Int := match it with
        | .Unsigned _ => (0, (2 ^ bits : Nat) - 1)
        | .Signed _ => (-((2 ^ (bits - 1) : Nat) : Int), ((2 ^ (bits - 1) : Nat) : Int) - 1)
      match collectValidIntRangesPure minV maxV pat with
      | none => none
      | some raw =>
        let clamped := raw.filter fun (lo, hi) => lo ≤ hi && hi ≥ minV && lo ≤ maxV
        let sorted := clamped.foldr insertRangeSortedPure []
        let niches := scanPatternRangesPure maxV (maxV + 1) minV [] sorted
        if niches.isEmpty then some none else some (some (.PatternedInt niches))
    | .Scalar .Char =>
      let minV : Int := 0
      let maxV : Int := 0x10FFFF
      match collectValidIntRangesPure minV maxV pat with
      | none => none
      | some raw =>
        let clamped := raw.filter fun (lo, hi) => lo ≤ hi && hi ≥ minV && lo ≤ maxV
        let sorted := clamped.foldr insertRangeSortedPure []
        let excl := scanPatternRangesPure maxV 0x110000 minV [] sorted
        let charBaseNiches : List (Int × Int) := [(0xD800, 0xE000), (0x110000, 0x100000000)]
        let niches := mergeIntervals (excl ++ charBaseNiches)
        if niches == charBaseNiches then some none else some (some (.PatternedInt niches))
    | _ => none
  | .Other _ => none

def isProvablyBitwiseCloneTyPure (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Scalar (.Integer _) | .Scalar .Bool | .Scalar .Char
    | .Ref _ .Shared | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _ _ _ _ | .Never | .PtrMetadata _ => true
    | .Pattern base _ | .Array base _ => isProvablyBitwiseCloneTyPure krate base fuel'
    | .TraitType tr assocId gatArgs =>
      match tr.kind with
      | .TraitImpl implRef =>
        match getTraitImpl? krate implRef.id with
        | some timpl =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocTy) =>
            let combined : MiniRust.LLBC.GenericArgs := {
              types := implRef.generics.types ++ gatArgs.types
              constGenerics := implRef.generics.constGenerics ++ gatArgs.constGenerics
              traitRefs := implRef.generics.traitRefs ++ gatArgs.traitRefs
            }
            isProvablyBitwiseCloneTyPure krate (substTyTotal combined assocTy) fuel'
          | none => false
        | none => false
      | .BuiltinOrAuto _ _ assocTypes _ =>
        match assocTypes.find? (fun p => p.1 == assocId) with
        | some (_, assocTy) => isProvablyBitwiseCloneTyPure krate assocTy fuel'
        | none => false
      | _ => false
    | .Adt ref =>
      match ref.builtin with
      | some (.Tuple _) => ref.generics.types.all (isProvablyBitwiseCloneTyPure krate · fuel')
      | some _ => false
      | none =>
        match getTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if isNonNullTypeDecl td || isDynMetadataTypeDecl td || isPhantomDataTypeDecl td then true
          else if td.isClosure then
            match td.kind with
            | .Struct fs => fs.all fun f => isProvablyBitwiseCloneTyPure krate (substTyTotal ref.generics f.ty) fuel'
            | _ => false
          else false
    | _ => false
termination_by structural fuel

def isStdGlobalAllocTyPure (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => isStdGlobalAllocTyPure krate (substTyTotal ref.generics inner) fuel'
        | _ => isGlobalAllocTypeDecl td
      | none => false
    | .TraitType tr assocId gatArgs =>
      match tr.kind with
      | .TraitImpl implRef =>
        match getTraitImpl? krate implRef.id with
        | some timpl =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocTy) =>
            let combined : MiniRust.LLBC.GenericArgs := {
              types := implRef.generics.types ++ gatArgs.types
              constGenerics := implRef.generics.constGenerics ++ gatArgs.constGenerics
              traitRefs := implRef.generics.traitRefs ++ gatArgs.traitRefs
            }
            isStdGlobalAllocTyPure krate (substTyTotal combined assocTy) fuel'
          | none => false
        | none => false
      | .BuiltinOrAuto _ _ assocTypes _ =>
        match assocTypes.find? (fun p => p.1 == assocId) with
        | some (_, assocTy) => isStdGlobalAllocTyPure krate assocTy fuel'
        | none => false
      | _ => false
    | _ => false
termination_by structural fuel

def isUnitPolyTy (krate : Crate) (bundle : PolyBundle) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.FnDef _) => true
  | some (.Adt 0 [] [] []) =>
    match getTypeDecl? krate 0 with
    | some td =>
      match td.kind with
      | .Struct [] =>
        td.generics.numTypes == 0 && td.generics.numConsts == 0 &&
        (td.itemMeta.isBuiltinTuple || td.itemMeta.name == "()" ||
          (!td.itemMeta.isLocal && td.itemMeta.shortName == "Tuple0")) &&
        !isBoxTypeDecl td && !isUnsafeWrapperTypeDecl td
      | _ => false
    | none => false
  | _ => false

def isEnumPlaceTy (krate : Crate) (ty : MiniRust.LLBC.Ty) : Bool :=
  match ty with
  | .Adt ref =>
    match getTypeDecl? krate ref.id with
    | some td => match td.kind with | .Enum _ => true | _ => false
    | none => false
  | _ => false

def isNoopDestructFnPtr (fp : MiniRust.LLBC.FnPtr) : Bool :=
  match fp.kind with
  | .Trait { kind := .BuiltinOrAuto true _ _ _, .. } _ => true
  | _ => false

def normalizeTopAdtOrScalar (krate : Crate) (ty : MiniRust.LLBC.Ty) (fuel : Nat := 16) :
    MiniRust.LLBC.Ty :=
  match fuel with
  | 0 => ty
  | fuel' + 1 =>
    match ty with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => normalizeTopAdtOrScalar krate (substTyTotal ref.generics inner) fuel'
        | _ => ty
      | none => ty
    | _ => ty

end PureHelpers

/-! ## Section 2: Declarative Type, TraitRef, Constant, & Callee Lowering -/

section CoreLoweringRelations

mutual
  /-- Declarative lowering of `MiniRust.LLBC.Ty` to `PolyTyId` in `bundle.polyTypes`. -/
  inductive PolyTyLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.Ty → PolyTyId → Prop where
    | scalarInt (it : MiniRust.LLBC.IntegerTy) (id : PolyTyId) (isPtr : Bool) :
        bundle.polyTypes[id]? = some (.Int (integerTyToMini ptrSize it) isPtr) →
        PolyTyLowers krate ptrSize bundle (.Scalar (.Integer it)) id
    | scalarBool (id : PolyTyId) :
        bundle.polyTypes[id]? = some .Bool →
        PolyTyLowers krate ptrSize bundle (.Scalar .Bool) id
    | scalarChar (id : PolyTyId) :
        bundle.polyTypes[id]? = some .Char →
        PolyTyLowers krate ptrSize bundle (.Scalar .Char) id
    | scalarFloat (nm : String) (id : PolyTyId) (msg : String) :
        bundle.polyTypes[id]? = some (.Unsupported msg) →
        PolyTyLowers krate ptrSize bundle (.Scalar (.Float nm)) id
    | array (elem : MiniRust.LLBC.Ty) (len : MiniRust.LLBC.ConstExpr)
        (id eId : PolyTyId) (c : PolyConst) :
        bundle.polyTypes[id]? = some (.Array eId c) →
        PolyTyLowers krate ptrSize bundle elem eId →
        PolyConstLowers krate ptrSize bundle len c →
        PolyTyLowers krate ptrSize bundle (.Array elem len) id
    | slice (elem : MiniRust.LLBC.Ty) (id eId : PolyTyId) :
        bundle.polyTypes[id]? = some (.Slice eId) →
        PolyTyLowers krate ptrSize bundle elem eId →
        PolyTyLowers krate ptrSize bundle (.Slice elem) id
    | refVTable (pointee : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind)
        (id : PolyTyId) (vtTid : Nat) :
        vtablePointeeTraitId? krate pointee = some vtTid →
        bundle.polyTypes[id]? = some (.VTablePtr vtTid) →
        PolyTyLowers krate ptrSize bundle (.Ref pointee rk) id
    | ref (pointee : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind) (id pId : PolyTyId) :
        vtablePointeeTraitId? krate pointee = none →
        bundle.polyTypes[id]? = some (.Ref (refKindToMini rk) pId) →
        PolyTyLowers krate ptrSize bundle pointee pId →
        PolyTyLowers krate ptrSize bundle (.Ref pointee rk) id
    | rawPtrVTable (pointee : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind)
        (id : PolyTyId) (vtTid : Nat) :
        vtablePointeeTraitId? krate pointee = some vtTid →
        bundle.polyTypes[id]? = some (.VTablePtr vtTid) →
        PolyTyLowers krate ptrSize bundle (.RawPtr pointee rk) id
    | rawPtr (pointee : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind)
        (id pId : PolyTyId) (mutbl : Mutability) :
        vtablePointeeTraitId? krate pointee = none →
        bundle.polyTypes[id]? = some (.RawPtr mutbl pId) →
        PolyTyLowers krate ptrSize bundle pointee pId →
        PolyTyLowers krate ptrSize bundle (.RawPtr pointee rk) id
    | fnDefBuiltin (b : MiniRust.LLBC.BuiltinFunId) (g : MiniRust.LLBC.GenericArgs)
        (id : PolyTyId) :
        bundle.polyTypes[id]? = some (.FnDef none) →
        PolyTyLowers krate ptrSize bundle (.FnDef { kind := .Builtin b, generics := g }) id
    | fnDefCallee (fp : MiniRust.LLBC.FnPtr) (id : PolyTyId) (callee : PolyCallee) :
        bundle.polyTypes[id]? = some (.FnDef (some callee)) →
        PolyCalleeLowers krate ptrSize bundle fp callee →
        PolyTyLowers krate ptrSize bundle (.FnDef fp) id
    | fnPtr (abi : String) (recvTy? : Option MiniRust.LLBC.Ty)
        (inputs : List MiniRust.LLBC.Ty) (output? : Option MiniRust.LLBC.Ty)
        (br : Nat) (id : PolyTyId) (inIds : List PolyTyId) (outId? : Option PolyTyId) :
        (abi == "Rust" || abi == "C" ||
          (abi == "RustCall" && isFnTraitVTableFnPtrPure krate recvTy?)) = true →
        bundle.polyTypes[id]? = some (.FnPtr abi inIds outId? br) →
        PolyTyListLowers krate ptrSize bundle inputs inIds →
        PolyOptTyLowers krate ptrSize bundle output? outId? →
        PolyTyLowers krate ptrSize bundle (.FnPtr abi recvTy? false inputs output? br) id
    | fnPtrUnsupported (abi : String) (recvTy? : Option MiniRust.LLBC.Ty) (isVar : Bool)
        (inputs : List MiniRust.LLBC.Ty) (output? : Option MiniRust.LLBC.Ty)
        (br : Nat) (id : PolyTyId) (msg : String) :
        (isVar || !(abi == "Rust" || abi == "C" ||
          (abi == "RustCall" && isFnTraitVTableFnPtrPure krate recvTy?))) = true →
        bundle.polyTypes[id]? = some (.Unsupported msg) →
        PolyTyLowers krate ptrSize bundle (.FnPtr abi recvTy? isVar inputs output? br) id
    | never (id : PolyTyId) :
        bundle.polyTypes[id]? = some .Never →
        PolyTyLowers krate ptrSize bundle .Never id
    | dynTraitNone (assocs : List (Nat × Nat × List Nat × Option MiniRust.LLBC.Ty))
        (clauseTids : List Nat)
        (aargs : List (Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr)))
        (id : PolyTyId) (msg : String) :
        bundle.polyTypes[id]? = some (.Unsupported msg) →
        PolyTyLowers krate ptrSize bundle (.DynTrait none assocs clauseTids aargs) id
    | dynTrait (tid : Nat) (assocs : List (Nat × Nat × List Nat × Option MiniRust.LLBC.Ty))
        (clauseTids : List Nat)
        (aargs : List (Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr)))
        (id : PolyTyId) (passocs : List (Nat × Nat × List Nat × Option PolyTyId))
        (isF rawU rawUU : Bool)
        (paargs : List (Option (List PolyTyId × List PolyConst))) :
        dynTraitMarkersPure krate clauseTids = (isF, rawU, rawUU) →
        bundle.polyTypes[id]? = some (.DynTrait tid passocs isF (rawU && rawUU)
          paargs rawU rawUU (sortDedupNatsPure clauseTids)) →
        PolyDynAssocsLower krate ptrSize bundle assocs passocs →
        PolyDynAssocArgsLower krate ptrSize bundle aargs paargs →
        PolyTyLowers krate ptrSize bundle (.DynTrait (some tid) assocs clauseTids aargs) id
    | ptrMetadata (pointee : MiniRust.LLBC.Ty) (id pId : PolyTyId) :
        bundle.polyTypes[id]? = some (.PtrMetadata pId) →
        PolyTyLowers krate ptrSize bundle pointee pId →
        PolyTyLowers krate ptrSize bundle (.PtrMetadata pointee) id
    | pattern (base : MiniRust.LLBC.Ty) (pat : MiniRust.LLBC.TypePattern)
        (id bId : PolyTyId) (expPat : Option PrimPattern) :
        computePrimPatternPure ptrSize base pat = some expPat →
        bundle.polyTypes[id]? = some (.Pattern bId expPat) →
        PolyTyLowers krate ptrSize bundle base bId →
        PolyTyLowers krate ptrSize bundle (.Pattern base pat) id
    | patternUnsupported (base : MiniRust.LLBC.Ty) (pat : MiniRust.LLBC.TypePattern)
        (id : PolyTyId) (msg : String) :
        computePrimPatternPure ptrSize base pat = none →
        bundle.polyTypes[id]? = some (.Unsupported msg) →
        PolyTyLowers krate ptrSize bundle (.Pattern base pat) id
    | typeVar (v : MiniRust.LLBC.DbVar) (id : PolyTyId) :
        bundle.polyTypes[id]? = some (.TypeVar v.depth v.id) →
        PolyTyLowers krate ptrSize bundle (.TypeVar v) id
    | traitType (tr : MiniRust.LLBC.TraitRef) (aid : Nat) (g : MiniRust.LLBC.GenericArgs)
        (id : PolyTyId) (trId : TraitRefId) (tArgs : List PolyTyId)
        (cArgs : List PolyConst) (trArgs : List TraitRefId) :
        bundle.polyTypes[id]? = some (.TraitType trId aid tArgs cArgs trArgs) →
        PolyTraitRefLowers krate ptrSize bundle tr trId →
        PolyTyListLowers krate ptrSize bundle g.types tArgs →
        PolyConstListLowers krate ptrSize bundle g.constGenerics cArgs →
        PolyTraitRefListLowers krate ptrSize bundle g.traitRefs trArgs →
        PolyTyLowers krate ptrSize bundle (.TraitType tr aid g) id
    | error (errMsg msg : String) (id : PolyTyId) :
        bundle.polyTypes[id]? = some (.Unsupported msg) →
        PolyTyLowers krate ptrSize bundle (.Error errMsg) id
    | adtBox (ref : MiniRust.LLBC.TypeDeclRef) (pt : MiniRust.LLBC.Ty)
        (id ptId : PolyTyId) (allocId? : Option PolyTyId) :
        isLoweredBoxRef krate ref = true →
        (effRefGenericsPure krate ref).types.head? = some pt →
        bundle.polyTypes[id]? = some (.Box ptId allocId?) →
        PolyTyLowers krate ptrSize bundle pt ptId →
        (((effRefGenericsPure krate ref).types[1]? = none ∧ allocId? = none) ∨
         (∃ aty, (effRefGenericsPure krate ref).types[1]? = some aty ∧
           isStdGlobalAllocTyPure krate aty = true ∧ allocId? = none) ∨
         (∃ aty aid, (effRefGenericsPure krate ref).types[1]? = some aty ∧
           isStdGlobalAllocTyPure krate aty = false ∧ allocId? = some aid ∧
           PolyTyLowers krate ptrSize bundle aty aid)) →
        PolyTyLowers krate ptrSize bundle (.Adt ref) id
    | adtNonNull (ref : MiniRust.LLBC.TypeDeclRef) (pt : MiniRust.LLBC.Ty)
        (id rawPtrId pId : PolyTyId) (mutbl : Mutability) :
        isLoweredBoxRef krate ref = false →
        isNonNullRef krate ref = true →
        (effRefGenericsPure krate ref).types.head? = some pt →
        bundle.polyTypes[id]? = some (.Pattern rawPtrId (some .PatternedPtrNonNull)) →
        bundle.polyTypes[rawPtrId]? = some (.RawPtr mutbl pId) →
        PolyTyLowers krate ptrSize bundle pt pId →
        PolyTyLowers krate ptrSize bundle (.Adt ref) id
    | adtDynMetadata (ref : MiniRust.LLBC.TypeDeclRef) (pt : MiniRust.LLBC.Ty)
        (id ptId : PolyTyId) :
        isLoweredBoxRef krate ref = false →
        isNonNullRef krate ref = false →
        isDynMetadataRef krate ref = true →
        (effRefGenericsPure krate ref).types.head? = some pt →
        bundle.polyTypes[id]? = some (.DynMetadata ptId) →
        PolyTyLowers krate ptrSize bundle pt ptId →
        PolyTyLowers krate ptrSize bundle (.Adt ref) id
    | adtStr (ref : MiniRust.LLBC.TypeDeclRef) (id : PolyTyId) :
        isLoweredBoxRef krate ref = false →
        isNonNullRef krate ref = false →
        isDynMetadataRef krate ref = false →
        ref.builtin = some .Str →
        (bundle.polyTypes[id]? = some .Str ∨
         ∃ u8Id, bundle.polyTypes[id]? = some (.Slice u8Id) ∧
           bundle.polyTypes[u8Id]? = some (.Int astU8IntTy)) →
        PolyTyLowers krate ptrSize bundle (.Adt ref) id
    | adtNominal (ref : MiniRust.LLBC.TypeDeclRef) (id : PolyTyId)
        (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId) :
        isLoweredBoxRef krate ref = false →
        isNonNullRef krate ref = false →
        isDynMetadataRef krate ref = false →
        ref.builtin ≠ some .Str →
        bundle.polyTypes[id]? = some (.Adt ref.id tArgs cArgs trArgs) →
        PolyTyListLowers krate ptrSize bundle ref.generics.types tArgs →
        PolyConstListLowers krate ptrSize bundle ref.generics.constGenerics cArgs →
        PolyTraitRefListLowers krate ptrSize bundle ref.generics.traitRefs trArgs →
        PolyTyLowers krate ptrSize bundle (.Adt ref) id

  inductive PolyTyListLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List MiniRust.LLBC.Ty → List PolyTyId → Prop where
    | nil : PolyTyListLowers krate ptrSize bundle [] []
    | cons (t : MiniRust.LLBC.Ty) (ts : List MiniRust.LLBC.Ty)
        (p : PolyTyId) (ps : List PolyTyId) :
        PolyTyLowers krate ptrSize bundle t p →
        PolyTyListLowers krate ptrSize bundle ts ps →
        PolyTyListLowers krate ptrSize bundle (t :: ts) (p :: ps)

  inductive PolyOptTyLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      Option MiniRust.LLBC.Ty → Option PolyTyId → Prop where
    | none : PolyOptTyLowers krate ptrSize bundle none none
    | some (t : MiniRust.LLBC.Ty) (p : PolyTyId) :
        PolyTyLowers krate ptrSize bundle t p →
        PolyOptTyLowers krate ptrSize bundle (some t) (some p)

  inductive PolyDynAssocsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List (Nat × Nat × List Nat × Option MiniRust.LLBC.Ty) →
      List (Nat × Nat × List Nat × Option PolyTyId) → Prop where
    | nil : PolyDynAssocsLower krate ptrSize bundle [] []
    | consSome (trTid aid : Nat) (sp : List Nat) (ty : MiniRust.LLBC.Ty) (pid : PolyTyId)
        (rest : List (Nat × Nat × List Nat × Option MiniRust.LLBC.Ty))
        (prest : List (Nat × Nat × List Nat × Option PolyTyId)) :
        PolyTyLowers krate ptrSize bundle ty pid →
        PolyDynAssocsLower krate ptrSize bundle rest prest →
        PolyDynAssocsLower krate ptrSize bundle ((trTid, aid, sp, some ty) :: rest)
          ((trTid, aid, sp, some pid) :: prest)
    | consTombstone (trTid aid : Nat) (sp : List Nat) (ty? : Option MiniRust.LLBC.Ty)
        (rest : List (Nat × Nat × List Nat × Option MiniRust.LLBC.Ty))
        (prest : List (Nat × Nat × List Nat × Option PolyTyId)) :
        PolyDynAssocsLower krate ptrSize bundle rest prest →
        PolyDynAssocsLower krate ptrSize bundle ((trTid, aid, sp, ty?) :: rest)
          ((trTid, aid, sp, none) :: prest)

  inductive PolyDynAssocArgsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List (Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr)) →
      List (Option (List PolyTyId × List PolyConst)) → Prop where
    | nil : PolyDynAssocArgsLower krate ptrSize bundle [] []
    | consSome (tys : List MiniRust.LLBC.Ty) (cs : List MiniRust.LLBC.ConstExpr)
        (ptys : List PolyTyId) (pcs : List PolyConst)
        (rest : List (Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr)))
        (prest : List (Option (List PolyTyId × List PolyConst))) :
        PolyTyListLowers krate ptrSize bundle tys ptys →
        PolyConstListLowers krate ptrSize bundle cs pcs →
        PolyDynAssocArgsLower krate ptrSize bundle rest prest →
        PolyDynAssocArgsLower krate ptrSize bundle (some (tys, cs) :: rest)
          (some (ptys, pcs) :: prest)
    | consTombstone (a? : Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr))
        (rest : List (Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr)))
        (prest : List (Option (List PolyTyId × List PolyConst))) :
        PolyDynAssocArgsLower krate ptrSize bundle rest prest →
        PolyDynAssocArgsLower krate ptrSize bundle (a? :: rest) (none :: prest)

  /-- Declarative lowering of `MiniRust.LLBC.TraitRef` to `TraitRefId` in `bundle.traitRefs`. -/
  inductive PolyTraitRefLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.TraitRef → TraitRefId → Prop where
    | traitImpl (iref : MiniRust.LLBC.TraitImplRef) (tid : Nat)
        (tg : MiniRust.LLBC.GenericArgs) (trId : TraitRefId)
        (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId) :
        bundle.traitRefs[trId]? = some (.TraitImpl iref.id tid tArgs cArgs trArgs) →
        PolyTyListLowers krate ptrSize bundle iref.generics.types tArgs →
        PolyConstListLowers krate ptrSize bundle iref.generics.constGenerics cArgs →
        PolyTraitRefListLowers krate ptrSize bundle iref.generics.traitRefs trArgs →
        PolyTraitRefLowers krate ptrSize bundle ⟨.TraitImpl iref, tid, tg⟩ trId
    | clause (v : MiniRust.LLBC.DbVar) (tid : Nat) (tg : MiniRust.LLBC.GenericArgs)
        (trId : TraitRefId) :
        bundle.traitRefs[trId]? = some (.Clause v.depth v.id tid) →
        PolyTraitRefLowers krate ptrSize bundle ⟨.Clause v, tid, tg⟩ trId
    | parentClause (base : MiniRust.LLBC.TraitRef) (cid tid : Nat)
        (tg : MiniRust.LLBC.GenericArgs) (trId bId : TraitRefId)
        (tArgs : List PolyTyId) (cArgs : List PolyConst) :
        bundle.traitRefs[trId]? = some (.ParentClause bId cid tid tArgs cArgs) →
        PolyTraitRefLowers krate ptrSize bundle base bId →
        PolyTyListLowers krate ptrSize bundle tg.types tArgs →
        PolyConstListLowers krate ptrSize bundle tg.constGenerics cArgs →
        PolyTraitRefLowers krate ptrSize bundle ⟨.ParentClause base cid, tid, tg⟩ trId
    | selfId (tid : Nat) (tg : MiniRust.LLBC.GenericArgs) (trId : TraitRefId) :
        bundle.traitRefs[trId]? = some (.SelfId tid) →
        PolyTraitRefLowers krate ptrSize bundle ⟨.SelfId, tid, tg⟩ trId
    | builtinOrAuto (isNoop : Bool) (parents : List MiniRust.LLBC.TraitRef)
        (assocs : List (Nat × MiniRust.LLBC.Ty)) (isBuiltinClone : Bool) (tid : Nat)
        (tg : MiniRust.LLBC.GenericArgs) (trId : TraitRefId) (pIds : List TraitRefId)
        (aIds : List (Nat × PolyTyId)) (pointeeSelfTy? : Option PolyTyId) (isCopyClone : Bool) :
        isCopyClone = (isBuiltinClone && match tg.types.head? with
          | some selfTy => isProvablyBitwiseCloneTyPure krate selfTy
          | none => false) →
        (if assocs.isEmpty && (isMarkerTraitIdPure krate tid "PointeeTrait" ||
            isMarkerTraitIdPure krate tid "DiscriminantKind") then
          PolyOptTyLowers krate ptrSize bundle tg.types[0]? pointeeSelfTy?
         else pointeeSelfTy? = none) →
        bundle.traitRefs[trId]? =
          some (.BuiltinOrAuto tid isNoop pIds aIds pointeeSelfTy? isCopyClone) →
        PolyTraitRefListLowers krate ptrSize bundle parents pIds →
        PolyTraitAssocPairsLower krate ptrSize bundle assocs aIds →
        PolyTraitRefLowers krate ptrSize bundle
          ⟨.BuiltinOrAuto isNoop parents assocs isBuiltinClone, tid, tg⟩ trId
    | dyn (tid : Nat) (tg : MiniRust.LLBC.GenericArgs) (trId : TraitRefId)
        (tArgs : List PolyTyId) (cArgs : List PolyConst) :
        bundle.traitRefs[trId]? = some (.Dyn tid tArgs cArgs) →
        PolyTyListLowers krate ptrSize bundle tg.types tArgs →
        PolyConstListLowers krate ptrSize bundle tg.constGenerics cArgs →
        PolyTraitRefLowers krate ptrSize bundle ⟨.Dyn, tid, tg⟩ trId
    | itemClause (base : MiniRust.LLBC.TraitRef) (aid cid : Nat)
        (gatG : MiniRust.LLBC.GenericArgs) (tid : Nat) (tg : MiniRust.LLBC.GenericArgs)
        (trId bId : TraitRefId) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (trArgs : List TraitRefId) (trTys : List PolyTyId) (trCs : List PolyConst) :
        bundle.traitRefs[trId]? =
          some (.ItemClause bId aid cid tid tArgs cArgs trArgs trTys trCs) →
        PolyTraitRefLowers krate ptrSize bundle base bId →
        PolyTyListLowers krate ptrSize bundle gatG.types tArgs →
        PolyConstListLowers krate ptrSize bundle gatG.constGenerics cArgs →
        PolyTraitRefListLowers krate ptrSize bundle gatG.traitRefs trArgs →
        PolyTyListLowers krate ptrSize bundle tg.types trTys →
        PolyConstListLowers krate ptrSize bundle tg.constGenerics trCs →
        PolyTraitRefLowers krate ptrSize bundle ⟨.ItemClause base aid cid gatG, tid, tg⟩ trId
    | unknown (uMsg msg : String) (tid : Nat) (tg : MiniRust.LLBC.GenericArgs)
        (trId : TraitRefId) :
        bundle.traitRefs[trId]? = some (.Unsupported msg) →
        PolyTraitRefLowers krate ptrSize bundle ⟨.Unknown uMsg, tid, tg⟩ trId

  inductive PolyTraitRefListLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List MiniRust.LLBC.TraitRef → List TraitRefId → Prop where
    | nil : PolyTraitRefListLowers krate ptrSize bundle [] []
    | cons (tr : MiniRust.LLBC.TraitRef) (trs : List MiniRust.LLBC.TraitRef)
        (id : TraitRefId) (ids : List TraitRefId) :
        PolyTraitRefLowers krate ptrSize bundle tr id →
        PolyTraitRefListLowers krate ptrSize bundle trs ids →
        PolyTraitRefListLowers krate ptrSize bundle (tr :: trs) (id :: ids)

  inductive PolyTraitAssocPairsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List (Nat × MiniRust.LLBC.Ty) → List (Nat × PolyTyId) → Prop where
    | nil : PolyTraitAssocPairsLower krate ptrSize bundle [] []
    | cons (aid : Nat) (ty : MiniRust.LLBC.Ty) (pty : PolyTyId)
        (rest : List (Nat × MiniRust.LLBC.Ty)) (prest : List (Nat × PolyTyId)) :
        PolyTyLowers krate ptrSize bundle ty pty →
        PolyTraitAssocPairsLower krate ptrSize bundle rest prest →
        PolyTraitAssocPairsLower krate ptrSize bundle ((aid, ty) :: rest) ((aid, pty) :: prest)

  /-- Declarative lowering of `MiniRust.LLBC.FnPtr` to `PolyCallee`. -/
  inductive PolyCalleeLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.FnPtr → PolyCallee → Prop where
    | funRef (fid : Nat) (g : MiniRust.LLBC.GenericArgs) (fr : PolyFunRef) :
        fr.funId = fid →
        PolyTyListLowers krate ptrSize bundle g.types fr.typeArgs →
        PolyConstListLowers krate ptrSize bundle g.constGenerics fr.constArgs →
        PolyTraitRefListLowers krate ptrSize bundle g.traitRefs fr.traitRefs →
        PolyCalleeLowers krate ptrSize bundle ⟨.Fun fid, g⟩ (.Fun fr)
    | traitMethod (tr : MiniRust.LLBC.TraitRef) (mid : Nat) (g : MiniRust.LLBC.GenericArgs)
        (trId : TraitRefId) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (trArgs : List TraitRefId) (selfTy? : Option PolyTyId) :
        PolyTraitRefLowers krate ptrSize bundle tr trId →
        PolyTyListLowers krate ptrSize bundle g.types tArgs →
        PolyConstListLowers krate ptrSize bundle g.constGenerics cArgs →
        PolyTraitRefListLowers krate ptrSize bundle g.traitRefs trArgs →
        PolyOptTyLowers krate ptrSize bundle tr.traitGenerics.types[0]? selfTy? →
        PolyCalleeLowers krate ptrSize bundle ⟨.Trait tr mid, g⟩
          (.Trait trId mid tArgs cArgs trArgs selfTy?)

  /-- Declarative lowering of `MiniRust.LLBC.ConstExpr` to `PolyConst`. -/
  inductive PolyConstLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.ConstExpr → PolyConst → Prop where
    | bool (b : Bool) (ty : MiniRust.LLBC.Ty) :
        PolyConstLowers krate ptrSize bundle ⟨.Bool b, ty⟩ (.Bool b)
    | int (iv : MiniRust.LLBC.IntegerValue) (ty : MiniRust.LLBC.Ty) :
        PolyConstLowers krate ptrSize bundle ⟨.Integer iv, ty⟩
          (.Int iv.value (integerTyToMini ptrSize iv.ty))
    | char (ch : Char) (ty : MiniRust.LLBC.Ty) :
        PolyConstLowers krate ptrSize bundle ⟨.Char ch, ty⟩ (.Int ch.val.toNat u32IntTy)
    | var (dv : MiniRust.LLBC.DbVar) (ty : MiniRust.LLBC.Ty) :
        PolyConstLowers krate ptrSize bundle ⟨.Var dv, ty⟩ (.Var dv.depth dv.id)
    | sizeOf (t ty : MiniRust.LLBC.Ty) (pty : PolyTyId) :
        PolyTyLowers krate ptrSize bundle t pty →
        PolyConstLowers krate ptrSize bundle ⟨.SizeOf t, ty⟩ (.SizeOf pty)
    | alignOf (t ty : MiniRust.LLBC.Ty) (pty : PolyTyId) :
        PolyTyLowers krate ptrSize bundle t pty →
        PolyConstLowers krate ptrSize bundle ⟨.AlignOf t, ty⟩ (.AlignOf pty)
    | typeId (t ty : MiniRust.LLBC.Ty) (pty : PolyTyId) :
        PolyTyLowers krate ptrSize bundle t pty →
        PolyConstLowers krate ptrSize bundle ⟨.TypeId t, ty⟩ (.TypeId pty)
    | offsetOf (tref : MiniRust.LLBC.TypeDeclRef) (vid? : Option Nat) (fid : Nat)
        (ty : MiniRust.LLBC.Ty) (pt : PolyTyId) :
        PolyTyLowers krate ptrSize bundle (.Adt tref) pt →
        PolyConstLowers krate ptrSize bundle ⟨.OffsetOf tref vid? fid, ty⟩ (.OffsetOf pt vid? fid)
    | ptrNoProvenance (addr : Int) (ty : MiniRust.LLBC.Ty) :
        PolyConstLowers krate ptrSize bundle ⟨.PtrNoProvenance addr, ty⟩ (.PtrNoProvenance addr)
    | fnPtrFun (isDef : Bool) (fp : MiniRust.LLBC.FnPtr) (ty : MiniRust.LLBC.Ty)
        (fr : PolyFunRef) :
        PolyCalleeLowers krate ptrSize bundle fp (.Fun fr) →
        PolyConstLowers krate ptrSize bundle
          ⟨if isDef then .FnDef fp else .FnPtr fp, ty⟩
          (.FnPtr fr.funId fr.typeArgs fr.constArgs fr.traitRefs)
    | fnPtrTrait (isDef : Bool) (fp : MiniRust.LLBC.FnPtr) (ty : MiniRust.LLBC.Ty)
        (trId : TraitRefId) (mid : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (trArgs : List TraitRefId) (selfTy? : Option PolyTyId) :
        PolyCalleeLowers krate ptrSize bundle fp (.Trait trId mid tArgs cArgs trArgs selfTy?) →
        PolyConstLowers krate ptrSize bundle
          ⟨if isDef then .FnDef fp else .FnPtr fp, ty⟩
          (.TraitFnPtr trId mid tArgs cArgs trArgs selfTy?)
    | global (gid : Nat) (g : MiniRust.LLBC.GenericArgs) (ty : MiniRust.LLBC.Ty)
        (tArgs : List PolyTyId) (cArgs : List PolyConst) :
        PolyTyListLowers krate ptrSize bundle g.types tArgs →
        PolyConstListLowers krate ptrSize bundle g.constGenerics cArgs →
        PolyConstLowers krate ptrSize bundle ⟨.Global gid g, ty⟩ (.GlobalRef gid tArgs cArgs)
    | discriminant (tref : MiniRust.LLBC.TypeDeclRef) (vid : Nat) (ty : MiniRust.LLBC.Ty)
        (td : MiniRust.LLBC.TypeDecl) (vs : List MiniRust.LLBC.VariantDecl)
        (dv : MiniRust.LLBC.VariantDecl) :
        getTypeDecl? krate tref.id = some td →
        td.kind = .Enum vs →
        vs[vid]? = some dv →
        PolyConstLowers krate ptrSize bundle ⟨.Discriminant tref vid, ty⟩
          (.Int dv.discriminant.value (integerTyToMini ptrSize dv.discriminant.ty))
    | traitConst (tr : MiniRust.LLBC.TraitRef) (cid : Nat) (ty : MiniRust.LLBC.Ty)
        (ptr : TraitRefId) :
        PolyTraitRefLowers krate ptrSize bundle tr ptr →
        PolyConstLowers krate ptrSize bundle ⟨.TraitConst tr cid, ty⟩ (.TraitConst ptr cid)
    | adtUnitEnum (vid : Nat) (tref : MiniRust.LLBC.TypeDeclRef)
        (td : MiniRust.LLBC.TypeDecl) (vs : List MiniRust.LLBC.VariantDecl)
        (dv : MiniRust.LLBC.VariantDecl) :
        getTypeDecl? krate tref.id = some td →
        td.kind = .Enum vs →
        vs[vid]? = some dv →
        PolyConstLowers krate ptrSize bundle ⟨.Adt (some vid) [], .Adt tref⟩
          (.Int dv.discriminant.value (integerTyToMini ptrSize dv.discriminant.ty))
    | unsupported (c : MiniRust.LLBC.ConstExpr) (msg : String) :
        (match c.kind with
         | .Float _ | .Str _ | .ByteStr _ | .RawMemory _ _ | .RefGlobal _ _
         | .VTableRef _ | .Adt none _ | .Adt (some _) (_ :: _) | .Repeat _ _
         | .Call _ _ | .Cast _ | .Opaque _ => true
         | .Discriminant tref vid =>
           match getTypeDecl? krate tref.id with
           | some td => match td.kind with | .Enum vs => (vs[vid]?).isNone | _ => true
           | none => true
         | .Adt (some vid) [] =>
           match c.ty with
           | .Adt tref =>
             match getTypeDecl? krate tref.id with
             | some td => match td.kind with | .Enum vs => (vs[vid]?).isNone | _ => true
             | none => true
           | _ => true
         | _ => false) = true →
        PolyConstLowers krate ptrSize bundle c (.Unsupported msg)

  inductive PolyConstListLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List MiniRust.LLBC.ConstExpr → List PolyConst → Prop where
    | nil : PolyConstListLowers krate ptrSize bundle [] []
    | cons (c : MiniRust.LLBC.ConstExpr) (cs : List MiniRust.LLBC.ConstExpr)
        (pc : PolyConst) (pcs : List PolyConst) :
        PolyConstLowers krate ptrSize bundle c pc →
        PolyConstListLowers krate ptrSize bundle cs pcs →
        PolyConstListLowers krate ptrSize bundle (c :: cs) (pc :: pcs)
end

end CoreLoweringRelations

/-! ## Section 3: Declarative Place, Operand, Cast, Rvalue, Scrutinee, & Call-Args Lowering -/

section ExprLoweringRelations

/-- Declarative pointer-coercion relation for `GetUserMetadata` (`Lower.lean:755-778`). -/
inductive MetadataPtrCoerces (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.Ty → PolyValueExpr → PolyValueExpr → Prop where
  | directRef (pt : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind) (e : PolyValueExpr) :
      MetadataPtrCoerces krate ptrSize bundle (.Ref pt rk) e e
  | directRaw (pt : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind) (e : PolyValueExpr) :
      MetadataPtrCoerces krate ptrSize bundle (.RawPtr pt rk) e e
  | patternWrap (inner : MiniRust.LLBC.Ty) (pat : MiniRust.LLBC.TypePattern)
      (e : PolyValueExpr) (ptrTy : PolyTyId) :
      (let un := unwrapPatternTy (.Pattern inner pat)
       match un with
       | .Ref _ _ | .RawPtr _ _ => PolyTyLowers krate ptrSize bundle un ptrTy
       | _ =>
         if isLoweredBoxTy krate un || isNonNullTy krate un then
           PolyTyLowers krate ptrSize bundle un ptrTy
         else
           ∃ mutbl p, bundle.polyTypes[ptrTy]? = some (.RawPtr mutbl p) ∧
             PolyTyLowers krate ptrSize bundle ((derefPointeeTy? krate un).getD un) p) →
      MetadataPtrCoerces krate ptrSize bundle (.Pattern inner pat) e
        (.UnOp (.Cast (.Transmute ptrTy)) e)
  | directBoxOrNonNull (ty : MiniRust.LLBC.Ty) (e : PolyValueExpr) :
      (isLoweredBoxTy krate ty || isNonNullTy krate ty) = true →
      MetadataPtrCoerces krate ptrSize bundle ty e e
  | derefWrap (ty pt : MiniRust.LLBC.Ty) (e : PolyValueExpr)
      (ptrTy pId : PolyTyId) (mutbl : Mutability) :
      (match ty with | .Ref _ _ | .RawPtr _ _ | .Pattern _ _ => false | _ => true) = true →
      (isLoweredBoxTy krate ty || isNonNullTy krate ty) = false →
      derefPointeeTy? krate ty = some pt →
      bundle.polyTypes[ptrTy]? = some (.RawPtr mutbl pId) →
      PolyTyLowers krate ptrSize bundle pt pId →
      MetadataPtrCoerces krate ptrSize bundle ty e (.UnOp (.Cast (.Transmute ptrTy)) e)
  | directOther (ty : MiniRust.LLBC.Ty) (e : PolyValueExpr) :
      (match ty with | .Ref _ _ | .RawPtr _ _ | .Pattern _ _ => false | _ => true) = true →
      (isLoweredBoxTy krate ty || isNonNullTy krate ty) = false →
      derefPointeeTy? krate ty = none →
      MetadataPtrCoerces krate ptrSize bundle ty e e

mutual
  /-- Declarative lowering of `MiniRust.LLBC.Place` to `PolyPlaceExpr`. -/
  inductive PlaceLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.Place → PolyPlaceExpr → Prop where
    | local (id : Nat) (ty : MiniRust.LLBC.Ty) :
        PlaceLowers krate ptrSize bundle ⟨.Local id, ty⟩ (.Local id)
    | global (gid : Nat) (g : MiniRust.LLBC.GenericArgs) (ty : MiniRust.LLBC.Ty)
        (tArgs : List PolyTyId) (cArgs : List PolyConst) :
        PolyTyListLowers krate ptrSize bundle g.types tArgs →
        PolyConstListLowers krate ptrSize bundle g.constGenerics cArgs →
        PlaceLowers krate ptrSize bundle ⟨.Global gid g, ty⟩ (.Global gid tArgs cArgs)
    | packedSubsliceIndex (innerBase : MiniRust.LLBC.Place)
        (fromOp toOp : MiniRust.LLBC.Operand) (fromEnd : Bool) (subTy : MiniRust.LLBC.Ty)
        (idxOp : MiniRust.LLBC.Operand) (ty : MiniRust.LLBC.Ty)
        (innerExpr : PolyPlaceExpr) (fromVal idxVal : PolyValueExpr) :
        (placePackedMinAlignAny? krate innerBase).isSome = true →
        PlaceLowers krate ptrSize bundle innerBase innerExpr →
        OperandLowers krate ptrSize bundle fromOp fromVal →
        OperandLowers krate ptrSize bundle idxOp idxVal →
        PlaceLowers krate ptrSize bundle
          ⟨.Projection ⟨.Projection innerBase (.Subslice fromOp toOp fromEnd), subTy⟩
            (.Index idxOp false), ty⟩
          (.Index innerExpr (.BinOp (.Int .Add) fromVal idxVal))
    | deref (base : MiniRust.LLBC.Place) (ty : MiniRust.LLBC.Ty)
        (baseExpr : PolyPlaceExpr) (pt : PolyTyId) :
        PlaceLowers krate ptrSize bundle base baseExpr →
        PolyTyLowers krate ptrSize bundle ty pt →
        PlaceLowers krate ptrSize bundle ⟨.Projection base .Deref, ty⟩ (.Deref (.Load baseExpr) pt)
    | fieldNonNull (base : MiniRust.LLBC.Place) (ty : MiniRust.LLBC.Ty) (mp : PolyPlaceExpr) :
        isNonNullTy krate base.ty = true →
        PlaceLowers krate ptrSize bundle base mp →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Field none 0), ty⟩ mp
    | fieldBoxOrDyn (base : MiniRust.LLBC.Place) (fid : Nat) (ty : MiniRust.LLBC.Ty)
        (baseExpr : PolyPlaceExpr) (tgt basePtrTy fieldTy basePt : PolyTyId)
        (m1 m2 : Mutability) :
        (fid = 0 ∨ fid = 1) →
        (if fid = 0 then isNonNullTy krate base.ty = false else True) →
        (isLoweredBoxTy krate base.ty || isDynMetadataTy krate base.ty) = true →
        PlaceLowers krate ptrSize bundle base baseExpr →
        PolyTyLowers krate ptrSize bundle ty fieldTy →
        bundle.polyTypes[tgt]? = some (.RawPtr m1 fieldTy) →
        bundle.polyTypes[basePtrTy]? = some (.RawPtr m2 basePt) →
        PolyTyLowers krate ptrSize bundle base.ty basePt →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Field none fid), ty⟩
          (.Deref (.UnOp (.Cast (.Transmute tgt))
            (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))) fieldTy)
    | fieldStruct (base : MiniRust.LLBC.Place) (fid : Nat) (ty : MiniRust.LLBC.Ty)
        (baseExpr : PolyPlaceExpr) :
        (fid = 0 → isNonNullTy krate base.ty = false) →
        (fid = 0 ∨ fid = 1 → (isLoweredBoxTy krate base.ty || isDynMetadataTy krate base.ty) = false) →
        PlaceLowers krate ptrSize bundle base baseExpr →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Field none fid), ty⟩
          (.Field baseExpr fid)
    | fieldVariant (base : MiniRust.LLBC.Place) (ref : MiniRust.LLBC.TypeDeclRef)
        (vid fid : Nat) (ty : MiniRust.LLBC.Ty) (baseExpr : PolyPlaceExpr) :
        base.ty = .Adt ref →
        PlaceLowers krate ptrSize bundle base baseExpr →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Field (some vid) fid), ty⟩
          (.Field (.Downcast baseExpr ref.id vid) fid)
    | index (base : MiniRust.LLBC.Place) (off : MiniRust.LLBC.Operand) (ty : MiniRust.LLBC.Ty)
        (baseExpr : PolyPlaceExpr) (offVal : PolyValueExpr) :
        PlaceLowers krate ptrSize bundle base baseExpr →
        OperandLowers krate ptrSize bundle off offVal →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Index off false), ty⟩
          (.Index baseExpr offVal)
    | indexFromEnd (base : MiniRust.LLBC.Place) (off : MiniRust.LLBC.Operand)
        (ty : MiniRust.LLBC.Ty) (baseExpr : PolyPlaceExpr) (lenVal offVal : PolyValueExpr) :
        PlaceLowers krate ptrSize bundle base baseExpr →
        OperandLowers krate ptrSize bundle off offVal →
        ((∃ elem len pc usizeId isPtr, base.ty = .Array elem len ∧
            lenVal = .Constant pc usizeId ∧
            bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ptrSize) isPtr) ∧
            PolyConstLowers krate ptrSize bundle len pc) ∨
         ((∀ elem len, base.ty ≠ .Array elem len) ∧
          ∃ basePtrTy mutbl basePt,
            lenVal = .UnOp .GetMetadata (.AddrOf baseExpr basePtrTy) ∧
            bundle.polyTypes[basePtrTy]? = some (.RawPtr mutbl basePt) ∧
            PolyTyLowers krate ptrSize bundle base.ty basePt)) →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Index off true), ty⟩
          (.Index baseExpr (.BinOp (.Int .Sub) lenVal offVal))
    | subsliceSlice (base : MiniRust.LLBC.Place) (elemTy resElem : MiniRust.LLBC.Ty)
        (fromOp toOp : MiniRust.LLBC.Operand) (fromEnd : Bool)
        (baseExpr : PolyPlaceExpr) (basePtrTy elemPolyId resPtrTy resPt : PolyTyId)
        (m1 m2 : Mutability) (basePt : PolyTyId) (fromVal endIdx : PolyValueExpr) :
        (base.ty = .Slice elemTy ∨ ∃ l, base.ty = .Array elemTy l) →
        PlaceLowers krate ptrSize bundle base baseExpr →
        bundle.polyTypes[basePtrTy]? = some (.RawPtr m1 basePt) →
        PolyTyLowers krate ptrSize bundle base.ty basePt →
        OperandLowers krate ptrSize bundle fromOp fromVal →
        PolyTyLowers krate ptrSize bundle elemTy elemPolyId →
        PolyTyLowers krate ptrSize bundle (.Slice resElem) resPt →
        bundle.polyTypes[resPtrTy]? = some (.RawPtr m2 resPt) →
        ((fromEnd = false ∧ OperandLowers krate ptrSize bundle toOp endIdx) ∨
         (fromEnd = true ∧ ∃ lenVal toVal, endIdx = .BinOp (.Int .Sub) lenVal toVal ∧
           OperandLowers krate ptrSize bundle toOp toVal ∧
           ((∃ len pc usizeId isPtr, base.ty = .Array elemTy len ∧
               lenVal = .Constant pc usizeId ∧
               bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ptrSize) isPtr) ∧
               PolyConstLowers krate ptrSize bundle len pc) ∨
            (base.ty = .Slice elemTy ∧
               lenVal = .UnOp .GetMetadata (.AddrOf baseExpr basePtrTy))))) →
        PlaceLowers krate ptrSize bundle
          ⟨.Projection base (.Subslice fromOp toOp fromEnd), .Slice resElem⟩
          (.Deref (.BinOp (.ConstructWidePointer resPtrTy false)
            (.BinOp (.PtrOffset true) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))
              (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId)))
            (.BinOp (.Int .Sub) endIdx fromVal)) resPt)
    | subsliceArray (base : MiniRust.LLBC.Place) (elemTy ty : MiniRust.LLBC.Ty)
        (fromOp toOp : MiniRust.LLBC.Operand) (fromEnd : Bool)
        (baseExpr : PolyPlaceExpr) (basePtrTy basePt elemPolyId resPt : PolyTyId)
        (m1 : Mutability) (fromVal : PolyValueExpr) :
        (base.ty = .Slice elemTy ∨ ∃ l, base.ty = .Array elemTy l) →
        (∀ e, ty ≠ .Slice e) →
        PlaceLowers krate ptrSize bundle base baseExpr →
        bundle.polyTypes[basePtrTy]? = some (.RawPtr m1 basePt) →
        PolyTyLowers krate ptrSize bundle base.ty basePt →
        OperandLowers krate ptrSize bundle fromOp fromVal →
        PolyTyLowers krate ptrSize bundle elemTy elemPolyId →
        PolyTyLowers krate ptrSize bundle ty resPt →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Subslice fromOp toOp fromEnd), ty⟩
          (.Deref (.BinOp (.PtrOffset true) (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy))
            (.BinOp (.Int .Mul) fromVal (.SizeOf elemPolyId))) resPt)
    | offset (base : MiniRust.LLBC.Place) (bytes : MiniRust.LLBC.Operand) (inB : Bool)
        (ty : MiniRust.LLBC.Ty) (baseExpr : PolyPlaceExpr) (basePtrTy basePt resPt : PolyTyId)
        (m1 : Mutability) (byteVal : PolyValueExpr) :
        PlaceLowers krate ptrSize bundle base baseExpr →
        bundle.polyTypes[basePtrTy]? = some (.RawPtr m1 basePt) →
        PolyTyLowers krate ptrSize bundle base.ty basePt →
        OperandLowers krate ptrSize bundle bytes byteVal →
        PolyTyLowers krate ptrSize bundle ty resPt →
        PlaceLowers krate ptrSize bundle ⟨.Projection base (.Offset bytes inB), ty⟩
          (.Deref (.BinOp (.PtrOffset inB)
            (.UnOp .GetThinPointer (.AddrOf baseExpr basePtrTy)) byteVal) resPt)

  /-- Declarative lowering of `MiniRust.LLBC.Operand` to `PolyValueExpr`. -/
  inductive OperandLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.Operand → PolyValueExpr → Prop where
    | packedSubslice (isMove : Bool) (p base : MiniRust.LLBC.Place) (fromIdx count : Nat)
        (elems : List PolyValueExpr) (resPt : PolyTyId) :
        packedSubsliceInfoAny? krate p = some (base, fromIdx, count) →
        elems.length = count →
        PolyTyLowers krate ptrSize bundle p.ty resPt →
        PackedSubsliceElemsLower krate ptrSize bundle base fromIdx 0 elems →
        OperandLowers krate ptrSize bundle (if isMove then .Move p else .Copy p) (.Tuple elems resPt)
    | ptrMetadata (isMove : Bool) (base : MiniRust.LLBC.Place) (ty : MiniRust.LLBC.Ty)
        (mBase : PolyPlaceExpr) (destPolyTy : PolyTyId) (ptrVal : PolyValueExpr) :
        packedSubsliceInfoAny? krate ⟨.Projection base .PtrMetadata, ty⟩ = none →
        PolyTyLowers krate ptrSize bundle ty destPolyTy →
        PlaceLowers krate ptrSize bundle base mBase →
        MetadataPtrCoerces krate ptrSize bundle base.ty (.Load mBase) ptrVal →
        OperandLowers krate ptrSize bundle
          (if isMove then .Move ⟨.Projection base .PtrMetadata, ty⟩
           else .Copy ⟨.Projection base .PtrMetadata, ty⟩)
          (.UnOp (.GetUserMetadata destPolyTy) ptrVal)
    | load (isMove : Bool) (p : MiniRust.LLBC.Place) (mp : PolyPlaceExpr) :
        packedSubsliceInfoAny? krate p = none →
        PlaceLowers krate ptrSize bundle p mp →
        OperandLowers krate ptrSize bundle (if isMove then .Move p else .Copy p) (.Load mp)
    | constOp (c : MiniRust.LLBC.ConstExpr) (expr : PolyValueExpr) :
        ConstOperandLowers krate ptrSize bundle c expr →
        OperandLowers krate ptrSize bundle (.Const c) expr

  inductive PackedSubsliceElemsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (base : MiniRust.LLBC.Place) (fromIdx : Nat) : Nat → List PolyValueExpr → Prop where
    | nil (idx : Nat) : PackedSubsliceElemsLower krate ptrSize bundle base fromIdx idx []
    | cons (idx : Nat) (mBase : PolyPlaceExpr) (usizeId : PolyTyId) (isPtr : Bool)
        (rest : List PolyValueExpr) :
        bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ptrSize) isPtr) →
        PlaceLowers krate ptrSize bundle base mBase →
        PackedSubsliceElemsLower krate ptrSize bundle base fromIdx (idx + 1) rest →
        PackedSubsliceElemsLower krate ptrSize bundle base fromIdx idx
          (.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + idx)) (usizeIntTy ptrSize)) usizeId)) :: rest)

  /-- Declarative lowering of `Operand.Const` expressions to `PolyValueExpr`. -/
  inductive ConstOperandLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      MiniRust.LLBC.ConstExpr → PolyValueExpr → Prop where
    | char (ch : Char) (ty : MiniRust.LLBC.Ty) (pc : PolyConst) (tyId u32Id : PolyTyId) :
        PolyConstLowers krate ptrSize bundle ⟨.Char ch, ty⟩ pc →
        PolyTyLowers krate ptrSize bundle ty tyId →
        bundle.polyTypes[u32Id]? = some (.Int u32IntTy) →
        ConstOperandLowers krate ptrSize bundle ⟨.Char ch, ty⟩
          (.UnOp (.Cast (.Transmute tyId)) (.Constant pc u32Id))
    | fnDef (fp : MiniRust.LLBC.FnPtr) (ty : MiniRust.LLBC.Ty) (unitId : PolyTyId) :
        isUnitPolyTy krate bundle unitId = true →
        ConstOperandLowers krate ptrSize bundle ⟨.FnDef fp, ty⟩ (.Tuple [] unitId)
    | repeatTuple (val : MiniRust.LLBC.ConstExpr) (iv : MiniRust.LLBC.IntegerValue)
        (cntTy ty : MiniRust.LLBC.Ty) (elems : List PolyValueExpr) (tyId : PolyTyId) :
        iv.value ≥ 0 →
        elems.length = iv.value.toNat →
        PolyTyLowers krate ptrSize bundle ty tyId →
        ConstOperandAllLower krate ptrSize bundle val elems →
        ConstOperandLowers krate ptrSize bundle ⟨.Repeat val ⟨.Integer iv, cntTy⟩, ty⟩
          (.Tuple elems tyId)
    | repeatDynamic (val cnt : MiniRust.LLBC.ConstExpr) (ty : MiniRust.LLBC.Ty)
        (mv : PolyValueExpr) (mCnt : PolyConst) (tyId : PolyTyId) :
        (∀ iv, cnt.kind ≠ .Integer iv) →
        ConstOperandLowers krate ptrSize bundle val mv →
        PolyConstLowers krate ptrSize bundle cnt mCnt →
        PolyTyLowers krate ptrSize bundle ty tyId →
        ConstOperandLowers krate ptrSize bundle ⟨.Repeat val cnt, ty⟩ (.Repeat mv mCnt tyId)
    | adtVariant (vid : Nat) (fields : List MiniRust.LLBC.ConstExpr)
        (ref : MiniRust.LLBC.TypeDeclRef) (vals : List PolyValueExpr) (tyId : PolyTyId) :
        PolyTyLowers krate ptrSize bundle (.Adt ref) tyId →
        ConstOperandListLowers krate ptrSize bundle fields vals →
        ConstOperandLowers krate ptrSize bundle ⟨.Adt (some vid) fields, .Adt ref⟩
          (.Variant ref.id vid (.Tuple vals tyId) tyId)
    | adtNonNull (f : MiniRust.LLBC.ConstExpr) (ty : MiniRust.LLBC.Ty)
        (tyId : PolyTyId) (v : PolyValueExpr) :
        isNonNullTy krate ty = true →
        PolyTyLowers krate ptrSize bundle ty tyId →
        ConstOperandLowers krate ptrSize bundle f v →
        ConstOperandLowers krate ptrSize bundle ⟨.Adt none [f], ty⟩
          (.UnOp (.Cast (.Transmute tyId)) v)
    | adtBoxOrDyn (f : MiniRust.LLBC.ConstExpr) (fs : List MiniRust.LLBC.ConstExpr)
        (ty : MiniRust.LLBC.Ty) (tyId : PolyTyId) (v : PolyValueExpr) :
        isNonNullTy krate ty = false →
        (isLoweredBoxTy krate ty || isDynMetadataTy krate ty) = true →
        PolyTyLowers krate ptrSize bundle ty tyId →
        ConstOperandLowers krate ptrSize bundle f v →
        ConstOperandLowers krate ptrSize bundle ⟨.Adt none (f :: fs), ty⟩
          (.UnOp (.Cast (.Transmute tyId)) v)
    | adtTuple (fields : List MiniRust.LLBC.ConstExpr) (ty : MiniRust.LLBC.Ty)
        (vals : List PolyValueExpr) (tyId : PolyTyId) :
        isNonNullTy krate ty = false →
        (isLoweredBoxTy krate ty || isDynMetadataTy krate ty) = false →
        PolyTyLowers krate ptrSize bundle ty tyId →
        ConstOperandListLowers krate ptrSize bundle fields vals →
        ConstOperandLowers krate ptrSize bundle ⟨.Adt none fields, ty⟩ (.Tuple vals tyId)
    | rawMemory (bs : List (Option UInt8)) (rels : List MiniRust.LLBC.GlobalReloc)
        (ty : MiniRust.LLBC.Ty) (gid : Nat) (pg : PolyGlobalDecl) :
        bundle.globals.find? (·.id == gid) = some pg →
        pg.bytes = some bs →
        pg.relocations = (rels.map fun r =>
          { offset := r.offset, globalId := r.globalId, targetOffset := r.targetOffset }) →
        PolyTyLowers krate ptrSize bundle ty pg.ty →
        ConstOperandLowers krate ptrSize bundle ⟨.RawMemory bs rels, ty⟩ (.Load (.Global gid [] []))
    | constant (c : MiniRust.LLBC.ConstExpr) (pc : PolyConst) (tyId : PolyTyId) :
        (match c.kind with
         | .Char _ | .FnDef _ | .Repeat _ _ | .Adt _ _ | .RawMemory _ _ => false
         | _ => true) = true →
        PolyConstLowers krate ptrSize bundle c pc →
        PolyTyLowers krate ptrSize bundle c.ty tyId →
        ConstOperandLowers krate ptrSize bundle c (.Constant pc tyId)

  inductive ConstOperandListLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
      List MiniRust.LLBC.ConstExpr → List PolyValueExpr → Prop where
    | nil : ConstOperandListLowers krate ptrSize bundle [] []
    | cons (c : MiniRust.LLBC.ConstExpr) (cs : List MiniRust.LLBC.ConstExpr)
        (v : PolyValueExpr) (vs : List PolyValueExpr) :
        ConstOperandLowers krate ptrSize bundle c v →
        ConstOperandListLowers krate ptrSize bundle cs vs →
        ConstOperandListLowers krate ptrSize bundle (c :: cs) (v :: vs)

  inductive ConstOperandAllLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (val : MiniRust.LLBC.ConstExpr) : List PolyValueExpr → Prop where
    | nil : ConstOperandAllLower krate ptrSize bundle val []
    | cons (e : PolyValueExpr) (es : List PolyValueExpr) :
        ConstOperandLowers krate ptrSize bundle val e →
        ConstOperandAllLower krate ptrSize bundle val es →
        ConstOperandAllLower krate ptrSize bundle val (e :: es)
end

/-- Declarative lowering of leaf `CastKind.Unsize` operations. -/
inductive UnsizeLeafLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.UnsizingMetadata → MiniRust.LLBC.Ty → MiniRust.LLBC.Ty →
    MiniRust.LLBC.Operand → PolyValueExpr → Prop where
  | vtableUpcastEmpty (srcTy destTy : MiniRust.LLBC.Ty) (op : MiniRust.LLBC.Operand)
      (tgt : PolyTyId) (mOp : PolyValueExpr) :
      (match derefPointeeTy? krate srcTy, derefPointeeTy? krate destTy with
       | some sPt, some dPt =>
         match pointeeVTableTraitId? krate sPt, pointeeVTableTraitId? krate dPt with
         | some sTid, some dTid => sTid = dTid
         | _, _ => True
       | _, _ => True) →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      OperandLowers krate ptrSize bundle op mOp →
      UnsizeLeafLowers krate ptrSize bundle (.VTableUpcast []) srcTy destTy op
        (.UnOp (.Cast (.Transmute tgt)) mOp)
  | constructWide (metadata : MiniRust.LLBC.UnsizingMetadata) (srcTy destTy : MiniRust.LLBC.Ty)
      (op : MiniRust.LLBC.Operand) (inner metaVal expr : PolyValueExpr) (tgt : PolyTyId) :
      (∀ p, metadata ≠ .VTableUpcast p) →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      ((needsRawPtrWrap krate srcTy = false ∧ OperandLowers krate ptrSize bundle op inner) ∨
       (needsRawPtrWrap krate srcTy = true ∧ ∃ srcPtrId mOp sPt mutbl sp,
         inner = .UnOp (.Cast (.Transmute srcPtrId)) mOp ∧
         OperandLowers krate ptrSize bundle op mOp ∧
         derefPointeeTy? krate srcTy = some sPt ∧
         bundle.polyTypes[srcPtrId]? = some (.RawPtr mutbl sp) ∧
         PolyTyLowers krate ptrSize bundle sPt sp)) →
      ((∃ len pc usizeId isPtr, metadata = .Length len ∧ metaVal = .Constant pc usizeId ∧
          bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ptrSize) isPtr) ∧
          PolyConstLowers krate ptrSize bundle len pc) ∨
       (∃ tr vc gid g tArgs cArgs trArgs metaTyId,
          metadata = .VTable tr vc ∧
          (unwrapConstCast vc).kind = .RefGlobal gid g ∧
          metaVal = .Constant (.VTablePtr gid tr.traitDeclId tArgs cArgs trArgs) metaTyId ∧
          bundle.polyTypes[metaTyId]? = some (.VTablePtr tr.traitDeclId) ∧
          PolyTyListLowers krate ptrSize bundle g.types tArgs ∧
          PolyConstListLowers krate ptrSize bundle g.constGenerics cArgs ∧
          PolyTraitRefListLowers krate ptrSize bundle g.traitRefs trArgs) ∨
       (∃ tr vc trId metaTyId,
          metadata = .VTable tr vc ∧
          (∀ gid g, (unwrapConstCast vc).kind ≠ .RefGlobal gid g) ∧
          metaVal = .Constant (.TraitVTablePtr trId tr.traitDeclId) metaTyId ∧
          bundle.polyTypes[metaTyId]? = some (.VTablePtr tr.traitDeclId) ∧
          ((∃ ptrTr, (unwrapConstCast vc).kind = .VTableRef ptrTr ∧
              PolyTraitRefLowers krate ptrSize bundle ptrTr trId) ∨
           ((∀ ptrTr, (unwrapConstCast vc).kind ≠ .VTableRef ptrTr) ∧
              PolyTraitRefLowers krate ptrSize bundle tr trId))) ∨
       ((metadata = .Unknown ∨ (∃ tr, metadata = .UnsizeClause tr) ∨
          (∃ tr, metadata = .CoerceUnsizedClause tr)) ∧
        ∃ elem len pc usizeId isPtr,
          derefPointeeTy? krate srcTy = some (.Array elem len) ∧
          metaVal = .Constant pc usizeId ∧
          bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ptrSize) isPtr) ∧
          PolyConstLowers krate ptrSize bundle len pc)) →
      ((needsRawPtrWrap krate destTy = false ∧
          expr = .BinOp (.ConstructWidePointer tgt false) (.UnOp .GetThinPointer inner) metaVal) ∨
       (needsRawPtrWrap krate destTy = true ∧ ∃ dstPtrId dPt mutbl dp,
          expr = .UnOp (.Cast (.Transmute tgt))
            (.BinOp (.ConstructWidePointer dstPtrId false) (.UnOp .GetThinPointer inner) metaVal) ∧
          derefPointeeTy? krate destTy = some dPt ∧
          bundle.polyTypes[dstPtrId]? = some (.RawPtr mutbl dp) ∧
          PolyTyLowers krate ptrSize bundle dPt dp)) →
      UnsizeLeafLowers krate ptrSize bundle metadata srcTy destTy op expr

/-- Declarative lowering of `MiniRust.LLBC.CastKind` to `PolyValueExpr`. -/
inductive CastLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.CastKind → MiniRust.LLBC.Operand → MiniRust.LLBC.Ty → PolyValueExpr → Prop where
  | scalarInt (it : MiniRust.LLBC.IntegerTy) (op : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (intOp : PolyValueExpr) :
      ((operandTy op = .Scalar .Char ∧ ∃ u32Id mOp,
          intOp = .UnOp (.Cast (.Transmute u32Id)) mOp ∧
          bundle.polyTypes[u32Id]? = some (.Int u32IntTy) ∧
          OperandLowers krate ptrSize bundle op mOp) ∨
       (operandTy op = .Scalar .Bool ∧ ∃ u8Id mOp,
          intOp = .UnOp (.Cast (.Transmute u8Id)) mOp ∧
          bundle.polyTypes[u8Id]? = some (.Int astU8IntTy) ∧
          OperandLowers krate ptrSize bundle op mOp) ∨
       (operandTy op ≠ .Scalar .Char ∧ operandTy op ≠ .Scalar .Bool ∧
          OperandLowers krate ptrSize bundle op intOp)) →
      CastLowers krate ptrSize bundle (.Scalar (.Integer it)) op destTy
        (.UnOp (.Cast (.IntToInt (integerTyToMini ptrSize it))) intOp)
  | scalarChar (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (charId : PolyTyId) (mOp : PolyValueExpr) :
      bundle.polyTypes[charId]? = some .Char →
      OperandLowers krate ptrSize bundle op mOp →
      CastLowers krate ptrSize bundle (.Scalar .Char) op destTy
        (.UnOp (.Cast (.Transmute charId)) (.UnOp (.Cast (.IntToInt u32IntTy)) mOp))
  | rawPtrCast (t : MiniRust.LLBC.Ty) (op : MiniRust.LLBC.Operand)
      (srcPt destTy : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind) (isRef : Bool)
      (srcPtId tgt : PolyTyId) (mOp : PolyValueExpr) :
      operandTy op = (if isRef then .Ref srcPt rk else .RawPtr srcPt rk) →
      PolyTyLowers krate ptrSize bundle srcPt srcPtId →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      OperandLowers krate ptrSize bundle op mOp →
      CastLowers krate ptrSize bundle (.RawPtr t) op destTy
        (.UnOp (.Cast (.RawPtrCast srcPtId tgt)) mOp)
  | rawPtrTransmute (t : MiniRust.LLBC.Ty) (op : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (tgt : PolyTyId) (mOp : PolyValueExpr) :
      PolyTyLowers krate ptrSize bundle destTy tgt →
      OperandLowers krate ptrSize bundle op mOp →
      CastLowers krate ptrSize bundle (.RawPtr t) op destTy (.UnOp (.Cast (.Transmute tgt)) mOp)
  | concretize (t : MiniRust.LLBC.Ty) (op : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (tgt : PolyTyId) (inner : PolyValueExpr) :
      isLeafPtrTy krate (operandTy op) = true →
      isLeafPtrTy krate destTy = true →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      ((needsRawPtrWrap krate (operandTy op) = false ∧
          OperandLowers krate ptrSize bundle op inner) ∨
       (needsRawPtrWrap krate (operandTy op) = true ∧ ∃ srcPtrId mOp sPt mutbl sp,
          inner = .UnOp (.Cast (.Transmute srcPtrId)) mOp ∧
          OperandLowers krate ptrSize bundle op mOp ∧
          derefPointeeTy? krate (operandTy op) = some sPt ∧
          bundle.polyTypes[srcPtrId]? = some (.RawPtr mutbl sp) ∧
          PolyTyLowers krate ptrSize bundle sPt sp)) →
      CastLowers krate ptrSize bundle (.Concretize t []) op destTy
        (.UnOp (.Cast (.Transmute tgt)) (.UnOp .GetThinPointer inner))
  | transmuteLike (ck : MiniRust.LLBC.CastKind) (op : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (tgt : PolyTyId) (mOp : PolyValueExpr) :
      ((∃ t, ck = .Transmute t) ∨ (∃ t, ck = .FnPtr t) ∨ ck = .Other "Subtype") →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      OperandLowers krate ptrSize bundle op mOp →
      CastLowers krate ptrSize bundle ck op destTy (.UnOp (.Cast (.Transmute tgt)) mOp)
  | fnDefToFnPtrFun (op : MiniRust.LLBC.Operand) (fp : MiniRust.LLBC.FnPtr)
      (destTy : MiniRust.LLBC.Ty) (fr : PolyFunRef) (tgt : PolyTyId) :
      operandTy op = .FnDef fp →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      PolyCalleeLowers krate ptrSize bundle fp (.Fun fr) →
      CastLowers krate ptrSize bundle (.Other "FnDefToFnPtr") op destTy
        (.Constant (.FnPtr fr.funId fr.typeArgs fr.constArgs fr.traitRefs) tgt)
  | fnDefToFnPtrTrait (op : MiniRust.LLBC.Operand) (fp : MiniRust.LLBC.FnPtr)
      (destTy : MiniRust.LLBC.Ty) (trId : TraitRefId) (mid : Nat)
      (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (selfTy? : Option PolyTyId) (tgt : PolyTyId) :
      operandTy op = .FnDef fp →
      PolyTyLowers krate ptrSize bundle destTy tgt →
      PolyCalleeLowers krate ptrSize bundle fp (.Trait trId mid tArgs cArgs trArgs selfTy?) →
      CastLowers krate ptrSize bundle (.Other "FnDefToFnPtr") op destTy
        (.Constant (.TraitFnPtr trId mid tArgs cArgs trArgs selfTy?) tgt)
  | fnPtrToUnsafe (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (expr : PolyValueExpr) :
      OperandLowers krate ptrSize bundle op expr →
      CastLowers krate ptrSize bundle (.Other "FnPtrToUnsafe") op destTy expr
  | unsize (t : MiniRust.LLBC.Ty) (metadata : MiniRust.LLBC.UnsizingMetadata) (path : List Nat)
      (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty) (expr : PolyValueExpr) :
      (path.isEmpty || isLeafPtrTy krate destTy) = true →
      isLeafPtrTy krate (operandTy op) = true →
      isLeafPtrTy krate destTy = true →
      UnsizeLeafLowers krate ptrSize bundle metadata (operandTy op) destTy op expr →
      CastLowers krate ptrSize bundle (.Unsize t metadata path) op destTy expr

def binOpKindLowers (isBool : Bool) : MiniRust.LLBC.BinOp → PolyBinOp → Bool
  | .Add .Wrap, .Int .Add | .Add .UB, .Int .AddUnchecked
  | .Sub .Wrap, .Int .Sub | .Sub .UB, .Int .SubUnchecked
  | .Mul .Wrap, .Int .Mul | .Mul .UB, .Int .MulUnchecked
  | .Div .Wrap, .Int .Div | .Div .UB, .Int .Div
  | .Rem .Wrap, .Int .Rem | .Rem .UB, .Int .Rem
  | .Shl .Wrap, .Int .Shl | .Shl .UB, .Int .ShlUnchecked
  | .Shr .Wrap, .Int .Shr | .Shr .UB, .Int .ShrUnchecked
  | .AddChecked, .IntWithOverflow .Add
  | .SubChecked, .IntWithOverflow .Sub
  | .MulChecked, .IntWithOverflow .Mul
  | .Eq, .Rel .Eq | .Ne, .Rel .Ne | .Lt, .Rel .Lt
  | .Le, .Rel .Le | .Gt, .Rel .Gt | .Ge, .Rel .Ge
  | .Cmp, .Rel .Cmp => true
  | .BitAnd, op => if isBool then op == .BoolBitAnd else op == .Int .BitAnd
  | .BitOr, op => if isBool then op == .BoolBitOr else op == .Int .BitOr
  | .BitXor, op => if isBool then op == .BoolXor else op == .Int .BitXor
  | _, _ => false

/-- Pattern-unwrapping operand lowering used by `Rvalue.BinaryOp`. -/
inductive PatOperandLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.Operand → PolyValueExpr → Prop where
  | patterned (op : MiniRust.LLBC.Operand) (base : MiniRust.LLBC.Ty)
      (pat : MiniRust.LLBC.TypePattern) (uty : PolyTyId) (mOp : PolyValueExpr) :
      operandTy op = .Pattern base pat →
      PolyTyLowers krate ptrSize bundle (unwrapPatternTy (.Pattern base pat)) uty →
      OperandLowers krate ptrSize bundle op mOp →
      PatOperandLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute uty)) mOp)
  | plain (op : MiniRust.LLBC.Operand) (e : PolyValueExpr) :
      (∀ b p, operandTy op ≠ .Pattern b p) →
      OperandLowers krate ptrSize bundle op e →
      PatOperandLowers krate ptrSize bundle op e

/-- Declarative lowering of `MiniRust.LLBC.Rvalue` (at destination type `destTy`) to `PolyValueExpr`. -/
inductive RvalueLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.Rvalue → MiniRust.LLBC.Ty → PolyValueExpr → Prop where
  | use (op : MiniRust.LLBC.Operand) (w : Bool) (destTy : MiniRust.LLBC.Ty) (e : PolyValueExpr) :
      OperandLowers krate ptrSize bundle op e →
      RvalueLowers krate ptrSize bundle (.Use op w) destTy e
  | ref (place : MiniRust.LLBC.Place) (bk : MiniRust.LLBC.BorrowKind)
      (destTy : MiniRust.LLBC.Ty) (target : PolyPlaceExpr) (ptrTy pt : PolyTyId) :
      PlaceLowers krate ptrSize bundle place target →
      bundle.polyTypes[ptrTy]? = some (.Ref
        (match bk with | .Mut | .TwoPhaseMut | .UniqueImmutable => .Mutable | _ => .Immutable) pt) →
      PolyTyLowers krate ptrSize bundle place.ty pt →
      RvalueLowers krate ptrSize bundle (.Ref place bk) destTy (.AddrOf target ptrTy)
  | rawPtr (place : MiniRust.LLBC.Place) (rk : MiniRust.LLBC.RefKind)
      (destTy : MiniRust.LLBC.Ty) (target : PolyPlaceExpr) (ptrTy pt : PolyTyId) (m : Mutability) :
      PlaceLowers krate ptrSize bundle place target →
      bundle.polyTypes[ptrTy]? = some (.RawPtr m pt) →
      PolyTyLowers krate ptrSize bundle place.ty pt →
      RvalueLowers krate ptrSize bundle (.RawPtr place rk) destTy (.AddrOf target ptrTy)
  | discriminant (place : MiniRust.LLBC.Place) (destTy : MiniRust.LLBC.Ty)
      (mp : PolyPlaceExpr) (ptId : PolyTyId) (expr : PolyValueExpr) :
      PlaceLowers krate ptrSize bundle place mp →
      PolyTyLowers krate ptrSize bundle place.ty ptId →
      ((∃ b pat it tgt, destTy = .Pattern b pat ∧
          unwrapPatternTy destTy = .Scalar (.Integer it) ∧
          PolyTyLowers krate ptrSize bundle destTy tgt ∧
          expr = .UnOp (.Cast (.Transmute tgt))
            (.UnOp (.Cast (.IntToInt (integerTyToMini ptrSize it)))
              (.GetDiscriminant mp (some ptId)))) ∨
       ((∀ b pat, destTy ≠ .Pattern b pat) ∧ ∃ it, destTy = .Scalar (.Integer it) ∧
          expr = .UnOp (.Cast (.IntToInt (integerTyToMini ptrSize it)))
            (.GetDiscriminant mp (some ptId))) ∨
       ((∀ it, unwrapPatternTy destTy ≠ .Scalar (.Integer it)) ∧
          expr = .GetDiscriminant mp (some ptId))) →
      RvalueLowers krate ptrSize bundle (.Discriminant place) destTy expr
  | aggVariant (ref : MiniRust.LLBC.TypeDeclRef) (vid : Nat) (fid? : Option Nat)
      (ops : List MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (vals : List PolyValueExpr) (tyId : PolyTyId) :
      PolyTyLowers krate ptrSize bundle destTy tyId →
      Forall2 (OperandLowers krate ptrSize bundle) ops vals →
      RvalueLowers krate ptrSize bundle (.Aggregate (.Adt ref (some vid) fid?) ops) destTy
        (.Variant ref.id vid (.Tuple vals tyId) tyId)
  | aggUnion (ref : MiniRust.LLBC.TypeDeclRef) (fid : Nat)
      (o : MiniRust.LLBC.Operand) (os : List MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (v : PolyValueExpr) (tyId : PolyTyId) :
      PolyTyLowers krate ptrSize bundle destTy tyId →
      OperandLowers krate ptrSize bundle o v →
      RvalueLowers krate ptrSize bundle (.Aggregate (.Adt ref none (some fid)) (o :: os)) destTy
        (.Union fid v tyId)
  | aggNonNull (ref : MiniRust.LLBC.TypeDeclRef) (o : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (v : PolyValueExpr) (tyId : PolyTyId) :
      isNonNullRef krate ref = true →
      PolyTyLowers krate ptrSize bundle destTy tyId →
      OperandLowers krate ptrSize bundle o v →
      RvalueLowers krate ptrSize bundle (.Aggregate (.Adt ref none none) [o]) destTy
        (.UnOp (.Cast (.Transmute tyId)) v)
  | aggBoxOrDyn (ref : MiniRust.LLBC.TypeDeclRef) (o : MiniRust.LLBC.Operand)
      (os : List MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (v : PolyValueExpr) (tyId : PolyTyId) :
      isNonNullRef krate ref = false →
      (isLoweredBoxTy krate destTy || isDynMetadataTy krate destTy) = true →
      PolyTyLowers krate ptrSize bundle destTy tyId →
      OperandLowers krate ptrSize bundle o v →
      RvalueLowers krate ptrSize bundle (.Aggregate (.Adt ref none none) (o :: os)) destTy
        (.UnOp (.Cast (.Transmute tyId)) v)
  | aggTuple (ref : MiniRust.LLBC.TypeDeclRef) (ops : List MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (vals : List PolyValueExpr) (tyId : PolyTyId) :
      isNonNullRef krate ref = false →
      (isLoweredBoxTy krate destTy || isDynMetadataTy krate destTy) = false →
      PolyTyLowers krate ptrSize bundle destTy tyId →
      Forall2 (OperandLowers krate ptrSize bundle) ops vals →
      RvalueLowers krate ptrSize bundle (.Aggregate (.Adt ref none none) ops) destTy
        (.Tuple vals tyId)
  | aggArray (elemTy : MiniRust.LLBC.Ty) (len : MiniRust.LLBC.ConstExpr)
      (ops : List MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (vals : List PolyValueExpr) (tyId : PolyTyId) :
      PolyTyLowers krate ptrSize bundle destTy tyId →
      Forall2 (OperandLowers krate ptrSize bundle) ops vals →
      RvalueLowers krate ptrSize bundle (.Aggregate (.Array elemTy len) ops) destTy
        (.Tuple vals tyId)
  | aggRawPtr (elemTy : MiniRust.LLBC.Ty) (rk : MiniRust.LLBC.RefKind)
      (tOp mOp : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (thin metaVal : PolyValueExpr) (tyId : PolyTyId) :
      PolyTyLowers krate ptrSize bundle destTy tyId →
      OperandLowers krate ptrSize bundle tOp thin →
      OperandLowers krate ptrSize bundle mOp metaVal →
      RvalueLowers krate ptrSize bundle (.Aggregate (.RawPtr elemTy rk) [tOp, mOp]) destTy
        (.BinOp (.ConstructWidePointer tyId true) thin metaVal)
  | unaryNotBool (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty) (mOp : PolyValueExpr) :
      operandTy op = .Scalar .Bool →
      OperandLowers krate ptrSize bundle op mOp →
      RvalueLowers krate ptrSize bundle (.UnaryOp .Not op) destTy (.UnOp .BoolNot mOp)
  | unaryNotInt (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty) (mOp : PolyValueExpr) :
      operandTy op ≠ .Scalar .Bool →
      OperandLowers krate ptrSize bundle op mOp →
      RvalueLowers krate ptrSize bundle (.UnaryOp .Not op) destTy (.UnOp (.Int .BitNot) mOp)
  | unaryNegWrap (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty) (mOp : PolyValueExpr) :
      OperandLowers krate ptrSize bundle op mOp →
      RvalueLowers krate ptrSize bundle (.UnaryOp (.Neg .Wrap) op) destTy (.UnOp (.Int .Neg) mOp)
  | unaryNegUb (op : MiniRust.LLBC.Operand) (it : MiniRust.LLBC.IntegerTy)
      (destTy : MiniRust.LLBC.Ty) (ity : PolyTyId) (isPtr : Bool) (mOp : PolyValueExpr) :
      unwrapPatternTy (operandTy op) = .Scalar (.Integer it) →
      bundle.polyTypes[ity]? = some (.Int (integerTyToMini ptrSize it) isPtr) →
      OperandLowers krate ptrSize bundle op mOp →
      RvalueLowers krate ptrSize bundle (.UnaryOp (.Neg .UB) op) destTy
        (.BinOp (.Int .SubUnchecked) (.Constant (.Int 0 (integerTyToMini ptrSize it)) ity) mOp)
  | unaryCast (ck : MiniRust.LLBC.CastKind) (op : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (expr : PolyValueExpr) :
      CastLowers krate ptrSize bundle ck op destTy expr →
      RvalueLowers krate ptrSize bundle (.UnaryOp (.Cast ck) op) destTy expr
  | unaryPtrMetadata (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (destPolyTy : PolyTyId) (mOp ptrVal : PolyValueExpr) :
      PolyTyLowers krate ptrSize bundle destTy destPolyTy →
      OperandLowers krate ptrSize bundle op mOp →
      MetadataPtrCoerces krate ptrSize bundle (operandTy op) mOp ptrVal →
      RvalueLowers krate ptrSize bundle (.UnaryOp .PtrMetadata op) destTy
        (.UnOp (.GetUserMetadata destPolyTy) ptrVal)
  | unaryVTableLookup (tref : MiniRust.LLBC.TypeDeclRef) (fieldKey : String)
      (op : MiniRust.LLBC.Operand) (destTy : MiniRust.LLBC.Ty)
      (td : MiniRust.LLBC.TypeDecl) (idx : Nat) (vtExpr expr : PolyValueExpr) :
      (fieldKey == "Drop" || fieldKey.startsWith "Method:") = true →
      getTypeDecl? krate tref.id = some td →
      (td.vtableFields.find? (·.1 == fieldKey)).map Prod.snd = some idx →
      (let isAlreadyVtPtr := match operandTy op, td.vtableTraitId with
         | .Ref pt _, some vtTid | .RawPtr pt _, some vtTid =>
           vtablePointeeTraitId? krate pt == some vtTid
         | _, _ => false
       (isAlreadyVtPtr = true ∧ OperandLowers krate ptrSize bundle op vtExpr) ∨
       (isAlreadyVtPtr = false ∧ td.vtableTraitId = none ∧
          OperandLowers krate ptrSize bundle op vtExpr) ∨
       (isAlreadyVtPtr = false ∧ ∃ vtTid vtPtrTy mOp,
          td.vtableTraitId = some vtTid ∧
          vtExpr = .UnOp (.Cast (.Transmute vtPtrTy)) mOp ∧
          bundle.polyTypes[vtPtrTy]? = some (.VTablePtr vtTid) ∧
          OperandLowers krate ptrSize bundle op mOp)) →
      (((∃ a r v ins out br, destTy = .FnPtr a r v ins out br) ∧
          expr = .UnOp (.VTableMethodLookup idx) vtExpr) ∨
       ((∀ a r v ins out br, destTy ≠ .FnPtr a r v ins out br) ∧ ∃ tgt,
          PolyTyLowers krate ptrSize bundle destTy tgt ∧
          expr = .UnOp (.Cast (.Transmute tgt)) (.UnOp (.VTableMethodLookup idx) vtExpr))) →
      RvalueLowers krate ptrSize bundle (.UnaryOp (.VTableLookup tref fieldKey) op) destTy expr
  | binaryOp (op : MiniRust.LLBC.BinOp) (lhs rhs : MiniRust.LLBC.Operand)
      (destTy : MiniRust.LLBC.Ty) (pop : PolyBinOp) (l r expr : PolyValueExpr) :
      binOpKindLowers (match unwrapPatternTy (operandTy lhs) with | .Scalar .Bool => true | _ => false)
        op pop = true →
      ((unwrapPatternTy (operandTy lhs) = .Scalar .Char ∧ ∃ rel u32L u32R l0 r0,
          pop = .Rel rel ∧
          l = .UnOp (.Cast (.Transmute u32L)) l0 ∧
          r = .UnOp (.Cast (.Transmute u32R)) r0 ∧
          bundle.polyTypes[u32L]? = some (.Int u32IntTy) ∧
          bundle.polyTypes[u32R]? = some (.Int u32IntTy) ∧
          PatOperandLowers krate ptrSize bundle lhs l0 ∧
          PatOperandLowers krate ptrSize bundle rhs r0) ∨
       (unwrapPatternTy (operandTy lhs) ≠ .Scalar .Char ∧
          PatOperandLowers krate ptrSize bundle lhs l ∧
          PatOperandLowers krate ptrSize bundle rhs r)) →
      (((op ≠ .Cmp ∨ ∃ it, destTy = .Scalar (.Integer it)) ∧ expr = .BinOp pop l r) ∨
       (op = .Cmp ∧ (∀ it, destTy ≠ .Scalar (.Integer it)) ∧ ∃ ordTy,
          PolyTyLowers krate ptrSize bundle destTy ordTy ∧
          expr = .UnOp (.Cast (.Transmute ordTy)) (.BinOp pop l r))) →
      RvalueLowers krate ptrSize bundle (.BinaryOp op lhs rhs) destTy expr
  | nullarySizeOf (ty destTy : MiniRust.LLBC.Ty) (pty : PolyTyId) :
      PolyTyLowers krate ptrSize bundle ty pty →
      RvalueLowers krate ptrSize bundle (.NullaryOp .SizeOf ty) destTy (.SizeOf pty)
  | nullaryAlignOf (ty destTy : MiniRust.LLBC.Ty) (pty : PolyTyId) :
      PolyTyLowers krate ptrSize bundle ty pty →
      RvalueLowers krate ptrSize bundle (.NullaryOp .AlignOf ty) destTy (.AlignOf pty)
  | nullaryUbChecks (ty destTy : MiniRust.LLBC.Ty) (bid : PolyTyId) :
      bundle.polyTypes[bid]? = some .Bool →
      RvalueLowers krate ptrSize bundle (.NullaryOp .UbChecks ty) destTy
        (.Constant (.Bool krate.runtimeChecks.ubChecks) bid)
  | nullaryOverflowChecks (ty destTy : MiniRust.LLBC.Ty) (bid : PolyTyId) :
      bundle.polyTypes[bid]? = some .Bool →
      RvalueLowers krate ptrSize bundle (.NullaryOp .OverflowChecks ty) destTy
        (.Constant (.Bool krate.runtimeChecks.overflowChecks) bid)
  | nullaryContractChecks (ty destTy : MiniRust.LLBC.Ty) (bid : PolyTyId) :
      bundle.polyTypes[bid]? = some .Bool →
      RvalueLowers krate ptrSize bundle (.NullaryOp .ContractChecks ty) destTy
        (.Constant (.Bool krate.runtimeChecks.contractChecks) bid)
  | lenConst (place : MiniRust.LLBC.Place) (ty : MiniRust.LLBC.Ty) (c : MiniRust.LLBC.ConstExpr)
      (destTy : MiniRust.LLBC.Ty) (pc : PolyConst) (usizeId : PolyTyId) (isPtr : Bool) :
      bundle.polyTypes[usizeId]? = some (.Int (usizeIntTy ptrSize) isPtr) →
      PolyConstLowers krate ptrSize bundle c pc →
      RvalueLowers krate ptrSize bundle (.Len place ty (some c)) destTy (.Constant pc usizeId)
  | lenSlice (place : MiniRust.LLBC.Place) (ty destTy : MiniRust.LLBC.Ty)
      (mp : PolyPlaceExpr) (ptrTy pt : PolyTyId) (m : Mutability) :
      PlaceLowers krate ptrSize bundle place mp →
      bundle.polyTypes[ptrTy]? = some (.RawPtr m pt) →
      PolyTyLowers krate ptrSize bundle place.ty pt →
      RvalueLowers krate ptrSize bundle (.Len place ty none) destTy
        (.UnOp .GetMetadata (.AddrOf mp ptrTy))
  | repeatTuple (val : MiniRust.LLBC.Operand) (elemTy : MiniRust.LLBC.Ty)
      (iv : MiniRust.LLBC.IntegerValue) (cntTy destTy : MiniRust.LLBC.Ty)
      (elems : List PolyValueExpr) (tyId : PolyTyId) :
      iv.value ≥ 0 →
      elems.length = iv.value.toNat →
      PolyTyLowers krate ptrSize bundle destTy tyId →
      (∀ e ∈ elems, OperandLowers krate ptrSize bundle val e) →
      RvalueLowers krate ptrSize bundle (.Repeat val elemTy ⟨.Integer iv, cntTy⟩) destTy
        (.Tuple elems tyId)
  | repeatDynamic (val : MiniRust.LLBC.Operand) (elemTy : MiniRust.LLBC.Ty)
      (count : MiniRust.LLBC.ConstExpr) (destTy : MiniRust.LLBC.Ty)
      (mv : PolyValueExpr) (mCnt : PolyConst) (tyId : PolyTyId) :
      (∀ iv, count.kind ≠ .Integer iv) →
      OperandLowers krate ptrSize bundle val mv →
      PolyConstLowers krate ptrSize bundle count mCnt →
      PolyTyLowers krate ptrSize bundle destTy tyId →
      RvalueLowers krate ptrSize bundle (.Repeat val elemTy count) destTy (.Repeat mv mCnt tyId)
  | shallowInitBox (op : MiniRust.LLBC.Operand) (ty destTy : MiniRust.LLBC.Ty)
      (tyId : PolyTyId) (v : PolyValueExpr) :
      PolyTyLowers krate ptrSize bundle destTy tyId →
      OperandLowers krate ptrSize bundle op v →
      RvalueLowers krate ptrSize bundle (.ShallowInitBox op ty) destTy
        (.UnOp (.Cast (.Transmute tyId)) v)

/-- Declarative lowering of `Switch` scrutinees. -/
inductive SwitchScrutLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.Operand → PolyValueExpr → Prop where
  | enumDiscriminant (p : MiniRust.LLBC.Place) (isMove : Bool)
      (mPlace : PolyPlaceExpr) (ptOpt : Option PolyTyId) :
      isEnumPlaceTy krate p.ty = true →
      PlaceLowers krate ptrSize bundle p mPlace →
      (∀ ptId, ptOpt = some ptId → PolyTyLowers krate ptrSize bundle p.ty ptId) →
      SwitchScrutLowers krate ptrSize bundle (if isMove then .Move p else .Copy p)
        (.GetDiscriminant mPlace ptOpt)
  | boolTransmute (op : MiniRust.LLBC.Operand) (mOp : PolyValueExpr) (u8Id : PolyTyId) :
      operandTy op = .Scalar .Bool →
      OperandLowers krate ptrSize bundle op mOp →
      bundle.polyTypes[u8Id]? = some (.Int astU8IntTy) →
      SwitchScrutLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute u8Id)) mOp)
  | charTransmute (op : MiniRust.LLBC.Operand) (mOp : PolyValueExpr) (u32Id : PolyTyId) :
      operandTy op = .Scalar .Char →
      OperandLowers krate ptrSize bundle op mOp →
      bundle.polyTypes[u32Id]? = some (.Int u32IntTy) →
      SwitchScrutLowers krate ptrSize bundle op (.UnOp (.Cast (.Transmute u32Id)) mOp)
  | direct (op : MiniRust.LLBC.Operand) (mOp : PolyValueExpr) :
      (∃ it, unwrapPatternTy (operandTy op) = .Scalar (.Integer it)) →
      OperandLowers krate ptrSize bundle op mOp →
      SwitchScrutLowers krate ptrSize bundle op mOp

/-- Declarative lowering of a single call argument (`Operand` → `PolyArgumentExpr`). -/
inductive CallArgLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    MiniRust.LLBC.Operand → PolyArgumentExpr → Prop where
  | moveInPlace (p : MiniRust.LLBC.Place) (mp : PolyPlaceExpr) :
      (∀ b, p.kind ≠ .Projection b .PtrMetadata) →
      packedSubsliceInfoAny? krate p = none →
      placePackedMinAlignAny? krate p = none →
      PlaceLowers krate ptrSize bundle p mp →
      CallArgLowers krate ptrSize bundle (.Move p) (.InPlace mp)
  | movePtrMetaByVal (base : MiniRust.LLBC.Place) (ty : MiniRust.LLBC.Ty) (mv : PolyValueExpr) :
      OperandLowers krate ptrSize bundle (.Move ⟨.Projection base .PtrMetadata, ty⟩) mv →
      CallArgLowers krate ptrSize bundle (.Move ⟨.Projection base .PtrMetadata, ty⟩) (.ByValue mv)
  | movePackedSubByVal (p : MiniRust.LLBC.Place) (mv : PolyValueExpr) :
      (packedSubsliceInfoAny? krate p).isSome = true →
      OperandLowers krate ptrSize bundle (.Move p) mv →
      CallArgLowers krate ptrSize bundle (.Move p) (.ByValue mv)
  | copyByVal (p : MiniRust.LLBC.Place) (mv : PolyValueExpr) :
      OperandLowers krate ptrSize bundle (.Copy p) mv →
      CallArgLowers krate ptrSize bundle (.Copy p) (.ByValue mv)
  | constByVal (c : MiniRust.LLBC.ConstExpr) (mv : PolyValueExpr) :
      OperandLowers krate ptrSize bundle (.Const c) mv →
      CallArgLowers krate ptrSize bundle (.Const c) (.ByValue mv)

abbrev CallArgsLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :=
  Forall2 (CallArgLowers krate ptrSize bundle)

end ExprLoweringRelations

/-! ## Section 4: Declarative Structured CFG & Synthesized Function Lowering (`FunDeclLowers`) -/

section FunLoweringRelations

inductive AstBoxAdtOpsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (locals : List (Nat × PolyTyId)) (userLocals : List Nat) :
    List MiniRust.LLBC.Operand → List Nat → List PolyStatement → Prop where
  | nil : AstBoxAdtOpsLower krate ptrSize bundle locals userLocals [] [] []
  | cons (op : MiniRust.LLBC.Operand) (ops : List MiniRust.LLBC.Operand)
      (tmp : Nat) (tmps : List Nat) (ptyId : PolyTyId) (mOp : PolyValueExpr)
      (restSs : List PolyStatement) :
      tmp ∉ userLocals →
      lookupLocal? locals tmp = some ptyId →
      PolyTyLowers krate ptrSize bundle (operandTy op) ptyId →
      OperandLowers krate ptrSize bundle op mOp →
      AstBoxAdtOpsLower krate ptrSize bundle locals userLocals ops tmps restSs →
      AstBoxAdtOpsLower krate ptrSize bundle locals userLocals (op :: ops) (tmp :: tmps)
        (.StorageLive tmp :: .Assign (.Local tmp) mOp :: restSs)

def checkCallRegularAbi (krate : Crate) (fp : MiniRust.LLBC.FnPtr) (cc : CallingConvention) : Bool :=
  match fp.kind with
  | .Fun fid =>
    match getFunDecl? krate fid with
    | some f => !f.signature.isVariadic &&
      lowerAbiToCallingConv? f.signature.abi (isFnTraitFunDeclPure krate f) == some cc
    | none => cc == .Rust
  | .Trait tr mid =>
    match (getTraitDecl? krate tr.traitDeclId).bind (fun td => (td.methodSigs[mid]?).join) with
    | some msig => !msig.isVariadic &&
      lowerAbiToCallingConv? msig.abi (isFnTraitDeclPure krate tr.traitDeclId) == some cc
    | none => cc == .Rust
  | .Builtin _ => false

def checkCallIndirectAbi (argCount : Nat) (fnFunc : MiniRust.LLBC.FnOperand)
    (cc : CallingConvention) : Bool :=
  match fnFunc with
  | .Move place =>
    let allowRc := match place.kind with | .Local lid => lid > argCount | _ => false
    match place.ty with
    | .FnPtr abi _ isVar _ _ _ => !isVar && lowerAbiToCallingConv? abi allowRc == some cc
    | _ => cc == .Rust
  | .Const c =>
    match c.ty with
    | .FnPtr abi _ isVar _ _ _ => !isVar && lowerAbiToCallingConv? abi false == some cc
    | _ => cc == .Rust
  | .Regular _ => false

mutual
  /-- Declarative lowering of `List MiniRust.LLBC.Statement` into `pf.blocks` at `(curBb, stmtIdx)`. -/
  inductive AstStmtsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) (pf : PolyFunction)
      (argCount : Nat) (userLocals : List Nat) :
      Bool → Bool → Bool → BbKind → List Nat → Nat → Nat → PolyStructuredExits →
      List MiniRust.LLBC.Statement → Prop where
    | nilEmpty (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb : Nat) (exits : PolyStructuredExits) :
        exits.normal = some curBb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks curBb 0 exits []
    | nilGoto (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx next : Nat) (fullSs : List PolyStatement)
        (exits : PolyStructuredExits) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto next, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] → exits.normal = some next →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits []
    | nilReturn (allowEmpty : Bool) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Return, kind := .Regular } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty false true
          .Regular disabledBrks curBb stmtIdx exits []
    | nilRetGoto (allowEmpty : Bool) (disabledBrks : List Nat) (curBb stmtIdx retBb : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto retBb, kind := .Regular } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] → exits.ret = some retBb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty false true
          .Regular disabledBrks curBb stmtIdx exits []
    | nilResumeUnwind (allowEmpty : Bool) (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .ResumeUnwind, kind := .Cleanup } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty true true
          .Cleanup disabledBrks curBb stmtIdx exits []
    | nilAbort (allowEmpty : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx : Nat) (fullSs : List PolyStatement) (exits : PolyStructuredExits) :
        exits.normal = none → expectedKind ≠ .Cleanup →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Intrinsic .Abort [] (.Local 0) none,
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty true true
          expectedKind disabledBrks curBb stmtIdx exits []
    | nop (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (curBb stmtIdx : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Nop :: rest)
    | storageLiveSkip (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = true →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.StorageLive loc :: rest)
    | storageLiveEmit (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = false → loc ∈ userLocals →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.StorageLive loc) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.StorageLive loc :: rest)
    | storageDeadSkip (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = true →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.StorageDead loc :: rest)
    | storageDeadEmit (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx loc : Nat) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        (loc == 0 || loc ≤ argCount) = false → loc ∈ userLocals →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.StorageDead loc) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.StorageDead loc :: rest)
    | placeMention (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits)
        (place : MiniRust.LLBC.Place) (mPlace : PolyPlaceExpr)
        (rest : List MiniRust.LLBC.Statement) :
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.PlaceMention mPlace) →
        PlaceLowers krate ptrSize bundle place mPlace →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.PlaceMention place :: rest)
    | setDiscriminant (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits)
        (dest : MiniRust.LLBC.Place) (ref : MiniRust.LLBC.TypeDeclRef)
        (vid : MiniRust.LLBC.VariantId) (mDest : PolyPlaceExpr)
        (rest : List MiniRust.LLBC.Statement) :
        dest.ty = .Adt ref →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind =
          some (.SetDiscriminant mDest ref.id vid) →
        PlaceLowers krate ptrSize bundle dest mDest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.SetDiscriminant dest vid :: rest)
    | assignSimple (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits)
        (dest : MiniRust.LLBC.Place) (rval : MiniRust.LLBC.Rvalue)
        (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (withRetag : Bool)
        (rest : List MiniRust.LLBC.Statement) :
        withRetag = (rvalueNeedsRetag rval && !tyDefinitelyNoRetag krate dest.ty) →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some (.Assign mDest mRval) →
        PlaceLowers krate ptrSize bundle dest mDest →
        RvalueLowers krate ptrSize bundle rval dest.ty mRval →
        (withRetag = true → polyBlockStmtAtKind? pf.blocks curBb (stmtIdx + 1) expectedKind =
          some (.Validate mDest false)) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + (if withRetag then 2 else 1)) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Assign dest rval :: rest)
    | assignBoxDerefTransmute (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits)
        (dest : MiniRust.LLBC.Place) (op : MiniRust.LLBC.Operand)
        (srcPlace boxPlace : MiniRust.LLBC.Place) (elem : MiniRust.LLBC.ProjectionElem)
        (mDest : PolyPlaceExpr) (tgt : PolyTyId) (innerVal : PolyValueExpr)
        (rest : List MiniRust.LLBC.Statement) :
        (op = .Copy srcPlace ∨ op = .Move srcPlace) → srcPlace.kind = .Projection boxPlace elem →
        polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind =
          some (.Assign mDest (.UnOp (.Cast (.Transmute tgt)) innerVal)) →
        PlaceLowers krate ptrSize bundle dest mDest →
        PolyTyLowers krate ptrSize bundle dest.ty tgt →
        ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy krate boxPlace.ty = true ∧
            PlaceLowers krate ptrSize bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
         OperandLowers krate ptrSize bundle op innerVal) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + 1) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits
          (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest)
    | assignBoxAdt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (exits : PolyStructuredExits)
        (dest : MiniRust.LLBC.Place) (ref : MiniRust.LLBC.TypeDeclRef)
        (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand)
        (ptrTmp : Nat) (extraTmps : List Nat) (mDest : PolyPlaceExpr) (destTyId : PolyTyId)
        (withRetag : Bool) (initStmts boxSlice fullSs : List PolyStatement)
        (term : PolyTerminator) (rest : List MiniRust.LLBC.Statement) :
        isLoweredBoxTy krate dest.ty = true → withRetag = (!tyDefinitelyNoRetag krate dest.ty) →
        (ptrTmp :: extraTmps).Nodup →
        AstBoxAdtOpsLower krate ptrSize bundle pf.locals userLocals (ptrOp :: extraOps)
          (ptrTmp :: extraTmps) initStmts →
        PlaceLowers krate ptrSize bundle dest mDest →
        PolyTyLowers krate ptrSize bundle dest.ty destTyId →
        boxSlice = initStmts ++
          [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
          ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
          (if withRetag then [.Validate mDest false] else []) →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx + boxSlice.length ≤ fullSs.length →
        (fullSs.drop stmtIdx).take boxSlice.length = boxSlice →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb (stmtIdx + boxSlice.length) exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits
          (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest)
    | returnStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (fullSs : List PolyStatement)
        (term : PolyTerminator) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        ((expectedKind = .Regular ∧ term = .Return) ∨
         (expectedKind ≠ .Regular ∧ term = .Intrinsic .Abort [] (.Local 0) none) ∨
         (expectedKind = .Regular ∧ ∃ retBb, term = .Goto retBb ∧ exits.ret = some retBb)) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Return :: rest)
    | breakStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx depth target : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        depth ∉ disabledBrks → exits.brk[depth]? = some target →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto target, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Break depth :: rest)
    | continueStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx depth target : Nat)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        exits.cont[depth]? = some target →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto target, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Continue depth :: rest)
    | unreachableStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (fullSs : List PolyStatement)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Unreachable, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.UndefinedBehavior :: rest)
    | unwindResumeStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (fullSs : List PolyStatement)
        (term : PolyTerminator) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        ((expectedKind = .Cleanup ∧ term = .ResumeUnwind) ∨
         (expectedKind ≠ .Cleanup ∧ term = .Intrinsic .Abort [] (.Local 0) none)) →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.UnwindResume :: rest)
    | unwindTerminateStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (funId : MiniRust.LLBC.FunDeclId)
        (fullSs : List PolyStatement) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Intrinsic .Abort [] (.Local 0) none,
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.UnwindTerminate funId :: rest)
    | panicStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat) (call : MiniRust.LLBC.Call)
        (onUnwind : MiniRust.LLBC.Block) (fullSs : List PolyStatement)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Intrinsic .Abort [] (.Local 0) none,
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Panic call onUnwind :: rest)
    | assertStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx abortBb nextOut : Nat)
        (data : MiniRust.LLBC.AssertData) (onUnwind : MiniRust.LLBC.Block)
        (fullSs : List PolyStatement) (u8Id : PolyTyId) (mCond : PolyValueExpr)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs,
                 terminator := .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond)
                   [(if data.expected then 1 else 0, nextOut)] abortBb,
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        operandTy data.cond = .Scalar .Bool →
        OperandLowers krate ptrSize bundle data.cond mCond →
        bundle.polyTypes[u8Id]? = some (.Int astU8IntTy) →
        lookupBlock? pf.blocks abortBb =
          some { statements := [],
                 terminator := if data.onFailureIsUb then .Unreachable
                   else .Intrinsic .Abort [] (.Local 0) none,
                 kind := expectedKind } →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Assert data onUnwind :: rest)
    | loopStmtCont (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx headerBb afterBb : Nat)
        (fullSs : List PolyStatement) (body : MiniRust.LLBC.Block)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto headerBb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals false inCleanup false
          expectedKind (disabledBrks.map (· + 1)) headerBb 0
          (exits.enterLoop afterBb headerBb) body.statements →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks afterBb 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Loop body :: rest)
    | loopStmtDiv (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx headerBb : Nat)
        (fullSs : List PolyStatement) (body : MiniRust.LLBC.Block)
        (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto headerBb, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals false inCleanup false
          expectedKind (0 :: disabledBrks.map (· + 1)) headerBb 0
          ((exits.withNormal none).enterLoop headerBb headerBb) body.statements →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Loop body :: rest)
    | switchStmtJoin (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx joinBb : Nat)
        (data : MiniRust.LLBC.SwitchData) (branches : List MiniRust.LLBC.Block)
        (fullSs : List PolyStatement) (mScrut : PolyValueExpr) (mCases : List (Int × Nat))
        (mFb : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Switch mScrut mCases mFb,
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        SwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut →
        (mCases.map Prod.fst).Nodup →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false
          expectedKind disabledBrks (exits.withNormal (some joinBb)) branches data.branches mCases →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false
          expectedKind disabledBrks (exits.withNormal (some joinBb)) branches data.fallback mFb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks joinBb 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Switch data branches :: rest)
    | switchStmtDiv (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx : Nat)
        (data : MiniRust.LLBC.SwitchData) (branches : List MiniRust.LLBC.Block)
        (fullSs : List PolyStatement) (mScrut : PolyValueExpr) (mCases : List (Int × Nat))
        (mFb : Nat) (exits : PolyStructuredExits) (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Switch mScrut mCases mFb,
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        SwitchScrutLowers krate ptrSize bundle data.scrutinee mScrut →
        (mCases.map Prod.fst).Nodup →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false
          expectedKind disabledBrks (exits.withNormal none) branches data.branches mCases →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false
          expectedKind disabledBrks (exits.withNormal none) branches data.fallback mFb →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Switch data branches :: rest)
    | dropConditional (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx nextOut : Nat)
        (place : MiniRust.LLBC.Place) (fnPtr : MiniRust.LLBC.FnPtr)
        (onUnwind : MiniRust.LLBC.Block) (fullSs : List PolyStatement)
        (mPlace : PolyPlaceExpr) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        isNoopDestructFnPtr fnPtr = true → PlaceLowers krate ptrSize bundle place mPlace →
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto nextOut, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [.PlaceMention mPlace] →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits
          (.Drop place fnPtr .Conditional onUnwind :: rest)
    | callStmt (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx nextW nextOut : Nat) (uwTgt? : Option Nat)
        (isPackedDest : Bool) (retTmp? : Option Nat) (call : MiniRust.LLBC.Call)
        (dest : MiniRust.LLBC.Place) (onUnwind : MiniRust.LLBC.Block)
        (fullSs nextStmts : List PolyStatement) (term : PolyTerminator)
        (mDest callDest : PolyPlaceExpr) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := term, kind := expectedKind } →
        stmtIdx ≤ fullSs.length → PlaceLowers krate ptrSize bundle dest mDest →
        isPackedDest = (placePackedMinAlignAny? krate dest).isSome →
        ((∃ callee cc cargs fp, term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
            call.func = .Regular fp ∧ PolyCalleeLowers krate ptrSize bundle fp callee ∧
            checkCallRegularAbi krate fp cc = true ∧
            CallArgsLowers krate ptrSize bundle call.args cargs) ∨
         (∃ fnVal cc cargs, term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
            ((∃ p mp, call.func = .Move p ∧ PlaceLowers krate ptrSize bundle p mp ∧
                fnVal = .Load mp) ∨
             (∃ c, call.func = .Const c ∧ OperandLowers krate ptrSize bundle (.Const c) fnVal)) ∧
            checkCallIndirectAbi argCount call.func cc = true ∧
            CallArgsLowers krate ptrSize bundle call.args cargs)) →
        ((isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop stmtIdx = [] ∧ callDest = mDest ∧
            nextStmts = [.Validate mDest false]) ∨
         (isPackedDest = true ∧ ∃ retTmp ptyId, retTmp? = some retTmp ∧ retTmp ∉ userLocals ∧
            lookupLocal? pf.locals retTmp = some ptyId ∧
            PolyTyLowers krate ptrSize bundle dest.ty ptyId ∧
            fullSs.drop stmtIdx = [.StorageLive retTmp] ∧ callDest = .Local retTmp ∧
            nextStmts = [.Validate (.Local retTmp) false,
              .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp])) →
        lookupBlock? pf.blocks nextW =
          some { statements := nextStmts, terminator := .Goto nextOut, kind := expectedKind } →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals expectedKind disabledBrks
          exits retTmp? uwTgt? onUnwind →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Call call dest onUnwind :: rest)
    | dropPrecise (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
        (disabledBrks : List Nat) (curBb stmtIdx nextOut : Nat) (uwOpt : Option Nat)
        (place : MiniRust.LLBC.Place) (fnPtr : MiniRust.LLBC.FnPtr)
        (onUnwind : MiniRust.LLBC.Block) (fullSs : List PolyStatement) (mPlace : PolyPlaceExpr)
        (pt : PolyTyId) (callee : PolyCallee) (packAlign? : Option Nat)
        (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (exits : PolyStructuredExits)
        (rest : List MiniRust.LLBC.Statement) :
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs,
                 terminator := .Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? [],
                 kind := expectedKind } →
        stmtIdx ≤ fullSs.length → fullSs.drop stmtIdx = [] →
        PlaceLowers krate ptrSize bundle place mPlace →
        PolyTyLowers krate ptrSize bundle place.ty pt →
        PolyCalleeLowers krate ptrSize bundle fnPtr callee →
        packAlign? = placePackedMinAlignAny? krate place →
        ((packAlign? = none ∧ packedSub? = none) ∨
         (∃ pa, packAlign? = some pa ∧ tyIsKnownUnsizedPure krate place.ty = false ∧
           ((packedSubsliceInfoAny? krate place = none ∧ packedSub? = none) ∨
            (∃ base fromIdx count mBase,
               packedSubsliceInfoAny? krate place = some (base, fromIdx, count) ∧
               PlaceLowers krate ptrSize bundle base mBase ∧
               packedSub? = some (mBase, fromIdx, count))))) →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals expectedKind disabledBrks
          exits none uwOpt onUnwind →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks nextOut 0 exits rest →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
          expectedKind disabledBrks curBb stmtIdx exits (.Drop place fnPtr .Precise onUnwind :: rest)

  inductive AstUnwindLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      BbKind → List Nat → PolyStructuredExits → Option Nat → Option Nat →
      MiniRust.LLBC.Block → Prop where
    | empty (callerKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits)
        (reqDead? : Option Nat) (onUnwind : MiniRust.LLBC.Block) :
        onUnwind.statements.isEmpty = true →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals callerKind disabledBrks
          exits reqDead? none onUnwind
    | direct (callerKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits)
        (uwBb : Nat) (onUnwind : MiniRust.LLBC.Block) :
        onUnwind.statements.isEmpty = false →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true true true
          (uwKind callerKind) [] uwBb 0 PolyStructuredExits.empty onUnwind.statements →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals callerKind disabledBrks
          exits none (some uwBb) onUnwind
    | wrapped (callerKind : BbKind) (disabledBrks : List Nat) (exits : PolyStructuredExits)
        (reqDead? : Option Nat) (uwBb uOut : Nat) (uSs : List PolyStatement)
        (onUnwind : MiniRust.LLBC.Block) :
        onUnwind.statements.isEmpty = false →
        ((reqDead? = none ∧ uSs = []) ∨
         (∃ retTmp, reqDead? = some retTmp ∧ uSs = [.StorageDead retTmp])) →
        lookupBlock? pf.blocks uwBb =
          some { statements := uSs, terminator := .Goto uOut, kind := uwKind callerKind } →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true true true
          (uwKind callerKind) [] uOut 0 PolyStructuredExits.empty onUnwind.statements →
        AstUnwindLower krate ptrSize bundle pf argCount userLocals callerKind disabledBrks
          exits reqDead? (some uwBb) onUnwind

  inductive AstSwitchBranchLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      Bool → Bool → BbKind → List Nat → PolyStructuredExits → List MiniRust.LLBC.Block →
      Nat → Nat → Prop where
    | mk (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (exits : PolyStructuredExits) (branches : List MiniRust.LLBC.Block) (idx tgtBb : Nat)
        (br : MiniRust.LLBC.Block) :
        branches[idx]? = some br →
        AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup canReturn
          expectedKind disabledBrks tgtBb 0 exits br.statements →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn
          expectedKind disabledBrks exits branches idx tgtBb

  inductive AstSwitchCasesLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
      (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat) :
      Bool → Bool → BbKind → List Nat → PolyStructuredExits → List MiniRust.LLBC.Block →
      List (MiniRust.LLBC.ConstExpr × Nat) → List (Int × Nat) → Prop where
    | nil (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (exits : PolyStructuredExits) (branches : List MiniRust.LLBC.Block) :
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn
          expectedKind disabledBrks exits branches [] []
    | cons (inCleanup canReturn : Bool) (expectedKind : BbKind) (disabledBrks : List Nat)
        (exits : PolyStructuredExits) (branches : List MiniRust.LLBC.Block)
        (c : MiniRust.LLBC.ConstExpr) (idx : Nat) (iv : Int) (tgtBb : Nat)
        (cs : List (MiniRust.LLBC.ConstExpr × Nat)) (mcs : List (Int × Nat)) :
        constSwitchInt? krate c = some iv →
        AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn
          expectedKind disabledBrks exits branches idx tgtBb →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn
          expectedKind disabledBrks exits branches cs mcs →
        AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup canReturn
          expectedKind disabledBrks exits branches ((c, idx) :: cs) ((iv, tgtBb) :: mcs)
end

def isPanicLangItemPure : Option String → Bool
  | some s => s.startsWith "Panic" || s == "BeginPanic"
  | none => false

def isAbortSynthFunDecl (fd : MiniRust.LLBC.FunDecl) : Bool :=
  isPanicLangItemPure fd.itemMeta.langItem ||
  fd.intrinsicName == some "abort_immediate" ||
  (!fd.itemMeta.isLocal && !fd.itemMeta.isExtern &&
    (match fd.signature.output with | .Never => true | _ => false) &&
    fd.itemMeta.name != "core::intrinsics::unreachable" &&
    fd.itemMeta.name != "core::hint::unreachable_unchecked")

def recognizeDirectIntrinsicOp? (fd : MiniRust.LLBC.FunDecl) : Option PolyIntrinsicOp :=
  if fd.body.isNone && fd.itemMeta.shortName == "minirust_print" then some .PrintStdout
  else if fd.body.isNone && fd.itemMeta.name.startsWith "intrinsics::" then
    match fd.itemMeta.shortName with
    | "print" => some .PrintStdout
    | "eprint" => some .PrintStderr
    | "exit" => some .Exit
    | "allocate" => some .Allocate
    | "deallocate" => some .Deallocate
    | "spawn" => some .Spawn
    | "join" => some .Join
    | "atomic_store" => some .AtomicStore
    | "atomic_load" => some .AtomicLoad
    | "compare_exchange" => some .AtomicCompareExchange
    | _ => none
  else
    match fd.intrinsicName with
    | some "assume" => some .Assume
    | some "raw_eq" => some .RawEq
    | _ => none

/-- Shared function header & signature lowering invariants for synthesized `PolyFunction`s. -/
structure SynthFunHeaderLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.FunDecl) (pf : PolyFunction) : Prop where
  id_eq : pf.id = fd.id
  name_eq : pf.name = fd.itemMeta.name
  start_eq : pf.start = 0
  ret_eq : pf.ret = 0
  special_none : pf.specialOp? = none
  constInit_none : pf.constInitKind = .None
  promoted_nil : pf.promotedLocals = []
  safety_eq : pf.safety = (if fd.signature.isUnsafe then .Unsafe else .Safe)
  numTypes_eq : pf.numTypeVars = fd.generics.numTypes
  numConsts_eq : pf.numConstVars = fd.generics.numConsts
  numClauses_eq : pf.numTraitClauses = fd.generics.numTraitClauses
  not_variadic : fd.signature.isVariadic = false
  cc_ok : lowerAbiToCallingConv? fd.signature.abi (isFnTraitFunDeclPure krate fd) =
    some pf.callingConvention
  implicitWrites_eq : pf.implicitWrites = (!fd.itemMeta.noWritable)
  targetFeatures_eq : pf.targetFeatures = fd.itemMeta.targetFeatures
  args_eq : pf.args = (List.range fd.signature.inputs.length).map (· + 1)
  locals_ok : ∃ retTy argTys,
    PolyTyLowers krate ptrSize bundle fd.signature.output retTy ∧
    PolyTyListLowers krate ptrSize bundle fd.signature.inputs argTys ∧
    pf.locals = (0, retTy) :: (argTys.zipIdx.map fun (pty, idx) => (idx + 1, pty))

/-- Declarative lowering of `MiniRust.LLBC.FunDecl` to `PolyFunction`, covering structured
    LLBC function bodies, explicit `Abort`/panic helpers, and harness/core intrinsics. -/
inductive FunDeclLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.FunDecl) (pf : PolyFunction) : Prop where
  | structuredBody (sb : MiniRust.LLBC.StructuredBody) (blk0 : PolyBasicBlock) :
      fd.body = some sb →
      pf.id = fd.id →
      pf.name = fd.itemMeta.name →
      pf.start = 0 →
      pf.ret = 0 →
      pf.specialOp? = none →
      pf.constInitKind = .None →
      pf.promotedLocals = [] →
      pf.safety = (if fd.signature.isUnsafe then .Unsafe else .Safe) →
      pf.numTypeVars = fd.generics.numTypes →
      pf.numConstVars = fd.generics.numConsts →
      pf.numTraitClauses = fd.generics.numTraitClauses →
      fd.signature.isVariadic = false →
      lowerAbiToCallingConv? fd.signature.abi (isFnTraitFunDeclPure krate fd) =
        some pf.callingConvention →
      pf.implicitWrites = (!fd.itemMeta.noWritable && !fd.isVTableShim) →
      pf.targetFeatures = fd.itemMeta.targetFeatures →
      pf.args = (List.range sb.argCount).map (· + 1) →
      (pf.blocks.map Prod.fst).Nodup →
      (∀ p ∈ pf.blocks, p.1 < UInt32.size / 2) →
      (pf.locals.map Prod.fst).Nodup →
      (∀ p ∈ pf.locals, p.1 < UInt32.size / 2) →
      (∀ lid ∈ polyBlocksLocalIds pf.blocks,
        lid < UInt32.size / 2 ∧ (lookupLocal? pf.locals lid).isSome) →
      fd.signature.inputs.length = sb.argCount →
      (sb.locals.map (·.index)).Nodup →
      (∀ ld ∈ sb.locals, ∃ pty, lookupLocal? pf.locals ld.index = some pty ∧
        PolyTyLowers krate ptrSize bundle ld.ty pty) →
      (∃ ld0 ∈ sb.locals, ld0.index = 0 ∧ ld0.ty = fd.signature.output) →
      (∀ (i : Nat) (argTy : MiniRust.LLBC.Ty), fd.signature.inputs[i]? = some argTy →
        ∃ ldi ∈ sb.locals, ldi.index = i + 1 ∧ ldi.ty = argTy) →
      lookupBlock? pf.blocks 0 = some blk0 →
      blk0.kind = .Regular →
      blk0.statements.take sb.argCount =
        pf.args.map (fun lid => .Validate (.Local lid) true) →
      AstStmtsLower krate ptrSize bundle pf sb.argCount (sb.locals.map (·.index))
        true false true .Regular [] 0 sb.argCount PolyStructuredExits.empty sb.body.statements →
      FunDeclLowers krate ptrSize bundle fd pf
  | synthAbort :
      isAbortSynthFunDecl fd = true →
      SynthFunHeaderLowers krate ptrSize bundle fd pf →
      pf.blocks = [(0, {
        statements := pf.args.map (fun lid => .Validate (.Local lid) true)
        terminator := .Intrinsic .Abort [] (.Local 0) none
        kind := .Regular
      })] →
      FunDeclLowers krate ptrSize bundle fd pf
  | synthIntrinsic (iop : PolyIntrinsicOp) :
      recognizeDirectIntrinsicOp? fd = some iop →
      iop ≠ .Allocate → iop ≠ .Deallocate →
      SynthFunHeaderLowers krate ptrSize bundle fd pf →
      pf.blocks = [
        (0, {
          statements := pf.args.map (fun lid => .Validate (.Local lid) true)
          terminator := .Intrinsic iop (pf.args.map (fun lid => .Load (.Local lid))) (.Local 0) (some 1)
          kind := .Regular
        }),
        (1, { statements := [], terminator := .Return, kind := .Regular })
      ] →
      FunDeclLowers krate ptrSize bundle fd pf

end FunLoweringRelations

/-! ## Section 5: Declarative Declaration, Layout-Oracle, & Top-Level `CrateLowered` -/

section CrateLoweringRelations

def ClauseSpecLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (unshifted : Bool) (tc : MiniRust.LLBC.TraitDeclRef)
    (spec : Nat × List PolyTyId × List PolyConst) : Prop :=
  let tys := if unshifted then tc.generics.types.map unshiftTyTotal else tc.generics.types
  let cs := if unshifted then tc.generics.constGenerics.map unshiftConstTotal
            else tc.generics.constGenerics
  spec.1 = tc.id ∧
  PolyTyListLowers krate ptrSize bundle tys spec.2.1 ∧
  PolyConstListLowers krate ptrSize bundle cs spec.2.2

def VariantDeclLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (v : MiniRust.LLBC.VariantDecl) (pv : String × Int × List PolyTyId) : Prop :=
  pv.1 = v.name ∧ pv.2.1 = v.discriminant.value ∧
  PolyTyListLowers krate ptrSize bundle (v.fields.map (·.ty)) pv.2.2

/-- Declarative lowering of `MiniRust.LLBC.TypeDecl` to `PolyAdtDecl`. -/
structure AdtDeclLowers (krate : Crate) (ti : MiniRust.LLBC.TargetInfo) (bundle : PolyBundle)
    (td : MiniRust.LLBC.TypeDecl) (adt : PolyAdtDecl) : Prop where
  id_eq : adt.id = td.id
  name_eq : adt.name = td.itemMeta.name
  numTypes_eq : adt.numTypeVars = td.generics.numTypes
  numConsts_eq : adt.numConstVars = td.generics.numConsts
  numClauses_eq : adt.numTraitClauses = td.generics.numTraitClauses
  unsafeCell_eq : adt.isUnsafeCell = isUnsafeCellTypeDecl td
  box_eq : adt.isBox = (isBoxTypeDecl td && td.generics.numTypes > 0)
  globalAlloc_eq : adt.isGlobalAlloc = isGlobalAllocTypeDecl td
  tuple_eq : adt.isTuple = td.itemMeta.isBuiltinTuple
  phantomPinned_eq : adt.isPhantomPinned = isPhantomPinnedTypeDecl td
  unsafePinned_eq : adt.isUnsafePinned = isUnsafePinnedTypeDecl td
  phantomData_eq : adt.isPhantomData = (isPhantomDataTypeDecl td && td.generics.numTypes > 0)
  coroutine_eq : adt.isCoroutine = td.isCoroutine
  vtableTrait_eq : adt.vtableTraitId? = td.vtableTraitId
  destructMask_eq : adt.destructClauseMask =
    some (td.traitClauseTraitIds.map fun tid => isMarkerTraitIdPure krate tid "Destruct")
  paramByVal_len : ∀ pbv, adt.paramByVal? = some pbv → pbv.length = td.generics.numTypes
  pinned_unpin_ok : (adt.isPhantomPinned || adt.isUnsafePinned) = true →
    adt.unpinRule = .Always false ∧ adt.unsafeUnpinRule = .Always false
  wrapper_freeze_ok : (adt.isUnsafeCell || adt.isUnsafePinned) = true →
    adt.freezeRule = .Always false
  enumDiscrTy_eq : adt.enumDiscrTy = match td.kind with
    | .Enum (v :: _) => some (integerTyToMini ti.ptrSize v.discriminant.ty)
    | _ => none
  enumDiscrPtr_eq : adt.enumDiscrIsPtrSized = match td.kind with
    | .Enum [] =>
      match (rawReprOptionsPure td ti.triple).explicitDiscrType with
      | some ety => ety == .Signed .Isize || ety == .Unsigned .Usize
      | none => true
    | .Enum (v :: _) => v.discriminant.ty == .Signed .Isize || v.discriminant.ty == .Unsigned .Usize
    | _ => false
  ptrMeta_ok :
    (td.ptrMetadata = .None ∧ adt.ptrMetadata = some .None) ∨
    (td.ptrMetadata = .Length ∧ adt.ptrMetadata = some .Length) ∨
    (∃ vtId, td.ptrMetadata = .VTable vtId ∧
      adt.ptrMetadata = ((getTypeDecl? krate vtId).bind (·.vtableTraitId)).map .VTable) ∨
    (∃ inner pty, td.ptrMetadata = .InheritFrom inner ∧
      adt.ptrMetadata = some (.InheritFrom pty) ∧
      PolyTyLowers krate ti.ptrSize bundle inner pty)
  repr_and_kind_ok :
    (adt.repr = reprOptionsPure td ti.triple ti.ptrSize ∧
      ((∃ fs pfs, td.kind = .Struct fs ∧ adt.kind = .Struct pfs ∧
          PolyTyListLowers krate ti.ptrSize bundle (fs.map (·.ty)) pfs) ∨
       (∃ fs pfs, td.kind = .Union fs ∧ adt.kind = .Union pfs ∧
          PolyTyListLowers krate ti.ptrSize bundle (fs.map (·.ty)) pfs) ∨
       (∃ vs pvs, td.kind = .Enum vs ∧ adt.kind = .Enum pvs ∧
          Forall2 (VariantDeclLowers krate ti.ptrSize bundle) vs pvs) ∨
       (∃ inner pInner, td.kind = .Alias inner ∧ adt.kind = .Alias pInner ∧
          PolyTyLowers krate ti.ptrSize bundle inner pInner) ∨
       ((td.kind = .Opaque ∨ ∃ msg, td.kind = .Error msg) ∧ adt.kind = .Opaque))) ∨
    (isUnsafeWrapperTypeDecl td = true ∧ td.generics.numTypes = 0 ∧ td.kind = .Opaque ∧
      ∃ inner pInner,
        (effectiveTypeDeclGenericsPure td { types := [], constGenerics := [], traitRefs := [] }).types.head? = some inner ∧
        adt.repr = { transparent := true } ∧ adt.kind = .Struct [pInner] ∧
        PolyTyLowers krate ti.ptrSize bundle inner pInner)
  clauseSpecs_ok :
    Forall2 (ClauseSpecLowers krate ti.ptrSize bundle false) td.traitClauses adt.traitClauseSpecs

def TraitMethodSigOptLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (trId : Nat) : Option MiniRust.LLBC.TraitMethodSig → Option PolyTraitMethodSig → Prop
  | none, none => True
  | some msig, some psig =>
    msig.isVariadic = false ∧
    lowerAbiToCallingConv? msig.abi (isFnTraitDeclPure krate trId) = some psig.abi ∧
    PolyTyListLowers krate ptrSize bundle msig.inputs psig.inputs ∧
    PolyTyLowers krate ptrSize bundle msig.output psig.output
  | some msig, none =>
    msig.isVariadic = true ∨ lowerAbiToCallingConv? msig.abi (isFnTraitDeclPure krate trId) = none
  | none, some _ => False

/-- Declarative lowering of `MiniRust.LLBC.TraitDecl` to `PolyTraitDecl`. -/
structure TraitDeclLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (tr : MiniRust.LLBC.TraitDecl) (ptd : PolyTraitDecl) : Prop where
  id_eq : ptd.id = tr.id
  name_eq : ptd.name = tr.itemMeta.name
  methods_eq : ptd.methods = tr.methods
  vtableSlots_eq : ptd.vtableMethodSlots = tr.vtableMethodSlots
  methodSigs_ok :
    Forall2 (TraitMethodSigOptLowers krate ptrSize bundle tr.id) tr.methodSigs ptd.methodSigs
  vtableMap_eq : ptd.vtableMethodMap = tr.vtableMethodMap
  superSlots_eq : ptd.superTraitSlots = tr.superTraitSlots
  dropSlot_eq : ptd.dropSlot? = tr.dropSlot?
  selfDestruct_eq : ptd.selfDestructClauseIdx? =
    (tr.impliedSelfClauses.find? fun (_, tid) => isMarkerTraitIdPure krate tid "Destruct").map Prod.fst
  impliedSelf_eq : ptd.impliedSelfClauseIds = some (tr.impliedSelfClauses.map Prod.fst)
  markers_eq :
    let (f, u, uu) := dynTraitMarkersPure krate [tr.id]
    ptd.impliedFreeze = f ∧ ptd.impliedUnpin = (u && uu)
  isLocal_eq : ptd.isLocal = tr.itemMeta.isLocal
  langItem_eq : ptd.langItem = tr.itemMeta.langItem
  sysrootCore_eq : ptd.isSysrootCore = MiniRust.LLBC.isRealCoreItem krate tr.itemMeta
  parentSpecs_ok :
    Forall2 (ClauseSpecLowers krate ptrSize bundle true) tr.impliedClauses ptd.parentClauseSpecs

inductive TraitDeclsSlotLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    Nat → List (Option MiniRust.LLBC.TraitDecl) → List PolyTraitDecl → Prop where
  | nil (idx : Nat) : TraitDeclsSlotLower krate ptrSize bundle idx [] []
  | consSome (idx : Nat) (tr : MiniRust.LLBC.TraitDecl) (ptd : PolyTraitDecl)
      (rest : List (Option MiniRust.LLBC.TraitDecl)) (prest : List PolyTraitDecl) :
      TraitDeclLowers krate ptrSize bundle tr ptd →
      TraitDeclsSlotLower krate ptrSize bundle (idx + 1) rest prest →
      TraitDeclsSlotLower krate ptrSize bundle idx (some tr :: rest) (ptd :: prest)
  | consNone (idx : Nat) (rest : List (Option MiniRust.LLBC.TraitDecl))
      (prest : List PolyTraitDecl) :
      TraitDeclsSlotLower krate ptrSize bundle (idx + 1) rest prest →
      TraitDeclsSlotLower krate ptrSize bundle idx (none :: rest)
        ({ id := idx, name := s!"<opaque_trait#{idx}>", methods := [] } :: prest)

def expectedPointeeSelfKind? (krate : Crate) (impl : MiniRust.LLBC.TraitImpl) :
    Option PointeeSelfKind :=
  if !impl.isNegative && impl.generics.numTypes == 0 && impl.generics.numConsts == 0 &&
      impl.generics.numTraitClauses == 0 && impl.implTypeArgs.length == 1 then
    match impl.implTypeArgs[0]?.map (normalizeTopAdtOrScalar krate) with
    | some (.Scalar (.Integer (.Unsigned .Usize))) => some .usize
    | some (.Adt ref) =>
      if ref.generics.types.isEmpty && ref.generics.constGenerics.isEmpty then
        match getTypeDecl? krate ref.id with
        | some td => if td.itemMeta.isBuiltinTuple && td.generics.numTypes == 0 then some .unit else none
        | none => none
      else none
    | _ => none
  else none

def expectedDiscSelfKind? (krate : Crate) (impl : MiniRust.LLBC.TraitImpl) :
    Option DiscSelfKind :=
  if !impl.isNegative && impl.generics.numTypes == 0 && impl.generics.numConsts == 0 &&
      impl.generics.numTraitClauses == 0 then
    match impl.implTypeArgs.head?.map (normalizeTopAdtOrScalar krate) with
    | some (.Scalar (.Integer it)) =>
      if impl.implTypeArgs.all (fun t =>
          match normalizeTopAdtOrScalar krate t with
          | .Scalar (.Integer it2) => it2 == it
          | _ => false) then
        match it with
        | .Signed .Isize => some .isize
        | .Unsigned .Usize => some .usize
        | _ => some .fixed
      else none
    | _ => none
  else none

/-- Declarative lowering of `MiniRust.LLBC.TraitImpl` to `PolyTraitImpl`. -/
structure TraitImplLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (impl : MiniRust.LLBC.TraitImpl) (pti : PolyTraitImpl) : Prop where
  id_eq : pti.id = impl.id
  name_eq : pti.name = impl.itemMeta.name
  traitId_eq : pti.traitId = impl.traitId
  numTypes_eq : pti.numTypeVars = impl.generics.numTypes
  numConsts_eq : pti.numConstVars = impl.generics.numConsts
  numClauses_eq : pti.numTraitClauses = impl.generics.numTraitClauses
  isNegative_eq : pti.isNegative = impl.isNegative
  vtableGlobal_eq : pti.vtableGlobalId = impl.vtableGlobalId
  pointeeSelf_eq : pti.pointeeSelfKind? = expectedPointeeSelfKind? krate impl
  discSelf_eq : pti.discSelfKind? = expectedDiscSelfKind? krate impl
  implTypeArgs_ok : PolyTyListLowers krate ptrSize bundle impl.implTypeArgs pti.implTypeArgs
  implConstArgs_ok : PolyConstListLowers krate ptrSize bundle impl.implConstArgs pti.implConstArgs
  clauseTypeArgs_ok : Forall2 (fun tc pts => PolyTyListLowers krate ptrSize bundle tc.generics.types pts)
    impl.traitClauses pti.clauseTypeArgs
  clauseSpecs_ok :
    Forall2 (ClauseSpecLowers krate ptrSize bundle false) impl.traitClauses pti.clauseSpecs
  impliedRefs_ok : PolyTraitRefListLowers krate ptrSize bundle impl.impliedTraitRefs pti.impliedTraitRefs
  types_ok : Forall2 (fun (a1, t) (a2, pt) => a1 = a2 ∧ PolyTyLowers krate ptrSize bundle t pt)
    impl.types pti.types
  typeClauses_ok : Forall2 (fun (a1, trs) (a2, ptrs) =>
      a1 = a2 ∧ PolyTraitRefListLowers krate ptrSize bundle trs ptrs)
    impl.typeClauses pti.typeClauses
  consts_ok : Forall2 (fun (c1, gid, cg) (c2, gr) =>
      c1 = c2 ∧ gr.declId = gid ∧
      PolyTyListLowers krate ptrSize bundle cg.types gr.typeArgs ∧
      PolyConstListLowers krate ptrSize bundle cg.constGenerics gr.constArgs ∧
      PolyTraitRefListLowers krate ptrSize bundle cg.traitRefs gr.traitRefs)
    impl.consts pti.consts
  methods_ok : Forall2 (fun (m1, fp) (m2, fr) =>
      m1 = m2 ∧ PolyCalleeLowers krate ptrSize bundle fp (.Fun fr))
    impl.methods pti.methods

/-- Declarative lowering of `MiniRust.LLBC.GlobalDecl` to `PolyGlobalDecl`. -/
structure GlobalDeclLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (g : MiniRust.LLBC.GlobalDecl) (pg : PolyGlobalDecl) : Prop where
  id_eq : pg.id = g.id
  name_eq : pg.name = g.itemMeta.name
  ty_ok : PolyTyLowers krate ptrSize bundle g.ty pg.ty
  align_ok : (g.align = none ∧ pg.align = Align.ONE) ∨
    (∃ a, g.align = some a ∧ Align.fromBytes a = some pg.align)
  isStatic_eq : pg.isStatic = g.isStatic
  isThreadLocal_eq : pg.isThreadLocal = g.isThreadLocal
  payload_ok :
    (g.isThreadLocal = true ∧ pg.bytes = none ∧ pg.relocations = [] ∧ pg.ptrMetadata? = none ∧
      pg.initFun? = none ∧ pg.initTypeArgs = [] ∧ pg.initConstArgs = [] ∧ pg.initTraitRefs = []) ∨
    (g.isThreadLocal = false ∧
      pg.bytes = g.bytes ∧
      pg.relocations = (g.relocations.map fun r =>
        { offset := r.offset, globalId := r.globalId, targetOffset := r.targetOffset }) ∧
      pg.bytesFromRustc = (g.bytes.isSome && g.isCtfeOrRawMem) ∧
      pg.isLocal = g.itemMeta.isLocal ∧
      pg.isTypeErasedRawMem = g.isCtfeOrRawMem ∧
      ((g.ptrMetadata = none ∧ pg.ptrMetadata? = none) ∨
       (∃ pm, g.ptrMetadata = some pm ∧ (unwrapConstCast pm).kind = .Adt none [] ∧
          pg.ptrMetadata? = none) ∨
       (∃ pm vgid vg traitId tArgs cArgs trArgs, g.ptrMetadata = some pm ∧
          (unwrapConstCast pm).kind = .RefGlobal vgid vg ∧
          (((getGlobalDecl? krate vgid).bind (·.vtableTraitDeclId)) <|>
            pointeeVTableTraitId? krate g.ty) = some traitId ∧
          pg.ptrMetadata? = some (.VTablePtr vgid traitId tArgs cArgs trArgs) ∧
          PolyTyListLowers krate ptrSize bundle vg.types tArgs ∧
          PolyConstListLowers krate ptrSize bundle vg.constGenerics cArgs ∧
          PolyTraitRefListLowers krate ptrSize bundle vg.traitRefs trArgs) ∨
       (∃ pm ptrTr trId, g.ptrMetadata = some pm ∧
          (unwrapConstCast pm).kind = .VTableRef ptrTr ∧
          PolyTraitRefLowers krate ptrSize bundle ptrTr trId ∧
          pg.ptrMetadata? = some (.TraitVTablePtr trId ptrTr.traitDeclId)) ∨
       (∃ pm pc, g.ptrMetadata = some pm ∧
          (unwrapConstCast pm).kind ≠ .Adt none [] ∧
          (∀ vgid vg, (unwrapConstCast pm).kind ≠ .RefGlobal vgid vg) ∧
          (∀ ptrTr, (unwrapConstCast pm).kind ≠ .VTableRef ptrTr) ∧
          PolyConstLowers krate ptrSize bundle pm pc ∧ pg.ptrMetadata? = some pc)) ∧
      ((g.bytes.isSome = true ∧ pg.initFun? = none ∧ pg.initTypeArgs = [] ∧
          pg.initConstArgs = [] ∧ pg.initTraitRefs = []) ∨
       (g.bytes = none ∧ g.initFun? = none ∧ pg.initFun? = none ∧ pg.initTypeArgs = [] ∧
          pg.initConstArgs = [] ∧ pg.initTraitRefs = []) ∨
       (g.bytes = none ∧ ∃ fid, g.initFun? = some fid ∧ pg.initFun? = some fid ∧
          ((g.initGenerics? = none ∧ pg.initTypeArgs = [] ∧
              pg.initConstArgs = [] ∧ pg.initTraitRefs = []) ∨
           (∃ fg, g.initGenerics? = some fg ∧
              PolyTyListLowers krate ptrSize bundle fg.types pg.initTypeArgs ∧
              PolyConstListLowers krate ptrSize bundle fg.constGenerics pg.initConstArgs ∧
              PolyTraitRefListLowers krate ptrSize bundle fg.traitRefs pg.initTraitRefs)))))

inductive VTableMethodsLower (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle) :
    List (Nat × MiniRust.LLBC.FnPtr) → List (Nat × PolyFunRef) → Prop where
  | nil : VTableMethodsLower krate ptrSize bundle [] []
  | consFun (slot : Nat) (fp : MiniRust.LLBC.FnPtr) (fr : PolyFunRef)
      (rest : List (Nat × MiniRust.LLBC.FnPtr)) (prest : List (Nat × PolyFunRef)) :
      PolyCalleeLowers krate ptrSize bundle fp (.Fun fr) →
      VTableMethodsLower krate ptrSize bundle rest prest →
      VTableMethodsLower krate ptrSize bundle ((slot, fp) :: rest) ((slot, fr) :: prest)
  | consSkip (slot : Nat) (fp : MiniRust.LLBC.FnPtr)
      (rest : List (Nat × MiniRust.LLBC.FnPtr)) (prest : List (Nat × PolyFunRef)) :
      (∀ fid, fp.kind ≠ .Fun fid) →
      VTableMethodsLower krate ptrSize bundle rest prest →
      VTableMethodsLower krate ptrSize bundle ((slot, fp) :: rest) prest

def VTableSuperSlotLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (raw : Nat × Nat × MiniRust.LLBC.VTableSuperTarget) (ps : PolyVTableSuperSlot) : Prop :=
  let (slotIdx, stId, target) := raw
  ps.slotIdx = slotIdx ∧ ps.superTraitId = stId ∧
  match target, ps.target with
  | .Global gid ga, .Global pgid tArgs cArgs trArgs =>
    gid = pgid ∧
    PolyTyListLowers krate ptrSize bundle ga.types tArgs ∧
    PolyConstListLowers krate ptrSize bundle ga.constGenerics cArgs ∧
    PolyTraitRefListLowers krate ptrSize bundle ga.traitRefs trArgs
  | .TraitRef tr, .TraitRef trId => PolyTraitRefLowers krate ptrSize bundle tr trId
  | _, _ => False

/-- Declarative lowering of a VTable `GlobalDecl` to `PolyVTableDecl`. -/
structure VTableDeclLowers (krate : Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (g : MiniRust.LLBC.GlobalDecl) (selfTyRaw : MiniRust.LLBC.Ty) (pvt : PolyVTableDecl) : Prop where
  id_eq : pvt.id = g.id
  name_eq : pvt.name = g.itemMeta.name
  traitId_eq : pvt.traitId = g.vtableTraitDeclId.getD 0
  numTypes_eq : pvt.numTypeVars = g.generics.numTypes
  numConsts_eq : pvt.numConstVars = g.generics.numConsts
  numClauses_eq : pvt.numTraitClauses = g.generics.numTraitClauses
  selfTy_ok : PolyTyLowers krate ptrSize bundle selfTyRaw pvt.selfTy
  methods_ok : VTableMethodsLower krate ptrSize bundle g.vtableMethods pvt.methods
  superSlots_ok : Forall2 (VTableSuperSlotLowers krate ptrSize bundle)
    g.vtableSuperTraits pvt.superSlots

def vtableGlobalsOf (krate : Crate) : List (MiniRust.LLBC.GlobalDecl × MiniRust.LLBC.Ty) :=
  (krate.globalDecls.toList.filterMap id).filterMap fun g =>
    if g.isVTable then g.vtableSelfTy.map (fun sty => (g, sty)) else none

/-- Layout-oracle validity against `HasRepr` (`MiniRust.Poly.OracleValid` on `traitsStubProgram`). -/
def OracleValid (T : Type) [Target T] (bundle : PolyBundle) : Prop :=
  MiniRust.Poly.OracleValid T (MiniRust.Poly.traitsStubProgram bundle) bundle

/-- Entry-point lowering consistency between `krate` and `bundle.startFn`. -/
def EntryPointLowers (krate : Crate) (bundle : PolyBundle) : Prop :=
  if krate.hasEntryPointField then
    (∃ epId, krate.entryPoint? = some epId ∧ (getFunDecl? krate epId).isSome ∧
      bundle.startFn = some epId ∧ ∃ pf ∈ bundle.functions.toList, pf.id = epId) ∨
    ((krate.entryPoint? = none ∨ ∃ epId, krate.entryPoint? = some epId ∧ getFunDecl? krate epId = none) ∧
      bundle.startFn = none)
  else
    let mainFd? := (krate.funDecls.toList.filterMap id).find? fun fd =>
      fd.itemMeta.isLocal && fd.itemMeta.name == s!"{krate.crateName}::main"
    bundle.startFn = mainFd?.map (·.id) ∧
    ∀ epId, bundle.startFn = some epId → ∃ pf ∈ bundle.functions.toList, pf.id = epId

/-- Top-level declarative specification that `bundle : PolyBundle` is a valid polymorphic
    MiniRust lowering of `krate : LLBC.Crate` under target `T`. -/
structure CrateLowered (T : Type) [Target T] (krate : Crate) (bundle : PolyBundle) : Prop where
  no_errors : krate.hasErrors = false
  crateName_eq : bundle.crateName = krate.crateName
  monoTypes_empty : bundle.monoTypes = #[]
  hasPointeeOnly_eq : bundle.hasPointeeOnly = bundle.oracle.entries.any (·.pointeeOnly)
  target_ok : ∃ ti ∈ krate.targets,
    bundle.targetTriple = ti.triple ∧
    bundle.targetPtrBytes = ti.ptrSize ∧
    bundle.cEnumMinBytes = ti.cEnumSmallestBytes ∧
    ti.ptrSize = (Target.ptrSize T).bytes.toNat ∧
    ti.isLittleEndian = (Target.endianness T == .LittleEndian) ∧
    Forall2 (AdtDeclLowers krate ti bundle)
      (krate.typeDecls.toList.filterMap id) bundle.adts.toList ∧
    TraitDeclsSlotLower krate ti.ptrSize bundle 0 krate.traitDecls.toList bundle.traits.toList ∧
    Forall2 (TraitImplLowers krate ti.ptrSize bundle)
      (krate.traitImpls.toList.filterMap id) bundle.traitImpls.toList ∧
    (let rawGlobals := krate.globalDecls.toList.filterMap id
     Forall2 (GlobalDeclLowers krate ti.ptrSize bundle)
       rawGlobals (bundle.globals.toList.take rawGlobals.length) ∧
     ∀ rg ∈ bundle.globals.toList.drop rawGlobals.length, rg.id ≥ 10000000 ∧ rg.bytes.isSome) ∧
    Forall2 (fun (g, sty) pvt => VTableDeclLowers krate ti.ptrSize bundle g sty pvt)
      (vtableGlobalsOf krate) bundle.vtables.toList ∧
    (bundle.functions.toList.map (·.id)).Nodup ∧
    (∀ pf ∈ bundle.functions.toList, ∃ fd, getFunDecl? krate pf.id = some fd ∧
      FunDeclLowers krate ti.ptrSize bundle fd pf) ∧
    (∀ fd ∈ krate.funDecls.toList.filterMap id,
      (∃ pf ∈ bundle.functions.toList, pf.id = fd.id ∧
        FunDeclLowers krate ti.ptrSize bundle fd pf) ∨
      (fd.body = none ∧ isAbortSynthFunDecl fd = false ∧
        recognizeDirectIntrinsicOp? fd = none ∧
        ∀ pf ∈ bundle.functions.toList, pf.id ≠ fd.id))
  entryPoint_ok : EntryPointLowers krate bundle
  oracle_valid : OracleValid T bundle

end CrateLoweringRelations

end LLBC
