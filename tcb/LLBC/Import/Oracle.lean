import LLBC.Syntax
import PolyMiniRust.Syntax

/-!
# Concrete `LayoutOracle` Extraction from Charon LLBC

Extracts `MiniRust.Poly.LayoutOracle` directly from Charon's `TypeDecl.layouts` and
`TypeDecl.monoLayouts`, without going through any external Rust exporter.

Supports **frontier `pointeeOnly` entries** for finitely deep polymorphic recursion behind `&`
or `Box` (e.g. `enum Nested<'a, T> { Empty, Cons(T, &'a Nested<'a, (T, T)>) }`):
if an instantiation's own `PointeeInfo` is computable from its Charon layout while its full
`MiniRust.Ty` cannot be constructed because an inner `&`-pointee lies past Charon's recursion
cutoff, we emit an `OracleEntry` with `pointeeOnly := true` (and a matching placeholder `monoTy`
carrying its exact `(size, align)`). `MiniRust.Poly.HasRepr` still checks `PointeeInfo.checkWf`,
`UnsafeCell`, `PhantomPinned`, and `freeze` on these frontier entries.
-/

namespace MiniRust.LLBC

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant TupleHeadLayout Offset)
open MiniRust.Poly (OracleEntry LayoutOracle ReprOptions TraitRefId ResolvedTy ResolvedTraitRef
  DynAssocVal normDynAssocs ReprCNicheTree normNicheTrees tySizeBytes? tyLayoutInhabited tyHasEnum
  computeReprCEnumNicheTree computeMultiNicheEnumTree
  NominalTyKey DynTraitArgKey normDynAssocArgKeys normDynAssocValKeys
  normDynAssocArgKeysList normDynAssocValKeysList lookupDynAssocWithArgs? normRawMarkers)

def getTypeDecl? (krate : Crate) (id : TypeDeclId) : Option TypeDecl :=
  (krate.typeDecls[id]?).join

def getTraitImpl? (krate : Crate) (id : TraitImplId) : Option TraitImpl :=
  (krate.traitImpls[id]?).join

def getFunDecl? (krate : Crate) (id : FunDeclId) : Option FunDecl :=
  (krate.funDecls[id]?).join

def getTraitDecl? (krate : Crate) (id : TraitDeclId) : Option TraitDecl :=
  (krate.traitDecls[id]?).join

def TypeDecl.isBox (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox" ||
  (!td.itemMeta.isLocal && td.itemMeta.name == "alloc::boxed::Box")

def TypeDecl.isNonNull (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "NonNull" ||
  (!td.itemMeta.isLocal && td.itemMeta.name == "core::ptr::non_null::NonNull")

def TypeDecl.isDynMetadata (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "DynMetadata" ||
  (!td.itemMeta.isLocal && (
    td.itemMeta.name == "core::ptr::metadata::DynMetadata" ||
    td.itemMeta.name == "std::ptr::DynMetadata"))

def TypeDecl.isUnsafeCell (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafeCell"

def TypeDecl.isPhantomPinned (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomPinned" ||
  (!td.itemMeta.isLocal && td.itemMeta.name == "core::marker::PhantomPinned")

def TypeDecl.isUnsafePinned (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafePinned" ||
  (!td.itemMeta.isLocal && (
    td.itemMeta.name == "core::pin::unsafe_pinned::UnsafePinned" ||
    td.itemMeta.name == "std::pin::UnsafePinned"))

/-- Both `UnsafeCell<T>` and `UnsafePinned<T>` (`#[repr(transparent)] struct UnsafePinned<T: ?Sized> { value: UnsafeCell<T> }`)
    are single-field transparent interior-mutable wrappers even when extracted as `.Opaque`. -/
def TypeDecl.isUnsafeWrapper (td : TypeDecl) : Bool :=
  td.isUnsafeCell || td.isUnsafePinned

def TypeDecl.isPhantomData (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomData" ||
  (!td.itemMeta.isLocal && (
    td.itemMeta.name == "core::marker::PhantomData" ||
    td.itemMeta.name == "std::marker::PhantomData"))

def implTargetsAdt (timpl : TraitImpl) (declId : TypeDeclId) : Bool :=
  match timpl.implTypeArgs with
  | [.Adt pr] => pr.id == declId
  | [.TypeVar _] => true
  | _ => false

/-- If `ty` is a Charon synthetic VTable `TypeDecl` (`vtableTraitId = some tid`), return `some tid`. -/
def vtablePointeeTraitId? (krate : Crate) : Ty → Option TraitDeclId
  | .Adt ref => (getTypeDecl? krate ref.id).bind (·.vtableTraitId)
  | _ => none

def TypeDecl.isGlobalAlloc (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "GlobalAlloc" ||
  (!td.itemMeta.isLocal && td.itemMeta.name == "alloc::alloc::Global")

/-- Generic `core`/`alloc`/`std` wrappers with an unconditional manual `impl Unpin` in the Rust
    standard library (which Charon omits from `translated.trait_impls` when unreferenced while
    leaving `marker_traits = None` on generic ADTs, `R30-H1`). `UnsafeUnpin` and `Freeze` remain
    structural on their fields. -/
def TypeDecl.hasUnconditionalStdUnpin (td : TypeDecl) : Bool :=
  !td.itemMeta.isLocal && (
    td.itemMeta.name == "core::future::ready::Ready" ||
    td.itemMeta.name == "core::future::Ready" ||
    td.itemMeta.name == "std::future::ready::Ready" ||
    td.itemMeta.name == "std::future::Ready" ||
    td.itemMeta.name == "core::async_iter::from_iter::FromIter" ||
    td.itemMeta.name == "core::async_iter::FromIter" ||
    td.itemMeta.name == "std::async_iter::from_iter::FromIter" ||
    td.itemMeta.name == "std::async_iter::FromIter" ||
    td.itemMeta.name == "alloc::rcs::rc::Rc" ||
    td.itemMeta.name == "alloc::rc::Rc" ||
    td.itemMeta.name == "std::rc::Rc" ||
    td.itemMeta.name == "alloc::rcs::rc::UniqueRc" ||
    td.itemMeta.name == "alloc::rc::UniqueRc" ||
    td.itemMeta.name == "std::rc::UniqueRc" ||
    td.itemMeta.name == "alloc::rcs::arc::Arc" ||
    td.itemMeta.name == "alloc::sync::Arc" ||
    td.itemMeta.name == "std::sync::Arc" ||
    td.itemMeta.name == "alloc::rcs::arc::UniqueArc" ||
    td.itemMeta.name == "alloc::sync::UniqueArc" ||
    td.itemMeta.name == "std::sync::UniqueArc")

def TypeDecl.hasNonLtParams (td : TypeDecl) : Bool :=
  td.generics.numTypes > 0 || td.generics.numConsts > 0 || td.generics.numTraitClauses > 0

def IntegerTy.toMini (ptrSize : Nat) (it : IntegerTy) : IntType :=
  let signed : Specr.Signedness := match it with
    | .Signed _ => .Signed
    | .Unsigned _ => .Unsigned
  { signed, size := ⟨it.byteSize ptrSize⟩ }

def RefKind.toMini : RefKind → Specr.Mutability
  | .Mut => .Mutable
  | .Shared => .Immutable

def RawReprAlgorithm.toPoly : RawReprAlgorithm → MiniRust.Poly.ReprAlgorithm
  | .Rust => .Rust
  | .C => .C
  | .Simd => .Simd

def RawAlignmentModifier.toPoly : RawAlignmentModifier → MiniRust.Poly.AlignmentModifier
  | .Align n => .Align n
  | .Pack n => .Pack n

def RawReprOptions.toPoly (ptrSize : Nat) (r : RawReprOptions) : ReprOptions :=
  { reprAlgo := r.reprAlgo.toPoly
    alignModif := r.alignModif.map RawAlignmentModifier.toPoly
    transparent := r.transparent
    explicitDiscrType := r.explicitDiscrType.map (IntegerTy.toMini ptrSize) }

def TypeDecl.rawReprOptions (td : TypeDecl) (triple : String) : RawReprOptions :=
  match td.layouts.find? (fun p => p.1 == triple) with
  | some (_, lay) => lay.repr
  | none =>
    match td.layouts.head? with
    | some (_, lay) => lay.repr
    | none =>
      match td.monoLayouts.head? with
      | some (_, ls) => (ls.head?.map (fun p => p.2.repr)).getD {}
      | none => {}

def TypeDecl.reprOptions (td : TypeDecl) (triple : String) (ptrSize : Nat) : ReprOptions :=
  (td.rawReprOptions triple).toPoly ptrSize

/-! ## Concrete Generic Substitution & Normalization -/

/-- Resolve `(isFreeze, isUnpin, isUnsafeUnpin)` for a `Ty::DynTrait` by transitively traversing all
    supertraits (`TraitDecl.impliedSelfClauses`) reachable from `clauseTids`. Marks traits
    visited on enqueue so every trait is visited at most once even on dense supertrait DAGs. -/
def dynTraitMarkers (krate : Crate) (clauseTids : List TraitDeclId) : Bool × Bool × Bool := Id.run do
  let mut visited : Std.HashSet TraitDeclId := {}
  let mut queue : List TraitDeclId := []
  for cid in clauseTids do
    if !visited.contains cid then
      visited := visited.insert cid
      queue := cid :: queue
  let mut isFreeze := false
  let mut isUnpin := false
  let mut isUnsafeUnpin := false
  let maxSteps := krate.traitDecls.size + clauseTids.length + 1
  for _ in [0:maxSteps] do
    match queue with
    | [] => break
    | cid :: rest =>
      queue := rest
      if let some td := getTraitDecl? krate cid then
        if td.itemMeta.langItem == some "Freeze" ||
            (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::Freeze" ||
              td.itemMeta.name == "std::marker::Freeze")) then
          isFreeze := true
        if td.itemMeta.langItem == some "Unpin" ||
            (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::Unpin" ||
              td.itemMeta.name == "std::marker::Unpin")) then
          isUnpin := true
        if td.itemMeta.langItem == some "UnsafeUnpin" ||
            (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::UnsafeUnpin" ||
              td.itemMeta.name == "std::marker::UnsafeUnpin")) then
          isUnsafeUnpin := true
        for (_, supId) in td.impliedSelfClauses do
          if !visited.contains supId then
            visited := visited.insert supId
            queue := supId :: queue
  return (isFreeze, isUnpin, isUnsafeUnpin)

/-- Resolve `PointeeInfo`'s `(freeze, unpin)` for a `Ty::DynTrait`, where
    `PointeeInfo.unpin = isUnpin && isUnsafeUnpin` (RFC 3467 `R28-H1`). -/
def dynTraitFreezeUnpin (krate : Crate) (clauseTids : List TraitDeclId) : Bool × Bool :=
  let (f, u, uu) := dynTraitMarkers krate clauseTids
  (f, u && uu)

mutual
  partial def substGenericArgs (env : GenericArgs) (g : GenericArgs) : GenericArgs :=
    { types := g.types.map (substTy env)
      constGenerics := g.constGenerics.map (substConst env)
      traitRefs := g.traitRefs.map (substTraitRef env) }

  partial def substTypeDeclRef (env : GenericArgs) (r : TypeDeclRef) : TypeDeclRef :=
    { r with generics := substGenericArgs env r.generics }

  partial def substPattern (env : GenericArgs) : TypePattern → TypePattern
    | .NotNull => .NotNull
    | .Range lo hi => .Range (lo.map (substConst env)) (hi.map (substConst env))
    | .OrPattern ps => .OrPattern (ps.map (substPattern env))
    | .Other t => .Other t

  partial def substTy (env : GenericArgs) : Ty → Ty
    | .Scalar s => .Scalar s
    | .Array e l => .Array (substTy env e) (substConst env l)
    | .Slice e => .Slice (substTy env e)
    | .Adt r => .Adt (substTypeDeclRef env r)
    | .Ref p k => .Ref (substTy env p) k
    | .RawPtr p k => .RawPtr (substTy env p) k
    | .FnDef fp => .FnDef (substFnPtr env fp)
    | .FnPtr abi r v => .FnPtr abi (r.map (substTy env)) v
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid (assocs.map fun (t, a, sp, y?) => (t, a, sp, y?.map (substTy env))) cs
        (aargs.map fun p? => p?.map fun (ts, ks) => (ts.map (substTy env), ks.map (substConst env)))
    | .Pattern b p => .Pattern (substTy env b) (substPattern env p)
    | .Never => .Never
    | .TypeVar v =>
      if v.depth == 0 then (env.types[v.id]?).getD (.TypeVar v)
      else .TypeVar v
    | .TraitType tr aid g =>
      .TraitType (substTraitRef env tr) aid (substGenericArgs env g)
    | .PtrMetadata p => .PtrMetadata (substTy env p)
    | .Error m => .Error m

  partial def substTraitRefKind (env : GenericArgs) : TraitRefKind → TraitRefKind
    | .TraitImpl r => .TraitImpl { r with generics := substGenericArgs env r.generics }
    | .Clause v =>
      if v.depth == 0 then
        match env.traitRefs[v.id]? with
        | some tr => tr.kind
        | none => .Clause v
      else .Clause v
    | .ParentClause b cid => .ParentClause (substTraitRef env b) cid
    | .ItemClause b aid cid g => .ItemClause (substTraitRef env b) aid cid (substGenericArgs env g)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c =>
      .BuiltinOrAuto b (ps.map (substTraitRef env)) (ts.map fun (aid, t) => (aid, substTy env t)) c
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def substTraitRef (env : GenericArgs) (tr : TraitRef) : TraitRef :=
    match tr.kind with
    | .Clause v =>
      if v.depth == 0 then
        match env.traitRefs[v.id]? with
        | some resolved => resolved
        | none => { tr with traitGenerics := substGenericArgs env tr.traitGenerics }
      else { tr with traitGenerics := substGenericArgs env tr.traitGenerics }
    | _ =>
      { tr with
        kind := substTraitRefKind env tr.kind
        traitGenerics := substGenericArgs env tr.traitGenerics }

  partial def substFnId (env : GenericArgs) : FnId → FnId
    | .Fun id => .Fun id
    | .Trait tr mid => .Trait (substTraitRef env tr) mid
    | .Builtin b => .Builtin b

  partial def substFnPtr (env : GenericArgs) (fp : FnPtr) : FnPtr :=
    { kind := substFnId env fp.kind, generics := substGenericArgs env fp.generics }

  partial def substConstKind (env : GenericArgs) : ConstExprKind → ConstExprKind
    | .FnDef fp => .FnDef (substFnPtr env fp)
    | .FnPtr fp => .FnPtr (substFnPtr env fp)
    | .Var v =>
      if v.depth == 0 then
        match env.constGenerics[v.id]? with
        | some c => c.kind
        | none => .Var v
      else .Var v
    | .Global id g => .Global id (substGenericArgs env g)
    | .SizeOf t => .SizeOf (substTy env t)
    | .AlignOf t => .AlignOf (substTy env t)
    | .OffsetOf r v f => .OffsetOf (substTypeDeclRef env r) v f
    | .Discriminant r v => .Discriminant (substTypeDeclRef env r) v
    | .RefGlobal id g => .RefGlobal id (substGenericArgs env g)
    | .VTableRef tr => .VTableRef (substTraitRef env tr)
    | .Adt vid fs => .Adt vid (fs.map (substConst env))
    | .Repeat v cnt => .Repeat (substConst env v) (substConst env cnt)
    | .Call fn args => .Call (substFnPtr env fn) (args.map (substConst env))
    | .TraitConst tr cid => .TraitConst (substTraitRef env tr) cid
    | .Cast c => .Cast (substConst env c)
    | other => other

  partial def substConst (env : GenericArgs) (c : ConstExpr) : ConstExpr :=
    match c.kind with
    | .Var v =>
      if v.depth == 0 then (env.constGenerics[v.id]?).getD c
      else { c with ty := substTy env c.ty }
    | _ => { kind := substConstKind env c.kind, ty := substTy env c.ty }
end

private partial def expandConcreteTraitRef (krate : Crate) (tr : TraitRef)
    (fuel : Nat := 16) : TraitRef :=
  if fuel == 0 then tr
  else match tr.kind with
  | .ParentClause base cid =>
    let expBase := expandConcreteTraitRef krate base (fuel - 1)
    match expBase.kind with
    | .TraitImpl iref =>
      match getTraitImpl? krate iref.id with
      | some timpl =>
        match timpl.impliedTraitRefs[cid]? with
        | some p => expandConcreteTraitRef krate (substTraitRef iref.generics p) (fuel - 1)
        | none => tr
      | none => tr
    | .BuiltinOrAuto _ ps _ _ =>
      match ps[cid]? with
      | some p => expandConcreteTraitRef krate p (fuel - 1)
      | none => tr
    | _ => tr
  | .ItemClause base assocId cid gatArgs =>
    let expBase := expandConcreteTraitRef krate base (fuel - 1)
    match expBase.kind with
    | .TraitImpl iref =>
      match getTraitImpl? krate iref.id with
      | some timpl =>
        match timpl.typeClauses.find? (fun p => p.1 == assocId) with
        | some (_, clauses) =>
          match clauses[cid]? with
          | some p =>
            let combined : GenericArgs := {
              types := iref.generics.types ++ gatArgs.types
              constGenerics := iref.generics.constGenerics ++ gatArgs.constGenerics
              traitRefs := iref.generics.traitRefs ++ gatArgs.traitRefs
            }
            expandConcreteTraitRef krate (substTraitRef combined p) (fuel - 1)
          | none => tr
        | none => tr
      | none => tr
    | _ => tr
  | _ => tr

private def isTraitSelfSuperClause (krate : Crate) (tid : TraitDeclId) (cid : TraitClauseId) : Bool :=
  match getTraitDecl? krate tid with
  | some td => td.impliedSelfClauses.any (·.1 == cid)
  | none => true

private def isDynTraitRefChain (krate : Crate) : TraitRef → Nat → Bool
  | _, 0 => false
  | t, f + 1 =>
    let t' := expandConcreteTraitRef krate t f
    match t'.kind with
    | .Dyn => true
    | .ParentClause b _ | .ItemClause b _ _ _ => isDynTraitRefChain krate b f
    | _ => false

private def extractDynSuperPath (krate : Crate) : TraitRef → Nat → List TraitClauseId
  | _, 0 => []
  | t, f + 1 =>
    let t' := expandConcreteTraitRef krate t f
    match t'.kind with
    | .ParentClause b cid =>
      let b' := expandConcreteTraitRef krate b f
      if isTraitSelfSuperClause krate b'.traitDeclId cid then
        extractDynSuperPath krate b' f ++ [cid]
      else
        []
    | _ => []

/-! ## Primitive Pattern (Niche Complement) Computation -/

private def insertRangeSorted (r : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [r]
  | x :: xs =>
    if r.1 < x.1 || (r.1 == x.1 && r.2 ≤ x.2) then r :: x :: xs
    else x :: insertRangeSorted r xs

private partial def collectValidIntRanges (minV maxV : Int) : TypePattern → Option (List (Int × Int))
  | .Range lo hi => do
    let l ← match lo with
      | none => some minV
      | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
    let h ← match hi with
      | none => some maxV
      | some c => match c.kind with | .Integer iv => some iv.value | .Char ch => some ch.val.toNat | _ => none
    return [(l, h)]
  | .OrPattern ps => do
    let mut acc : List (Int × Int) := []
    for p in ps do
      acc := acc ++ (← collectValidIntRanges minV maxV p)
    return acc
  | _ => none

/-- Compute MiniRust's `PrimPattern` (half-open invalid/niche ranges) from a Charon `TypePattern`.
    Returns `.ok none` only when a fully recognized pattern covers the entire domain (no niches);
    returns `.error` for any unrecognized or unsupported pattern so validity invariants are never
    silently widened. -/
def computePrimPattern (ptrSize : Nat) (base : Ty) (pat : TypePattern) :
    Except String (Option PrimPattern) :=
  match pat with
  | .NotNull =>
    match base with
    | .Ref _ _ | .RawPtr _ _ | .FnPtr _ _ _ => .ok (some .PatternedPtrNonNull)
    | _ => .error s!"unsupported TypePattern::NotNull on base type {repr base}"
  | .Range _ _ | .OrPattern _ =>
    match base with
    | .Scalar (.Integer it) =>
      let bits := it.byteSize ptrSize * 8
      let (minV, maxV) : Int × Int := match it with
        | .Unsigned _ => (0, (2 ^ bits : Nat) - 1)
        | .Signed _ => (-((2 ^ (bits - 1) : Nat) : Int), ((2 ^ (bits - 1) : Nat) : Int) - 1)
      let upper := maxV + 1
      match collectValidIntRanges minV maxV pat with
      | none => .error s!"unsupported integer TypePattern {repr pat}"
      | some raw =>
        let clamped := raw.filter fun (lo, hi) => lo ≤ hi && hi ≥ minV && lo ≤ maxV
        let sorted := clamped.foldr insertRangeSorted []
        Id.run do
          let mut niches : List (Int × Int) := []
          let mut cur := minV
          let mut done := false
          for (lo, hi) in sorted do
            if done then break
            if lo > cur then
              niches := niches ++ [(cur, lo)]
            if hi ≥ maxV then
              done := true
            else if hi + 1 > cur then
              cur := hi + 1
          if !done then
            niches := niches ++ [(cur, upper)]
          if niches.isEmpty then .ok none else .ok (some (.PatternedInt niches))
    | _ => .error s!"unsupported TypePattern {repr pat} on base type {repr base}"
  | .Other msg =>
    .error s!"unsupported TypePattern `{msg}` on base type {repr base}"

private def constIntVal? (c : ConstExpr) : Option Int :=
  match c.kind with
  | .Integer iv => some iv.value
  | .Bool b => some (if b then 1 else 0)
  | .Char ch => some (Int.ofNat ch.val.toNat)
  | _ => none

private def kratePtrSize (krate : Crate) : Nat :=
  (krate.targets.head?.map (·.ptrSize)).getD 8

private def llbcUnitTupleDeclId? (krate : Crate) : Option Nat :=
  krate.typeDecls.findSome? fun td? =>
    td?.bind fun td =>
      if td.itemMeta.isBuiltinTuple && (match td.kind with | .Struct [] => true | _ => false) then
        some td.id
      else none

mutual
  private partial def llbcMetaKindOpt (krate : Crate) (ty : Ty) (fuel : Nat := 16) :
      Option PointerMetaKind :=
    if fuel == 0 then none
    else match normalizeMonoTy krate ty (fuel - 1) with
    | .Slice _ => some .ElementCount
    | .DynTrait (some tid) _ _ _ => some (.VTablePointer ⟨⟨UInt32.ofNat tid⟩⟩)
    | .Pattern b _ => llbcMetaKindOpt krate b (fuel - 1)
    | .Adt ref =>
      if ref.builtin == some .Str then some .ElementCount
      else match getTypeDecl? krate ref.id with
      | none => none
      | some td =>
        match td.ptrMetadata with
        | .None => some .None
        | .Length => some .ElementCount
        | .VTable vtId =>
          (getTypeDecl? krate vtId).bind (·.vtableTraitId) |>.map fun tid =>
            .VTablePointer ⟨⟨UInt32.ofNat tid⟩⟩
        | .InheritFrom inner =>
          llbcMetaKindOpt krate (substTy ref.generics inner) (fuel - 1)
    | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _
    | .Never | .PtrMetadata _ => some .None
    | _ => none

  /-- Compute the nominal type key of a concrete LLBC `Ty` (`R25-H3`), matching
      `Poly/Monomorphize.lean:polyNominalTyKey` bit-for-bit. -/
  private partial def llbcNominalTyKey (krate : Crate) (ptrSize : Nat) (ty : Ty)
      (fuel : Nat := 16) : NominalTyKey :=
    if fuel == 0 then .unknown
    else match normalizeMonoTy krate ty (fuel - 1) with
    | .Scalar (.Integer it) => .int (it.toMini ptrSize)
    | .Scalar .Bool => .bool
    | .Scalar .Char => .char
    | .Never => .never
    | .Ref p k => .ref k.toMini (llbcNominalTyKey krate ptrSize p (fuel - 1))
    | .Array e l =>
      match constIntVal? l with
      | some n => .array (llbcNominalTyKey krate ptrSize e (fuel - 1)) n
      | none => .unknown
    | .Slice e => .slice (llbcNominalTyKey krate ptrSize e (fuel - 1))
    | .Pattern b pat =>
      match computePrimPattern ptrSize b pat with
      | .ok pp => .pattern (llbcNominalTyKey krate ptrSize b (fuel - 1)) pp
      | .error _ => .unknown
    | .PtrMetadata p =>
      -- Normalize `<T as Pointee>::Metadata` to Rust's canonical metadata type (`()`,
      -- `usize`, or `DynMetadata<dyn Tr>`) so `Option<<dyn Tr as Pointee>::Metadata>` matches
      -- `Option<DynMetadata<dyn Tr>>` identically in `LayoutOracle` (`r13_h1_iso`).
      match llbcMetaKindOpt krate p (fuel - 1) with
      | some .None =>
        match llbcUnitTupleDeclId? krate with
        | some uid => .adt uid [] []
        | none => .ptrMetadata (llbcNominalTyKey krate ptrSize p (fuel - 1))
      | some .ElementCount => .int { signed := .Unsigned, size := ⟨ptrSize⟩ }
      | some (.VTablePointer _) => .dynMetadata .unknown
      | none => .ptrMetadata (llbcNominalTyKey krate ptrSize p (fuel - 1))
    | .Adt ref =>
      if ref.builtin == some .Str then
        .slice (.int { signed := .Unsigned, size := ⟨1⟩ })
      else
        let td? := getTypeDecl? krate ref.id
        if ref.builtin == some .Box || (td?.map TypeDecl.isBox |>.getD false) then
          match ref.generics.types.head? with
          | some pt =>
            let allocKey? : Option NominalTyKey := match ref.generics.types[1]? with
              | some allocTy =>
                let isStdGlobal := match normalizeMonoTy krate allocTy (fuel - 1) with
                  | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
                  | _ => false
                if isStdGlobal then none else some (llbcNominalTyKey krate ptrSize allocTy (fuel - 1))
              | none => none
            .box (llbcNominalTyKey krate ptrSize pt (fuel - 1)) allocKey?
          | none => .unknown
        else if (td?.map TypeDecl.isNonNull |>.getD false) then
          match ref.generics.types.head? with
          | some pt => .nonNull (llbcNominalTyKey krate ptrSize pt (fuel - 1))
          | none => .unknown
        else if (td?.map TypeDecl.isDynMetadata |>.getD false) then
          match ref.generics.types.head? with
          | some pt => .dynMetadata (llbcNominalTyKey krate ptrSize pt (fuel - 1))
          | none => .unknown
        else match td?.map TypeDecl.kind with
        | some (.Alias inner) =>
          llbcNominalTyKey krate ptrSize (substTy ref.generics inner) (fuel - 1)
        | _ =>
          match ref.generics.constGenerics.mapM constIntVal? with
          | some cs => .adt ref.id (ref.generics.types.map (llbcNominalTyKey krate ptrSize · (fuel - 1))) cs
          | none => .unknown
    | _ => .unknown

  private partial def llbcTraitArgKey? (krate : Crate) (ptrSize : Nat)
      (tys : List Ty) (cs : List ConstExpr) (fuel : Nat := 16) : Option DynTraitArgKey :=
    if fuel == 0 then none
    else
      let tks := tys.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
      if tks.all NominalTyKey.isConcrete then
        (cs.mapM constIntVal?).map fun cks => (tks, cks)
      else none

  partial def normalizeMonoTy (krate : Crate) (ty : Ty) (fuel : Nat := 16) : Ty :=
    if fuel == 0 then ty
    else match ty with
    | .TraitType tr assocId gatArgs =>
      let tr := expandConcreteTraitRef krate tr
      match tr.kind with
      | .TraitImpl implRef =>
        match getTraitImpl? krate implRef.id with
        | some timpl =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocTy) =>
            let combined : GenericArgs := {
              types := implRef.generics.types ++ gatArgs.types
              constGenerics := implRef.generics.constGenerics ++ gatArgs.constGenerics
              traitRefs := implRef.generics.traitRefs ++ gatArgs.traitRefs
            }
            normalizeMonoTy krate (substTy combined assocTy) (fuel - 1)
          | none => ty
        | none => ty
      | .BuiltinOrAuto _ _ assocTypes _ =>
        match assocTypes.find? (fun p => p.1 == assocId) with
        | some (_, assocTy) => normalizeMonoTy krate assocTy (fuel - 1)
        | none =>
          if assocId == 0 &&
             ((getTraitDecl? krate tr.traitDeclId).map fun td =>
               td.itemMeta.langItem == some "Pointee" ||
               (!td.itemMeta.isLocal && td.itemMeta.name == "core::ptr::metadata::Pointee")) == some true then
            match tr.traitGenerics.types.head? with
            | some selfTy => .PtrMetadata (normalizeMonoTy krate selfTy (fuel - 1))
            | none => ty
          else ty
      | .Dyn | .ParentClause _ _ | .ItemClause _ _ _ _ =>
        if isDynTraitRefChain krate tr fuel then
          let sp := extractDynSuperPath krate tr fuel
          match tr.traitGenerics.types.head? with
          | some selfTy =>
            match normalizeMonoTy krate selfTy (fuel - 1) with
            | .DynTrait _ assocs _ aargs =>
              let ptrSz := kratePtrSize krate
              let qArgKey? := llbcTraitArgKey? krate ptrSz
                (tr.traitGenerics.types.drop 1) tr.traitGenerics.constGenerics (fuel - 1)
              let argKeys := aargs.map fun p? => p?.bind fun (ts, ks) =>
                llbcTraitArgKey? krate ptrSz ts ks (fuel - 1)
              let valKeys := assocs.map fun (_, _, _, y?) => match y? with
                | some y => llbcNominalTyKey krate ptrSz y (fuel - 1)
                | none => .unknown
              match lookupDynAssocWithArgs?
                  (fun a b => beqTy (normalizeMonoTy krate a (fuel - 1)) (normalizeMonoTy krate b (fuel - 1)))
                  assocs argKeys valKeys tr.traitDeclId assocId sp qArgKey? with
              | some assocTy => normalizeMonoTy krate assocTy (fuel - 1)
              | none => ty
            | _ => ty
          | none => ty
        else ty
      | _ => ty
    | .Adt ref =>
      let normArgs : GenericArgs := {
        ref.generics with
        types := ref.generics.types.map (normalizeMonoTy krate · (fuel - 1))
      }
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => normalizeMonoTy krate (substTy normArgs inner) (fuel - 1)
        | _ => .Adt { ref with generics := normArgs }
      | none => .Adt { ref with generics := normArgs }
    | .Ref p k => .Ref (normalizeMonoTy krate p (fuel - 1)) k
    | .RawPtr p k => .RawPtr (normalizeMonoTy krate p (fuel - 1)) k
    | .Array e l => .Array (normalizeMonoTy krate e (fuel - 1)) l
    | .Slice e => .Slice (normalizeMonoTy krate e (fuel - 1))
    | .Pattern b p => .Pattern (normalizeMonoTy krate b (fuel - 1)) p
    | .PtrMetadata p => .PtrMetadata (normalizeMonoTy krate p (fuel - 1))
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.map fun (t, a, sp, y?) => (t, a, sp, y?.map (normalizeMonoTy krate · (fuel - 1))))
        cs
        (aargs.map fun p? => p?.map fun (ts, ks) => (ts.map (normalizeMonoTy krate · (fuel - 1)), ks))
    | .FnPtr abi r v => .FnPtr abi (r.map (normalizeMonoTy krate · (fuel - 1))) v
    | other => other
end

/-! ## Raw Layout Lookup & Monomorphic Lowering -/

private def sameConstArg (a b : ConstExpr) : Bool :=
  match constIntVal? a, constIntVal? b with
  | some x, some y => x == y
  | _, _ => a == b

private def sameConstArgs : List ConstExpr → List ConstExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => sameConstArg a b && sameConstArgs as bs
  | _, _ => false

/-- Marker traits with no associated types whose concrete `TraitRef` form (`BuiltinOrAuto` vs
    `TraitImpl` drop-glue vs `ParentClause`) cannot change an ADT's memory layout. -/
private def isLayoutIrrelevantMarkerTrait (krate : Crate) (tid : TraitDeclId) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    match td.itemMeta.langItem with
    | some "Destruct" | some "Sized" | some "MetaSized" | some "PointeeSized"
    | some "Copy" | some "Unpin" | some "UnsafeUnpin"
    | some "Freeze" | some "Send" | some "Sync" => true
    | _ =>
      if td.itemMeta.isLocal then false
      else match td.itemMeta.name with
      | "core::marker::Destruct" | "core::marker::Sized"
      | "core::marker::MetaSized" | "core::marker::PointeeSized"
      | "core::marker::Copy" | "core::marker::Unpin" | "core::marker::UnsafeUnpin"
      | "core::marker::Freeze" | "core::marker::Send" | "core::marker::Sync"
      | "std::marker::Destruct" | "std::marker::Sized"
      | "std::marker::Copy" | "std::marker::Unpin" | "std::marker::UnsafeUnpin"
      | "std::marker::Freeze" | "std::marker::Send" | "std::marker::Sync" => true
      | _ => false
  | none => false

/-- Non-`Destruct` builtin/auto marker traits matching `Poly/Monomorphize.lean:isDynBuiltinMarkerTrait` (`R18-M1`). -/
private def isDynBuiltinMarkerTraitLLBC (krate : Crate) (tid : TraitDeclId) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    match td.itemMeta.langItem with
    | some "Sized" | some "MetaSized" | some "PointeeSized"
    | some "Copy" | some "Unpin" | some "UnsafeUnpin"
    | some "Freeze" | some "Send" | some "Sync" => true
    | _ =>
      if td.itemMeta.isLocal then false
      else match td.itemMeta.name with
      | "core::marker::Sized" | "core::marker::MetaSized" | "core::marker::PointeeSized"
      | "core::marker::Copy" | "core::marker::Unpin" | "core::marker::UnsafeUnpin"
      | "core::marker::Freeze" | "core::marker::Send" | "core::marker::Sync"
      | "std::marker::Sized" | "std::marker::Copy" | "std::marker::Unpin"
      | "std::marker::UnsafeUnpin" | "std::marker::Freeze"
      | "std::marker::Send" | "std::marker::Sync" => true
      | _ => false
  | none => false

mutual
  private partial def sameMonoTyList (krate : Crate) (ts1 ts2 : List Ty) (fuel : Nat := 32) : Bool :=
    match ts1, ts2 with
    | [], [] => true
    | t1 :: rest1, t2 :: rest2 =>
      sameMonoTy krate t1 t2 fuel && sameMonoTyList krate rest1 rest2 fuel
    | _, _ => false

  private partial def sameMonoAssocTypes (krate : Crate)
      (as1 as2 : List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty)) (fuel : Nat := 32) : Bool :=
    match as1, as2 with
    | [], [] => true
    | (t1, a1, sp1, y1?) :: r1, (t2, a2, sp2, y2?) :: r2 =>
      let sameVal := match y1?, y2? with
        | none, none => true
        | some y1, some y2 => sameMonoTy krate (normalizeMonoTy krate y1) (normalizeMonoTy krate y2) fuel
        | _, _ => false
      t1 == t2 && a1 == a2 && sp1 == sp2 && sameVal &&
      sameMonoAssocTypes krate r1 r2 fuel
    | _, _ => false

  private partial def sameMonoAssocTraitArgs (krate : Crate)
      (a1 a2 : List (Option (List Ty × List ConstExpr))) (fuel : Nat := 32) : Bool :=
    match a1, a2 with
    | [], [] => true
    | none :: r1, none :: r2 => sameMonoAssocTraitArgs krate r1 r2 fuel
    | some (ts1, cs1) :: r1, some (ts2, cs2) :: r2 =>
      sameMonoTyList krate (ts1.map (normalizeMonoTy krate)) (ts2.map (normalizeMonoTy krate)) fuel &&
      sameConstArgs cs1 cs2 &&
      sameMonoAssocTraitArgs krate r1 r2 fuel
    | _, _ => false

  private partial def sameMonoTraitRefList (krate : Crate)
      (rs1 rs2 : List TraitRef) (fuel : Nat := 32) : Bool :=
    match rs1, rs2 with
    | [], [] => true
    | r1 :: rest1, r2 :: rest2 =>
      sameMonoTraitRef krate r1 r2 fuel && sameMonoTraitRefList krate rest1 rest2 fuel
    | _, _ => false

  private partial def sameMonoTraitRef (krate : Crate) (tr1 tr2 : TraitRef) (fuel : Nat := 32) : Bool :=
    if fuel == 0 then beqTraitRef tr1 tr2
    else
      let r1 := expandConcreteTraitRef krate tr1
      let r2 := expandConcreteTraitRef krate tr2
      if r1.traitDeclId != r2.traitDeclId then false
      else if isLayoutIrrelevantMarkerTrait krate r1.traitDeclId then true
      else match r1.kind, r2.kind with
      | .TraitImpl i1, .TraitImpl i2 =>
        i1.id == i2.id &&
        sameMonoTyList krate (i1.generics.types.map (normalizeMonoTy krate))
          (i2.generics.types.map (normalizeMonoTy krate)) (fuel - 1) &&
        sameConstArgs i1.generics.constGenerics i2.generics.constGenerics &&
        sameMonoTraitRefList krate i1.generics.traitRefs i2.generics.traitRefs (fuel - 1)
      | .BuiltinOrAuto _ _ as1 _, .BuiltinOrAuto _ _ as2 _ =>
        as1.length == as2.length &&
        (as1.zip as2).all fun ((id1, t1), (id2, t2)) =>
          id1 == id2 && sameMonoTy krate (normalizeMonoTy krate t1) (normalizeMonoTy krate t2) (fuel - 1)
      | .Dyn, .Dyn =>
        sameMonoTyList krate (r1.traitGenerics.types.map (normalizeMonoTy krate))
          (r2.traitGenerics.types.map (normalizeMonoTy krate)) (fuel - 1) &&
        sameConstArgs r1.traitGenerics.constGenerics r2.traitGenerics.constGenerics
      | .ParentClause b1 c1, .ParentClause b2 c2 =>
        c1 == c2 && sameMonoTraitRef krate b1 b2 (fuel - 1)
      | .ItemClause b1 a1 c1 g1, .ItemClause b2 a2 c2 g2 =>
        a1 == a2 && c1 == c2 && sameMonoTraitRef krate b1 b2 (fuel - 1) &&
        sameMonoTyList krate (g1.types.map (normalizeMonoTy krate))
          (g2.types.map (normalizeMonoTy krate)) (fuel - 1) &&
        sameConstArgs g1.constGenerics g2.constGenerics &&
        sameMonoTraitRefList krate g1.traitRefs g2.traitRefs (fuel - 1)
      | .SelfId, .SelfId => true
      | .Clause v1, .Clause v2 => v1 == v2
      | _, _ => beqTraitRef r1 r2

  private partial def sameMonoTy (krate : Crate) (t1 t2 : Ty) (fuel : Nat := 32) : Bool :=
    if fuel == 0 then t1 == t2
    else
      match t1, t2 with
      | .Adt r1, .Adt r2 =>
        r1.id == r2.id && r1.builtin == r2.builtin &&
        sameMonoTyList krate (r1.generics.types.map (normalizeMonoTy krate))
          (r2.generics.types.map (normalizeMonoTy krate)) (fuel - 1) &&
        sameConstArgs r1.generics.constGenerics r2.generics.constGenerics &&
        sameMonoTraitRefList krate r1.generics.traitRefs r2.generics.traitRefs (fuel - 1)
      | .Array e1 l1, .Array e2 l2 =>
        sameMonoTy krate e1 e2 (fuel - 1) && sameConstArg l1 l2
      | .Slice e1, .Slice e2 => sameMonoTy krate e1 e2 (fuel - 1)
      | .Ref p1 k1, .Ref p2 k2 => k1 == k2 && sameMonoTy krate p1 p2 (fuel - 1)
      | .RawPtr p1 k1, .RawPtr p2 k2 => k1 == k2 && sameMonoTy krate p1 p2 (fuel - 1)
      | .Pattern b1 p1, .Pattern b2 p2 => sameMonoTy krate b1 b2 (fuel - 1) && beqPattern p1 p2
      | .PtrMetadata p1, .PtrMetadata p2 => sameMonoTy krate p1 p2 (fuel - 1)
      | .Scalar s1, .Scalar s2 => s1 == s2
      | .FnPtr a1 r1 v1, .FnPtr a2 r2 v2 =>
        a1 == a2 && v1 == v2 && match r1, r2 with
          | none, none => true
          | some x, some y => sameMonoTy krate x y (fuel - 1)
          | _, _ => false
      | .DynTrait d1 as1 cs1 aa1, .DynTrait d2 as2 cs2 aa2 =>
        d1 == d2 && cs1 == cs2 && sameMonoAssocTypes krate as1 as2 (fuel - 1) &&
        sameMonoAssocTraitArgs krate aa1 aa2 (fuel - 1)
      | .Never, .Never => true
      | _, _ => t1 == t2
end

private def lookupRawLayout (krate : Crate) (triple : String) (td : TypeDecl)
    (g : GenericArgs) : Option RawLayout :=
  if !td.hasNonLtParams then
    (td.layouts.find? (fun p => p.1 == triple)).map Prod.snd
  else
    let normTarget := g.types.map (normalizeMonoTy krate)
    let matching := td.monoLayouts.filterMap fun (key, ls) =>
      if sameMonoTyList krate (key.types.map (normalizeMonoTy krate)) normTarget &&
         sameConstArgs key.constGenerics g.constGenerics &&
         sameMonoTraitRefList krate key.traitRefs g.traitRefs then
        (ls.find? (fun p => p.1 == triple)).map Prod.snd
      else none
    match matching with
    | [] => none
    | [lay] => some lay
    | first :: rest =>
      if rest.all (· == first) then some first
      else none

private def mkAlign? (n : Nat) : Except String Align :=
  match Align.fromBytes n with
  | some a => return a
  | none => throw s!"invalid alignment {n}"

private def arrayCells (elemSize : Nat) (count : Nat)
    (cells : List (Offset × Size)) : List (Offset × Size) :=
  Id.run do
    let mut out : List (Offset × Size) := []
    for i in [0:count] do
      let base := i * elemSize
      for (o, s) in cells do
        out := out ++ [(⟨base + o.raw⟩, s)]
    return out

private def allCellsStrategy : LayoutStrategy → UnsafeCellStrategy
  | .Sized sz _ =>
    if sz.raw == 0 then .Sized [] else .Sized [(⟨0⟩, sz)]
  | .Slice esz _ =>
    if esz.raw == 0 then .Slice [] else .Slice [(⟨0⟩, esz)]
  | .Tuple head tail =>
    let hc := if head.«end».raw == 0 then [] else [(⟨0⟩, head.«end»)]
    .Tuple hc (allCellsStrategy tail)
  | .TraitObject _ => .TraitObject

private def insertCellInterval (c : Offset × Size) : List (Offset × Size) → List (Offset × Size)
  | [] => [c]
  | x :: xs =>
    if c.1.raw < x.1.raw || (c.1.raw == x.1.raw && c.2.raw ≤ x.2.raw) then
      c :: x :: xs
    else
      x :: insertCellInterval c xs

private def coalesceCellIntervals : List (Offset × Size) → List (Offset × Size)
  | [] => []
  | [c] => [c]
  | c1 :: c2 :: rest =>
    if c2.1.raw ≤ c1.1.raw + c1.2.raw then
      let merged : Offset × Size :=
        (⟨c1.1.raw⟩, ⟨max (c1.1.raw + c1.2.raw) (c2.1.raw + c2.2.raw) - c1.1.raw⟩)
      coalesceCellIntervals (merged :: rest)
    else
      c1 :: coalesceCellIntervals (c2 :: rest)
termination_by l => l.length

private def normalizeCellIntervals (cells : List (Offset × Size)) : List (Offset × Size) :=
  let nonEmpty := cells.filter (fun c => c.2.raw != 0)
  coalesceCellIntervals (nonEmpty.foldr insertCellInterval [])

private def tagFrontierPointeeErr (res : Except String (PointeeInfo × Bool)) :
    Except String (PointeeInfo × Bool) :=
  match res with
  | .ok v => .ok v
  | .error msg =>
    if msg.startsWith "missing layout for " || msg.startsWith "missing layout for cells of " then
      .error s!"frontier pointee: {msg}"
    else
      .error msg

private def placeholderTyForLayout : LayoutStrategy → MiniRust.Ty
  | .Sized sz al => .Tuple [] { «end» := sz, align := al, packed_align := none } none
  | .Slice sz al =>
    .Slice (.Tuple [] { «end» := sz, align := al, packed_align := none } none)
  | .TraitObject tn => .TraitObject tn
  | .Tuple head tail => .Tuple [] head (some (placeholderTyForLayout tail))

/-- Expected non-malformed reasons a `TypeDecl` instantiation cannot be lowered into a full
    `MiniRust.Ty` (unsupported MiniRust primitives, opaque/excluded external declarations,
    non-constant array lengths, or unmonomorphized field layouts). Malformed layout data
    (e.g. missing field offsets, invalid alignments, bad discriminators) is NOT skippable. -/
private def isSkippableMonoErr (msg : String) : Bool :=
  msg.startsWith "unsupported float" ||
  msg.startsWith "cannot lower opaque TypeDecl" ||
  msg.startsWith "cannot lower error TypeDecl" ||
  msg.startsWith "missing TypeDecl" ||
  msg.startsWith "missing vtable trait for TypeDecl" ||
  msg.startsWith "non-constant array len" ||
  msg.startsWith "missing layout for " ||
  msg.startsWith "unsized opaque non-struct " ||
  msg.startsWith "cannot lower non-monomorphic Ty" ||
  msg.startsWith "cannot lower non-monomorphic TraitClause" ||
  msg.startsWith "cannot compute mono layout for " ||
  msg.startsWith "cannot compute unsafe_cells for " ||
  msg.startsWith "non-integer const arg" ||
  msg.startsWith "out-of-scope: custom-box-allocator:" ||
  msg.startsWith "out-of-scope: complex-marker-impl:" ||
  msg.startsWith "out-of-scope: abi:" ||
  msg.startsWith "out-of-scope: c-variadic:" ||
  msg.startsWith "out-of-scope: dyn-auto-trait:"

/-- True iff `tid` is one of the standard `Fn`/`FnMut`/`FnOnce` traits. -/
def isFnTraitDecl (krate : Crate) (tid : TraitDeclId) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    td.itemMeta.langItem == some "Fn" ||
    td.itemMeta.langItem == some "FnMut" ||
    td.itemMeta.langItem == some "FnOnce" ||
    (!td.itemMeta.isLocal && (
      td.itemMeta.name == "core::ops::function::Fn" ||
      td.itemMeta.name == "core::ops::function::FnMut" ||
      td.itemMeta.name == "core::ops::function::FnOnce" ||
      td.itemMeta.name == "std::ops::Fn" ||
      td.itemMeta.name == "std::ops::FnMut" ||
      td.itemMeta.name == "std::ops::FnOnce"))
  | none => false

/-- True iff `recvTy?` is a `&dyn Fn*` / `*const dyn Fn*` vtable receiver for a `RustCall` fn ptr. -/
def isFnTraitVTableFnPtr (krate : Crate) (recvTy? : Option Ty) : Bool :=
  match recvTy? with
  | some (.Ref (.DynTrait (some tid) _ _ _) _)
  | some (.RawPtr (.DynTrait (some tid) _ _ _) _) => isFnTraitDecl krate tid
  | _ => false

/-- Match a `TraitDeclId` against a marker trait's lang item or canonical `core`/`std` path. -/
def isMarkerTraitId (krate : Crate) (tid : TraitDeclId) (langName coreName stdName : String) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    td.itemMeta.langItem == some langName ||
    (!td.itemMeta.isLocal && (td.itemMeta.name == coreName || td.itemMeta.name == stdName))
  | none => false

/-- Check whether a monomorphic LLBC `Ty` is `Sized` (`some true`), unsized (`some false`),
    or unknown (`none`). -/
partial def isMonoTySized? (krate : Crate) (ty : Ty) (fuel : Nat := 32) : Option Bool :=
  if fuel == 0 then none
  else match normalizeMonoTy krate ty with
  | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _
  | .Never | .PtrMetadata _ => some true
  | .Slice _ | .DynTrait _ _ _ _ => some false
  | .Pattern b _ => isMonoTySized? krate b (fuel - 1)
  | .Adt ref =>
    if ref.builtin == some .Str then some false
    else if ref.builtin == some .Box then some true
    else match getTypeDecl? krate ref.id with
      | none => none
      | some td =>
        if td.isBox || td.isNonNull || td.isDynMetadata || td.isPhantomPinned then some true
        else if !td.hasNonLtParams && td.markerTraits.isSome then
          td.markerTraits.map (·.isSized)
        else match td.kind with
          | .Struct fs =>
            match fs.getLast? with
            | none => some true
            | some last => isMonoTySized? krate (substTy ref.generics last.ty) (fuel - 1)
          | .Union _ | .Enum _ => some true
          | .Alias inner => isMonoTySized? krate (substTy ref.generics inner) (fuel - 1)
          | .Opaque =>
            if td.isUnsafeWrapper then
              match ref.generics.types.head? with
              | some inner => isMonoTySized? krate inner (fuel - 1)
              | none => some true
            else none
          | .Error _ => none
  | _ => none

private inductive UnifyResult where
  | matched (tyB : List (Nat × Ty)) (constB : List (Nat × ConstExpr))
  | mismatch
  | unknown
  deriving Inhabited

private partial def unifyPatConst (pat act : ConstExpr)
    (tyB : List (Nat × Ty)) (constB : List (Nat × ConstExpr)) : UnifyResult :=
  match pat.kind with
  | .Var v =>
    if !v.isFree && v.depth == 0 then
      match constB.find? (·.1 == v.id) with
      | some (_, prev) =>
        match constIntVal? prev, constIntVal? act with
        | some a, some b => if a == b then .matched tyB constB else .mismatch
        | _, _ => if beqConst prev act then .matched tyB constB else .unknown
      | none => .matched tyB ((v.id, act) :: constB)
    else .unknown
  | _ =>
    match constIntVal? pat, constIntVal? act with
    | some a, some b => if a == b then .matched tyB constB else .mismatch
    | _, _ => if beqConst pat act then .matched tyB constB else .unknown

/-- True if `ty` contains information erased by `LLBC.Ty` (regions on `&`/`dyn`/region-generic ADTs,
    function pointer signatures, `FnDef`s, or unresolved associated/error types), so structural
    equality `beqTy a b` cannot prove Rust type equality for repeated type-variable unification. -/
private partial def tyHasErasedInfo (krate : Crate) (ty : Ty) (fuel : Nat := 32) : Bool :=
  if fuel == 0 then true
  else match ty with
    | .FnPtr _ _ _ | .FnDef _ | .Ref _ _ | .DynTrait _ _ _ _ | .TraitType _ _ _ | .Error _ => true
    | .Array e _ | .Slice e | .RawPtr e _ | .Pattern e _ | .PtrMetadata e =>
      tyHasErasedInfo krate e (fuel - 1)
    | .Adt ref =>
      let hasRegions := match getTypeDecl? krate ref.id with
        | some td => td.generics.numRegions > 0
        | none => true
      hasRegions || ref.generics.types.any (tyHasErasedInfo krate · (fuel - 1))
    | .Scalar _ | .Never | .TypeVar _ => false

private partial def unifyPatTy (krate : Crate) (pat act : Ty)
    (tyB : List (Nat × Ty)) (constB : List (Nat × ConstExpr)) (fuel : Nat := 32) : UnifyResult :=
  if fuel == 0 then .unknown
  else
    let actN := normalizeMonoTy krate act
    match pat with
    | .TypeVar v =>
      if !v.isFree && v.depth == 0 then
        match tyB.find? (·.1 == v.id) with
        | some (_, prev) =>
          let prevN := normalizeMonoTy krate prev
          if tyHasErasedInfo krate prevN || tyHasErasedInfo krate actN then
            if beqTy prevN actN then .unknown else .mismatch
          else if beqTy prevN actN then .matched tyB constB else .mismatch
        | none => .matched ((v.id, actN) :: tyB) constB
      else .unknown
    | .TraitType _ _ _ | .DynTrait _ _ _ _ | .FnPtr _ _ _ | .Error _ => .unknown
    | _ =>
      match actN with
      | .TypeVar _ | .TraitType _ _ _ | .Error _ => .unknown
      | _ =>
        match pat, actN with
        | .Scalar s1, .Scalar s2 => if s1 == s2 then .matched tyB constB else .mismatch
        | .Never, .Never => .matched tyB constB
        | .Slice e1, .Slice e2 => unifyPatTy krate e1 e2 tyB constB (fuel - 1)
        | .Array e1 l1, .Array e2 l2 =>
          match unifyPatTy krate e1 e2 tyB constB (fuel - 1) with
          | .matched tyB' constB' => unifyPatConst l1 l2 tyB' constB'
          | other => other
        | .Ref p1 k1, .Ref p2 k2 =>
          if k1 == k2 then unifyPatTy krate p1 p2 tyB constB (fuel - 1) else .mismatch
        | .RawPtr p1 k1, .RawPtr p2 k2 =>
          if k1 == k2 then unifyPatTy krate p1 p2 tyB constB (fuel - 1) else .mismatch
        | .PtrMetadata p1, .PtrMetadata p2 => unifyPatTy krate p1 p2 tyB constB (fuel - 1)
        | .Pattern b1 p1, .Pattern b2 p2 =>
          if beqPattern p1 p2 then unifyPatTy krate b1 b2 tyB constB (fuel - 1) else .unknown
        | .Adt r1, .Adt r2 =>
          if r1.id != r2.id || r1.generics.types.length != r2.generics.types.length ||
              r1.generics.constGenerics.length != r2.generics.constGenerics.length then
            .mismatch
          else
            let rec goTys (ps as_ : List Ty) (tb : List (Nat × Ty)) (cb : List (Nat × ConstExpr)) : UnifyResult :=
              match ps, as_ with
              | [], [] => .matched tb cb
              | p :: pr, a :: ar =>
                match unifyPatTy krate p a tb cb (fuel - 1) with
                | .matched tb' cb' => goTys pr ar tb' cb'
                | other => other
              | _, _ => .mismatch
            let rec goConsts (ps as_ : List ConstExpr) (tb : List (Nat × Ty)) (cb : List (Nat × ConstExpr)) : UnifyResult :=
              match ps, as_ with
              | [], [] => .matched tb cb
              | p :: pr, a :: ar =>
                match unifyPatConst p a tb cb with
                | .matched tb' cb' => goConsts pr ar tb' cb'
                | other => other
              | _, _ => .mismatch
            match goTys r1.generics.types r2.generics.types tyB constB with
            | .matched tb' cb' => goConsts r1.generics.constGenerics r2.generics.constGenerics tb' cb'
            | other => other
        | _, _ => .mismatch

private def typeDeclRepr? (td : TypeDecl) : Option RawReprOptions :=
  match td.layouts.head? with
  | some (_, lay) => some lay.repr
  | none =>
    match td.monoLayouts.head? with
    | some (_, ls) => (ls.head?).map (·.2.repr)
    | none => none

private def krateHasReprCEnum (krate : Crate) : Bool :=
  krate.typeDecls.any fun tdOpt =>
    match tdOpt with
    | some td =>
      match td.kind with
      | .Enum _ => (typeDeclRepr? td).map (·.reprAlgo == .C) |>.getD false
      | _ => false
    | none => false

/-- Compute the exact `ReprCNicheTree` for a concrete LLBC type `ty` paired with its already-lowered
    `MiniRust.Ty` (`R16-H2`, `R16-H3`). Calls the exact same shared helpers in `Poly/Syntax.lean`
    as `Poly/Monomorphize.lean:resolvePoly?`, so oracle keys and monomorphization agree bit-for-bit.
    Returns `.none` in O(1) when `krate` contains no `#[repr(C)]` enums. -/
private partial def monoReprCNicheTree (krate : Crate) (ti : TargetInfo) (hasReprCEnum : Bool)
    (ty : Ty) (monoTy : MiniRust.Ty) (fuel : Nat := 64) : ReprCNicheTree :=
  if !hasReprCEnum || fuel == 0 || !tyHasEnum monoTy then .none
  else
    let ptrBytes : Int := Int.ofNat ti.ptrSize
    match normalizeMonoTy krate ty with
    | .Array elem _ =>
      match monoTy with
      | .Array mElem cnt =>
        if cnt == 0 then .none
        else ReprCNicheTree.mkArray (monoReprCNicheTree krate ti hasReprCEnum elem mElem (fuel - 1))
      | _ => .none
    | .Pattern base _ =>
      match monoTy with
      | .PatternedPrim mBase _ => monoReprCNicheTree krate ti hasReprCEnum base mBase (fuel - 1)
      | _ => .none
    | .Adt ref =>
      if ref.builtin == some .Str || ref.builtin == some .Box then .none
      else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
        match monoTy with
        | .Tuple tFields _ none =>
          if tFields.length != ref.generics.types.length then .none
          else
            let fts := (tFields.zip ref.generics.types).map fun ((foff, fty), pty) =>
              (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                if !tyHasEnum fty then .none
                else monoReprCNicheTree krate ti hasReprCEnum pty fty (fuel - 1))
            ReprCNicheTree.mkFields fts
        | _ => .none
      else match getTypeDecl? krate ref.id with
      | none => .none
      | some td =>
        if td.isBox || td.isNonNull || td.isDynMetadata || td.isPhantomData || td.isPhantomPinned then .none
        else match td.kind with
        | .Alias inner =>
          monoReprCNicheTree krate ti hasReprCEnum (substTy ref.generics inner) monoTy (fuel - 1)
        | .Opaque =>
          if td.isUnsafeWrapper then
            match monoTy, ref.generics.types.head? with
            | .Tuple [(foff, fty)] _ none, some inner =>
              ReprCNicheTree.mkFields [(foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                if !tyHasEnum fty then .none
                else monoReprCNicheTree krate ti hasReprCEnum inner fty (fuel - 1))]
            | _, _ => .none
          else .none
        | .Union _ | .Error _ => .none
        | .Struct fs =>
          match monoTy with
          | .Tuple tFields _ none =>
            if tFields.length != fs.length then .none
            else
              let fts := (tFields.zip fs).map fun ((foff, fty), f) =>
                (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                  if !tyHasEnum fty then .none
                  else monoReprCNicheTree krate ti hasReprCEnum (substTy ref.generics f.ty) fty (fuel - 1))
              ReprCNicheTree.mkFields fts
          | _ => .none
        | .Enum vs =>
          let repr? := typeDeclRepr? td
          if (repr?.map (·.reprAlgo == .C)).getD false then
            let fallbackTagTy? : Option IntType :=
              ((repr?.bind (·.explicitDiscrType)).map (IntegerTy.toMini ti.ptrSize)) <|>
              (vs.head?.map fun v => v.discriminant.ty.toMini ti.ptrSize)
            computeReprCEnumNicheTree ptrBytes monoTy (vs.map (·.discriminant.value)) fallbackTagTy?
          else match monoTy with
          | .Enum vmap _ disc _ _ =>
            let inhabVars := vmap.entries.filter fun (_, v) => tyLayoutInhabited v.ty (fuel - 1)
            match inhabVars with
            | [(liveDisc, liveVar)] =>
              if liveVar.tagger.entries.isEmpty then
                match vs.find? (fun v => v.discriminant.value == liveDisc), liveVar.ty with
                | some vd, .Tuple tFields _ none =>
                  if tFields.length != vd.fields.length then .none
                  else
                    let fts := (tFields.zip vd.fields).map fun ((foff, fty), f) =>
                      (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                        if !tyHasEnum fty then .none
                        else monoReprCNicheTree krate ti hasReprCEnum (substTy ref.generics f.ty) fty (fuel - 1))
                    ReprCNicheTree.mkSinglePayload (ReprCNicheTree.mkFields fts)
                | _, _ => .none
              else .none
            | _ :: _ :: _ =>
              match disc with
              | .Branch _ _ (.Known untaggedDisc) _ =>
                match vmap.get untaggedDisc, vs.find? (fun v => v.discriminant.value == untaggedDisc) with
                | some uvar, some vd =>
                  match uvar.ty with
                  | .Tuple tFields _ none =>
                    if tFields.length != vd.fields.length then .none
                    else
                      let fts := (tFields.zip vd.fields).map fun ((foff, fty), f) =>
                        (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                          if !tyHasEnum fty then .none
                          else monoReprCNicheTree krate ti hasReprCEnum (substTy ref.generics f.ty) fty (fuel - 1))
                      computeMultiNicheEnumTree ptrBytes monoTy (ReprCNicheTree.mkFields fts)
                  | _ => .none
                | _, _ => .none
              | _ => .none
            | _ => .none
          | _ => .none
    | _ => .none

mutual
  private def llbcTyMentionsTypeVar (vid : Nat) (ty : Ty) (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .TypeVar v => v.depth == 0 && v.id == vid
      | .Scalar _ | .Never | .Error _ => false
      | .Ref pt _ | .RawPtr pt _ | .Array pt _ | .Slice pt | .Pattern pt _ | .PtrMetadata pt =>
        llbcTyMentionsTypeVar vid pt fuel'
      | .FnPtr _ ret? _ =>
        match ret? with
        | some r => llbcTyMentionsTypeVar vid r fuel'
        | none => false
      | .FnDef fp =>
        llbcTyListMentionsTypeVar vid fp.generics.types fuel' ||
        llbcTraitRefListMentionsTypeVar vid fp.generics.traitRefs fuel'
      | .DynTrait _ assocs _ aargs =>
        llbcDynAssocsMentionTypeVar vid assocs fuel' ||
        llbcDynAssocTraitArgsMentionTypeVar vid aargs fuel'
      | .Adt ref =>
        llbcTyListMentionsTypeVar vid ref.generics.types fuel' ||
        llbcTraitRefListMentionsTypeVar vid ref.generics.traitRefs fuel'
      | .TraitType tr _ g =>
        llbcTraitRefMentionsTypeVar vid tr fuel' ||
        llbcTyListMentionsTypeVar vid g.types fuel' ||
        llbcTraitRefListMentionsTypeVar vid g.traitRefs fuel'
  termination_by structural fuel

  private def llbcTyListMentionsTypeVar (vid : Nat) (ts : List Ty) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ts with
      | [] => false
      | t :: rest =>
        llbcTyMentionsTypeVar vid t fuel' ||
        llbcTyListMentionsTypeVar vid rest fuel'
  termination_by structural fuel

  private def llbcDynAssocsMentionTypeVar (vid : Nat)
      (assocs : List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match assocs with
      | [] => false
      | (_, _, _, aty?) :: rest =>
        (match aty? with
         | some aty => llbcTyMentionsTypeVar vid aty fuel'
         | none => false) ||
        llbcDynAssocsMentionTypeVar vid rest fuel'
  termination_by structural fuel

  private def llbcDynAssocTraitArgsMentionTypeVar (vid : Nat)
      (aargs : List (Option (List Ty × List ConstExpr))) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match aargs with
      | [] => false
      | none :: rest => llbcDynAssocTraitArgsMentionTypeVar vid rest fuel'
      | some (ts, _) :: rest =>
        llbcTyListMentionsTypeVar vid ts fuel' ||
        llbcDynAssocTraitArgsMentionTypeVar vid rest fuel'
  termination_by structural fuel

  private def llbcAssocPairsMentionTypeVar (vid : Nat)
      (assocs : List (AssocTypeId × Ty)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match assocs with
      | [] => false
      | (_, aty) :: rest =>
        llbcTyMentionsTypeVar vid aty fuel' ||
        llbcAssocPairsMentionTypeVar vid rest fuel'
  termination_by structural fuel

  private def llbcTraitRefMentionsTypeVar (vid : Nat) (tr : TraitRef) (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      let kindHits := match tr.kind with
        | .TraitImpl iref =>
          llbcTyListMentionsTypeVar vid iref.generics.types fuel' ||
          llbcTraitRefListMentionsTypeVar vid iref.generics.traitRefs fuel'
        | .Clause _ | .SelfId | .Unknown _ => true
        | .ParentClause base _ => llbcTraitRefMentionsTypeVar vid base fuel'
        | .ItemClause base _ _ g =>
          llbcTraitRefMentionsTypeVar vid base fuel' ||
          llbcTyListMentionsTypeVar vid g.types fuel' ||
          llbcTraitRefListMentionsTypeVar vid g.traitRefs fuel'
        | .BuiltinOrAuto _ ps assocs _ =>
          llbcTraitRefListMentionsTypeVar vid ps fuel' ||
          llbcAssocPairsMentionTypeVar vid assocs fuel'
        | .Dyn => false
      kindHits ||
      llbcTyListMentionsTypeVar vid tr.traitGenerics.types fuel' ||
      llbcTraitRefListMentionsTypeVar vid tr.traitGenerics.traitRefs fuel'
  termination_by structural fuel

  private def llbcTraitRefListMentionsTypeVar (vid : Nat) (rs : List TraitRef) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match rs with
      | [] => false
      | r :: rest =>
        llbcTraitRefMentionsTypeVar vid r fuel' ||
        llbcTraitRefListMentionsTypeVar vid rest fuel'
  termination_by structural fuel
end

mutual
  private def llbcTyMayProjectTypeArgs (krate : Crate) (ty : Ty) (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .TypeVar _ | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _
      | .Never | .DynTrait _ _ _ _ | .PtrMetadata _ => false
      | .Array e _ | .Slice e | .Pattern e _ =>
        llbcTyMayProjectTypeArgs krate e fuel'
      | .TraitType _ _ _ | .Error _ => true
      | .Adt ref =>
        if ref.builtin == some .Str then false
        else if ref.builtin == some .Box then
          match ref.generics.types[1]? with
          | some allocTy => llbcTyMayProjectTypeArgs krate allocTy fuel'
          | none => false
        else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
          llbcTyListMayProject krate ref.generics.types fuel'
        else match getTypeDecl? krate ref.id with
        | none => true
        | some td =>
          llbcAdtMayProjectTypeArgs krate td fuel' ||
          llbcTyArgListMayProject krate td ref.generics.types 0 fuel'
  termination_by structural fuel

  private def llbcTyListMayProject (krate : Crate) (ts : List Ty) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ts with
      | [] => false
      | t :: rest =>
        llbcTyMayProjectTypeArgs krate t fuel' ||
        llbcTyListMayProject krate rest fuel'
  termination_by structural fuel

  private def llbcTyArgListMayProject (krate : Crate) (td : TypeDecl)
      (tArgs : List Ty) (argIdx : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (llbcAdtUsesTypeVarByValue krate td argIdx fuel' &&
          llbcTyMayProjectTypeArgs krate t fuel') ||
        llbcTyArgListMayProject krate td rest (argIdx + 1) fuel'
  termination_by structural fuel

  private def llbcFieldListMayProject (krate : Crate) (fs : List FieldDecl) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match fs with
      | [] => false
      | f :: rest =>
        llbcTyMayProjectTypeArgs krate f.ty fuel' ||
        llbcFieldListMayProject krate rest fuel'
  termination_by structural fuel

  private def llbcVariantListMayProject (krate : Crate) (vs : List VariantDecl) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | v :: rest =>
        llbcFieldListMayProject krate v.fields fuel' ||
        llbcVariantListMayProject krate rest fuel'
  termination_by structural fuel

  private def llbcAdtMayProjectTypeArgs (krate : Crate) (td : TypeDecl) (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if td.isBox || td.isNonNull || td.isDynMetadata || td.isUnsafeWrapper then false
      else match td.kind with
      | .Struct fs | .Union fs => llbcFieldListMayProject krate fs fuel'
      | .Enum vs => llbcVariantListMayProject krate vs fuel'
      | .Alias inner => llbcTyMayProjectTypeArgs krate inner fuel'
      | .Opaque | .Error _ => true
  termination_by structural fuel

  def llbcTyUsesTypeVarByValue (krate : Crate) (vid : Nat) (ty : Ty)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .TypeVar v => v.depth == 0 && v.id == vid
      | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _
      | .Never | .DynTrait _ _ _ _ | .PtrMetadata _ => false
      | .Array e len => constIntVal? len != some 0 && llbcTyUsesTypeVarByValue krate vid e fuel'
      | .Slice e | .Pattern e _ =>
        llbcTyUsesTypeVarByValue krate vid e fuel'
      | .TraitType _ _ _ | .Error _ => true
      | .Adt ref =>
        if ref.builtin == some .Str then false
        else if ref.builtin == some .Box then
          match ref.generics.types[1]? with
          | some allocTy => llbcTyUsesTypeVarByValue krate vid allocTy fuel'
          | none => false
        else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
          llbcTyListUsesTypeVarByValue krate vid ref.generics.types fuel'
        else match getTypeDecl? krate ref.id with
        | none => true
        | some td =>
          llbcTyArgListUsesByValue krate td vid ref.generics.types 0 fuel' ||
          (llbcAdtMayProjectTypeArgs krate td fuel' &&
            (llbcTyListMentionsTypeVar vid ref.generics.types fuel' ||
             llbcTraitRefListMentionsTypeVar vid ref.generics.traitRefs fuel'))
  termination_by structural fuel

  private def llbcTyListUsesTypeVarByValue (krate : Crate) (vid : Nat)
      (ts : List Ty) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ts with
      | [] => false
      | t :: rest =>
        llbcTyUsesTypeVarByValue krate vid t fuel' ||
        llbcTyListUsesTypeVarByValue krate vid rest fuel'
  termination_by structural fuel

  private def llbcTyArgListUsesByValue (krate : Crate) (td : TypeDecl) (vid : Nat)
      (tArgs : List Ty) (argIdx : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (llbcAdtUsesTypeVarByValue krate td argIdx fuel' &&
          llbcTyUsesTypeVarByValue krate vid t fuel') ||
        llbcTyArgListUsesByValue krate td vid rest (argIdx + 1) fuel'
  termination_by structural fuel

  private def llbcFieldListUsesTypeVarByValue (krate : Crate) (vid : Nat)
      (fs : List FieldDecl) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match fs with
      | [] => false
      | f :: rest =>
        llbcTyUsesTypeVarByValue krate vid f.ty fuel' ||
        llbcFieldListUsesTypeVarByValue krate vid rest fuel'
  termination_by structural fuel

  private def llbcVariantListUsesTypeVarByValue (krate : Crate) (vid : Nat)
      (vs : List VariantDecl) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | v :: rest =>
        llbcFieldListUsesTypeVarByValue krate vid v.fields fuel' ||
        llbcVariantListUsesTypeVarByValue krate vid rest fuel'
  termination_by structural fuel

  def llbcAdtUsesTypeVarByValue (krate : Crate) (td : TypeDecl) (paramIdx : Nat)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if td.isBox then paramIdx == 1
      else if td.isNonNull || td.isDynMetadata then false
      else if td.isUnsafeWrapper then paramIdx == 0
      else match td.kind with
      | .Struct fs | .Union fs => llbcFieldListUsesTypeVarByValue krate paramIdx fs fuel'
      | .Enum vs => llbcVariantListUsesTypeVarByValue krate paramIdx vs fuel'
      | .Alias inner => llbcTyUsesTypeVarByValue krate paramIdx inner fuel'
      | .Opaque | .Error _ => true
  termination_by structural fuel
end

private partial def sanitizeEnumDiscriminator (inhabDiscs : List Int) :
    Discriminator → Discriminator
  | .Invalid => .Invalid
  | .Known d => if inhabDiscs.contains d then .Known d else .Invalid
  | .Branch off ty fb ⟨entries⟩ =>
    .Branch off ty (sanitizeEnumDiscriminator inhabDiscs fb)
      ⟨entries.map fun (r, c) => (r, sanitizeEnumDiscriminator inhabDiscs c)⟩

structure MarkerTraitStatus where
  freeze : Bool
  unpin : Bool
  unsafeUnpin : Bool
  freezeExact : Bool := true
  unpinExact : Bool := true
  unsafeUnpinExact : Bool := true
  deriving Repr, BEq

def MarkerTraitStatus.pointeeUnpin (s : MarkerTraitStatus) : Bool :=
  s.unpin && s.unsafeUnpin

def MarkerTraitStatus.pointeeExact (s : MarkerTraitStatus) : Bool :=
  let upOk := (s.unpinExact && s.unsafeUnpinExact) ||
              (s.unpinExact && !s.unpin) ||
              (s.unsafeUnpinExact && !s.unsafeUnpin)
  s.freezeExact && upOk

private def conjExact (v1 e1 v2 e2 : Bool) : Bool × Bool :=
  let v := v1 && v2
  let e := (e1 && e2) || (e1 && !v1) || (e2 && !v2)
  (v, e)

mutual
  private partial def checkBoxAlloc? (krate : Crate) (_ti : TargetInfo) (g : GenericArgs)
      (_fuel : Nat) : Except String Unit := do
    -- In Rust / Miri (`-Zmiri-tree-borrows`), `Box<T, A>` only receives unique retagging and a
    -- Tree Borrows protector when `A = alloc::alloc::Global` (`R29-M1`).
    if let some allocTy := g.types[1]? then
      let isStdGlobal := match normalizeMonoTy krate allocTy with
        | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
        | _ => false
      if !isStdGlobal then
        throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{repr allocTy}`)"

  partial def monoMetaKind? (krate : Crate) (ty : Ty) (fuel : Nat := 32) :
      Except String PointerMetaKind := do
    if fuel == 0 then throw "monoMetaKind? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Slice _ => return .ElementCount
    | .DynTrait (some tid) _ _ _ => return .VTablePointer ⟨⟨UInt32.ofNat tid⟩⟩
    | .DynTrait none _ _ _ => throw "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .Pattern b _ => monoMetaKind? krate b (fuel - 1)
    | .Adt ref =>
      if ref.builtin == some .Str then return .ElementCount
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      match td.ptrMetadata with
      | .None => return .None
      | .Length => return .ElementCount
      | .VTable vtId =>
        match (getTypeDecl? krate vtId).bind (·.vtableTraitId) with
        | some tid => return .VTablePointer ⟨⟨UInt32.ofNat tid⟩⟩
        | none => throw s!"missing vtable trait for TypeDecl #{vtId}"
      | .InheritFrom inner =>
        monoMetaKind? krate (substTy ref.generics inner) (fuel - 1)
    | .Scalar (.Float f) => throw s!"unsupported float {f}"
    | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _
    | .Never | .PtrMetadata _ => return .None
    | other => throw s!"cannot lower non-monomorphic Ty {repr other}"

  partial def monoLayoutStrategy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) :
      Except String LayoutStrategy := do
    if fuel == 0 then throw "monoLayoutStrategy? fuel exhausted"
    let ptrAl ← mkAlign? (ti.scalarAlign (.Integer (.Unsigned .Usize)))
    match normalizeMonoTy krate ty with
    | .Scalar (.Integer it) =>
      let sz := it.byteSize ti.ptrSize
      return .Sized ⟨sz⟩ (← mkAlign? (ti.scalarAlign (.Integer it)))
    | .Scalar .Bool => return .Sized ⟨1⟩ (← mkAlign? (ti.scalarAlign .Bool))
    | .Scalar .Char => return .Sized ⟨4⟩ (← mkAlign? (ti.scalarAlign .Char))
    | .Scalar (.Float f) => throw s!"unsupported float {f}"
    | .Ref pointee _ | .RawPtr pointee _ =>
      let mk ← monoMetaKind? krate pointee
      let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
      return .Sized ⟨sz⟩ ptrAl
    | .FnDef _ | .Never => return .Sized Size.ZERO Align.ONE
    | .FnPtr _ _ _ => return .Sized ⟨ti.ptrSize⟩ ptrAl
    | .Pattern b pat =>
      let _ ← computePrimPattern ti.ptrSize b pat
      monoLayoutStrategy? krate ti b (fuel - 1)
    | .PtrMetadata pointee =>
      match ← monoMetaKind? krate pointee with
      | .None => return .Sized Size.ZERO Align.ONE
      | _ => return .Sized ⟨ti.ptrSize⟩ ptrAl
    | .DynTrait (some tid) _ _ _ => return .TraitObject ⟨⟨UInt32.ofNat tid⟩⟩
    | .DynTrait none _ _ _ => throw "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .Slice elem =>
      let .Sized esz eal ← monoLayoutStrategy? krate ti elem (fuel - 1)
        | throw "unsized slice element"
      return .Slice esz eal
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array length"
      if n < 0 then throw "negative array length"
      let .Sized esz eal ← monoLayoutStrategy? krate ti elem (fuel - 1)
        | throw "unsized array element"
      return .Sized ⟨esz.raw * n.toNat⟩ eal
    | .Adt ref =>
      if ref.builtin == some .Str then
        return .Slice ⟨1⟩ Align.ONE
      if ref.builtin == some .Box then
        if let some pt := ref.generics.types.head? then
          checkBoxAlloc? krate ti ref.generics fuel
          let mk ← monoMetaKind? krate pt
          let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
          return .Sized ⟨sz⟩ ptrAl
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        if let some pt := ref.generics.types.head? then
          checkBoxAlloc? krate ti ref.generics fuel
          let mk ← monoMetaKind? krate pt
          let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
          return .Sized ⟨sz⟩ ptrAl
      if td.isNonNull then
        if let some pt := ref.generics.types.head? then
          let mk ← monoMetaKind? krate pt
          let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
          return .Sized ⟨sz⟩ ptrAl
      if td.isDynMetadata then
        return .Sized ⟨ti.ptrSize⟩ ptrAl
      let some lay := overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics
        | throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
      let isUnsized := match td.kind with
        | .Struct fs =>
          match fs.getLast? with
          | some last => isMonoTySized? krate (substTy ref.generics last.ty) (fuel - 1) == some false
          | none => false
        | .Opaque =>
          if td.isUnsafeWrapper then
            match ref.generics.types.head? with
            | some inner => isMonoTySized? krate inner (fuel - 1) == some false
            | none => false
          else false
        | _ => false
      match lay.size, lay.align, isUnsized with
      | some sz, some al, false => return .Sized ⟨sz⟩ (← mkAlign? al)
      | _, _, _ =>
        match td.kind with
        | .Struct fs =>
          let some last := fs.getLast? | throw s!"unsized empty struct `{td.itemMeta.name}`"
          let some vl := (lay.variantLayouts[0]?).join
            | throw s!"missing variant layout for `{td.itemMeta.name}`"
          let some tailOff := (vl.fieldOffsets[fs.length - 1]?).join
            | throw s!"missing tail offset for `{td.itemMeta.name}`"
          let tail ← monoLayoutStrategy? krate ti (substTy ref.generics last.ty) (fuel - 1)
          let packed? ← match lay.repr.alignModif with
            | some (.Pack p) => pure (some (← mkAlign? p))
            | _ => pure none
          let mut headAl := match lay.repr.alignModif with | some (.Align a) => a | _ => 1
          for f in fs.dropLast do
            let .Sized _ fal ← monoLayoutStrategy? krate ti (substTy ref.generics f.ty) (fuel - 1)
              | throw "unsized head field"
            let ea := match packed? with | some p => min fal.bytes.toNat p.bytes.toNat | none => fal.bytes.toNat
            headAl := max headAl ea
          return .Tuple { «end» := ⟨tailOff⟩, align := ← mkAlign? headAl, packed_align := packed? } tail
        | .Opaque =>
          if td.isUnsafeWrapper then
            let some inner := ref.generics.types.head? | throw s!"{td.itemMeta.name} missing type arg"
            let tail ← monoLayoutStrategy? krate ti inner (fuel - 1)
            return .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } tail
          else
            throw s!"unsized opaque non-struct `{td.itemMeta.name}` (#{ref.id})"
        | _ => throw s!"unsized non-struct `{td.itemMeta.name}` (#{ref.id})"
    | other => throw s!"cannot compute mono layout for {repr other}"

  private partial def checkMarkerTraitImpls? (krate : Crate) (ref : TypeDeclRef)
      (adtName : String) (langName : String) (customImpls : List TraitImpl) (fuel : Nat)
      (customImplVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := []) :
      Except String (Option Bool) := do
    if customImpls.isEmpty then return none
    if fuel == 0 then
      throw s!"out-of-scope: complex-marker-impl: fuel exhausted checking {langName} impl for `{adtName}` (#{ref.id})"
    let mut sawAnyPosImplForAdt := false
    let mut sawDefPos := false
    let mut sawDefNeg := false
    let mut sawUnknown := false
    for timpl in customImpls do
      if timpl.isBuiltin then continue
      match timpl.implTypeArgs with
      | [patTy] =>
        let targetsThisAdt := match patTy with
          | .Adt pr => pr.id == ref.id
          | .TypeVar _ => true
          | _ => false
        if !targetsThisAdt then continue
        if !timpl.isNegative then
          sawAnyPosImplForAdt := true
        if timpl.hasRegionOrTypeConstraint then
          sawUnknown := true
          continue
        match unifyPatTy krate patTy (.Adt ref) [] [] with
        | .mismatch => continue
        | .unknown => sawUnknown := true
        | .matched tyB constB =>
          let substTypes : List Ty := (List.range timpl.generics.numTypes).map fun i =>
            match tyB.find? (·.1 == i) with
            | some (_, t) => t
            | none => .TypeVar { depth := 0, id := i }
          let substConsts : List ConstExpr := (List.range timpl.generics.numConsts).map fun i =>
            match constB.find? (·.1 == i) with
            | some (_, c) => c
            | none => { kind := .Var { depth := 0, id := i }, ty := .Scalar (.Integer (.Unsigned .Usize)) }
          let substEnv : GenericArgs := { types := substTypes, constGenerics := substConsts, traitRefs := [] }
          let mut anyFalse := false
          let mut anyUnknown := false
          for cl in timpl.traitClauses do
            if isMarkerTraitId krate cl.id "Destruct" "core::marker::Destruct" "std::marker::Destruct" ||
                isMarkerTraitId krate cl.id "PointeeSized" "core::marker::PointeeSized" "std::marker::PointeeSized" then
              pure ()
            else if isMarkerTraitId krate cl.id "MetaSized" "core::marker::MetaSized" "std::marker::MetaSized" then
              match cl.generics.types[0]? with
              | some argTy =>
                let subArg := normalizeMonoTy krate (substTy substEnv argTy)
                match subArg with
                | .TypeVar _ | .TraitType _ _ _ | .Error _ => anyUnknown := true
                | .Adt aref =>
                  match getTypeDecl? krate aref.id with
                  | some atd =>
                    if atd.kind matches .Opaque && !atd.isUnsafeWrapper && atd.markerTraits.isNone then
                      anyUnknown := true
                  | none => anyUnknown := true
                | _ => pure ()
              | none => anyUnknown := true
            else if isMarkerTraitId krate cl.id "Sized" "core::marker::Sized" "std::marker::Sized" then
              match cl.generics.types[0]? with
              | some argTy =>
                match isMonoTySized? krate (substTy substEnv argTy) with
                | some true => pure ()
                | some false => anyFalse := true; break
                | none => anyUnknown := true
              | none => anyUnknown := true
            else if isMarkerTraitId krate cl.id "Unpin" "core::marker::Unpin" "std::marker::Unpin" then
              match cl.generics.types[0]? with
              | some argTy =>
                let s ← monoMarkerTraits? krate (substTy substEnv argTy) (fuel - 1) [] customImplVisited
                if !s.unpinExact then anyUnknown := true
                else if !s.unpin then anyFalse := true; break
              | none => anyUnknown := true
            else if isMarkerTraitId krate cl.id "UnsafeUnpin" "core::marker::UnsafeUnpin" "std::marker::UnsafeUnpin" then
              match cl.generics.types[0]? with
              | some argTy =>
                let s ← monoMarkerTraits? krate (substTy substEnv argTy) (fuel - 1) [] customImplVisited
                if !s.unsafeUnpinExact then anyUnknown := true
                else if !s.unsafeUnpin then anyFalse := true; break
              | none => anyUnknown := true
            else if isMarkerTraitId krate cl.id "Freeze" "core::marker::Freeze" "std::marker::Freeze" then
              match cl.generics.types[0]? with
              | some argTy =>
                let s ← monoMarkerTraits? krate (substTy substEnv argTy) (fuel - 1) [] customImplVisited
                if !s.freezeExact then anyUnknown := true
                else if !s.freeze then anyFalse := true; break
              | none => anyUnknown := true
            else
              anyUnknown := true
          if anyFalse then
            continue
          else if anyUnknown then
            sawUnknown := true
          else if timpl.isNegative then
            sawDefNeg := true
          else
            sawDefPos := true
      | _ => sawUnknown := true
    if sawDefPos && !sawDefNeg then return some true
    else if sawDefNeg && !sawDefPos then return some false
    else if sawDefPos && sawDefNeg then
      throw s!"out-of-scope: complex-marker-impl: conflicting {langName} impls for `{adtName}` (#{ref.id})"
    else if sawUnknown then
      throw s!"out-of-scope: complex-marker-impl: undecidable {langName} impl for `{adtName}` (#{ref.id})"
    else if sawAnyPosImplForAdt then
      -- In Rust, any explicit positive `impl Unpin`/`UnsafeUnpin`/`Freeze` on an ADT suppresses
      -- structural auto-trait derivation for all non-matching instantiations of that ADT.
      return some false
    else return none

  partial def monoMarkerTraits? (krate : Crate) (ty : Ty) (fuel : Nat := 32)
      (structVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := [])
      (customImplVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := []) :
      Except String MarkerTraitStatus := do
    if fuel == 0 then
      return { freeze := false, unpin := false, unsafeUnpin := false,
               freezeExact := false, unpinExact := false, unsafeUnpinExact := false }
    match normalizeMonoTy krate ty with
    | .Array e _ | .Slice e | .Pattern e _ =>
      monoMarkerTraits? krate e (fuel - 1) structVisited customImplVisited
    | .DynTrait _ _ clauseTids _ =>
      let (f, u, uu) := dynTraitMarkers krate clauseTids
      return { freeze := f, unpin := u, unsafeUnpin := uu }
    | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _ | .Never | .PtrMetadata _ =>
      return { freeze := true, unpin := true, unsafeUnpin := true }
    | .Adt ref =>
      if ref.builtin == some .Str then
        return { freeze := true, unpin := true, unsafeUnpin := true }
      let td? := getTypeDecl? krate ref.id
      if ref.builtin == some .Box || (td?.map TypeDecl.isBox |>.getD false) then
        if let some allocTy := ref.generics.types[1]? then
          let isStdGlobal := match normalizeMonoTy krate allocTy with
            | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
            | _ => false
          if !isStdGlobal then
            throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{repr allocTy}`)"
        return { freeze := true, unpin := true, unsafeUnpin := true }
      let some td := td? | return { freeze := false, unpin := false, unsafeUnpin := false,
                                     freezeExact := false, unpinExact := false, unsafeUnpinExact := false }
      if td.isNonNull || td.isDynMetadata || td.isGlobalAlloc then
        return { freeze := true, unpin := true, unsafeUnpin := true }
      if td.isPhantomPinned then
        return { freeze := true, unpin := false, unsafeUnpin := false }
      if td.isUnsafePinned then
        return { freeze := false, unpin := false, unsafeUnpin := false }
      if td.isPhantomData then
        let r ← match ref.generics.types.head? with
          | some inner => monoMarkerTraits? krate inner (fuel - 1) structVisited customImplVisited
          | none => pure { freeze := true, unpin := true, unsafeUnpin := true }
        return { freeze := true, unpin := r.unpin, unsafeUnpin := true,
                 freezeExact := true, unpinExact := r.unpinExact, unsafeUnpinExact := true }
      if td.isUnsafeCell then
        let r ← match ref.generics.types.head? with
          | some inner => monoMarkerTraits? krate inner (fuel - 1) structVisited customImplVisited
          | none => pure { freeze := true, unpin := true, unsafeUnpin := true }
        return { freeze := false, unpin := r.unpin, unsafeUnpin := r.unsafeUnpin,
                 freezeExact := true, unpinExact := r.unpinExact, unsafeUnpinExact := r.unsafeUnpinExact }
      -- Track structural auto-trait cycles coinductively (greatest fixed point, `R20-H1`) while
      -- failing closed on cyclic explicit custom marker impls (which are inductive in Rust).
      let normArgs := ref.generics.types.map (normalizeMonoTy krate)
      let visitEntry := (ref.id, normArgs, ref.generics.constGenerics, ref.generics.traitRefs)
      let matchesVisit (p : TypeDeclId × List Ty × List ConstExpr × List TraitRef) : Bool :=
        p.1 == ref.id &&
        sameMonoTyList krate p.2.1 normArgs &&
        sameConstArgs p.2.2.1 ref.generics.constGenerics &&
        sameMonoTraitRefList krate p.2.2.2 ref.generics.traitRefs
      if customImplVisited.any matchesVisit then
        throw s!"out-of-scope: complex-marker-impl: cyclic custom marker impl for `{td.itemMeta.name}` (#{ref.id})"
      if structVisited.any matchesVisit then
        return { freeze := true, unpin := true, unsafeUnpin := true }
      let structVisited' := visitEntry :: structVisited
      let customImplVisited' := visitEntry :: customImplVisited
      let foldFields (fs : List FieldDecl) : Except String MarkerTraitStatus := do
        let mut fr := true
        let mut frEx := true
        let mut up := true
        let mut upEx := true
        let mut uu := true
        let mut uuEx := true
        for f in fs do
          let fs' ← monoMarkerTraits? krate (substTy ref.generics f.ty) (fuel - 1) structVisited' customImplVisited
          let (fr', frEx') := conjExact fr frEx fs'.freeze fs'.freezeExact
          let (up', upEx') := conjExact up upEx fs'.unpin fs'.unpinExact
          let (uu', uuEx') := conjExact uu uuEx fs'.unsafeUnpin fs'.unsafeUnpinExact
          fr := fr'; frEx := frEx'
          up := up'; upEx := upEx'
          uu := uu'; uuEx := uuEx'
        return { freeze := fr, unpin := up, unsafeUnpin := uu,
                 freezeExact := frEx, unpinExact := upEx, unsafeUnpinExact := uuEx }
      let base ← match td.kind with
        | .Struct fs | .Union fs => foldFields fs
        | .Enum vs => do
          let mut fr := true
          let mut frEx := true
          let mut up := true
          let mut upEx := true
          let mut uu := true
          let mut uuEx := true
          for v in vs do
            let vs' ← foldFields v.fields
            let (fr', frEx') := conjExact fr frEx vs'.freeze vs'.freezeExact
            let (up', upEx') := conjExact up upEx vs'.unpin vs'.unpinExact
            let (uu', uuEx') := conjExact uu uuEx vs'.unsafeUnpin vs'.unsafeUnpinExact
            fr := fr'; frEx := frEx'
            up := up'; upEx := upEx'
            uu := uu'; uuEx := uuEx'
          pure { freeze := fr, unpin := up, unsafeUnpin := uu,
                 freezeExact := frEx, unpinExact := upEx, unsafeUnpinExact := uuEx }
        | .Alias inner =>
          monoMarkerTraits? krate (substTy ref.generics inner) (fuel - 1) structVisited' customImplVisited
        -- Unknown/generic opaque types: conservatively assume !Freeze, !Unpin, !UnsafeUnpin
        -- (most UB-avoiding) with `exact = false` so callers can emit an audit warning.
        | .Opaque | .Error _ =>
          pure { freeze := false, unpin := false, unsafeUnpin := false,
                 freezeExact := false, unpinExact := false, unsafeUnpinExact := false }
      -- Only trust Charon's `'static`-evaluated `td.markerTraits` (ONLY for `Freeze` and `Unpin`;
      -- Charon does NOT report `UnsafeUnpin`!) when `td` has NO parameters at all (`R9-H1`).
      let zeroParamMt? : Option MarkerTraits :=
        if !td.hasNonLtParams && td.generics.numRegions == 0 then td.markerTraits else none
      let (finalFr, finalFrEx) ← match zeroParamMt? with
        | some mt => pure (mt.isFreeze, true)
        | none =>
          match ← checkMarkerTraitImpls? krate ref td.itemMeta.name "Freeze" krate.customFreezeImpls (fuel - 1) customImplVisited' with
          | some fVal => pure (fVal, true)
          | none => pure (base.freeze, base.freezeExact)
      let (finalUp, finalUpEx) ←
        if td.hasUnconditionalStdUnpin then pure (true, true)
        else match zeroParamMt? with
        | some mt => pure (mt.isUnpin, true)
        | none =>
          match ← checkMarkerTraitImpls? krate ref td.itemMeta.name "Unpin" krate.customUnpinImpls (fuel - 1) customImplVisited' with
          | some uVal => pure (uVal, true)
          | none => pure (base.unpin, base.unpinExact)
      let (finalUU, finalUUEx) ←
        match ← checkMarkerTraitImpls? krate ref td.itemMeta.name "UnsafeUnpin" krate.customUnsafeUnpinImpls (fuel - 1) customImplVisited' with
        | some uuVal => pure (uuVal, true)
        | none => pure (base.unsafeUnpin, base.unsafeUnpinExact)
      return { freeze := finalFr, unpin := finalUp, unsafeUnpin := finalUU,
               freezeExact := finalFrEx, unpinExact := finalUpEx, unsafeUnpinExact := finalUUEx }
    | _ =>
      return { freeze := false, unpin := false, unsafeUnpin := false,
               freezeExact := false, unpinExact := false, unsafeUnpinExact := false }

  partial def monoFreezeAndUnpin? (krate : Crate) (ty : Ty) (fuel : Nat := 32)
      (structVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := [])
      (customImplVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := []) :
      Except String (Bool × Bool × Bool) := do
    let s ← monoMarkerTraits? krate ty fuel structVisited customImplVisited
    return (s.freeze, s.pointeeUnpin, s.pointeeExact)

  partial def monoUnsafeCells? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) :
      Except String UnsafeCellStrategy := do
    if fuel == 0 then throw "monoUnsafeCells? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _ | .Never | .PtrMetadata _ =>
      return .Sized []
    | .DynTrait _ _ _ _ => return .TraitObject
    | .Pattern b _ => monoUnsafeCells? krate ti b (fuel - 1)
    | .Slice elem =>
      let .Sized ec ← monoUnsafeCells? krate ti elem (fuel - 1)
        | throw "unsized slice element cells"
      return .Slice (normalizeCellIntervals ec)
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array len"
      if n < 0 then throw "negative array len"
      let .Sized esz _ ← monoLayoutStrategy? krate ti elem (fuel - 1)
        | throw "unsized array elem"
      let .Sized ec ← monoUnsafeCells? krate ti elem (fuel - 1)
        | throw "unsized array elem cells"
      return .Sized (normalizeCellIntervals (arrayCells esz.raw n.toNat ec))
    | .Adt ref =>
      if ref.builtin == some .Str then return .Slice []
      if ref.builtin == some .Box then
        checkBoxAlloc? krate ti ref.generics fuel
        return .Sized []
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        checkBoxAlloc? krate ti ref.generics fuel
        return .Sized []
      if td.isNonNull || td.isDynMetadata then return .Sized []
      if td.isUnsafeWrapper then
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay?)
      -- `monoFreezeAndUnpin?` defaults unknown `freeze` conservatively to `false`, so `.ok (true, _, _)`
      -- guarantees `freeze = true` even when `unpin` is inexact (e.g. `PhantomData<OpaqueGeneric<T>>`, `R23-H4`).
      match monoFreezeAndUnpin? krate ty (fuel - 1) with
      | .ok (true, _, _) =>
        match td.kind with
        | .Enum _ | .Union _ => return .Sized []
        | .Struct _ | .Opaque =>
          if let .ok .None := monoMetaKind? krate ty (fuel - 1) then
            return .Sized []
        | _ => pure ()
      | _ => pure ()
      let some lay := overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics
        | throw s!"missing layout for cells of `{td.itemMeta.name}` (#{ref.id})"
      let addVariantFields (fs : List FieldDecl) (vl? : Option RawVariantLayout)
          (acc : List (Offset × Size)) :
          Except String (List (Offset × Size) × Option UnsafeCellStrategy) := do
        if fs.isEmpty then return (acc, none)
        let some vl := vl?
          | throw s!"missing variant layout for cells of `{td.itemMeta.name}` (#{ref.id})"
        let mut sized := acc
        let mut tail : Option UnsafeCellStrategy := none
        for (f, idx) in fs.zipIdx do
          let fty := substTy ref.generics f.ty
          let some off := (vl.fieldOffsets[idx]?).join
            | throw s!"missing field offset {idx} for cells of `{td.itemMeta.name}` (#{ref.id})"
          match ← monoUnsafeCells? krate ti fty (fuel - 1) with
          | .Sized fc =>
            for (co, cs) in fc do
              sized := sized ++ [(⟨off + co.raw⟩, cs)]
          | other => tail := some other
        return (sized, tail)
      match td.kind with
      | .Struct fs =>
        let (sized, tail) ← addVariantFields fs ((lay.variantLayouts[0]?).join) []
        let normSized := normalizeCellIntervals sized
        match tail with
        | none => return .Sized normSized
        | some tc => return .Tuple normSized tc
      | .Union fs =>
        -- Validate field cells (e.g. Box allocators / unresolved fields), then mark the full
        -- union as interior-mutable (`R22-H3`, matching Miri & upstream `minimize/src/ty.rs:126-133`;
        -- known `Freeze` unions already returned `.Sized []` above).
        let _ ← addVariantFields fs ((lay.variantLayouts[0]?).join) []
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay?)
      | .Enum vs =>
        -- Validate inhabited variant field cells (e.g. Box allocators / unresolved fields),
        -- and preserve per-field `UnsafeCell` granularity for tagless single-inhabited-variant
        -- enums (`Variants::Single`, i.e. `.Known vIdx` with empty `vl.tagger` and a
        -- layout-inhabited variant, `R26B-H1`). Multi-variant, tagged, and uninhabited
        -- (`.Invalid`) `!Freeze` enums conservatively cover `[0..size)` (`R22-H3`).
        let knownIdx? : Option Nat := match lay.discriminator with
          | some (.Known vIdx) => some vIdx
          | _ => none
        let mut knownTaglessCells? : Option (List (Offset × Size)) := none
        for (v, idx) in vs.zipIdx do
          let vl? := (lay.variantLayouts[idx]?).join
          match vl? with
          | some vl =>
            let (sized, _) ← addVariantFields v.fields (some vl) []
            if knownIdx? == some idx && vl.tagger.isEmpty &&
                v.fields.all (fun f => monoLayoutInhabited krate ti (substTy ref.generics f.ty)) then
              knownTaglessCells? := some sized
          | none =>
            if knownIdx? == some idx && v.fields.isEmpty then
              knownTaglessCells? := some []
        match knownTaglessCells? with
        | some sized => return .Sized (normalizeCellIntervals sized)
        | none => return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay?)
      | .Alias inner => monoUnsafeCells? krate ti (substTy ref.generics inner) (fuel - 1)
      | .Opaque | .Error _ =>
        -- Known `Freeze` non-generic sized opaques returned `.Sized []` above; any remaining
        -- `!Freeze` or unknown/generic opaque type conservatively marks the full layout as cells.
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay?)
    | other => throw s!"cannot compute unsafe_cells for {repr other}"

  private partial def evalInhabitedPred (krate : Crate) (ti : TargetInfo)
      (g : GenericArgs) (fuel : Nat) : InhabitedPred → Bool
    | .True => true
    | .False => false
    | .And ps => ps.all (evalInhabitedPred krate ti g fuel)
    | .Or ps => ps.any (evalInhabitedPred krate ti g fuel)
    | .ConstIsZero c =>
      match constIntVal? (substConst g c) with
      | some n => n == 0
      | none => true
    | .GenericType gt =>
      monoInhabited krate ti (substTy g gt) (fuel - 1)

  partial def monoInhabited (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) : Bool :=
    if fuel == 0 then true
    else match normalizeMonoTy krate ty with
      | .Never => false
      | .Ref p _ =>
        if (vtablePointeeTraitId? krate p).isSome then true
        else monoInhabited krate ti p (fuel - 1)
      | .Pattern b pat =>
        if !monoInhabited krate ti b (fuel - 1) then false
        else match b, computePrimPattern ti.ptrSize b pat with
          | .Scalar (.Integer it), .ok (some pp) =>
            MiniRust.Ty.isInhabited (.PatternedPrim (.Int (it.toMini ti.ptrSize)) pp)
          | _, _ => true
      | .Array elem len =>
        match constIntVal? len with
        | some n => n == 0 || monoInhabited krate ti elem (fuel - 1)
        | none => true
      | .Slice _ => true
      | .Adt ref =>
        if ref.builtin == some .Box then
          let ptInhab := match ref.generics.types.head? with
            | some pt => monoInhabited krate ti pt (fuel - 1)
            | none => true
          let allocInhab := match ref.generics.types[1]? with
            | some allocTy => monoInhabited krate ti allocTy (fuel - 1)
            | none => true
          ptInhab && allocInhab
        else if ref.builtin == some .Str then true
        else match getTypeDecl? krate ref.id with
        | some td =>
          if td.isBox then
            let ptInhab := match ref.generics.types.head? with
              | some pt => monoInhabited krate ti pt (fuel - 1)
              | none => true
            let allocInhab := match ref.generics.types[1]? with
              | some allocTy => monoInhabited krate ti allocTy (fuel - 1)
              | none => true
            ptInhab && allocInhab
          else if td.isNonNull || td.isDynMetadata then true
          else match td.kind with
          | .Union _ => true
          | .Struct fs =>
            fs.all fun f => monoInhabited krate ti (substTy ref.generics f.ty) (fuel - 1)
          | .Enum vs =>
            vs.any fun v => v.fields.all fun f =>
              monoInhabited krate ti (substTy ref.generics f.ty) (fuel - 1)
          | .Alias inner =>
            monoInhabited krate ti (substTy ref.generics inner) (fuel - 1)
          | .Opaque | .Error _ =>
            if td.isUnsafeWrapper then
              match ref.generics.types.head? with
              | some inner => monoInhabited krate ti inner (fuel - 1)
              | none => true
            else match overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics with
            | some lay => evalInhabitedPred krate ti ref.generics fuel lay.inhabited
            | none => true
        | none => true
      | _ => true

  /-- Mirrors `MiniRust.Poly.tyLayoutInhabited` directly on LLBC `Ty` without recursing through
      pointer/reference/Box pointees, matching `monoTy?`'s `sanitizeEnumDiscriminator` check
      without exponential recursion on self-referential single-variant enums (`R26B-H1`). -/
  private partial def monoLayoutInhabited (krate : Crate) (ti : TargetInfo) (ty : Ty)
      (fuel : Nat := 64) (overrideLay? : Option RawLayout := none) : Bool :=
    if fuel == 0 then true
    else match normalizeMonoTy krate ty with
      | .Never | .Slice _ | .DynTrait _ _ _ _ => false
      | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _ | .PtrMetadata _ => true
      | .Pattern b pat =>
        if !monoLayoutInhabited krate ti b (fuel - 1) then false
        else match b, computePrimPattern ti.ptrSize b pat with
          | .Scalar (.Integer it), .ok (some pp) =>
            MiniRust.Ty.isInhabited (.PatternedPrim (.Int (it.toMini ti.ptrSize)) pp)
          | _, _ => true
      | .Array elem len =>
        match constIntVal? len with
        | some n => n == 0 || monoLayoutInhabited krate ti elem (fuel - 1)
        | none => true
      | .Adt ref =>
        if ref.builtin == some .Str then false
        else if ref.builtin == some .Box then true
        else match getTypeDecl? krate ref.id with
        | some td =>
          if td.isBox || td.isNonNull || td.isDynMetadata then true
          else match td.kind with
          | .Union _ => true
          | .Struct fs =>
            fs.all fun f => monoLayoutInhabited krate ti (substTy ref.generics f.ty) (fuel - 1)
          | .Enum vs =>
            vs.any fun v => v.fields.all fun f =>
              monoLayoutInhabited krate ti (substTy ref.generics f.ty) (fuel - 1)
          | .Alias inner =>
            monoLayoutInhabited krate ti (substTy ref.generics inner) (fuel - 1)
          | .Opaque | .Error _ =>
            if td.isUnsafeWrapper then
              match ref.generics.types.head? with
              | some inner => monoLayoutInhabited krate ti inner (fuel - 1)
              | none => true
            else match overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics with
            | some lay => evalInhabitedPred krate ti ref.generics fuel lay.inhabited
            | none => true
        | none => true
      | _ => true

  partial def monoPointeeInfoWithMarkers? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) :
      Except String (PointeeInfo × Bool × Bool × Bool) := do
    let layout ← monoLayoutStrategy? krate ti ty fuel overrideLay?
    let s ← monoMarkerTraits? krate ty fuel
    let unsafe_cells ← monoUnsafeCells? krate ti ty fuel overrideLay?
    let inhabited := monoInhabited krate ti ty fuel overrideLay?
    return ({ layout, inhabited, unsafe_cells, freeze := s.freeze, unpin := s.pointeeUnpin },
      s.pointeeExact, s.unpin, s.unsafeUnpin)

  partial def monoPointeeInfo? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) :
      Except String (PointeeInfo × Bool) := do
    let (pi, exact, _, _) ← monoPointeeInfoWithMarkers? krate ti ty fuel overrideLay?
    return (pi, exact)

  private partial def convertDiscriminator? (ptrSize : Nat) (variants : List VariantDecl) :
      RawDiscriminator → Except String Discriminator
    | .Known vid =>
      match variants[vid]? with
      | some v => return .Known v.discriminant.value
      | none => throw s!"invalid variant id {vid} in discriminator"
    | .Invalid => return .Invalid
    | .Branch off? intTy children fallback => do
      let some off := off? | throw "non-concrete discriminator offset"
      let fb ← convertDiscriminator? ptrSize variants fallback
      let mut cmap : SpecMap (Int × Int) Discriminator := SpecMap.empty
      for (lo, hi, sub) in children do
        let d ← convertDiscriminator? ptrSize variants sub
        cmap := (cmap.insert (lo.value, hi.value + 1) d).2
      return .Branch ⟨off⟩ (intTy.toMini ptrSize) fb cmap

  private partial def monoTupleTy? (krate : Crate) (ti : TargetInfo) (fields : List FieldDecl)
      (vl? : Option RawVariantLayout) (lay : RawLayout) (g : GenericArgs)
      (fuel : Nat) (allowElided : Bool := false) : Except String MiniRust.Ty := do
    if fields.isEmpty then
      let sz := lay.size.getD 0
      let al ← mkAlign? (lay.align.getD 1)
      return .Tuple [] { «end» := ⟨sz⟩, align := al, packed_align := none } none
    if vl?.isNone then
      if !allowElided then
        throw "missing variant layout for non-empty fields"
      if !fields.any (fun f => !monoInhabited krate ti (substTy g f.ty) (fuel - 1)) then
        throw "elided enum variant is not uninhabited"
    let mut sizedFields : List (Offset × MiniRust.Ty) := []
    let mut unsizedField : Option MiniRust.Ty := none
    let mut tailOff : Option Nat := none
    for (f, idx) in fields.zipIdx do
      let fty := substTy g f.ty
      let mty ← monoTy? krate ti fty (fuel - 1)
      let fLay ← monoLayoutStrategy? krate ti fty (fuel - 1)
      let off ← match vl? with
        | some vl =>
          match (vl.fieldOffsets[idx]?).join with
          | some o => pure o
          | none => throw s!"missing field offset {idx}"
        | none =>
          -- Elided uninhabited enum variant (only 1-ZST fields; matches Charon `types.rs`).
          if fLay != .Sized Size.ZERO Align.ONE then
            throw s!"elided enum variant field {idx} is not a 1-ZST ({repr fLay})"
          pure 0
      if fLay.isSized then
        sizedFields := sizedFields ++ [(⟨off⟩, mty)]
      else
        unsizedField := some mty
        tailOff := some off
    let packed? ← match lay.repr.alignModif with
      | some (.Pack p) => pure (some (← mkAlign? p))
      | _ => pure none
    match unsizedField with
    | none =>
      let some sz := lay.size | throw "missing size on sized tuple/struct"
      let some al := lay.align | throw "missing align on sized tuple/struct"
      return .Tuple sizedFields { «end» := ⟨sz⟩, align := ← mkAlign? al, packed_align := none } none
    | some uty =>
      let some endOff := tailOff | throw "missing tail offset on unsized struct"
      let mut headAl := match lay.repr.alignModif with | some (.Align a) => a | _ => 1
      for f in fields.dropLast do
        let .Sized _ fal ← monoLayoutStrategy? krate ti (substTy g f.ty) (fuel - 1)
          | throw "unsized head field"
        let ea := match packed? with | some p => min fal.bytes.toNat p.bytes.toNat | none => fal.bytes.toNat
        headAl := max headAl ea
      return .Tuple sizedFields
        { «end» := ⟨endOff⟩, align := ← mkAlign? headAl, packed_align := packed? }
        (some uty)

  private partial def hasFloatInTy (krate : Crate) (ty : Ty) (fuel : Nat := 36) : Bool :=
    if fuel == 0 then false
    else match ty with
    | .Scalar (.Float _) => true
    | .Array e _ | .Slice e | .Ref e _ | .RawPtr e _ | .Pattern e _ | .PtrMetadata e =>
      hasFloatInTy krate e (fuel - 1)
    | .DynTrait _ assocs _ aargs =>
      (assocs.any fun (_, _, _, y?) => match y? with | some aty => hasFloatInTy krate aty (fuel - 1) | none => false) ||
      (aargs.any fun p? => match p? with | some (ts, _) => ts.any (hasFloatInTy krate · (fuel - 1)) | none => false)
    | .TraitType tr _ g =>
      hasFloatInTraitRef krate tr (fuel - 1) ||
      g.types.any (hasFloatInTy krate · (fuel - 1)) ||
      g.traitRefs.any (hasFloatInTraitRef krate · (fuel - 1)) ||
      (let norm := normalizeMonoTy krate ty 4
       norm != ty && hasFloatInTy krate norm (fuel - 1))
    | .Adt ref =>
      ref.generics.types.any (hasFloatInTy krate · (fuel - 1)) ||
      ref.generics.traitRefs.any (hasFloatInTraitRef krate · (fuel - 1)) ||
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.kind with
        | .Alias inner => hasFloatInTy krate (substTy ref.generics inner) (fuel - 1)
        | _ => false
      | none => false
    | _ => false

  private partial def hasFloatInTraitRef (krate : Crate) (tr : TraitRef) (fuel : Nat := 36) : Bool :=
    if fuel == 0 then false
    else
      let kindHit := match tr.kind with
        | .TraitImpl iref =>
          iref.generics.types.any (hasFloatInTy krate · (fuel - 1)) ||
          iref.generics.traitRefs.any (hasFloatInTraitRef krate · (fuel - 1))
        | .ParentClause b _ => hasFloatInTraitRef krate b (fuel - 1)
        | .ItemClause b _ _ g =>
          hasFloatInTraitRef krate b (fuel - 1) ||
          g.types.any (hasFloatInTy krate · (fuel - 1)) ||
          g.traitRefs.any (hasFloatInTraitRef krate · (fuel - 1))
        | .BuiltinOrAuto _ ps ts _ =>
          ps.any (hasFloatInTraitRef krate · (fuel - 1)) ||
          ts.any fun (_, t) => hasFloatInTy krate t (fuel - 1)
        | _ => false
      kindHit ||
      tr.traitGenerics.types.any (hasFloatInTy krate · (fuel - 1)) ||
      tr.traitGenerics.traitRefs.any (hasFloatInTraitRef krate · (fuel - 1))

  private partial def checkRefPointeeValidM (krate : Crate) (ti : TargetInfo)
      (pointee : Ty) (byValue : Bool) (fuel : Nat := 36) :
      StateT (List (Bool × TypeDeclId × List Ty × List ConstExpr × List TraitRef)) (Except String) Unit := do
    if fuel == 0 then
      throw "frontier pointee: cannot compute mono layout for deeply nested type"
    if hasFloatInTy krate pointee then
      throw "frontier pointee: unsupported float in pointee"
    match normalizeMonoTy krate pointee with
    | .Scalar (.Float f) =>
      throw s!"frontier pointee: unsupported float {f}"
    | .Array e len =>
      let isZero := constIntVal? len == some 0
      checkRefPointeeValidM krate ti e (byValue && !isZero) (fuel - 1)
    | .Slice e | .Pattern e _ =>
      checkRefPointeeValidM krate ti e byValue (fuel - 1)
    | .Ref inner _ =>
      if (vtablePointeeTraitId? krate inner).isNone then
        checkRefPointeeValidM krate ti inner false (fuel - 1)
    | .DynTrait none _ _ _ =>
      throw "frontier pointee: out-of-scope: dyn-auto-trait"
    | .Adt ref =>
      if ref.builtin == some .Str then return ()
      let some td := getTypeDecl? krate ref.id
        | throw s!"frontier pointee: missing TypeDecl #{ref.id}"
      if ref.builtin == some .Box || td.isBox then
        match checkBoxAlloc? krate ti ref.generics fuel with
        | .ok () => pure ()
        | .error e => throw s!"frontier pointee: {e}"
        if let some pt := ref.generics.types.head? then
          checkRefPointeeValidM krate ti pt false (fuel - 1)
        return ()
      if td.isNonNull || td.isDynMetadata then return ()
      let normArgs := ref.generics.types.map (normalizeMonoTy krate)
      let key := (byValue, ref.id, normArgs, ref.generics.constGenerics, ref.generics.traitRefs)
      let vis ← get
      if vis.any (fun p =>
        p.1 == byValue && p.2.1 == ref.id &&
        sameMonoTyList krate p.2.2.1 normArgs &&
        sameConstArgs p.2.2.2.1 ref.generics.constGenerics &&
        sameMonoTraitRefList krate p.2.2.2.2 ref.generics.traitRefs) then
        return ()
      if vis.length >= 1024 then
        throw "frontier pointee: cannot compute mono layout for deeply nested type"
      set (key :: vis)
      let canRetryPo := !byValue && match td.kind with | .Struct _ | .Union _ => true | _ => false
      for (argT, idx) in ref.generics.types.zipIdx do
        let argByVal := !canRetryPo && llbcAdtUsesTypeVarByValue krate td idx
        checkRefPointeeValidM krate ti argT argByVal (fuel - 1)
      if !td.isUnsafeWrapper && (match td.kind with | .Opaque => true | _ => false) &&
          (lookupRawLayout krate ti.triple td ref.generics).isNone then
        throw s!"frontier pointee: missing layout for opaque TypeDecl `{td.itemMeta.name}`"
      let needFull := byValue || (match td.kind with | .Enum _ => true | _ => false)
      if needFull then
        match td.kind with
        | .Struct fs | .Union fs =>
          for f in fs do
            checkRefPointeeValidM krate ti (substTy ref.generics f.ty) true (fuel - 1)
        | .Enum vs =>
          for v in vs do
            for f in v.fields do
              checkRefPointeeValidM krate ti (substTy ref.generics f.ty) true (fuel - 1)
        | .Opaque =>
          if td.isUnsafeWrapper then
            if let some inner := ref.generics.types.head? then
              checkRefPointeeValidM krate ti inner true (fuel - 1)
          else if byValue then
            throw s!"frontier pointee: cannot lower opaque TypeDecl `{td.itemMeta.name}`"
        | .Alias inner =>
          checkRefPointeeValidM krate ti (substTy ref.generics inner) true (fuel - 1)
        | .Error msg =>
          throw s!"frontier pointee: type error: {msg}"
    | _ => return ()

  private partial def checkRefPointeeValid? (krate : Crate) (ti : TargetInfo)
      (pointee : Ty) (byValue : Bool := false) (fuel : Nat := 36) : Except String Unit :=
    (checkRefPointeeValidM krate ti pointee byValue (max fuel 36)).run' []

  /-- Recursively validate custom `Box<T, A>` allocators appearing anywhere syntactically inside
      an ADT instance's type arguments, trait refs, or field types (including inside
      `PhantomData<Box<T, A>>` or cyclic wrappers), so dead ADTs referencing unsupported custom
      allocators are skipped cleanly during oracle extraction rather than aborting whole-crate
      `importLlbc?`. Visited set is keyed on `(declId, normTypes, constGenerics, traitRefs)` (`R24-H3`). -/
  private partial def checkBoxAllocsInTraitRefM (krate : Crate) (ti : TargetInfo) (tr : TraitRef)
      (fuel : Nat := 36) :
      StateT (List (TypeDeclId × List Ty × List ConstExpr × List TraitRef)) (Except String) Unit := do
    if fuel == 0 then
      throw "cannot compute mono layout for deeply nested type"
    match tr.kind with
    | .TraitImpl iref =>
      for t in iref.generics.types do
        checkBoxAllocsInTyM krate ti t (fuel - 1)
      for sub in iref.generics.traitRefs do
        checkBoxAllocsInTraitRefM krate ti sub (fuel - 1)
    | .ParentClause b _ =>
      checkBoxAllocsInTraitRefM krate ti b (fuel - 1)
    | .ItemClause b _ _ g =>
      checkBoxAllocsInTraitRefM krate ti b (fuel - 1)
      for t in g.types do
        checkBoxAllocsInTyM krate ti t (fuel - 1)
      for sub in g.traitRefs do
        checkBoxAllocsInTraitRefM krate ti sub (fuel - 1)
    | .BuiltinOrAuto _ ps ts _ =>
      for p in ps do
        checkBoxAllocsInTraitRefM krate ti p (fuel - 1)
      for (_, t) in ts do
        checkBoxAllocsInTyM krate ti t (fuel - 1)
    | _ => pure ()
    for t in tr.traitGenerics.types do
      checkBoxAllocsInTyM krate ti t (fuel - 1)
    for sub in tr.traitGenerics.traitRefs do
      checkBoxAllocsInTraitRefM krate ti sub (fuel - 1)

  private partial def checkBoxAllocsInTyM (krate : Crate) (ti : TargetInfo) (ty : Ty)
      (fuel : Nat := 36) :
      StateT (List (TypeDeclId × List Ty × List ConstExpr × List TraitRef)) (Except String) Unit := do
    if fuel == 0 then
      throw "cannot compute mono layout for deeply nested type"
    match normalizeMonoTy krate ty with
    | .Array e _ | .Slice e | .Ref e _ | .RawPtr e _ | .Pattern e _ | .PtrMetadata e =>
      checkBoxAllocsInTyM krate ti e (fuel - 1)
    | .DynTrait _ assocs _ aargs =>
      for (_, _, _, aty?) in assocs do
        if let some aty := aty? then
          checkBoxAllocsInTyM krate ti aty (fuel - 1)
      for p? in aargs do
        if let some (ts, _) := p? then
          for t in ts do
            checkBoxAllocsInTyM krate ti t (fuel - 1)
    | .TraitType tr _ g =>
      checkBoxAllocsInTraitRefM krate ti tr (fuel - 1)
      for t in g.types do
        checkBoxAllocsInTyM krate ti t (fuel - 1)
      for sub in g.traitRefs do
        checkBoxAllocsInTraitRefM krate ti sub (fuel - 1)
    | .Adt ref =>
      let isBox := ref.builtin == some .Box ||
        ((getTypeDecl? krate ref.id).map TypeDecl.isBox |>.getD false)
      if isBox then
        liftM (checkBoxAlloc? krate ti ref.generics fuel)
      for t in ref.generics.types do
        checkBoxAllocsInTyM krate ti t (fuel - 1)
      for tr in ref.generics.traitRefs do
        checkBoxAllocsInTraitRefM krate ti tr (fuel - 1)
      if !isBox && ref.builtin != some .Str then
        if let some td := getTypeDecl? krate ref.id then
          if !td.isNonNull && !td.isDynMetadata && !td.isPhantomData then
            let normArgs := ref.generics.types.map (normalizeMonoTy krate)
            let key := (ref.id, normArgs, ref.generics.constGenerics, ref.generics.traitRefs)
            let vis ← get
            if vis.any (fun p =>
              p.1 == ref.id &&
              sameMonoTyList krate p.2.1 normArgs &&
              sameConstArgs p.2.2.1 ref.generics.constGenerics &&
              sameMonoTraitRefList krate p.2.2.2 ref.generics.traitRefs) then
              return ()
            if vis.length >= 1024 then
              throw "cannot compute mono layout for deeply nested type"
            set (key :: vis)
            match td.kind with
            | .Struct fs | .Union fs =>
              for f in fs do
                checkBoxAllocsInTyM krate ti (substTy ref.generics f.ty) (fuel - 1)
            | .Enum vs =>
              for v in vs do
                for f in v.fields do
                  checkBoxAllocsInTyM krate ti (substTy ref.generics f.ty) (fuel - 1)
            | .Alias inner =>
              checkBoxAllocsInTyM krate ti (substTy ref.generics inner) (fuel - 1)
            | _ => pure ()
    | _ => return ()

  private partial def checkBoxAllocsInAdt? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
      (g : GenericArgs) : Except String Unit :=
    (do
      set [(td.id, g.types.map (normalizeMonoTy krate), g.constGenerics, g.traitRefs)]
      for t in g.types do
        checkBoxAllocsInTyM krate ti t
      for tr in g.traitRefs do
        checkBoxAllocsInTraitRefM krate ti tr
      match td.kind with
      | .Struct fs | .Union fs =>
        for f in fs do
          checkBoxAllocsInTyM krate ti (substTy g f.ty)
      | .Enum vs =>
        for v in vs do
          for f in v.fields do
            checkBoxAllocsInTyM krate ti (substTy g f.ty)
      | _ => return ()).run' []

  /-- True iff a `pointeeOnly` element `ty` of `[ty; 0]` has exact marker traits (`R23-H2`) AND
      matches `buildConcreteOracle`'s emission rules so an enclosing full entry will pass `HasRepr`
      without referencing a skipped ADT instance (`R23-H3`, `R24-H2`). -/
  private partial def zeroLenElemCanBePointeeOnly? (krate : Crate) (ti : TargetInfo)
      (ty : Ty) (fuel : Nat := 16) : Bool :=
    if fuel == 0 then false
    else match normalizeMonoTy krate ty with
    | .Array e len =>
      (constIntVal? len).isSome && zeroLenElemCanBePointeeOnly? krate ti e (fuel - 1)
    | .Slice e =>
      zeroLenElemCanBePointeeOnly? krate ti e (fuel - 1)
    | .Pattern e pat =>
      (computePrimPattern ti.ptrSize e pat).isOk && zeroLenElemCanBePointeeOnly? krate ti e (fuel - 1)
    | .Adt ref =>
      if ref.builtin == some .Str || ref.builtin == some .Box then false
      else match getTypeDecl? krate ref.id with
      | none => false
      | some td =>
        if td.isBox || td.isNonNull || td.isDynMetadata then false
        else match td.kind with
        | .Alias inner => zeroLenElemCanBePointeeOnly? krate ti (substTy ref.generics inner) (fuel - 1)
        | .Error _ => false
        | .Opaque =>
          !td.isUnsafeWrapper && !td.hasNonLtParams && td.generics.numRegions == 0 &&
          td.markerTraits.isSome && (lookupRawLayout krate ti.triple td ref.generics).isSome &&
          (match monoPointeeInfo? krate ti ty (fuel - 1) with | .ok (_, true) => true | _ => false)
        | .Struct _ | .Union _ =>
          !(ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate)) &&
          (checkBoxAllocsInAdt? krate ti td ref.generics).isOk &&
          (lookupRawLayout krate ti.triple td ref.generics).isSome &&
          (match monoPointeeInfo? krate ti ty (fuel - 1) with | .ok (_, true) => true | _ => false) &&
          (ref.generics.constGenerics.all fun c => (constIntVal? c).isSome) &&
          (ref.generics.traitRefs.all fun tr => (monoResolvedTraitRef? krate ti tr (fuel - 1)).isOk) &&
          (ref.generics.types.all fun t =>
            (monoTy? krate ti t (fuel - 1)).isOk || zeroLenElemCanBePointeeOnly? krate ti t (fuel - 1))
        | .Enum _ =>
          !(ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate)) &&
          (checkBoxAllocsInAdt? krate ti td ref.generics).isOk &&
          (lookupRawLayout krate ti.triple td ref.generics).isSome &&
          (match monoPointeeInfo? krate ti ty (fuel - 1) with | .ok (_, true) => true | _ => false) &&
          (ref.generics.constGenerics.all fun c => (constIntVal? c).isSome) &&
          (ref.generics.traitRefs.all fun tr => (monoResolvedTraitRef? krate ti tr (fuel - 1)).isOk) &&
          (ref.generics.types.all fun t => (monoTy? krate ti t (fuel - 1)).isOk)
    | _ => false

  partial def monoTy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) :
      Except String MiniRust.Ty := do
    if fuel == 0 then throw "monoTy? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Scalar (.Integer it) => return .Int (it.toMini ti.ptrSize)
    | .Scalar .Bool => return .Bool
    | .Scalar .Char => return IntType.charType
    | .Scalar (.Float f) => throw s!"unsupported float {f}"
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array len"
      match monoTy? krate ti elem (fuel - 1) with
      | .ok mElem => return .Array mElem n
      | .error err =>
        if n == 0 && zeroLenElemCanBePointeeOnly? krate ti elem (min (fuel - 1) 16) then
          -- `[T; 0]` holds zero elements, so a `pointeeOnly` element with exact marker traits
          -- and an emitted oracle entry (e.g. `[FloatPhant<RC>; 0]`) is valid by value.
          let (mElem, _) ← monoTyOrPointee? krate ti elem true (fuel - 1)
          return .Array mElem 0
        else
          throw err
    | .Slice elem => return .Slice (← monoTy? krate ti elem (fuel - 1))
    | .Ref pointee rk =>
      if let some vtTid := vtablePointeeTraitId? krate pointee then
        return .Ptr (.VTablePtr ⟨⟨UInt32.ofNat vtTid⟩⟩)
      checkRefPointeeValid? krate ti pointee false (fuel - 1)
      let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pointee (fuel - 1))
      return .Ptr (.Ref rk.toMini pi)
    | .RawPtr pointee _ =>
      if let some vtTid := vtablePointeeTraitId? krate pointee then
        return .Ptr (.VTablePtr ⟨⟨UInt32.ofNat vtTid⟩⟩)
      let mk ← monoMetaKind? krate pointee
      return .Ptr (.Raw mk)
    | .FnDef _ => return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
    | .FnPtr abi recvTy? isVariadic =>
      if isVariadic then
        throw "out-of-scope: c-variadic: C-variadic function pointer"
      else if abi == "Rust" || abi == "C" ||
          (abi == "RustCall" && isFnTraitVTableFnPtr krate recvTy?) then
        return .Ptr .FnPtr
      else
        throw s!"out-of-scope: abi: unsupported function pointer ABI `{abi}`"
    | .Never =>
      return .Enum SpecMap.empty { signed := .Unsigned, size := ⟨1⟩ } .Invalid Size.ZERO Align.ONE
    | .DynTrait (some tid) _ _ _ => return .TraitObject ⟨⟨UInt32.ofNat tid⟩⟩
    | .DynTrait none _ _ _ => throw "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .PtrMetadata pointee =>
      match ← monoMetaKind? krate pointee with
      | .None => return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
      | .ElementCount => return .Int { signed := .Unsigned, size := ⟨ti.ptrSize⟩ }
      | .VTablePointer _ => return .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
    | .Pattern base pat =>
      let mBase ← monoTy? krate ti base (fuel - 1)
      match ← computePrimPattern ti.ptrSize base pat with
      | some pp => return .PatternedPrim mBase pp
      | none => return mBase
    | .Adt ref =>
      if ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate) then
        throw "unsupported float in generic args"
      if ref.builtin == some .Str then
        return .Slice (.Int { signed := .Unsigned, size := ⟨1⟩ })
      if ref.builtin == some .Box then
        if let some pt := ref.generics.types.head? then
          checkBoxAlloc? krate ti ref.generics fuel
          checkRefPointeeValid? krate ti pt false (fuel - 1)
          let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pt (fuel - 1))
          return .Ptr (.Box pi)
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        if let some pt := ref.generics.types.head? then
          checkBoxAlloc? krate ti ref.generics fuel
          checkRefPointeeValid? krate ti pt false (fuel - 1)
          let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pt (fuel - 1))
          return .Ptr (.Box pi)
      if td.isNonNull then
        if let some pt := ref.generics.types.head? then
          let mk ← monoMetaKind? krate pt
          return .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
      if td.isDynMetadata then
        return .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
      for (argT, idx) in ref.generics.types.zipIdx do
        checkRefPointeeValid? krate ti argT (llbcAdtUsesTypeVarByValue krate td idx) (fuel - 1)
      let some lay := overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics
        | throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
      match td.kind with
      | .Struct fs =>
        monoTupleTy? krate ti fs ((lay.variantLayouts[0]?).join) lay ref.generics fuel
      | .Union fs =>
        let some vl := (lay.variantLayouts[0]?).join | throw "union missing variant layout"
        let some chunks := lay.unionChunks | throw "union missing chunks"
        let some sz := lay.size | throw "union missing size"
        let some al := lay.align | throw "union missing align"
        let mut ufields : List (Offset × MiniRust.Ty) := []
        for (f, idx) in fs.zipIdx do
          let some off := (vl.fieldOffsets[idx]?).join | throw "union missing field offset"
          let fty ← monoTy? krate ti (substTy ref.generics f.ty) (fuel - 1)
          ufields := ufields ++ [(⟨off⟩, fty)]
        let mchunks := chunks.map fun (o, s) => (⟨o⟩, ⟨s⟩)
        return .Union ufields mchunks ⟨sz⟩ (← mkAlign? al)
      | .Enum vs =>
        let some sz := lay.size | throw "enum missing size"
        let some al := lay.align | throw "enum missing align"
        let discTy : IntType := match vs.head? with
          | some v => v.discriminant.ty.toMini ti.ptrSize
          | none => { signed := .Unsigned, size := ⟨1⟩ }
        let rawDisc ← match lay.discriminator with
          | some d => convertDiscriminator? ti.ptrSize vs d
          | none => pure .Invalid
        let mut vmap : SpecMap Int Variant := SpecMap.empty
        let mut inhabDiscs : List Int := []
        for (v, idx) in vs.zipIdx do
          let vl? := (lay.variantLayouts[idx]?).join
          let vty ← monoTupleTy? krate ti v.fields vl? lay ref.generics fuel (allowElided := true)
          let vLayoutInhab := tyLayoutInhabited vty
          if vLayoutInhab then
            inhabDiscs := inhabDiscs ++ [v.discriminant.value]
          let mut tagger : SpecMap Offset (IntType × Int) := SpecMap.empty
          if vLayoutInhab then
            if let some vl := vl? then
              for (toff, iv) in vl.tagger do
                tagger := (tagger.insert ⟨toff⟩ (iv.ty.toMini ti.ptrSize, iv.value)).2
          vmap := (vmap.insert v.discriminant.value { ty := vty, tagger }).2
        let disc := sanitizeEnumDiscriminator inhabDiscs rawDisc
        return .Enum vmap discTy disc ⟨sz⟩ (← mkAlign? al)
      | .Alias inner => monoTy? krate ti (substTy ref.generics inner) (fuel - 1)
      | .Opaque =>
        if td.isUnsafeWrapper then
          let some inner := ref.generics.types.head? | throw s!"{td.itemMeta.name} missing type arg"
          let innerMono ← monoTy? krate ti inner (fuel - 1)
          match lay.size, lay.align, innerMono.metaKind == .None with
          | some sz, some al, true =>
            return .Tuple [(⟨0⟩, innerMono)]
              { «end» := ⟨sz⟩, align := ← mkAlign? al, packed_align := none } none
          | _, _, _ =>
            return .Tuple []
              { «end» := Size.ZERO, align := Align.ONE, packed_align := none } (some innerMono)
        else
          throw s!"cannot lower opaque TypeDecl `{td.itemMeta.name}`"
      | .Error _ => throw s!"cannot lower error TypeDecl `{td.itemMeta.name}`"
    | other => throw s!"cannot lower non-monomorphic Ty {repr other}"

  partial def monoTyOrPointee? (krate : Crate) (ti : TargetInfo) (ty : Ty)
      (allowPointeeOnly : Bool) (fuel : Nat := 32) : Except String (MiniRust.Ty × Bool) := do
    if fuel == 0 then throw "monoTyOrPointee? fuel exhausted"
    if !allowPointeeOnly then
      return (← monoTy? krate ti ty fuel, false)
    match normalizeMonoTy krate ty with
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array len"
      let (eTy, ePo) ← monoTyOrPointee? krate ti elem true (fuel - 1)
      return (.Array eTy n, ePo && n != 0)
    | .Slice elem =>
      let (eTy, ePo) ← monoTyOrPointee? krate ti elem true (fuel - 1)
      return (.Slice eTy, ePo)
    | .Pattern base pat =>
      let (bTy, bPo) ← monoTyOrPointee? krate ti base true (fuel - 1)
      match ← computePrimPattern ti.ptrSize base pat with
      | some pp => return (.PatternedPrim bTy pp, bPo)
      | none => return (bTy, bPo)
    | .Adt ref =>
      let isStrOrBox := ref.builtin == some .Str || ref.builtin == some .Box ||
        ((getTypeDecl? krate ref.id).map fun td => td.isBox || td.isNonNull || td.isDynMetadata).getD false
      if isStrOrBox then
        return (← monoTy? krate ti ty fuel, false)
      match monoTy? krate ti ty fuel with
      | .ok mty => return (mty, false)
      | .error err =>
        if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
          let (pi, _) ← monoPointeeInfo? krate ti ty fuel
          return (placeholderTyForLayout pi.layout, true)
        else
          throw err
    | _ => return (← monoTy? krate ti ty fuel, false)

  /-- True iff `Clone::clone(&self) -> Self` (and `clone_from`) for `ty` is guaranteed in Rust
      to equal bitwise copy `*self` (`*self = *src`) with no possibility of a user-defined
      `Clone` or `Drop` impl. Conservative (`false`) on all named user ADTs (even if `Copy`),
      `Box`, `&mut`, floats, `TypeVar`, `TraitType`, and fuel exhaustion. -/
  partial def isProvablyBitwiseCloneTy (krate : Crate) (ty : Ty) (fuel : Nat := 32) : Bool :=
    if fuel == 0 then false
    else match normalizeMonoTy krate ty with
    | .Scalar (.Integer _) | .Scalar .Bool | .Scalar .Char => true
    | .Ref _ .Shared => true
    | .RawPtr _ _ => true
    | .FnDef _ | .FnPtr _ _ _ | .Never | .PtrMetadata _ => true
    | .Pattern base _ => isProvablyBitwiseCloneTy krate base (fuel - 1)
    | .Array elem _ => isProvablyBitwiseCloneTy krate elem (fuel - 1)
    | .Adt ref =>
      match ref.builtin with
      | some (.Tuple _) =>
        ref.generics.types.all (isProvablyBitwiseCloneTy krate · (fuel - 1))
      | some _ => false
      | none =>
        match getTypeDecl? krate ref.id with
        | none => false
        | some td =>
          if td.isNonNull || td.isDynMetadata || td.isPhantomData then true
          else if td.isClosure then
            match td.kind with
            | .Struct fs =>
              fs.all fun f => isProvablyBitwiseCloneTy krate (substTy ref.generics f.ty) (fuel - 1)
            | _ => false
          else false
    | _ => false

  private partial def monoDynAssocs? (krate : Crate) (ti : TargetInfo) (hasReprC : Bool)
      (ty : Ty) (fuel : Nat := 32) :
      List (Nat × Nat × List Nat × Option DynAssocVal) ×
      List (Option DynTraitArgKey) ×
      List NominalTyKey :=
    if fuel == 0 then ([], [], [])
    else match normalizeMonoTy krate ty with
      | .DynTrait _ assocs _ aargs =>
        let da := assocs.map fun (trTid, aid, sp, aty?) =>
          match aty? with
          | some aty =>
            match monoResolvedTy? krate ti hasReprC aty (fuel - 1) with
            | .ok r => (trTid, aid, sp, some r.toDynAssocVal)
            | .error _ => (trTid, aid, sp, none)
          | none => (trTid, aid, sp, none)
        let argKeys := normDynAssocArgKeys <| aargs.map fun p? =>
          p?.bind fun (ts, ks) => llbcTraitArgKey? krate ti.ptrSize ts ks (fuel - 1)
        let valKeys := normDynAssocValKeys <| assocs.map fun (_, _, _, aty?) =>
          match aty? with
          | some aty => llbcNominalTyKey krate ti.ptrSize aty (fuel - 1)
          | none => .unknown
        (da, argKeys, valKeys)
      | _ => ([], [], [])

  private partial def monoResolvedTy? (krate : Crate) (ti : TargetInfo) (hasReprC : Bool)
      (t : Ty) (fuel : Nat := 32) : Except String ResolvedTy := do
    if fuel == 0 then throw "monoResolvedTy? fuel exhausted"
    let (mty, isPo) ← monoTyOrPointee? krate ti t true (fuel - 1)
    let (pi, _, rawUp, rawUU) ← monoPointeeInfoWithMarkers? krate ti t (fuel - 1)
    let nt := if isPo then .none else monoReprCNicheTree krate ti hasReprC t mty
    let (da, daArgKeys, daValKeys) := monoDynAssocs? krate ti hasReprC t (fuel - 1)
    return {
      ty := mty, pointee := pi, isPointeeOnly := isPo, nicheTree := nt,
      dynAssocs := da, dynAssocArgKeys := daArgKeys, dynAssocValKeys := daValKeys,
      nominalKey := llbcNominalTyKey krate ti.ptrSize t (fuel - 1),
      rawUnpin? := if rawUp == pi.unpin then none else some rawUp,
      rawUnsafeUnpin? := if rawUU == pi.unpin then none else some rawUU
    }

  partial def monoResolvedTraitRef? (krate : Crate) (ti : TargetInfo) (tr : TraitRef)
      (fuel : Nat := 32) : Except String ResolvedTraitRef := do
    if fuel == 0 then throw "monoResolvedTraitRef? fuel exhausted"
    let hasReprC := krateHasReprCEnum krate
    let tr := expandConcreteTraitRef krate tr
    match tr.kind with
    | .TraitImpl iref =>
      let rTys ← iref.generics.types.mapM (monoResolvedTy? krate ti hasReprC · (fuel - 1))
      let mConsts ← iref.generics.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => pure v
        | none => throw "non-integer const arg"
      let rTrs ← iref.generics.traitRefs.mapM (monoResolvedTraitRef? krate ti · (fuel - 1))
      return .Impl iref.id rTys mConsts rTrs
    | .BuiltinOrAuto isNoop _ assocTypes isBuiltinClone =>
      if isNoop then return .NoopDestruct
      else
        let mut resolvedAssoc := assocTypes.filterMap fun (aid, aty) =>
          match monoResolvedTy? krate ti hasReprC aty (fuel - 1) with
          | .ok r => some (aid, r)
          | .error _ => none
        if !(resolvedAssoc.any (·.1 == 0)) &&
           ((getTraitDecl? krate tr.traitDeclId).map fun td =>
             td.itemMeta.langItem == some "Pointee" ||
             (!td.itemMeta.isLocal && td.itemMeta.name == "core::ptr::metadata::Pointee")) == some true then
          if let some selfTy := tr.traitGenerics.types.head? then
            let pmTy : Ty := .PtrMetadata selfTy
            match monoTyOrPointee? krate ti pmTy true (fuel - 1), monoPointeeInfo? krate ti pmTy (fuel - 1) with
            | .ok (mty, isPo), .ok (pi, _) =>
              resolvedAssoc := (0, {
                ty := mty, pointee := pi, isPointeeOnly := isPo,
                nominalKey := llbcNominalTyKey krate ti.ptrSize pmTy (fuel - 1)
              }) :: resolvedAssoc
            | _, _ => pure ()
        let isCopyClone := isBuiltinClone && match tr.traitGenerics.types.head? with
          | some selfTy => isProvablyBitwiseCloneTy krate selfTy
          | none => false
        return .Builtin tr.traitDeclId resolvedAssoc isCopyClone
    | .SelfId => return .Builtin tr.traitDeclId
    | .Dyn =>
      -- Extract `dynAssocs` strictly from `rTys[0]?` (`Self`, `R19-H2`, `R20-H2`) and preserve
      -- `none` tombstones (`R19-H1`) plus arbitrarily nested inner `dyn` bindings (`R20-H2`, `R25-H3`).
      let rTys ← tr.traitGenerics.types.mapM (monoResolvedTy? krate ti hasReprC · (fuel - 1))
      let (dynAssocs, assocArgKeys, assocValKeys) :=
        match rTys[0]? with
        | some r0 =>
          (r0.dynAssocs.map fun (trTid, aid, sp, v?) => (trTid, aid, sp, v?.map DynAssocVal.toResolvedTy),
           r0.dynAssocArgKeys, r0.dynAssocValKeys)
        | none => ([], [], [])
      let mConsts ← tr.traitGenerics.constGenerics.mapM fun c => do
        let some n := constIntVal? c
          | throw s!"unsupported non-integer const arg in Dyn trait ref: {repr c}"
        return n
      let nonSelfArgKey? := llbcTraitArgKey? krate ti.ptrSize
        (tr.traitGenerics.types.drop 1) tr.traitGenerics.constGenerics (fuel - 1)
      return .Dyn tr.traitDeclId rTys mConsts dynAssocs [] [] assocArgKeys assocValKeys nonSelfArgKey?
    | .ParentClause base cid =>
      match ← monoResolvedTraitRef? krate ti base (fuel - 1) with
      | .Dyn baseTid dynTys dynConsts dynAssocs _ dynSuperPath dynAssocArgKeys dynAssocValKeys _ =>
        if isDynBuiltinMarkerTraitLLBC krate tr.traitDeclId then
          return .Builtin tr.traitDeclId
        let isDestruct := match getTraitDecl? krate tr.traitDeclId with
          | some td => td.itemMeta.langItem == some "Destruct" ||
              (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::Destruct" || td.itemMeta.name == "std::marker::Destruct"))
          | none => false
        let isSelfSuper := isTraitSelfSuperClause krate baseTid cid
        let nonSelfArgKey? := llbcTraitArgKey? krate ti.ptrSize
          (tr.traitGenerics.types.drop 1) tr.traitGenerics.constGenerics (fuel - 1)
        match tr.traitGenerics.types[0]? with
        | some selfTy =>
          match normalizeMonoTy krate selfTy with
          | dt@(.DynTrait _ _ _ _) =>
            let rSelf ← monoResolvedTy? krate ti hasReprC dt (fuel - 1)
            if isSelfSuper && dynTys[0]?.map (·.ty) == some rSelf.ty then
              let selfEntry := dynTys[0]?.getD rSelf
              if isDestruct == true then
                return .Dyn tr.traitDeclId [selfEntry] [] dynAssocs [] (dynSuperPath ++ [cid]) dynAssocArgKeys dynAssocValKeys none
              else
                let extraTys ← (tr.traitGenerics.types.drop 1).mapM (monoResolvedTy? krate ti hasReprC · (fuel - 1))
                let supConsts ← tr.traitGenerics.constGenerics.mapM fun c => do
                  let some n := constIntVal? c
                    | throw s!"unsupported non-integer const arg in ParentClause Dyn trait ref: {repr c}"
                  return n
                return .Dyn tr.traitDeclId (selfEntry :: extraTys) supConsts dynAssocs [] (dynSuperPath ++ [cid]) dynAssocArgKeys dynAssocValKeys nonSelfArgKey?
            else
              -- Clause on an associated type or non-`Self` parameter (`R17-H2`, `R19-M2`, `R20-H2`):
              -- preserve its own `extraTys`/`supConsts` and extract `innerAssocs` from normalized `rSelf`.
              if isDestruct == true then
                return .Dyn tr.traitDeclId [rSelf] [] [] [] [] [] [] none
              else
                let extraTys ← (tr.traitGenerics.types.drop 1).mapM (monoResolvedTy? krate ti hasReprC · (fuel - 1))
                let supConsts ← tr.traitGenerics.constGenerics.mapM fun c => do
                  let some n := constIntVal? c
                    | throw s!"unsupported non-integer const arg in ParentClause Dyn trait ref: {repr c}"
                  return n
                let innerAssocs := rSelf.dynAssocs.map fun (trTid, aid, sp, v?) =>
                  (trTid, aid, sp, v?.map DynAssocVal.toResolvedTy)
                return .Dyn tr.traitDeclId (rSelf :: extraTys) supConsts innerAssocs [] [] rSelf.dynAssocArgKeys rSelf.dynAssocValKeys nonSelfArgKey?
          | _ =>
            if isDestruct == true then return .UnknownDestruct
            else return .UnsupportedDynAssocBound tr.traitDeclId
        | none => return .Dyn tr.traitDeclId dynTys dynConsts dynAssocs [] (dynSuperPath ++ [cid]) dynAssocArgKeys dynAssocValKeys nonSelfArgKey?
      | .UnsupportedDynAssocBound _ =>
        if isDynBuiltinMarkerTraitLLBC krate tr.traitDeclId then
          return .Builtin tr.traitDeclId
        let isDestruct := match getTraitDecl? krate tr.traitDeclId with
          | some td => td.itemMeta.langItem == some "Destruct" ||
              (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::Destruct" || td.itemMeta.name == "std::marker::Destruct"))
          | none => false
        if isDestruct then return .UnknownDestruct
        else return .UnsupportedDynAssocBound tr.traitDeclId
      | _ => return .Builtin tr.traitDeclId
    | .ItemClause base _ _ _ =>
      match ← monoResolvedTraitRef? krate ti base (fuel - 1) with
      | .Dyn _ _ _ _ _ _ _ _ _ =>
        if isDynBuiltinMarkerTraitLLBC krate tr.traitDeclId then
          return .Builtin tr.traitDeclId
        let isDestruct := match getTraitDecl? krate tr.traitDeclId with
          | some td => td.itemMeta.langItem == some "Destruct" ||
              (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::Destruct" || td.itemMeta.name == "std::marker::Destruct"))
          | none => false
        let nonSelfArgKey? := llbcTraitArgKey? krate ti.ptrSize
          (tr.traitGenerics.types.drop 1) tr.traitGenerics.constGenerics (fuel - 1)
        match tr.traitGenerics.types[0]? with
        | some selfTy =>
          match normalizeMonoTy krate selfTy with
          | dt@(.DynTrait _ _ _ _) =>
            let rSelf ← monoResolvedTy? krate ti hasReprC dt (fuel - 1)
            if isDestruct == true then
              return .Dyn tr.traitDeclId [rSelf] [] [] [] [] [] [] none
            else
              let extraTys ← (tr.traitGenerics.types.drop 1).mapM (monoResolvedTy? krate ti hasReprC · (fuel - 1))
              let supConsts ← tr.traitGenerics.constGenerics.mapM fun c => do
                let some n := constIntVal? c
                  | throw s!"unsupported non-integer const arg in ItemClause Dyn trait ref: {repr c}"
                return n
              let innerAssocs := rSelf.dynAssocs.map fun (trTid, aid, sp, v?) =>
                (trTid, aid, sp, v?.map DynAssocVal.toResolvedTy)
              return .Dyn tr.traitDeclId (rSelf :: extraTys) supConsts innerAssocs [] [] rSelf.dynAssocArgKeys rSelf.dynAssocValKeys nonSelfArgKey?
          | _ =>
            if isDestruct == true then return .UnknownDestruct
            else return .UnsupportedDynAssocBound tr.traitDeclId
        | none =>
          if isDestruct == true then return .UnknownDestruct
          else return .UnsupportedDynAssocBound tr.traitDeclId
      | .UnsupportedDynAssocBound _ =>
        if isDynBuiltinMarkerTraitLLBC krate tr.traitDeclId then
          return .Builtin tr.traitDeclId
        let isDestruct := match getTraitDecl? krate tr.traitDeclId with
          | some td => td.itemMeta.langItem == some "Destruct" ||
              (!td.itemMeta.isLocal && (td.itemMeta.name == "core::marker::Destruct" || td.itemMeta.name == "std::marker::Destruct"))
          | none => false
        if isDestruct then return .UnknownDestruct
        else return .UnsupportedDynAssocBound tr.traitDeclId
      | _ => return .Builtin tr.traitDeclId
    | .Clause v => throw s!"cannot lower non-monomorphic TraitClause {repr v}"
    | .Unknown msg => throw s!"unsupported TraitRef: {msg}"
end

private def lowerInstanceTypeArgs? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (hasReprC : Bool) (tys : List Ty) (forcePointeeOnly : Bool := false) :
    Except String (List MiniRust.Ty × List PointeeInfo × List Bool × List ReprCNicheTree ×
      List (List (Nat × Nat × List Nat × Option DynAssocVal)) ×
      List (List (Option DynTraitArgKey)) ×
      List (List NominalTyKey) ×
      List NominalTyKey ×
      List (Option (Bool × Bool))) := do
  let mut typeArgs : List MiniRust.Ty := []
  let mut typeArgPointees : List PointeeInfo := []
  let mut typeArgPo : List Bool := []
  let mut typeArgNt : List ReprCNicheTree := []
  let mut typeArgDa : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := []
  let mut typeArgDaArgKeys : List (List (Option DynTraitArgKey)) := []
  let mut typeArgDaValKeys : List (List NominalTyKey) := []
  let mut typeArgNomKeys : List NominalTyKey := []
  let mut typeArgRawM : List (Option (Bool × Bool)) := []
  for (t, idx) in tys.zipIdx do
    let byVal := llbcAdtUsesTypeVarByValue krate td idx
    let allowPo := forcePointeeOnly || !byVal
    let (mty, isPo) ← monoTyOrPointee? krate ti t allowPo
    let (pi, _, rawUp, rawUU) ← monoPointeeInfoWithMarkers? krate ti t
    let nt := if isPo then .none else monoReprCNicheTree krate ti hasReprC t mty
    let (da, daArgKeys, daValKeys) := monoDynAssocs? krate ti hasReprC t
    let rawM : Option (Bool × Bool) := if rawUp == rawUU then none else some (rawUp, rawUU)
    typeArgs := typeArgs ++ [mty]
    typeArgPointees := typeArgPointees ++ [pi]
    typeArgPo := typeArgPo ++ [isPo]
    typeArgNt := typeArgNt ++ [nt]
    typeArgDa := typeArgDa ++ [da]
    typeArgDaArgKeys := typeArgDaArgKeys ++ [daArgKeys]
    typeArgDaValKeys := typeArgDaValKeys ++ [daValKeys]
    typeArgNomKeys := typeArgNomKeys ++ [llbcNominalTyKey krate ti.ptrSize t]
    typeArgRawM := typeArgRawM ++ [rawM]
  return (typeArgs, typeArgPointees, typeArgPo, normNicheTrees typeArgNt, normDynAssocs typeArgDa,
    normDynAssocArgKeysList typeArgDaArgKeys, typeArgDaValKeys, typeArgNomKeys, normRawMarkers typeArgRawM)

private def lowerInstanceTypeArgsWithRetry? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (hasReprC : Bool) (tys : List Ty) (allowPointeeFrontier : Bool) :
    Except String (List MiniRust.Ty × List PointeeInfo × List Bool × List ReprCNicheTree ×
      List (List (Nat × Nat × List Nat × Option DynAssocVal)) ×
      List (List (Option DynTraitArgKey)) ×
      List (List NominalTyKey) ×
      List NominalTyKey ×
      List (Option (Bool × Bool)) × Option String) :=
  -- Never retry enums with `forcePointeeOnly := true`: enum niche/discriminant layout depends on
  -- inner type niches that `PointeeInfo` erases, which would alias distinct enum instances.
  let canRetry := allowPointeeFrontier && match td.kind with
    | .Struct _ | .Union _ => true
    | _ => false
  match lowerInstanceTypeArgs? krate ti td hasReprC tys false with
  | .ok (a, b, c, d, da, dak, dvk, nk, rm) => .ok (a, b, c, d, da, dak, dvk, nk, rm, none)
  | .error err =>
    if canRetry && (isSkippableMonoErr err || err.startsWith "frontier pointee: ") then
      match lowerInstanceTypeArgs? krate ti td hasReprC tys true with
      | .ok (a, b, c, d, da, dak, dvk, nk, rm) => .ok (a, b, c, d, da, dak, dvk, nk, rm, some err)
      | .error err2 =>
        if isSkippableMonoErr err2 || err2.startsWith "frontier pointee: " then
          .error err
        else
          .error err2
    else
      .error err

private def oracleEntryRawMarkersEq (a b : OracleEntry) : Bool :=
  match a.pointeeInfo, b.pointeeInfo with
  | some pia, some pib =>
    a.rawUnpin?.getD pia.unpin == b.rawUnpin?.getD pib.unpin &&
    a.rawUnsafeUnpin?.getD pia.unpin == b.rawUnsafeUnpin?.getD pib.unpin
  | none, none =>
    a.rawUnpin? == b.rawUnpin? && a.rawUnsafeUnpin? == b.rawUnsafeUnpin?
  | _, _ => false

private def insertOracleEntryChecked {m : Type → Type} [Monad m] [MonadExcept String m]
    (entries : List OracleEntry) (e : OracleEntry) : m (List OracleEntry) := do
  let sameKey (cur : OracleEntry) : Bool :=
    cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs
      e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys
      e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers
  match entries.find? sameKey with
  | none => return entries ++ [e]
  | some prev =>
    let sameRaw := oracleEntryRawMarkersEq prev e
    if prev.monoTy == e.monoTy && prev.pointeeInfo == e.pointeeInfo && prev.pointeeOnly == e.pointeeOnly && sameRaw then
      return entries
    else if prev.pointeeOnly && !e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
      return entries.map fun cur => if sameKey cur then e else cur
    else if !prev.pointeeOnly && e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
      return entries
    else
      throw s!"conflicting duplicate oracle entry for `{e.name}` (#{e.declId})"

/-- Extract a concrete `LayoutOracle` from Charon's `TypeDecl.layouts` and `TypeDecl.monoLayouts`.
    `internTraitRef` maps each concrete `LLBC.TraitRef` attached to a monomorphic instantiation
    into the caller's `PolyBundle.traitRefs` table (for `HasRepr` associated-type checks). -/
def buildConcreteOracle {m : Type → Type} [Monad m] [MonadExcept String m]
    (krate : Crate) (ti : TargetInfo)
    (internTraitRef : TraitRef → m TraitRefId) : m LayoutOracle := do
  let hasReprC := krateHasReprCEnum krate
  let mut entries : List OracleEntry := []
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isSkippableKind := match td.kind with
      | .Alias _ | .Error _ => true
      | _ => false
    if ((td.isBox || td.isNonNull || td.isDynMetadata) && td.generics.numTypes > 0) || isSkippableKind then
      continue
    let isNonCellOpaque := match td.kind with
      | .Opaque => !td.isUnsafeWrapper
      | _ => false
    let allowPointeeFrontier := match td.kind with
      | .Struct _ | .Union _ => true
      | _ => false
    let instances : List (GenericArgs × RawLayout) :=
      if !td.hasNonLtParams then
        match td.layouts.find? (fun p => p.1 == ti.triple) with
        | some (_, lay) => [({ types := [], constGenerics := [], traitRefs := [] }, lay)]
        | none => []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          (ls.find? (fun p => p.1 == ti.triple)).map fun (_, lay) => (g, lay)
    for (g, rawLay) in instances do
      let selfTy : Ty := .Adt { id := td.id, generics := g }
      if g.types.any (hasFloatInTy krate) || g.traitRefs.any (hasFloatInTraitRef krate) then
        continue
      match checkBoxAllocsInAdt? krate ti td g with
      | .ok () => pure ()
      | .error err =>
        if isSkippableMonoErr err then continue
        else pure ()
      let (typeArgs, typeArgPointees, typeArgPo, typeArgNt, typeArgDa, typeArgDaArgKeys, typeArgDaValKeys, typeArgNomKeys, typeArgRawMarkers, forcedErr?) ←
        match lowerInstanceTypeArgsWithRetry? krate ti td hasReprC g.types allowPointeeFrontier with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then continue
          else throw s!"failed to lower type args for `{td.itemMeta.name}` (#{td.id}): {err}"
      let constArgs? : Except String (List Int) := g.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => Except.ok v
        | none => Except.error "non-integer const arg"
      let constArgs ← match constArgs? with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err then continue
          else throw s!"failed to lower const args for `{td.itemMeta.name}` (#{td.id}): {err}"
      let resolvedTraitArgs ← match g.traitRefs.mapM (monoResolvedTraitRef? krate ti) with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " ||
             err.startsWith "unsupported ItemClause" || err.startsWith "unsupported TraitRef:" then
            continue
          else
            throw s!"failed to resolve trait args for `{td.itemMeta.name}` (#{td.id}): {err}"
      let trIds ← g.traitRefs.mapM internTraitRef
      if isNonCellOpaque then
        -- Emit a `pointeeOnly` entry for opaque types that have a concrete `rustc` layout so
        -- declared `&Opaque<..>` / `Box<Opaque<..>>` fields resolve without allowing by-value use.
        match monoPointeeInfoWithMarkers? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok (pi, exact, rawUp, rawUU) =>
          let placeholder := placeholderTyForLayout pi.layout
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            name := td.itemMeta.name
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
            rawUnpin? := some rawUp
            rawUnsafeUnpin? := some rawUU
            markerTraitsExact := exact
            pointeeOnly := true
          }
        | .error err =>
          if isSkippableMonoErr err then pure ()
          else throw s!"failed to compute PointeeInfo for opaque `{td.itemMeta.name}` (#{td.id}): {err}"
      else if forcedErr?.isSome then
        match monoPointeeInfoWithMarkers? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok (pi, exact, rawUp, rawUU) =>
          let placeholder := placeholderTyForLayout pi.layout
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            name := td.itemMeta.name
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
            rawUnpin? := some rawUp
            rawUnsafeUnpin? := some rawUU
            markerTraitsExact := exact
            pointeeOnly := true
          }
        | .error err =>
          if isSkippableMonoErr err then
            pure ()
          else
            throw s!"failed to compute PointeeInfo for `{td.itemMeta.name}` (#{td.id}): {err}"
      else
        match monoTy? krate ti selfTy (overrideLay? := some rawLay),
              monoPointeeInfoWithMarkers? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok mty, .ok (pi, exact, rawUp, rawUU) =>
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            name := td.itemMeta.name
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := mty
            pointeeInfo := some pi
            rawUnpin? := some rawUp
            rawUnsafeUnpin? := some rawUU
            markerTraitsExact := exact
            pointeeOnly := false
          }
        | .error err, .ok (pi, exact, rawUp, rawUU) =>
          -- Emit a `pointeeOnly` frontier entry when `monoTy?` stopped either behind `&`/`Box`
          -- (polymorphic recursion cutoff) or on an unlowerable/opaque field while `PointeeInfo`
          -- is known. Never downgrade malformed layouts or unexpected errors.
          if err.startsWith "frontier pointee: " || isSkippableMonoErr err then
            let placeholder := placeholderTyForLayout pi.layout
            entries ← insertOracleEntryChecked entries {
              declId := td.id
              name := td.itemMeta.name
              typeArgs
              typeArgPointees
              typeArgPointeeOnly := typeArgPo
              typeArgNicheTrees := typeArgNt
              typeArgDynAssocs := typeArgDa
              typeArgDynAssocArgKeys := typeArgDaArgKeys
              typeArgDynAssocValKeys := typeArgDaValKeys
              typeArgNominalKeys := typeArgNomKeys
              typeArgRawMarkers
              constArgs
              traitRefs := trIds
              resolvedTraitArgs
              monoTy := placeholder
              pointeeInfo := some pi
              rawUnpin? := some rawUp
              rawUnsafeUnpin? := some rawUU
              markerTraitsExact := exact
              pointeeOnly := true
            }
          else
            throw s!"failed to lower layout for `{td.itemMeta.name}` (#{td.id}): {err}"
        | _, .error err =>
          if isSkippableMonoErr err then
            pure ()
          else
            throw s!"failed to compute PointeeInfo for `{td.itemMeta.name}` (#{td.id}): {err}"
  return { entries }

structure AuditEvent where
  isLocal : Bool
  itemName : String
  message : String
  deriving Repr, BEq

structure OracleAuditStats where
  candidateInstances : Nat := 0
  localCandidateInstances : Nat := 0
  fullEntries : Nat := 0
  localFullEntries : Nat := 0
  opaqueFrontierEntries : Nat := 0
  localOpaqueFrontierEntries : Nat := 0
  recursionFrontierEntries : Nat := 0
  localRecursionFrontierEntries : Nat := 0
  skippedTypeDeclsNoLayout : Nat := 0
  localSkippedTypeDeclsNoLayout : Nat := 0
  skippedTypeDeclsAliasOrErr : Nat := 0
  skippedTypeDeclsBox : Nat := 0
  skipped : Array AuditEvent := #[]
  errors : Array AuditEvent := #[]
  deriving Repr

/-- Non-fail-fast variant of `buildConcreteOracle` that records every verified, frontier,
    skipped (`isSkippableMonoErr`), and hard-error instantiation for corpus auditing. -/
def buildConcreteOracleAudit {m : Type → Type} [Monad m]
    (krate : Crate) (ti : TargetInfo)
    (internTraitRef : TraitRef → m (Except String TraitRefId)) :
    m (LayoutOracle × OracleAuditStats) := do
  let hasReprC := krateHasReprCEnum krate
  let mut entriesRev : List OracleEntry := []
  let mut stats : OracleAuditStats := {}
  let insertEntry (isLoc : Bool) (nm : String) (e : OracleEntry)
      (rev : List OracleEntry) (st : OracleAuditStats) :
      List OracleEntry × OracleAuditStats :=
    let sameKey (cur : OracleEntry) : Bool :=
      cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs
        e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys
        e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers
    match rev.find? sameKey with
    | none => (e :: rev, st)
    | some prev =>
      let sameRaw := oracleEntryRawMarkersEq prev e
      if prev.monoTy == e.monoTy && prev.pointeeInfo == e.pointeeInfo && prev.pointeeOnly == e.pointeeOnly && sameRaw then
        (rev, st)
      else if prev.pointeeOnly && !e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
        (rev.map fun cur => if sameKey cur then e else cur, st)
      else if !prev.pointeeOnly && e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
        (rev, st)
      else
        (rev, { st with errors := st.errors.push {
          isLocal := isLoc
          itemName := nm
          message := s!"conflicting duplicate oracle entry for `{e.name}` (#{e.declId})" } })
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isLoc := td.itemMeta.isLocal
    let nm := td.itemMeta.name
    let isSkippableKind := match td.kind with
      | .Alias _ | .Error _ => true
      | _ => false
    if (td.isBox || td.isNonNull || td.isDynMetadata) && td.generics.numTypes > 0 then
      stats := { stats with skippedTypeDeclsBox := stats.skippedTypeDeclsBox + 1 }
      continue
    if isSkippableKind then
      stats := { stats with skippedTypeDeclsAliasOrErr := stats.skippedTypeDeclsAliasOrErr + 1 }
      continue
    let isNonCellOpaque := match td.kind with
      | .Opaque => !td.isUnsafeWrapper
      | _ => false
    let allowPointeeFrontier := match td.kind with
      | .Struct _ | .Union _ => true
      | _ => false
    let instances : List (GenericArgs × RawLayout) :=
      if !td.hasNonLtParams then
        match td.layouts.find? (fun p => p.1 == ti.triple) with
        | some (_, lay) => [({ types := [], constGenerics := [], traitRefs := [] }, lay)]
        | none => []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          (ls.find? (fun p => p.1 == ti.triple)).map fun (_, lay) => (g, lay)
    if instances.isEmpty then
      stats := { stats with
        skippedTypeDeclsNoLayout := stats.skippedTypeDeclsNoLayout + 1
        localSkippedTypeDeclsNoLayout := stats.localSkippedTypeDeclsNoLayout + (if isLoc then 1 else 0) }
      continue
    for (g, rawLay) in instances do
      stats := { stats with
        candidateInstances := stats.candidateInstances + 1
        localCandidateInstances := stats.localCandidateInstances + (if isLoc then 1 else 0) }
      let selfTy : Ty := .Adt { id := td.id, generics := g }
      if g.types.any (hasFloatInTy krate) || g.traitRefs.any (hasFloatInTraitRef krate) then
        stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := "unsupported float in generic args" } }
        continue
      match checkBoxAllocsInAdt? krate ti td g with
      | .ok () => pure ()
      | .error err =>
        if isSkippableMonoErr err then
          stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := err } }
          continue
        else pure ()
      let (typeArgs, typeArgPointees, typeArgPo, typeArgNt, typeArgDa, typeArgDaArgKeys, typeArgDaValKeys, typeArgNomKeys, typeArgRawMarkers, forcedErr?) ←
        match lowerInstanceTypeArgsWithRetry? krate ti td hasReprC g.types allowPointeeFrontier with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"type arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower type args for `{nm}` (#{td.id}): {err}" } }
          continue
      let constArgs? : Except String (List Int) := g.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => Except.ok v
        | none => Except.error "non-integer const arg"
      let constArgs ← match constArgs? with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"const arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower const args for `{nm}` (#{td.id}): {err}" } }
          continue
      let resolvedTraitArgs ← match g.traitRefs.mapM (monoResolvedTraitRef? krate ti) with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " ||
             err.startsWith "unsupported ItemClause" || err.startsWith "unsupported TraitRef:" then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"trait arg: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to resolve trait args for `{nm}` (#{td.id}): {err}" } }
          continue
      let mut trIds : List TraitRefId := []
      let mut trErr : Option String := none
      for tr in g.traitRefs do
        match ← internTraitRef tr with
        | .ok id => trIds := trIds ++ [id]
        | .error err =>
          trErr := some err
          break
      if let some err := trErr then
        stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"internTraitRef for `{nm}` (#{td.id}): {err}" } }
        continue
      if isNonCellOpaque then
        match monoPointeeInfoWithMarkers? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok (pi, exact, rawUp, rawUU) =>
          let placeholder := placeholderTyForLayout pi.layout
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
            rawUnpin? := some rawUp
            rawUnsafeUnpin? := some rawUU
            markerTraitsExact := exact
            pointeeOnly := true
          } entriesRev stats
          entriesRev := rev'
          stats := { st' with
            opaqueFrontierEntries := st'.opaqueFrontierEntries + 1
            localOpaqueFrontierEntries := st'.localOpaqueFrontierEntries + (if isLoc then 1 else 0) }
        | .error err =>
          if isSkippableMonoErr err then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"opaque PointeeInfo: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to compute PointeeInfo for opaque `{nm}` (#{td.id}): {err}" } }
      else if let some err := forcedErr? then
        match monoPointeeInfoWithMarkers? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok (pi, exact, rawUp, rawUU) =>
          let placeholder := placeholderTyForLayout pi.layout
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
            rawUnpin? := some rawUp
            rawUnsafeUnpin? := some rawUU
            markerTraitsExact := exact
            pointeeOnly := true
          } entriesRev stats
          entriesRev := rev'
          if err.startsWith "frontier pointee: " then
            stats := { st' with
              recursionFrontierEntries := st'.recursionFrontierEntries + 1
              localRecursionFrontierEntries := st'.localRecursionFrontierEntries + (if isLoc then 1 else 0) }
          else
            stats := { st' with
              opaqueFrontierEntries := st'.opaqueFrontierEntries + 1
              localOpaqueFrontierEntries := st'.localOpaqueFrontierEntries + (if isLoc then 1 else 0) }
        | .error piErr =>
          if isSkippableMonoErr piErr then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"PointeeInfo: {piErr}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to compute PointeeInfo for `{nm}` (#{td.id}): {piErr}" } }
      else
        match monoTy? krate ti selfTy (overrideLay? := some rawLay),
              monoPointeeInfoWithMarkers? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok mty, .ok (pi, exact, rawUp, rawUU) =>
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            typeArgNicheTrees := typeArgNt
            typeArgDynAssocs := typeArgDa
            typeArgDynAssocArgKeys := typeArgDaArgKeys
            typeArgDynAssocValKeys := typeArgDaValKeys
            typeArgNominalKeys := typeArgNomKeys
            typeArgRawMarkers
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := mty
            pointeeInfo := some pi
            rawUnpin? := some rawUp
            rawUnsafeUnpin? := some rawUU
            markerTraitsExact := exact
            pointeeOnly := false
          } entriesRev stats
          entriesRev := rev'
          stats := { st' with
            fullEntries := st'.fullEntries + 1
            localFullEntries := st'.localFullEntries + (if isLoc then 1 else 0) }
        | .error err, .ok (pi, exact, rawUp, rawUU) =>
          if err.startsWith "frontier pointee: " || isSkippableMonoErr err then
            let placeholder := placeholderTyForLayout pi.layout
            let (rev', st') := insertEntry isLoc nm {
              declId := td.id
              name := nm
              typeArgs
              typeArgPointees
              typeArgPointeeOnly := typeArgPo
              typeArgNicheTrees := typeArgNt
              typeArgDynAssocs := typeArgDa
              typeArgDynAssocArgKeys := typeArgDaArgKeys
              typeArgDynAssocValKeys := typeArgDaValKeys
              typeArgNominalKeys := typeArgNomKeys
              typeArgRawMarkers
              constArgs
              traitRefs := trIds
              resolvedTraitArgs
              monoTy := placeholder
              pointeeInfo := some pi
              rawUnpin? := some rawUp
              rawUnsafeUnpin? := some rawUU
              markerTraitsExact := exact
              pointeeOnly := true
            } entriesRev stats
            entriesRev := rev'
            if err.startsWith "frontier pointee: " then
              stats := { st' with
                recursionFrontierEntries := st'.recursionFrontierEntries + 1
                localRecursionFrontierEntries := st'.localRecursionFrontierEntries + (if isLoc then 1 else 0) }
            else
              stats := { st' with
                opaqueFrontierEntries := st'.opaqueFrontierEntries + 1
                localOpaqueFrontierEntries := st'.localOpaqueFrontierEntries + (if isLoc then 1 else 0) }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to lower layout for `{nm}` (#{td.id}): {err}" } }
        | _, .error err =>
          if isSkippableMonoErr err then
            stats := { stats with skipped := stats.skipped.push { isLocal := isLoc, itemName := nm, message := s!"PointeeInfo: {err}" } }
          else
            stats := { stats with errors := stats.errors.push { isLocal := isLoc, itemName := nm, message := s!"failed to compute PointeeInfo for `{nm}` (#{td.id}): {err}" } }
  return ({ entries := entriesRev.reverse }, stats)

end MiniRust.LLBC
