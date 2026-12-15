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
open MiniRust.Poly (OracleEntry LayoutOracle ReprOptions TraitRefId
  PolyUnpinRule tySizeBytes? tyLayoutInhabited
  mergeIntervals FnDefKey NominalTyKey TraitArgKey normTraitArgKeys
  DynTraitArgKey normDynAssocArgKeys lookupDynAssocWithArgs? lookupDynAssocKey?
  cutoffStubPointeeInfo opaqueWitnessTy applyPrimPattern)

def getTypeDecl? (krate : Crate) (id : TypeDeclId) : Option TypeDecl :=
  (krate.typeDecls[id]?).join

def getTraitImpl? (krate : Crate) (id : TraitImplId) : Option TraitImpl :=
  (krate.traitImpls[id]?).join

def getFunDecl? (krate : Crate) (id : FunDeclId) : Option FunDecl :=
  (krate.funDecls[id]?).join

def getTraitDecl? (krate : Crate) (id : TraitDeclId) : Option TraitDecl :=
  (krate.traitDecls[id]?).join

def TypeDecl.isBox (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox"

def TypeDecl.isNonNull (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "NonNull"

def TypeDecl.isDynMetadata (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "DynMetadata"

def TypeDecl.isUnsafeCell (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafeCell"

def TypeDecl.isPhantomPinned (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomPinned" ||
  (!td.itemMeta.isLocal && td.itemMeta.diagnosticItem? == some "PhantomPinned" &&
    td.itemMeta.name == "core::marker::PhantomPinned")

def TypeDecl.isUnsafePinned (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafePinned"

/-- Both `UnsafeCell<T>` and `UnsafePinned<T>` (`#[repr(transparent)] struct UnsafePinned<T: ?Sized> { value: UnsafeCell<T> }`)
    are single-field transparent interior-mutable wrappers even when extracted as `.Opaque`. -/
def TypeDecl.isUnsafeWrapper (td : TypeDecl) : Bool :=
  td.isUnsafeCell || td.isUnsafePinned

def TypeDecl.isPhantomData (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomData"

/-- Return `g` when non-empty or when `td` is generic; otherwise fall back to `td.instantiatedGenerics?`
    recorded from `PathElem::Instantiated` / `PathElem::Monomorphized` in `charon --monomorphize` (`R41B-M1`, `R41D-M1`). -/
def effectiveTypeDeclGenerics (td : TypeDecl) (g : GenericArgs) : GenericArgs :=
  if !g.types.isEmpty || !g.constGenerics.isEmpty || !g.traitRefs.isEmpty ||
      td.generics.numTypes > 0 || td.generics.numConsts > 0 then g
  else td.instantiatedGenerics?.getD g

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
  td.itemMeta.langItem == some "GlobalAlloc"

def TypeDecl.isOpaque (td : TypeDecl) : Bool :=
  match td.kind with | .Opaque => true | _ => false

def TypeDecl.isStdNonZero (td : TypeDecl) : Bool :=
  !td.isOpaque &&
  !td.itemMeta.isLocal &&
  td.itemMeta.diagnosticItem? == some "NonZero" && (
    td.itemMeta.name == "core::num::nonzero::NonZero" ||
    td.itemMeta.name == "core::num::NonZero" ||
    td.itemMeta.name == "std::num::NonZero") &&
  td.generics.numTypes == 1 && td.generics.numConsts == 0

/-- True iff `td` is real `std::thread::JoinHandle<T>` extracted opaquely (`--opaque std::thread`).
    In real `std`, `JoinHandle<T>` wraps `JoinInner<'static, T>` (thin thread handle + `Arc<Packet>`,
    24 bytes / align 8 on `x86_64`), which is unconditionally `Freeze`, `Unpin`, and `UnsafeUnpin`. -/
def TypeDecl.isRealStdJoinHandle (krate : Crate) (td : TypeDecl) : Bool :=
  isRealStdItem krate td.itemMeta &&
  (td.itemMeta.name == "std::thread::join_handle::JoinHandle" ||
   td.itemMeta.name == "std::thread::JoinHandle") &&
  td.isOpaque && td.generics.numTypes == 1 && td.generics.numConsts == 0

/-- Concrete `(size, align)` carrier layout for opaque `std::thread::JoinHandle<T>` from `td.layouts`. -/
def TypeDecl.joinHandleCarrierLayout? (krate : Crate) (ti : TargetInfo) (td : TypeDecl) :
    Option (Nat × Nat) :=
  if !td.isRealStdJoinHandle krate then none
  else match td.layouts.find? (fun p => p.1 == ti.triple) with
  | some (_, lay) =>
    match lay.size, lay.align with
    | some sz, some al =>
      if sz >= 2 * ti.ptrSize && al >= ti.ptrSize then some (sz, al) else none
    | _, _ => none
  | none => none

/-- True iff generic `td` has a concrete polymorphic-invariant `RawLayout` emitted by `rustc` in
    `td.layouts` (e.g., pointer-indirected `DropGuard<'a, T, A>` or opaque `JoinHandle<T>`). -/
def TypeDecl.concretePolyInvariantLayout? (krate : Crate) (triple : String) (td : TypeDecl) :
    Option RawLayout :=
  if !(td.generics.numTypes > 0 || td.generics.numConsts > 0 || td.generics.numTraitClauses > 0) then none
  else match td.layouts.find? (fun p => p.1 == triple) with
  | none => none
  | some (_, lay) =>
    if lay.size.isSome && lay.align.isSome then
      if td.isRealStdJoinHandle krate then
        some lay
      else if !td.isUnsafeWrapper && !td.itemMeta.isBuiltinTuple && !td.isPhantomData &&
              !td.isBox && !td.isNonNull && !td.isDynMetadata then
        match td.kind with
        | .Struct fs =>
          match lay.variantLayouts with
          | [some vl] =>
            if vl.fieldOffsets.length == fs.length && vl.fieldOffsets.all (·.isSome) then
              some lay
            else none
          | _ => none
        | _ => none
      else none
    else none

/-- Generic `core`/`alloc`/`std` wrappers with an unconditional manual `impl Unpin` in the Rust
    standard library (which Charon omits from `translated.trait_impls` when unreferenced while
    leaving `marker_traits = None` on generic ADTs, `R30-H1`, `R35C-L1`). `UnsafeUnpin` and `Freeze` remain
    structural on their fields (except `NonZero<T>`, whose `ZeroablePrimitive` bound restricts `T` to primitive integers).
    Gated on `!td.isOpaque` so `.Opaque` generic stdlib types have zero special-casing and fail closed. -/
def TypeDecl.hasUnconditionalStdUnpin (krate : Crate) (td : TypeDecl) : Bool :=
  !td.isOpaque && (
  td.isStdNonZero ||
  (isRealCoreItem krate td.itemMeta && (
    td.itemMeta.name == "core::future::ready::Ready" ||
    td.itemMeta.name == "core::future::Ready" ||
    td.itemMeta.name == "core::async_iter::from_iter::FromIter" ||
    td.itemMeta.name == "core::async_iter::FromIter")) ||
  (isRealAllocItem krate td.itemMeta && (
    td.itemMeta.name == "alloc::rcs::rc::Rc" ||
    td.itemMeta.name == "alloc::rc::Rc" ||
    td.itemMeta.name == "alloc::rcs::rc::UniqueRc" ||
    td.itemMeta.name == "alloc::rc::UniqueRc" ||
    td.itemMeta.name == "alloc::rcs::arc::Arc" ||
    td.itemMeta.name == "alloc::sync::Arc" ||
    td.itemMeta.name == "alloc::rcs::arc::UniqueArc" ||
    td.itemMeta.name == "alloc::sync::UniqueArc")) ||
  (isRealStdItem krate td.itemMeta && (
    td.itemMeta.name == "std::future::ready::Ready" ||
    td.itemMeta.name == "std::future::Ready" ||
    td.itemMeta.name == "std::async_iter::from_iter::FromIter" ||
    td.itemMeta.name == "std::async_iter::FromIter" ||
    td.itemMeta.name == "std::rc::Rc" ||
    td.itemMeta.name == "std::rc::UniqueRc" ||
    td.itemMeta.name == "std::sync::Arc" ||
    td.itemMeta.name == "std::sync::UniqueArc")))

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
        if td.itemMeta.langItem == some "Freeze" then
          isFreeze := true
        if td.itemMeta.langItem == some "Unpin" then
          isUnpin := true
        if td.itemMeta.langItem == some "UnsafeUnpin" then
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
  partial def substGenericArgs (env : GenericArgs) (g : GenericArgs) :
      GenericArgs :=
    { types := g.types.map (substTy env)
      constGenerics := g.constGenerics.map (substConst env)
      traitRefs := g.traitRefs.map (substTraitRef env) }

  partial def substTypeDeclRef (env : GenericArgs) (r : TypeDeclRef) :
      TypeDeclRef :=
    { r with generics := substGenericArgs env r.generics }

  partial def substPattern (env : GenericArgs) (p : TypePattern) :
      TypePattern :=
    match p with
    | .NotNull => .NotNull
    | .Range lo hi =>
      .Range (lo.map (substConst env)) (hi.map (substConst env))
    | .OrPattern ps => .OrPattern (ps.map (substPattern env))
    | .Other t => .Other t

  partial def substTy (env : GenericArgs) (t : Ty) : Ty :=
    match t with
    | .Scalar s => .Scalar s
    | .Array e l => .Array (substTy env e) (substConst env l)
    | .Slice e => .Slice (substTy env e)
    | .Adt r => .Adt (substTypeDeclRef env r)
    | .Ref p k => .Ref (substTy env p) k
    | .RawPtr p k => .RawPtr (substTy env p) k
    | .FnDef fp => .FnDef (substFnPtr env fp)
    | .FnPtr abi r v ins out? br =>
      .FnPtr abi (r.map (substTy env)) v
        (ins.map (substTy env))
        (out?.map (substTy env))
        br
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.map fun (t, a, sp, y?) => (t, a, sp, y?.map (substTy env))) cs
        (aargs.map fun p? => p?.map fun (ts, ks) =>
          (ts.map (substTy env), ks.map (substConst env)))
    | .Pattern b p => .Pattern (substTy env b) (substPattern env p)
    | .Never => .Never
    | .TypeVar v =>
      if v.depth == 0 then (env.types[v.id]?).getD (.TypeVar v)
      else .TypeVar v
    | .TraitType tr aid g =>
      .TraitType (substTraitRef env tr) aid (substGenericArgs env g)
    | .PtrMetadata p => .PtrMetadata (substTy env p)
    | .Error m => .Error m

  partial def substTraitRefKind (env : GenericArgs) (k : TraitRefKind) :
      TraitRefKind :=
    match k with
    | .TraitImpl r => .TraitImpl { r with generics := substGenericArgs env r.generics }
    | .Clause v =>
      if v.depth == 0 then
        match env.traitRefs[v.id]? with
        | some tr => tr.kind
        | none => .Clause v
      else .Clause v
    | .ParentClause b cid => .ParentClause (substTraitRef env b) cid
    | .ItemClause b aid cid g =>
      .ItemClause (substTraitRef env b) aid cid (substGenericArgs env g)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c =>
      .BuiltinOrAuto b (ps.map (substTraitRef env))
        (ts.map fun (aid, t) => (aid, substTy env t)) c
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

  partial def substFnId (env : GenericArgs) (id : FnId) : FnId :=
    match id with
    | .Fun fid => .Fun fid
    | .Trait tr mid => .Trait (substTraitRef env tr) mid
    | .Builtin b => .Builtin b

  partial def substFnPtr (env : GenericArgs) (fp : FnPtr) : FnPtr :=
    { kind := substFnId env fp.kind, generics := substGenericArgs env fp.generics }

  partial def substConstKind (env : GenericArgs) (k : ConstExprKind) :
      ConstExprKind :=
    match k with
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
    | .Ref _ _ | .RawPtr _ _ | .FnPtr .. => .ok (some .PatternedPtrNonNull)
    | _ => .error s!"out-of-scope: pattern: unsupported TypePattern::NotNull on base type {repr base}"
  | .Range _ _ | .OrPattern _ =>
    match base with
    | .Scalar (.Integer it) =>
      let bits := it.byteSize ptrSize * 8
      let (minV, maxV) : Int × Int := match it with
        | .Unsigned _ => (0, (2 ^ bits : Nat) - 1)
        | .Signed _ => (-((2 ^ (bits - 1) : Nat) : Int), ((2 ^ (bits - 1) : Nat) : Int) - 1)
      let upper := maxV + 1
      match collectValidIntRanges minV maxV pat with
      | none => .error s!"out-of-scope: pattern: unsupported integer TypePattern {repr pat}"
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
    | .Scalar .Char =>
      let minV : Int := 0
      let maxV : Int := 0x10FFFF
      let upper : Int := 0x110000
      match collectValidIntRanges minV maxV pat with
      | none => .error s!"out-of-scope: pattern: unsupported char TypePattern {repr pat}"
      | some raw =>
        let clamped := raw.filter fun (lo, hi) => lo ≤ hi && hi ≥ minV && lo ≤ maxV
        let sorted := clamped.foldr insertRangeSorted []
        Id.run do
          let mut excl : List (Int × Int) := []
          let mut cur := minV
          let mut done := false
          for (lo, hi) in sorted do
            if done then break
            if lo > cur then
              excl := excl ++ [(cur, lo)]
            if hi ≥ maxV then
              done := true
            else if hi + 1 > cur then
              cur := hi + 1
          if !done then
            excl := excl ++ [(cur, upper)]
          let charBaseNiches : List (Int × Int) := [(0xD800, 0xE000), (0x110000, 0x100000000)]
          let niches := mergeIntervals (excl ++ charBaseNiches)
          if niches == charBaseNiches then .ok none else .ok (some (.PatternedInt niches))
    | _ => .error s!"out-of-scope: pattern: unsupported TypePattern {repr pat} on base type {repr base}"
  | .Other msg =>
    .error s!"out-of-scope: pattern: unsupported TypePattern `{msg}` on base type {repr base}"

def constIntVal? (c : ConstExpr) : Option Int :=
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

def sortDedupNats (xs : List Nat) : List Nat :=
  let rec insertSorted (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSorted x ys
  xs.foldl (fun acc x => insertSorted x acc) []

/-- True iff `tid` is one of the standard `Fn`/`FnMut`/`FnOnce` traits. -/
def isFnTraitDecl (krate : Crate) (tid : TraitDeclId) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    td.itemMeta.langItem == some "Fn" ||
    td.itemMeta.langItem == some "FnMut" ||
    td.itemMeta.langItem == some "FnOnce"
  | none => false

/-- True iff `recvTy?` is a `&dyn Fn*` / `*const dyn Fn*` vtable receiver for a `RustCall` fn ptr. -/
def isFnTraitVTableFnPtr (krate : Crate) (recvTy? : Option Ty) : Bool :=
  match recvTy? with
  | some (.Ref (.DynTrait (some tid) _ _ _) _)
  | some (.RawPtr (.DynTrait (some tid) _ _ _) _) => isFnTraitDecl krate tid
  | _ => false

def checkFnPtrAbi? (krate : Crate) (abi : String) (recvTy? : Option Ty) (isVariadic : Bool) : Except String Unit :=
  if isVariadic then
    throw "out-of-scope: c-variadic: C-variadic function pointer"
  else if abi == "Rust" || abi == "C" ||
      (abi == "RustCall" && isFnTraitVTableFnPtr krate recvTy?) then
    return ()
  else
    throw s!"out-of-scope: abi: unsupported function pointer ABI `{abi}`"

/-- Match `PolyBundle.isIgnoredClauseTrait` (`Phase 2`): marker/destruct traits without
    associated types whose concrete `TraitRef` form normalizes to `none` in `TraitArgKey`. -/
def isLayoutIrrelevantMarkerTrait (krate : Crate) (tid : TraitDeclId) : Bool :=
  match getTraitDecl? krate tid with
  | some td =>
    match td.itemMeta.langItem with
    | some "Destruct" | some "Sized" | some "MetaSized" | some "PointeeSized"
    | some "Copy" | some "Unpin" | some "UnsafeUnpin"
    | some "Freeze" | some "Send" | some "Sync" | some "Tuple" => true
    | _ => false
  | none => false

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
    | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr ..
    | .Never | .PtrMetadata _ => some .None
    | _ => none

  private partial def llbcTailDynTraitKey (krate : Crate) (ptrSize : Nat) (ty : Ty)
      (fallbackTid : Nat) (fuel : Nat := 32) : NominalTyKey :=
    if fuel == 0 then .dynTrait fallbackTid false false false false [] [] []
    else match normalizeMonoTy krate ty (fuel - 1) with
    | .DynTrait (some _) .. => llbcNominalTyKey krate ptrSize ty (fuel - 1)
    | .Pattern b _ => llbcTailDynTraitKey krate ptrSize b fallbackTid (fuel - 1)
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | some td =>
        match td.ptrMetadata with
        | .VTable vtId =>
          match (getTypeDecl? krate vtId).bind (·.vtableTraitId) with
          | some tid => .dynTrait tid false false false false [] [] []
          | none =>
            match td.kind with
            | .Struct fs =>
              match fs.getLast? with
              | some last => llbcTailDynTraitKey krate ptrSize (substTy ref.generics last.ty) fallbackTid (fuel - 1)
              | none => .dynTrait fallbackTid false false false false [] [] []
            | .Opaque =>
              if td.isUnsafeWrapper then
                match (effectiveTypeDeclGenerics td ref.generics).types[0]? with
                | some inner => llbcTailDynTraitKey krate ptrSize inner fallbackTid (fuel - 1)
                | none => .dynTrait fallbackTid false false false false [] [] []
              else .dynTrait fallbackTid false false false false [] [] []
            | _ => .dynTrait fallbackTid false false false false [] [] []
        | .None | .Length => .dynTrait fallbackTid false false false false [] [] []
        | .InheritFrom inner =>
          llbcTailDynTraitKey krate ptrSize (substTy ref.generics inner) fallbackTid (fuel - 1)
      | none => .dynTrait fallbackTid false false false false [] [] []
    | _ => .dynTrait fallbackTid false false false false [] [] []

  private partial def llbcPtrMetadataNominalKey (krate : Crate) (ptrSize : Nat)
      (mk : PointerMetaKind) (pointee : Ty) (pointeeKey : NominalTyKey)
      (fuel : Nat := 32) : NominalTyKey :=
    match mk with
    | .None =>
      match llbcUnitTupleDeclId? krate with
      | some uid => .adt uid [] []
      | none => .ptrMetadata pointeeKey
    | .ElementCount =>
      .int { signed := .Unsigned, size := ⟨ptrSize⟩ } true
    | .VTablePointer tn =>
      .dynMetadata (llbcTailDynTraitKey krate ptrSize pointee tn.1.raw.toNat fuel)

  private partial def llbcFnDefKey (krate : Crate) (ptrSize : Nat) (fp : FnPtr)
      (fuel : Nat := 48) : FnDefKey :=
    if fuel == 0 then .generic
    else
      match fp.generics.constGenerics.mapM constIntVal? with
      | none => .generic
      | some cs =>
        let tks := fp.generics.types.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
        match fp.kind with
        | .Fun fid => .fun fid tks cs
        | .Trait tr mid =>
          let tid := tr.traitDeclId
          let selfKey? : Option NominalTyKey := match tr.traitGenerics.types[0]? with
            | some sp => some (llbcNominalTyKey krate ptrSize sp (fuel - 1))
            | none =>
              let trExp := expandConcreteTraitRef krate tr
              match trExp.kind with
              | .TraitImpl iref =>
                (getTraitImpl? krate iref.id).bind fun timpl =>
                  timpl.implTypeArgs[0]?.map fun sp =>
                    llbcNominalTyKey krate ptrSize (substTy iref.generics sp) (fuel - 1)
              | .BuiltinOrAuto _ _ _ _ =>
                match trExp.traitGenerics.types[0]? with
                | some sp => some (llbcNominalTyKey krate ptrSize sp (fuel - 1))
                | none => none
              | .Dyn | .ItemClause _ _ _ _ | .ParentClause _ _ =>
                match llbcTraitArgWithSelf? krate ptrSize tr (fuel - 1) with
                | .ok (some (.dyn _ _ _, sk?)) => sk?
                | _ => none
              | _ => none
          .trait tid mid selfKey? tks cs
        | .Builtin _ => .generic

  /-- Compute the nominal type key of a concrete LLBC `Ty` (`Phase 2`), matching
      `Poly/Monomorphize.lean:evalNominalTyKey?` bit-for-bit. -/
  partial def llbcNominalTyKey (krate : Crate) (ptrSize : Nat) (ty : Ty)
      (fuel : Nat := 48) : NominalTyKey :=
    if fuel == 0 then .unknown
    else match normalizeMonoTy krate ty (fuel - 1) with
    | .Scalar (.Integer it) =>
      .int (it.toMini ptrSize) (it matches .Signed .Isize | .Unsigned .Usize)
    | .Scalar .Bool => .bool
    | .Scalar .Char => .char
    | .Scalar (.Float f) => .unsupported s!"out-of-scope: float: {f}"
    | .Never => .never
    | .Ref p k =>
      if let some vtTid := vtablePointeeTraitId? krate p then
        .vtablePtr vtTid
      else
        .ref k.toMini (llbcNominalTyKey krate ptrSize p (fuel - 1))
    | .RawPtr p k =>
      if let some vtTid := vtablePointeeTraitId? krate p then
        .vtablePtr vtTid
      else
        .rawPtr k.toMini (llbcNominalTyKey krate ptrSize p (fuel - 1))
    | .FnDef fp =>
      match fp.kind with
      | .Builtin _ => .fnDef .generic
      | _ => .fnDef (llbcFnDefKey krate ptrSize fp (fuel - 1))
    | .FnPtr abi recvTy? isVariadic inputs output? boundRegions =>
      if isVariadic then
        .unsupported "out-of-scope: c-variadic: C-variadic function pointer"
      else if abi == "Rust" || abi == "C" ||
          (abi == "RustCall" && isFnTraitVTableFnPtr krate recvTy?) then
        let inKeys := inputs.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
        let outKey? := output?.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
        .fnPtr abi inKeys outKey? boundRegions
      else
        .unsupported s!"out-of-scope: abi: unsupported function pointer ABI `{abi}`"
    | .Array e l =>
      match constIntVal? l with
      | some n => .array (llbcNominalTyKey krate ptrSize e (fuel - 1)) n
      | none => .unknown
    | .Slice e => .slice (llbcNominalTyKey krate ptrSize e (fuel - 1))
    | .Pattern b pat =>
      match computePrimPattern ptrSize b pat with
      | .ok pp =>
        match pp, normalizeMonoTy krate b (fuel - 1) with
        | some .PatternedPtrNonNull, .RawPtr pt _ =>
          if (vtablePointeeTraitId? krate pt).isSome then
            .pattern (llbcNominalTyKey krate ptrSize b (fuel - 1)) pp
          else
            .nonNull (llbcNominalTyKey krate ptrSize pt (fuel - 1))
        | _, _ => .pattern (llbcNominalTyKey krate ptrSize b (fuel - 1)) pp
      | .error msg => .unsupported msg
    | .PtrMetadata p =>
      let pKey := llbcNominalTyKey krate ptrSize p (fuel - 1)
      match llbcMetaKindOpt krate p (fuel - 1) with
      | some mk => llbcPtrMetadataNominalKey krate ptrSize mk p pKey (fuel - 1)
      | none => .ptrMetadata pKey
    | .DynTrait none _ _ _ =>
      .unsupported "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .DynTrait (some tid) assocs clauseTids assocTraitArgs =>
      let (isFreeze, rawUnpin, rawUnsafeUnpin) := dynTraitMarkers krate clauseTids
      let isPointeeUnpin := rawUnpin && rawUnsafeUnpin
      let autoTraitIds := sortDedupNats clauseTids
      let nomAssocs := assocs.map fun (trTid, aid, sp, pty?) =>
        (trTid, aid, sp, pty?.map (llbcNominalTyKey krate ptrSize · (fuel - 1)))
      let nomTraitArgs := normDynAssocArgKeys <| (List.range assocs.length).map fun i =>
        (assocTraitArgs.getD i none).bind fun (ts, cs) =>
          llbcDynTraitArgKey? krate ptrSize ts cs (fuel - 1)
      .dynTrait tid isFreeze isPointeeUnpin rawUnpin rawUnsafeUnpin autoTraitIds nomAssocs nomTraitArgs
    | .Error msg => .unsupported s!"type error: {msg}"
    | .Adt ref =>
      if ref.builtin == some .Str then .str
      else
        let td? := getTypeDecl? krate ref.id
        let effGen := match td? with
          | some td => effectiveTypeDeclGenerics td ref.generics
          | none => ref.generics
        if ref.builtin == some .Box || (td?.map TypeDecl.isBox |>.getD false) then
          match effGen.types.head? with
          | some pt =>
            let allocKey? : Option NominalTyKey := match effGen.types[1]? with
              | some allocTy =>
                let isStdGlobal : Bool := match normalizeMonoTy krate allocTy (fuel - 1) with
                  | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
                  | _ => false
                if isStdGlobal == true then none else some (llbcNominalTyKey krate ptrSize allocTy (fuel - 1))
              | none => none
            .box (llbcNominalTyKey krate ptrSize pt (fuel - 1)) allocKey?
          | none => .unknown
        else if (td?.map TypeDecl.isNonNull |>.getD false) then
          match effGen.types.head? with
          | some pt => .nonNull (llbcNominalTyKey krate ptrSize pt (fuel - 1))
          | none => .unsupported "NonNull missing type arg"
        else if (td?.map TypeDecl.isDynMetadata |>.getD false) then
          match effGen.types.head? with
          | some pt => .dynMetadata (llbcNominalTyKey krate ptrSize pt (fuel - 1))
          | none => .unsupported "DynMetadata missing type arg"
        else match td?.map TypeDecl.kind with
        | some (.Alias inner) =>
          llbcNominalTyKey krate ptrSize (substTy ref.generics inner) (fuel - 1)
        | _ =>
          match ref.generics.constGenerics.mapM constIntVal? with
          | some cs => .adt ref.id (ref.generics.types.map (llbcNominalTyKey krate ptrSize · (fuel - 1))) cs
          | none => .unknown
    | _ => .unknown

  private partial def llbcDynTraitArgKey? (krate : Crate) (ptrSize : Nat)
      (tys : List Ty) (cs : List ConstExpr) (fuel : Nat := 48) : Option DynTraitArgKey :=
    if fuel == 0 then none
    else
      let tks := tys.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
      if tks.all NominalTyKey.isConcrete then
        (cs.mapM constIntVal?).map fun cks => (tks, cks)
      else none

  private partial def llbcTraitArgWithSelf? (krate : Crate) (ptrSize : Nat) (tr : TraitRef)
      (fuel : Nat := 48) : Except String (Option (TraitArgKey × Option NominalTyKey)) := do
    if fuel == 0 then throw "llbcTraitArgKey? fuel exhausted"
    let trExp := expandConcreteTraitRef krate tr
    let tid := trExp.traitDeclId
    if isLayoutIrrelevantMarkerTrait krate tid && !(trExp.kind matches .TraitImpl _) then
      return none
    match trExp.kind with
    | .TraitImpl iref =>
      if let some timpl := getTraitImpl? krate iref.id then
        if timpl.isNegative then
          throw s!"cannot use negative TraitImpl `{timpl.itemMeta.name}` (#{iref.id}) as a positive trait witness"
      if isLayoutIrrelevantMarkerTrait krate tid then
        return none
      let tyKeys := iref.generics.types.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
      let consts ← iref.generics.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => Except.ok v
        | none => Except.error "non-integer const arg"
      let trKeys ← iref.generics.traitRefs.mapM (llbcTraitArgKey? krate ptrSize · (fuel - 1))
      return some (.impl iref.id tyKeys consts (normTraitArgKeys trKeys), none)
    | .Clause v =>
      throw s!"cannot lower non-monomorphic TraitClause {repr v}"
    | .BuiltinOrAuto isNoop _ assocTypes _ =>
      if isNoop || isLayoutIrrelevantMarkerTrait krate tid then return none
      let mut assocKeys : List (Nat × NominalTyKey) :=
        assocTypes.map fun (aid, pty) => (aid, llbcNominalTyKey krate ptrSize pty (fuel - 1))
      let langItem? := (getTraitDecl? krate tid).bind (·.itemMeta.langItem)
      if assocKeys.isEmpty then
        if let some selfTy := trExp.traitGenerics.types[0]? then
          if langItem? == some "DiscriminantKind" then
            if let some it := llbcDiscriminantIntegerTy? krate selfTy (fuel - 1) then
              assocKeys := (0, .int (it.toMini ptrSize) (it matches .Signed .Isize | .Unsigned .Usize)) :: assocKeys
          else if langItem? == some "PointeeTrait" then
            if let some mk := llbcMetaKindOpt krate selfTy (fuel - 1) then
              let pKey := llbcNominalTyKey krate ptrSize selfTy (fuel - 1)
              assocKeys := (0, llbcPtrMetadataNominalKey krate ptrSize mk selfTy pKey (fuel - 1)) :: assocKeys
      return some (.builtin tid assocKeys, none)
    | .SelfId =>
      return some (.builtin tid [], none)
    | .Dyn =>
      let nonSelfArgKey? := llbcDynTraitArgKey? krate ptrSize
        (trExp.traitGenerics.types.drop 1) trExp.traitGenerics.constGenerics (fuel - 1)
      let selfKey? := trExp.traitGenerics.types[0]?.map (llbcNominalTyKey krate ptrSize · (fuel - 1))
      return some (.dyn tid [] nonSelfArgKey?, selfKey?)
    | .ItemClause base assocId cid _ =>
      let base? ← llbcTraitArgWithSelf? krate ptrSize base (fuel - 1)
      match base? with
      | some (.impl implId .., _) =>
        throw s!"unsupported ItemClause (missing type_clause {cid} on TraitImpl #{implId})"
      | some (.builtin _ _, _) =>
        return some (.builtin tid [], none)
      | some (.dyn baseTid superPath baseNonSelfArgKey?, selfKey?) =>
        let nonSelfArgKey? := llbcDynTraitArgKey? krate ptrSize
          (trExp.traitGenerics.types.drop 1) trExp.traitGenerics.constGenerics (fuel - 1)
        let itemSelfKey? : Option NominalTyKey := match trExp.traitGenerics.types[0]? with
          | some sp => some (llbcNominalTyKey krate ptrSize sp (fuel - 1))
          | none =>
            match selfKey? with
            | some (.dynTrait _ _ _ _ _ _ assocs assocTraitArgs) =>
              lookupDynAssocKey? assocs assocTraitArgs baseTid assocId superPath baseNonSelfArgKey?
            | _ => none
        match itemSelfKey? with
        | some sk@(.dynTrait ..) => return some (.dyn tid [] nonSelfArgKey?, some sk)
        | _ => return none
      | none => return none
    | .ParentClause base cid =>
      let base? ← llbcTraitArgWithSelf? krate ptrSize base (fuel - 1)
      match base? with
      | some (.impl implId .., _) =>
        throw s!"unsupported ParentClause (missing implied_trait_ref {cid} on TraitImpl #{implId})"
      | some (.builtin _ _, _) =>
        return some (.builtin tid [], none)
      | some (.dyn baseTid superPath _, selfKey?) =>
        let nonSelfArgKey? := llbcDynTraitArgKey? krate ptrSize
          (trExp.traitGenerics.types.drop 1) trExp.traitGenerics.constGenerics (fuel - 1)
        let isSelfSuper := isTraitSelfSuperClause krate baseTid cid
        if isSelfSuper then
          return some (.dyn tid (superPath ++ [cid]) nonSelfArgKey?, selfKey?)
        else
          let nextSelfKey? := match trExp.traitGenerics.types[0]? with
            | some sp => some (llbcNominalTyKey krate ptrSize sp (fuel - 1))
            | none => selfKey?
          match nextSelfKey? with
          | some sk@(.dynTrait ..) => return some (.dyn tid [] nonSelfArgKey?, some sk)
          | _ => return none
      | none => return none
    | .Unknown msg => throw s!"unsupported TraitRef: {msg}"

  partial def llbcTraitArgKey? (krate : Crate) (ptrSize : Nat) (tr : TraitRef)
      (fuel : Nat := 48) : Except String (Option TraitArgKey) := do
    if fuel == 0 then throw "llbcTraitArgKey? fuel exhausted"
    return (← llbcTraitArgWithSelf? krate ptrSize tr (fuel - 1)).map Prod.fst

  /-- Resolve `<selfTy as core::marker::DiscriminantKind>::Discriminant` as an `LLBC.IntegerTy`,
      returning `none` when `selfTy` is non-monomorphic, opaque, coroutine, or an error (`C1-1`, `C3-M2`). -/
  private partial def llbcDiscriminantIntegerTy? (krate : Crate) (selfTy : Ty)
      (fuel : Nat := 16) : Option IntegerTy :=
    if fuel == 0 then none
    else match normalizeMonoTy krate selfTy (fuel - 1) with
    | .Scalar _ | .Never | .Array _ _ | .Slice _ | .Ref _ _ | .RawPtr _ _
    | .FnDef _ | .FnPtr .. | .DynTrait _ _ _ _ | .PtrMetadata _ =>
      some (.Unsigned .U8)
    | .Pattern base _ => llbcDiscriminantIntegerTy? krate base (fuel - 1)
    | .Adt ref =>
      if ref.builtin == some .Str || ref.builtin == some .Box ||
         (match ref.builtin with | some (.Tuple _) => true | _ => false) then
        some (.Unsigned .U8)
      else match getTypeDecl? krate ref.id with
      | none => none
      | some td =>
        if td.isBox || td.isNonNull || td.isDynMetadata || td.isPhantomData ||
           td.isPhantomPinned || td.isUnsafeWrapper then
          some (.Unsigned .U8)
        else if td.isCoroutine then
          none
        else match td.kind with
        | .Enum [] => some (.Signed .Isize)
        | .Enum (v :: _) => some v.discriminant.ty
        | .Struct _ | .Union _ => some (.Unsigned .U8)
        | .Alias inner => llbcDiscriminantIntegerTy? krate (substTy ref.generics inner) (fuel - 1)
        | .Opaque | .Error _ => none
    | .TypeVar _ | .TraitType _ _ _ | .Error _ => none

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
          if assocId == 0 then
            let langItem? := (getTraitDecl? krate tr.traitDeclId).bind (·.itemMeta.langItem)
            if langItem? == some "PointeeTrait" then
              match tr.traitGenerics.types.head? with
              | some selfTy => .PtrMetadata (normalizeMonoTy krate selfTy (fuel - 1))
              | none => ty
            else if langItem? == some "DiscriminantKind" then
              match tr.traitGenerics.types.head? with
              | some selfTy =>
                match llbcDiscriminantIntegerTy? krate selfTy (fuel - 1) with
                | some it => .Scalar (.Integer it)
                | none => ty
              | none => ty
            else ty
          else ty
      | .Dyn | .ParentClause _ _ | .ItemClause _ _ _ _ =>
        if isDynTraitRefChain krate tr fuel then
          let sp := extractDynSuperPath krate tr fuel
          match tr.traitGenerics.types.head? with
          | some selfTy =>
            match normalizeMonoTy krate selfTy (fuel - 1) with
            | .DynTrait _ assocs _ aargs =>
              let ptrSz := kratePtrSize krate
              let qArgKey? := llbcDynTraitArgKey? krate ptrSz
                (tr.traitGenerics.types.drop 1) tr.traitGenerics.constGenerics (fuel - 1)
              let argKeys := aargs.map fun p? => p?.bind fun (ts, ks) =>
                llbcDynTraitArgKey? krate ptrSz ts ks (fuel - 1)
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
    | .FnPtr abi r v ins out? br =>
      .FnPtr abi (r.map (normalizeMonoTy krate · (fuel - 1))) v
        (ins.map (normalizeMonoTy krate · (fuel - 1)))
        (out?.map (normalizeMonoTy krate · (fuel - 1))) br
    | other => other
end

/-- Resolve `<selfTy as core::marker::DiscriminantKind>::Discriminant` as a `MiniRust.IntType` (`C1-1`, `C3-M2`).
    Matches `rustc`'s `Ty::discriminant_ty`:
    - `Enum` with 0 variants (`enum Empty {}`): `isize`
    - `Enum` with ≥ 1 variants: `v.discriminant.ty`
    - All other concrete non-opaque/non-coroutine types (including `!` / `Ty.Never`): `u8`. -/
def monoDiscriminantIntTy? (krate : Crate) (ti : TargetInfo) (selfTy : Ty)
    (fuel : Nat := 32) : Except String IntType := do
  match llbcDiscriminantIntegerTy? krate selfTy fuel with
  | some it => return it.toMini ti.ptrSize
  | none =>
    match normalizeMonoTy krate selfTy fuel with
    | .Adt ref =>
      match getTypeDecl? krate ref.id with
      | none => throw s!"missing TypeDecl #{ref.id}"
      | some td =>
        if td.isCoroutine then
          throw s!"cannot lower opaque TypeDecl `{td.itemMeta.name}`"
        else match td.kind with
        | .Opaque => throw s!"cannot lower opaque TypeDecl `{td.itemMeta.name}`"
        | .Error _ => throw s!"cannot lower error TypeDecl `{td.itemMeta.name}`"
        | _ => throw "non-monomorphic self type for DiscriminantKind"
    | _ => throw "non-monomorphic self type for DiscriminantKind"

/-! ## Raw Layout Lookup & Monomorphic Lowering -/

private def sameConstArg (a b : ConstExpr) : Bool :=
  match constIntVal? a, constIntVal? b with
  | some x, some y => x == y
  | _, _ => a == b

private def sameConstArgs : List ConstExpr → List ConstExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => sameConstArg a b && sameConstArgs as bs
  | _, _ => false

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
        let expandBuiltinAssocs (r : TraitRef) (assocs : List (AssocTypeId × Ty)) : List (AssocTypeId × Ty) :=
          if assocs.any (·.1 == 0) then assocs
          else
            let lang? := (getTraitDecl? krate r.traitDeclId).bind (·.itemMeta.langItem)
            match r.traitGenerics.types.head? with
            | some selfTy =>
              if lang? == some "PointeeTrait" then (0, .PtrMetadata selfTy) :: assocs
              else if lang? == some "DiscriminantKind" then
                match llbcDiscriminantIntegerTy? krate selfTy with
                | some it => (0, .Scalar (.Integer it)) :: assocs
                | none => assocs
              else assocs
            | none => assocs
        let eas1 := expandBuiltinAssocs r1 as1
        let eas2 := expandBuiltinAssocs r2 as2
        eas1.length == eas2.length &&
        (eas1.zip eas2).all fun ((id1, t1), (id2, t2)) =>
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
      | .FnPtr a1 r1 v1 in1 out1 br1, .FnPtr a2 r2 v2 in2 out2 br2 =>
        a1 == a2 && v1 == v2 && br1 == br2 &&
        (match r1, r2 with
          | none, none => true
          | some x, some y => sameMonoTy krate x y (fuel - 1)
          | _, _ => false) &&
        sameMonoTyList krate in1 in2 (fuel - 1) &&
        (match out1, out2 with
          | none, none => true
          | some x, some y => sameMonoTy krate x y (fuel - 1)
          | _, _ => false)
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
    | [] => td.concretePolyInvariantLayout? krate triple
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

private def emptyCellsStrategy : LayoutStrategy → UnsafeCellStrategy
  | .Sized _ _ => .Sized []
  | .Slice _ _ => .Slice []
  | .Tuple _ tail => .Tuple [] (emptyCellsStrategy tail)
  | .TraitObject _ => .TraitObject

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

private def discWitnessDataChunks (d : Discriminator) (fuel : Nat := 32) : List (Offset × Size) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match d with
    | .Known _ | .Invalid => []
    | .Branch off vty fb ⟨children⟩ =>
      (off, vty.size) :: discWitnessDataChunks fb fuel' ++
        (children.foldl (fun acc (_, sub) => acc ++ discWitnessDataChunks sub fuel') [])
termination_by structural fuel

private def witnessTyDataChunks (ptrBytes : Nat) (ty : MiniRust.Ty) (fuel : Nat := 32) :
    List (Offset × Size) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match ty with
    | .Int it =>
      if it.size.raw > 0 then [(Size.ZERO, it.size)] else []
    | .Bool =>
      [(Size.ZERO, Size.fromBytesConst 1)]
    | .Ptr pt =>
      match tySizeBytes? ptrBytes (.Ptr pt) with
      | some sz => if sz > 0 then [(Size.ZERO, ⟨sz.toNat⟩)] else []
      | none => []
    | .PatternedPrim base _ =>
      witnessTyDataChunks ptrBytes base fuel'
    | .Tuple fields _ none =>
      normalizeCellIntervals (fields.foldl (fun acc (off, fty) =>
        acc ++ (witnessTyDataChunks ptrBytes fty fuel').map (fun (o, s) => (⟨off.raw + o.raw⟩, s))) [])
    | .Tuple _ _ (some _) | .Slice _ | .TraitObject _ => []
    | .Array elem count =>
      if count ≤ 0 then []
      else
        let ec := witnessTyDataChunks ptrBytes elem fuel'
        let esz := ((tySizeBytes? ptrBytes elem).getD 0).toNat
        if esz == 0 || ec.isEmpty then []
        else if ec == [(Size.ZERO, ⟨esz⟩)] then [(Size.ZERO, ⟨esz * count.toNat⟩)]
        else
          normalizeCellIntervals ((List.range count.toNat).foldl (fun acc i =>
            acc ++ ec.map (fun (o, s) => (⟨i * esz + o.raw⟩, s))) [])
    | .Union _ chunks _ _ =>
      normalizeCellIntervals chunks
    | .Enum ⟨vEntries⟩ _ disc _ _ =>
      let varTaggerChunks (v : Variant) : List (Offset × Size) :=
        v.tagger.entries.map fun (off, (ity, _)) => (off, ity.size)
      match disc with
      | .Invalid =>
        normalizeCellIntervals (vEntries.foldl (fun acc (_, v) =>
          acc ++ witnessTyDataChunks ptrBytes v.ty fuel' ++ varTaggerChunks v) [])
      | .Known d =>
        match vEntries.find? (fun p => p.1 == d) with
        | some (_, v) =>
          normalizeCellIntervals (witnessTyDataChunks ptrBytes v.ty fuel' ++ varTaggerChunks v)
        | none => []
      | .Branch .. =>
        normalizeCellIntervals (discWitnessDataChunks disc ++ vEntries.foldl (fun acc (_, v) =>
          acc ++ witnessTyDataChunks ptrBytes v.ty fuel' ++ varTaggerChunks v) [])
termination_by structural fuel

private def tagFrontierPointeeErr (res : Except String (PointeeInfo × Bool)) :
    Except String (PointeeInfo × Bool) :=
  match res with
  | .ok v => .ok v
  | .error msg =>
    if msg.startsWith "missing layout for " || msg.startsWith "missing layout for cells of " then
      .error s!"frontier pointee: {msg}"
    else
      .error msg

def placeholderTyForLayout : LayoutStrategy → MiniRust.Ty
  | .Sized sz al => .Tuple [] { «end» := sz, align := al, packed_align := none } none
  | .Slice sz al =>
    .Slice (.Tuple [] { «end» := sz, align := al, packed_align := none } none)
  | .TraitObject tn => .TraitObject tn
  | .Tuple head tail => .Tuple [] head (some (placeholderTyForLayout tail))

/-- Expected non-malformed reasons a `TypeDecl` instantiation cannot be lowered into a full
    `MiniRust.Ty` (unsupported MiniRust primitives, opaque/excluded external declarations,
    non-constant array lengths, or unmonomorphized field layouts). Malformed layout data
    (e.g. missing field offsets, invalid alignments, bad discriminators) is NOT skippable. -/
def isSkippableMonoErr (msg : String) : Bool :=
  msg.startsWith "unsupported float" ||
  msg.startsWith "cannot lower opaque TypeDecl" ||
  msg.startsWith "cannot lower error TypeDecl" ||
  msg.startsWith "missing TypeDecl" ||
  msg.startsWith "missing vtable trait for TypeDecl" ||
  msg.startsWith "non-constant array len" ||
  msg.startsWith "missing layout for " ||
  msg.startsWith "unsized opaque non-struct " ||
  msg.startsWith "cannot lower non-monomorphic Ty" ||
  msg.startsWith "non-monomorphic self type for DiscriminantKind" ||
  msg.startsWith "cannot lower non-monomorphic TraitClause" ||
  msg.startsWith "cannot compute mono layout for " ||
  msg.startsWith "cannot compute unsafe_cells for " ||
  msg.startsWith "non-integer const arg" ||
  msg.startsWith "out-of-scope: custom-box-allocator:" ||
  msg.startsWith "out-of-scope: complex-marker-impl:" ||
  msg.startsWith "out-of-scope: abi:" ||
  msg.startsWith "out-of-scope: c-variadic:" ||
  msg.startsWith "out-of-scope: dyn-auto-trait:" ||
  msg.startsWith "out-of-scope: simd:" ||
  msg.startsWith "out-of-scope: pattern:"

/-- Match a `TraitDeclId` against a marker trait's lang item. -/
def isMarkerTraitId (krate : Crate) (tid : TraitDeclId) (langName : String)
    (_coreName : String := "") (_stdName : String := "") : Bool :=
  match getTraitDecl? krate tid with
  | some td => td.itemMeta.langItem == some langName
  | none => false

/-- Check whether a monomorphic LLBC `Ty` is `Sized` (`some true`), unsized (`some false`),
    or unknown (`none`). -/
partial def isMonoTySized? (krate : Crate) (ty : Ty) (fuel : Nat := 32) : Option Bool :=
  if fuel == 0 then none
  else match normalizeMonoTy krate ty with
  | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr ..
  | .Never | .PtrMetadata _ => some true
  | .Slice _ | .DynTrait _ _ _ _ => some false
  | .Pattern b _ => isMonoTySized? krate b (fuel - 1)
  | .Adt ref =>
    if ref.builtin == some .Str then some false
    else if ref.builtin == some .Box then some true
    else match getTypeDecl? krate ref.id with
      | none => none
      | some td =>
        if td.isBox || td.isNonNull || td.isDynMetadata || td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc then some true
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
              match (effectiveTypeDeclGenerics td ref.generics).types.head? with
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
    | .FnPtr .. | .FnDef _ | .Ref _ _ | .DynTrait _ _ _ _ | .TraitType _ _ _ | .Error _ => true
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
    | .TraitType _ _ _ | .DynTrait _ _ _ _ | .FnPtr .. | .Error _ => .unknown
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
      | .FnPtr _ ret? _ ins out? _ =>
        (match ret? with | some r => llbcTyMentionsTypeVar vid r fuel' | none => false) ||
        llbcTyListMentionsTypeVar vid ins fuel' ||
        (match out? with | some o => llbcTyMentionsTypeVar vid o fuel' | none => false)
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
      | .TypeVar _ | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr ..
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
      (fuel : Nat := 64) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .TypeVar v => v.depth == 0 && v.id == vid
      | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr ..
      | .Never | .DynTrait _ _ _ _ | .PtrMetadata _ => false
      | .Array e len =>
        (includeZeroArray || constIntVal? len != some 0) &&
          llbcTyUsesTypeVarByValue krate vid e fuel' includeZeroArray
      | .Slice e | .Pattern e _ =>
        llbcTyUsesTypeVarByValue krate vid e fuel' includeZeroArray
      | .TraitType _ _ _ | .Error _ => true
      | .Adt ref =>
        if ref.builtin == some .Str then false
        else if ref.builtin == some .Box then
          match ref.generics.types[1]? with
          | some allocTy => llbcTyUsesTypeVarByValue krate vid allocTy fuel' includeZeroArray
          | none => false
        else if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
          llbcTyListUsesTypeVarByValue krate vid ref.generics.types fuel' includeZeroArray
        else match getTypeDecl? krate ref.id with
        | none => true
        | some td =>
          llbcTyArgListUsesByValue krate td vid ref.generics.types 0 fuel' includeZeroArray ||
          (llbcAdtMayProjectTypeArgs krate td fuel' &&
            (llbcTyListMentionsTypeVar vid ref.generics.types fuel' ||
             llbcTraitRefListMentionsTypeVar vid ref.generics.traitRefs fuel'))
  termination_by structural fuel

  private def llbcTyListUsesTypeVarByValue (krate : Crate) (vid : Nat)
      (ts : List Ty) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ts with
      | [] => false
      | t :: rest =>
        llbcTyUsesTypeVarByValue krate vid t fuel' includeZeroArray ||
        llbcTyListUsesTypeVarByValue krate vid rest fuel' includeZeroArray
  termination_by structural fuel

  private def llbcTyArgListUsesByValue (krate : Crate) (td : TypeDecl) (vid : Nat)
      (tArgs : List Ty) (argIdx : Nat) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (llbcAdtUsesTypeVarByValue krate td argIdx fuel' includeZeroArray &&
          llbcTyUsesTypeVarByValue krate vid t fuel' includeZeroArray) ||
        llbcTyArgListUsesByValue krate td vid rest (argIdx + 1) fuel' includeZeroArray
  termination_by structural fuel

  private def llbcFieldListUsesTypeVarByValue (krate : Crate) (vid : Nat)
      (fs : List FieldDecl) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match fs with
      | [] => false
      | f :: rest =>
        llbcTyUsesTypeVarByValue krate vid f.ty fuel' includeZeroArray ||
        llbcFieldListUsesTypeVarByValue krate vid rest fuel' includeZeroArray
  termination_by structural fuel

  private def llbcVariantListUsesTypeVarByValue (krate : Crate) (vid : Nat)
      (vs : List VariantDecl) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | v :: rest =>
        llbcFieldListUsesTypeVarByValue krate vid v.fields fuel' includeZeroArray ||
        llbcVariantListUsesTypeVarByValue krate vid rest fuel' includeZeroArray
  termination_by structural fuel

  def llbcAdtUsesTypeVarByValue (krate : Crate) (td : TypeDecl) (paramIdx : Nat)
      (fuel : Nat := 64) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if td.isBox then paramIdx == 1
      else if td.isNonNull || td.isDynMetadata || td.isPhantomData then false
      else if td.isUnsafeWrapper then paramIdx == 0
      else match td.kind with
      | .Struct fs | .Union fs => llbcFieldListUsesTypeVarByValue krate paramIdx fs fuel' includeZeroArray
      | .Enum vs => llbcVariantListUsesTypeVarByValue krate paramIdx vs fuel' includeZeroArray
      | .Alias inner => llbcTyUsesTypeVarByValue krate paramIdx inner fuel' includeZeroArray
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

private def computePolyMarkerRuleFromImpls (krate : Crate) (td : TypeDecl)
    (customImpls : List TraitImpl) (langName : String) : PolyUnpinRule := Id.run do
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
        if isMarkerTraitId krate cl.id "Destruct" ||
            isMarkerTraitId krate cl.id "PointeeSized" ||
            isMarkerTraitId krate cl.id "MetaSized" then
          pure ()
        else if isMarkerTraitId krate cl.id "Sized" then
          match cl.generics.types with
          | [.TypeVar v] =>
            if !v.isFree && v.depth == 0 then sizedVars := v.id :: sizedVars
            else return .Unknown
          | _ => return .Unknown
        else if isMarkerTraitId krate cl.id langName then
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

private instance : Inhabited PolyUnpinRule := ⟨.Structural⟩

private def mergeInhabDepsFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel' + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeInhabDepsFuel fuel' xs (y :: ys)
    else if y < x then y :: mergeInhabDepsFuel fuel' (x :: xs) ys
    else x :: mergeInhabDepsFuel fuel' xs ys

private def mergeInhabDeps (xs ys : List Nat) : List Nat :=
  mergeInhabDepsFuel (xs.length + ys.length) xs ys

private def andInhabRes (a b : Option Bool × List Nat) : Option Bool × List Nat :=
  if (a.1 == some false && a.2.isEmpty) || (b.1 == some false && b.2.isEmpty) then
    (some false, [])
  else if a.1 == some false && b.1 == some false then
    (some false, mergeInhabDeps a.2 b.2)
  else if a.1 == some false then
    (some false, a.2)
  else if b.1 == some false then
    (some false, b.2)
  else if a.1.isNone || b.1.isNone then
    (none, [])
  else
    (some true, mergeInhabDeps a.2 b.2)

private def orInhabRes (a b : Option Bool × List Nat) : Option Bool × List Nat :=
  if (a.1 == some true && a.2.isEmpty) || (b.1 == some true && b.2.isEmpty) then
    (some true, [])
  else if a.1 == some true && b.1 == some true then
    (some true, mergeInhabDeps a.2 b.2)
  else if a.1 == some true then
    (some true, a.2)
  else if b.1 == some true then
    (some true, b.2)
  else if a.1.isNone || b.1.isNone then
    (none, [])
  else
    (some false, mergeInhabDeps a.2 b.2)

private abbrev InhabMemoMap :=
  Std.HashMap TypeDeclId (List (List Ty × List ConstExpr × List TraitRef × Option Bool × List Nat))

private def staticTailAlign : LayoutStrategy → Nat
  | .Sized _ al => al.bytes.toNat
  | .Slice _ al => al.bytes.toNat
  | .Tuple head tail =>
    let ta := staticTailAlign tail
    let capped := match head.packed_align with
      | some p => min ta p.bytes.toNat
      | none => ta
    max head.align.bytes.toNat capped
  | .TraitObject _ => 1

mutual
  /-- Compute the `PolyUnpinRule` for `core::marker::Unpin` on `td` from its concrete
      `markerTraits` and any non-builtin `core::marker::Unpin` (and `Freeze`) `TraitImpl`s targeting `td`. -/
  partial def computePolyUnpinRule (krate : Crate) (td : TypeDecl) : PolyUnpinRule := Id.run do
    if td.isPhantomPinned || td.isUnsafePinned then
      return .Always false
    if td.hasUnconditionalStdUnpin krate || td.isBox || td.isNonNull || td.isDynMetadata || td.isGlobalAlloc || td.isRealStdJoinHandle krate then
      return .Always true
    if td.isPhantomData then
      if td.generics.numTypes > 0 then
        return .IfTypeVars [0] [] false
      if !td.hasNonLtParams && td.generics.numRegions == 0 then
        if let some mt := td.markerTraits then
          return .Always mt.isUnpin
      match monoMarkerTraits? krate (.Adt { id := td.id, generics := { types := [], constGenerics := [], traitRefs := [] } }) with
      | .ok s => return if s.unpinExact then .Always s.unpin else .Unknown
      | .error _ => return .Unknown
    -- If any custom (non-builtin) Freeze impl targets `td` and isn't handled explicitly
    -- (`UnsafeCell`/`UnsafePinned`/`NonZero`), fail closed rather than silently ignoring it (`R21-M1`).
    if !td.isUnsafeWrapper && krate.customFreezeImpls.any (fun ti => !ti.isBuiltin && implTargetsAdt ti td.id) then
      return .Unknown
    -- Only trust Charon's `'static`-evaluated `td.markerTraits` when `td` has NO parameters at all
    -- (including no region parameters, `R9-H1`).
    if !td.hasNonLtParams && td.generics.numRegions == 0 then
      if let some mt := td.markerTraits then
        return .Always mt.isUnpin
    let rule := computePolyMarkerRuleFromImpls krate td krate.customUnpinImpls "Unpin"
    if td.isOpaque && !td.isUnsafeWrapper && rule == .Structural then
      return .Unknown
    return rule

  /-- Compute the `PolyUnpinRule` for `core::marker::UnsafeUnpin` on `td` (RFC 3467 `R28-H1`).
      Does NOT shortcut via Charon's `td.markerTraits`, which omits `UnsafeUnpin`. -/
  partial def computePolyUnsafeUnpinRule (krate : Crate) (td : TypeDecl) : PolyUnpinRule := Id.run do
    if td.isPhantomPinned || td.isUnsafePinned then
      return .Always false
    if td.isPhantomData || td.isStdNonZero ||
        td.isBox || td.isNonNull || td.isDynMetadata || td.isGlobalAlloc || td.isRealStdJoinHandle krate then
      return .Always true
    if !td.isUnsafeWrapper && krate.customFreezeImpls.any (fun ti => !ti.isBuiltin && implTargetsAdt ti td.id) then
      return .Unknown
    let rule := computePolyMarkerRuleFromImpls krate td krate.customUnsafeUnpinImpls "UnsafeUnpin"
    if td.isOpaque && !td.isUnsafeWrapper && rule == .Structural then
      return .Unknown
    return rule

  /-- Compute the `PolyUnpinRule` for `core::marker::Freeze` on `td`. -/
  partial def computePolyFreezeRule (krate : Crate) (td : TypeDecl) : PolyUnpinRule := Id.run do
    if td.isUnsafeWrapper then
      return .Always false
    if td.isBox || td.isNonNull || td.isDynMetadata || td.isGlobalAlloc ||
        td.isStdNonZero || td.isPhantomPinned || td.isPhantomData || td.isRealStdJoinHandle krate then
      return .Always true
    if krate.customFreezeImpls.any (fun ti => !ti.isBuiltin && implTargetsAdt ti td.id) then
      return .Unknown
    if !td.hasNonLtParams && td.generics.numRegions == 0 then
      if let some mt := td.markerTraits then
        return .Always mt.isFreeze
    match td.kind with
    | .Opaque => return .Unknown
    | _ => return .Structural

  /-- True iff `td` is a non-alias, non-error ADT whose custom `Unpin`/`UnsafeUnpin`/`Freeze`
      impls lower to an unsupported `PolyUnpinRule.Unknown` (`R41C-H2`, `R42C-M1`), matching
      `Poly/HasRepr.lean` (allowing `.Unknown` on 0-param `.Opaque` strictly for `unsafeUnpinRule`). -/
  partial def typeDeclHasComplexCustomMarkerImpl (krate : Crate) (td : TypeDecl) : Bool :=
    if td.isPhantomPinned || td.isUnsafePinned then false
    else match td.kind with
    | .Alias _ | .Error _ => false
    | .Opaque =>
      computePolyUnpinRule krate td == .Unknown ||
      computePolyFreezeRule krate td == .Unknown ||
      ((td.hasNonLtParams || td.generics.numRegions > 0) && computePolyUnsafeUnpinRule krate td == .Unknown) ||
      (!td.isUnsafeWrapper && krate.customFreezeImpls.any (fun ti => !ti.isBuiltin && implTargetsAdt ti td.id))
    | .Struct _ | .Enum _ | .Union _ =>
      computePolyUnpinRule krate td == .Unknown ||
      computePolyUnsafeUnpinRule krate td == .Unknown ||
      computePolyFreezeRule krate td == .Unknown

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

  partial def monoMetaKind? (krate : Crate) (ty : Ty) (fuel : Nat := 32)
      (triple : String := "") :
      Except String PointerMetaKind := do
    if fuel == 0 then throw "monoMetaKind? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Slice _ => return .ElementCount
    | .DynTrait (some tid) _ _ _ => return .VTablePointer ⟨⟨UInt32.ofNat tid⟩⟩
    | .DynTrait none _ _ _ => throw "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .Pattern b _ => monoMetaKind? krate b (fuel - 1) triple
    | .Adt ref =>
      if ref.builtin == some .Str then return .ElementCount
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      let isSimdNonStruct :=
        (match td.kind with | .Union _ | .Enum _ => true | _ => false) &&
        (if triple.isEmpty then
          td.layouts.any (·.2.repr.reprAlgo == .Simd) ||
          td.monoLayouts.any (·.2.any (·.2.repr.reprAlgo == .Simd))
        else
          (td.rawReprOptions triple).reprAlgo == .Simd ||
          ((lookupRawLayout krate triple td ref.generics).map (·.repr.reprAlgo == .Simd)).getD false)
      if isSimdNonStruct then
        throw "out-of-scope: simd: #[repr(simd)] types are not modeled"
      match td.ptrMetadata with
      | .None => return .None
      | .Length => return .ElementCount
      | .VTable vtId =>
        match (getTypeDecl? krate vtId).bind (·.vtableTraitId) with
        | some tid => return .VTablePointer ⟨⟨UInt32.ofNat tid⟩⟩
        | none => throw s!"missing vtable trait for TypeDecl #{vtId}"
      | .InheritFrom inner =>
        monoMetaKind? krate (substTy ref.generics inner) (fuel - 1) triple
    | .Scalar (.Float f) => throw s!"unsupported float {f}"
    | .FnPtr abi recvTy? isVariadic .. =>
      checkFnPtrAbi? krate abi recvTy? isVariadic
      return .None
    | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _
    | .Never | .PtrMetadata _ => return .None
    | other => throw s!"cannot lower non-monomorphic Ty {repr other}"

  private partial def witnessFloatSizeAlign? (ti : TargetInfo) (f : String) : Option (Nat × Nat) :=
    let sz? : Option Nat := match f with
      | "F16" => some 2
      | "F32" => some 4
      | "F64" => some 8
      | "F128" => some 16
      | _ => none
    sz?.map fun sz =>
      let al := match ti.primitiveAlignments.find? (fun p => p.1 == .Float f) with
        | some (_, a) => a
        | none => if sz == 8 && ti.ptrSize == 4 then 4 else sz
      (sz, al)

  partial def monoLayoutStrategy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) (allowFloat : Bool := false) :
      Except String LayoutStrategy := do
    if fuel == 0 then throw "monoLayoutStrategy? fuel exhausted"
    let ptrAl ← mkAlign? (ti.scalarAlign (.Integer (.Unsigned .Usize)))
    match normalizeMonoTy krate ty with
    | .Scalar (.Integer it) =>
      let sz := it.byteSize ti.ptrSize
      return .Sized ⟨sz⟩ (← mkAlign? (ti.scalarAlign (.Integer it)))
    | .Scalar .Bool => return .Sized ⟨1⟩ (← mkAlign? (ti.scalarAlign .Bool))
    | .Scalar .Char => return .Sized ⟨4⟩ (← mkAlign? (ti.scalarAlign .Char))
    | .Scalar (.Float f) =>
      if allowFloat then
        match witnessFloatSizeAlign? ti f with
        | some (sz, al) => return .Sized ⟨sz⟩ (← mkAlign? al)
        | none => throw s!"unsupported float {f}"
      else throw s!"unsupported float {f}"
    | .Ref pointee _ | .RawPtr pointee _ =>
      let mk ← monoMetaKind? krate pointee (triple := ti.triple)
      let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
      return .Sized ⟨sz⟩ ptrAl
    | .FnDef _ | .Never => return .Sized Size.ZERO Align.ONE
    | .FnPtr abi recvTy? isVariadic .. =>
      checkFnPtrAbi? krate abi recvTy? isVariadic
      return .Sized ⟨ti.ptrSize⟩ ptrAl
    | .Pattern b pat =>
      let _ ← computePrimPattern ti.ptrSize b pat
      monoLayoutStrategy? krate ti b (fuel - 1) (allowFloat := allowFloat)
    | .PtrMetadata pointee =>
      match ← monoMetaKind? krate pointee (triple := ti.triple) with
      | .None => return .Sized Size.ZERO Align.ONE
      | _ => return .Sized ⟨ti.ptrSize⟩ ptrAl
    | .DynTrait (some tid) _ _ _ => return .TraitObject ⟨⟨UInt32.ofNat tid⟩⟩
    | .DynTrait none _ _ _ => throw "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .Slice elem =>
      let .Sized esz eal ← monoLayoutStrategy? krate ti elem (fuel - 1) (allowFloat := allowFloat)
        | throw "unsized slice element"
      return .Slice esz eal
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array length"
      if n < 0 then throw "negative array length"
      let .Sized esz eal ← monoLayoutStrategy? krate ti elem (fuel - 1) (allowFloat := allowFloat)
        | throw "unsized array element"
      return .Sized ⟨esz.raw * n.toNat⟩ eal
    | .Adt ref =>
      if ref.builtin == some .Str then
        return .Slice ⟨1⟩ Align.ONE
      let td? := getTypeDecl? krate ref.id
      let effGen := match td? with
        | some td => effectiveTypeDeclGenerics td ref.generics
        | none => ref.generics
      if ref.builtin == some .Box then
        if let some pt := effGen.types.head? then
          checkBoxAlloc? krate ti effGen fuel
          let mk ← monoMetaKind? krate pt (triple := ti.triple)
          let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
          return .Sized ⟨sz⟩ ptrAl
      let some td := td? | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        if let some pt := effGen.types.head? then
          checkBoxAlloc? krate ti effGen fuel
          let mk ← monoMetaKind? krate pt (triple := ti.triple)
          let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
          return .Sized ⟨sz⟩ ptrAl
      if td.isNonNull then
        if let some pt := effGen.types.head? then
          let mk ← monoMetaKind? krate pt (triple := ti.triple)
          let sz := match mk with | .None => ti.ptrSize | _ => ti.ptrSize * 2
          return .Sized ⟨sz⟩ ptrAl
      if td.isDynMetadata then
        return .Sized ⟨ti.ptrSize⟩ ptrAl
      if td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc then
        return .Sized Size.ZERO Align.ONE
      let some lay := overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics
        | let isTup := td.itemMeta.isBuiltinTuple || (match ref.builtin with | some (.Tuple _) => true | _ => false)
          match isTup || td.isUnsafeWrapper, td.kind with
          | true, .Struct fs =>
            let mut off : Nat := 0
            let mut maxAl : Nat := 1
            let mut unsizedTail? : Option (Nat × LayoutStrategy) := none
            for (f, idx) in fs.zipIdx do
              let fty := substTy ref.generics f.ty
              match ← monoLayoutStrategy? krate ti fty (fuel - 1) (allowFloat := allowFloat) with
              | .Sized fsz fal =>
                let al := fal.bytes.toNat
                let fOff := if al == 0 then off else ((off + al - 1) / al) * al
                off := fOff + fsz.bytes.toNat
                maxAl := max maxAl al
              | tail =>
                if idx + 1 == fs.length then
                  let tal := staticTailAlign tail
                  let alignedOff := if tal == 0 then off else ((off + tal - 1) / tal) * tal
                  unsizedTail? := some (alignedOff, tail)
                else
                  throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
            match unsizedTail? with
            | some (tailOff, tail) =>
              return .Tuple { «end» := ⟨tailOff⟩, align := ← mkAlign? maxAl, packed_align := none } tail
            | none =>
              let totalSz := if maxAl == 0 then off else ((off + maxAl - 1) / maxAl) * maxAl
              return .Sized ⟨totalSz⟩ (← mkAlign? maxAl)
          | _, _ =>
            if td.isUnsafeWrapper && td.isOpaque then
              let some inner := effGen.types.head?
                | throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
              match ← monoLayoutStrategy? krate ti inner (fuel - 1) (allowFloat := allowFloat) with
              | .Sized isz ial => return .Sized isz ial
              | tail => return .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } tail
            else
              throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
      let isNonStruct := match td.kind with | .Union _ | .Enum _ => true | _ => false
      if isNonStruct && (lay.repr.reprAlgo == .Simd || (td.rawReprOptions ti.triple).reprAlgo == .Simd) then
        throw "out-of-scope: simd: #[repr(simd)] types are not modeled"
      let isUnsized := match td.kind with
        | .Struct fs =>
          match fs.getLast? with
          | some last => isMonoTySized? krate (substTy ref.generics last.ty) (fuel - 1) == some false
          | none => false
        | .Opaque =>
          if td.isUnsafeWrapper then
            match effGen.types.head? with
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
          let tail ← monoLayoutStrategy? krate ti (substTy ref.generics last.ty) (fuel - 1) (allowFloat := allowFloat)
          let packed? ← match lay.repr.alignModif with
            | some (.Pack p) => pure (some (← mkAlign? p))
            | _ => pure none
          let mut headAl := match lay.repr.alignModif with | some (.Align a) => a | _ => 1
          for f in fs.dropLast do
            let .Sized _ fal ← monoLayoutStrategy? krate ti (substTy ref.generics f.ty) (fuel - 1) (allowFloat := allowFloat)
              | throw "unsized head field"
            let ea := match packed? with | some p => min fal.bytes.toNat p.bytes.toNat | none => fal.bytes.toNat
            headAl := max headAl ea
          return .Tuple { «end» := ⟨tailOff⟩, align := ← mkAlign? headAl, packed_align := packed? } tail
        | .Opaque =>
          if td.isUnsafeWrapper then
            let some inner := effGen.types.head? | throw s!"{td.itemMeta.name} missing type arg"
            let tail ← monoLayoutStrategy? krate ti inner (fuel - 1) (allowFloat := allowFloat)
            return .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } tail
          else
            throw s!"unsized opaque non-struct `{td.itemMeta.name}` (#{ref.id})"
        | _ => throw s!"unsized non-struct `{td.itemMeta.name}` (#{ref.id})"
    | other => throw s!"cannot compute mono layout for {repr other}"

  private partial def checkMarkerTraitImpls? (krate : Crate) (ref : TypeDeclRef)
      (adtName : String) (langName : String) (customImpls : List TraitImpl) (fuel : Nat)
      (structVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := [])
      (customImplVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := [])
      (nextCustomImplVisited : List (TypeDeclId × List Ty × List ConstExpr × List TraitRef) := customImplVisited) :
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
                let (sv, cv) :=
                  if !timpl.isNegative && langName == "Unpin" then (structVisited, customImplVisited)
                  else ([], nextCustomImplVisited)
                let s ← monoMarkerTraits? krate (substTy substEnv argTy) (fuel - 1) sv cv
                if !s.unpinExact then anyUnknown := true
                else if !s.unpin then anyFalse := true; break
              | none => anyUnknown := true
            else if isMarkerTraitId krate cl.id "UnsafeUnpin" "core::marker::UnsafeUnpin" "std::marker::UnsafeUnpin" then
              match cl.generics.types[0]? with
              | some argTy =>
                let (sv, cv) :=
                  if !timpl.isNegative && langName == "UnsafeUnpin" then (structVisited, customImplVisited)
                  else ([], nextCustomImplVisited)
                let s ← monoMarkerTraits? krate (substTy substEnv argTy) (fuel - 1) sv cv
                if !s.unsafeUnpinExact then anyUnknown := true
                else if !s.unsafeUnpin then anyFalse := true; break
              | none => anyUnknown := true
            else if isMarkerTraitId krate cl.id "Freeze" "core::marker::Freeze" "std::marker::Freeze" then
              match cl.generics.types[0]? with
              | some argTy =>
                let (sv, cv) :=
                  if !timpl.isNegative && langName == "Freeze" then (structVisited, customImplVisited)
                  else ([], nextCustomImplVisited)
                let s ← monoMarkerTraits? krate (substTy substEnv argTy) (fuel - 1) sv cv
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
    | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr .. | .Never | .PtrMetadata _ =>
      return { freeze := true, unpin := true, unsafeUnpin := true }
    | .Adt ref =>
      if ref.builtin == some .Str then
        return { freeze := true, unpin := true, unsafeUnpin := true }
      let td? := getTypeDecl? krate ref.id
      let effGen := match td? with
        | some td => effectiveTypeDeclGenerics td ref.generics
        | none => ref.generics
      if ref.builtin == some .Box || (td?.map TypeDecl.isBox |>.getD false) then
        if let some allocTy := effGen.types[1]? then
          let isStdGlobal := match normalizeMonoTy krate allocTy with
            | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
            | _ => false
          if !isStdGlobal then
            throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{repr allocTy}`)"
        return { freeze := true, unpin := true, unsafeUnpin := true }
      let some td := td? | return { freeze := false, unpin := false, unsafeUnpin := false,
                                     freezeExact := false, unpinExact := false, unsafeUnpinExact := false }
      if td.isNonNull || td.isDynMetadata || td.isGlobalAlloc || td.isStdNonZero || td.isRealStdJoinHandle krate then
        return { freeze := true, unpin := true, unsafeUnpin := true }
      if td.isPhantomPinned then
        return { freeze := true, unpin := false, unsafeUnpin := false }
      if td.isUnsafePinned then
        return { freeze := false, unpin := false, unsafeUnpin := false }
      if td.isPhantomData then
        match effGen.types.head? with
        | some inner =>
          let r ← monoMarkerTraits? krate inner (fuel - 1) structVisited customImplVisited
          return { freeze := true, unpin := r.unpin, unsafeUnpin := true,
                   freezeExact := true, unpinExact := r.unpinExact, unsafeUnpinExact := true }
        | none =>
          let (up, upEx) :=
            if !td.hasNonLtParams && td.generics.numRegions == 0 then
              match td.markerTraits with
              | some mt => (mt.isUnpin, true)
              | none => (true, true)
            else (false, false)
          return { freeze := true, unpin := up, unsafeUnpin := true,
                   freezeExact := true, unpinExact := upEx, unsafeUnpinExact := true }
      if td.isUnsafeCell then
        match effGen.types.head? with
        | some inner =>
          let r ← monoMarkerTraits? krate inner (fuel - 1) structVisited customImplVisited
          return { freeze := false, unpin := r.unpin, unsafeUnpin := r.unsafeUnpin,
                   freezeExact := true, unpinExact := r.unpinExact, unsafeUnpinExact := r.unsafeUnpinExact }
        | none =>
          match td.kind with
          | .Struct fs =>
            let mut up := true
            let mut upEx := true
            let mut uu := true
            let mut uuEx := true
            for f in fs do
              let fs' ← monoMarkerTraits? krate (substTy ref.generics f.ty) (fuel - 1) structVisited customImplVisited
              let (up', upEx') := conjExact up upEx fs'.unpin fs'.unpinExact
              let (uu', uuEx') := conjExact uu uuEx fs'.unsafeUnpin fs'.unsafeUnpinExact
              up := up'; upEx := upEx'
              uu := uu'; uuEx := uuEx'
            return { freeze := false, unpin := up, unsafeUnpin := uu,
                     freezeExact := true, unpinExact := upEx, unsafeUnpinExact := uuEx }
          | _ =>
            let (up, upEx) :=
              if !td.hasNonLtParams && td.generics.numRegions == 0 then
                match td.markerTraits with
                | some mt => (mt.isUnpin, true)
                | none => (false, false)
              else (false, false)
            return { freeze := false, unpin := up, unsafeUnpin := false,
                     freezeExact := true, unpinExact := upEx, unsafeUnpinExact := false }
      if typeDeclHasComplexCustomMarkerImpl krate td then
        throw s!"out-of-scope: complex-marker-impl: unsupported custom marker trait impl for `{td.itemMeta.name}` (#{ref.id})"
      -- Track structural & positive auto-trait cycles coinductively (greatest fixed point, `R20-H1`, `R41C-H1`)
      -- while failing closed on cyclic negative/cross-trait custom marker impls.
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
        -- Remaining non-stdlib generic `.Opaque` types without extracted bodies or marker impls:
        -- fall back to `!Freeze, !Unpin, !UnsafeUnpin` with `exact = false` so callers emit an
        -- explicit audit warning (relaxing `&T` `Frozen` and `&mut T` `Unpin` protectors may miss
        -- Tree Borrows aliasing/protector UB unless extracted with `--extract-opaque-bodies` /
        -- `--extract-foreign-types`).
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
          match ← checkMarkerTraitImpls? krate ref td.itemMeta.name "Freeze" krate.customFreezeImpls (fuel - 1) structVisited' customImplVisited customImplVisited' with
          | some fVal => pure (fVal, true)
          | none => pure (base.freeze, base.freezeExact)
      let (finalUp, finalUpEx) ←
        if td.hasUnconditionalStdUnpin krate then pure (true, true)
        else match zeroParamMt? with
        | some mt => pure (mt.isUnpin, true)
        | none =>
          match ← checkMarkerTraitImpls? krate ref td.itemMeta.name "Unpin" krate.customUnpinImpls (fuel - 1) structVisited' customImplVisited customImplVisited' with
          | some uVal => pure (uVal, true)
          | none => pure (base.unpin, base.unpinExact)
      let (finalUU, finalUUEx) ←
        match ← checkMarkerTraitImpls? krate ref td.itemMeta.name "UnsafeUnpin" krate.customUnsafeUnpinImpls (fuel - 1) structVisited' customImplVisited customImplVisited' with
        | some uuVal => pure (uuVal, true)
        | none => pure (base.unsafeUnpin, base.unsafeUnpinExact)
      if td.isOpaque && !td.isUnsafeWrapper && !td.isPhantomPinned &&
          !td.isBox && !td.isNonNull && !td.isDynMetadata &&
          !td.isGlobalAlloc && !td.isPhantomData then
        if !finalFrEx || !finalUpEx ||
            ((td.hasNonLtParams || td.generics.numRegions > 0) && finalUp && !finalUUEx) then
          throw s!"out-of-scope: opaque-generic-markers: generic opaque type `{td.itemMeta.name}` (#{ref.id}) has unknown Freeze/Unpin marker traits (extract with --extract-foreign-types / --extract-opaque-bodies)"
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
      (overrideLay? : Option RawLayout := none) (allowFloat : Bool := false) :
      Except String UnsafeCellStrategy := do
    if fuel == 0 then throw "monoUnsafeCells? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr .. | .Never | .PtrMetadata _ =>
      return .Sized []
    | .DynTrait _ _ _ _ => return .TraitObject
    | .Pattern b _ => monoUnsafeCells? krate ti b (fuel - 1) (allowFloat := allowFloat)
    | .Slice elem =>
      let .Sized ec ← monoUnsafeCells? krate ti elem (fuel - 1) (allowFloat := allowFloat)
        | throw "unsized slice element cells"
      return .Slice (normalizeCellIntervals ec)
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array len"
      if n < 0 then throw "negative array len"
      let .Sized esz _ ← monoLayoutStrategy? krate ti elem (fuel - 1) (allowFloat := allowFloat)
        | throw "unsized array elem"
      let .Sized ec ← monoUnsafeCells? krate ti elem (fuel - 1) (allowFloat := allowFloat)
        | throw "unsized array elem cells"
      return .Sized (normalizeCellIntervals (arrayCells esz.raw n.toNat ec))
    | .Adt ref =>
      if ref.builtin == some .Str then return .Slice []
      let td? := getTypeDecl? krate ref.id
      let effGen := match td? with
        | some td => effectiveTypeDeclGenerics td ref.generics
        | none => ref.generics
      if ref.builtin == some .Box then
        checkBoxAlloc? krate ti effGen fuel
        return .Sized []
      let some td := td? | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        checkBoxAlloc? krate ti effGen fuel
        return .Sized []
      if td.isNonNull || td.isDynMetadata || td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc || td.isRealStdJoinHandle krate then return .Sized []
      if td.isUnsafeWrapper then
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay? (allowFloat := allowFloat))
      -- `monoFreezeAndUnpin?` defaults unknown `freeze` conservatively to `false`, so `.ok (true, _, _)`
      -- guarantees `freeze = true` even when `unpin` is inexact (e.g. `PhantomData<OpaqueGeneric<T>>`, `R23-H4`).
      match monoFreezeAndUnpin? krate ty (fuel - 1) with
      | .ok (true, _, _) =>
        match td.kind with
        | .Enum _ | .Union _ => return .Sized []
        | .Struct _ =>
          if let .ok .None := monoMetaKind? krate ty (fuel - 1) (triple := ti.triple) then
            return .Sized []
        | .Opaque =>
          return emptyCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay? (allowFloat := allowFloat))
        | _ => pure ()
      | _ => pure ()
      if td.isOpaque then
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay? (allowFloat := allowFloat))
      let lay ← match overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics with
        | some l => pure l
        | none =>
          let isTup := td.itemMeta.isBuiltinTuple || (match ref.builtin with | some (.Tuple _) => true | _ => false)
          match isTup || td.isUnsafeWrapper, td.kind with
          | true, .Struct fs =>
            let mut off : Nat := 0
            let mut maxAl : Nat := 1
            let mut fieldOffsets : List (Option Nat) := []
            let mut isUnsized : Bool := false
            for (f, idx) in fs.zipIdx do
              let fty := substTy ref.generics f.ty
              match ← monoLayoutStrategy? krate ti fty (fuel - 1) (allowFloat := allowFloat) with
              | .Sized fsz fal =>
                let al := fal.bytes.toNat
                let fOff := if al == 0 then off else ((off + al - 1) / al) * al
                fieldOffsets := fieldOffsets ++ [some fOff]
                off := fOff + fsz.bytes.toNat
                maxAl := max maxAl al
              | tail =>
                if idx + 1 == fs.length then
                  let tal := staticTailAlign tail
                  let alignedOff := if tal == 0 then off else ((off + tal - 1) / tal) * tal
                  fieldOffsets := fieldOffsets ++ [some alignedOff]
                  isUnsized := true
                else
                  throw s!"missing layout for cells of `{td.itemMeta.name}` (#{ref.id})"
            let totalSz := if maxAl == 0 then off else ((off + maxAl - 1) / maxAl) * maxAl
            pure {
              size := if isUnsized then none else some totalSz
              align := if isUnsized then none else some maxAl
              discriminator := none
              inhabited := .True
              variantLayouts := [some { fieldOffsets, inhabited := .True, tagger := [] }]
              unionChunks := none
              repr := {}
            }
          | _, _ => throw s!"missing layout for cells of `{td.itemMeta.name}` (#{ref.id})"
      let isNonStruct := match td.kind with | .Union _ | .Enum _ => true | _ => false
      if isNonStruct && (lay.repr.reprAlgo == .Simd || (td.rawReprOptions ti.triple).reprAlgo == .Simd) then
        throw "out-of-scope: simd: #[repr(simd)] types are not modeled"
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
          match ← monoUnsafeCells? krate ti fty (fuel - 1) (allowFloat := allowFloat) with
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
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay? (allowFloat := allowFloat))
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
            if knownIdx? == some idx && vl.tagger.isEmpty then
              let allLayoutInhab ← v.fields.allM fun f => do
                match monoLayoutInhabited krate ti (substTy ref.generics f.ty) with
                | some b => pure b
                | none => throw "monoLayoutInhabited fuel exhausted in monoUnsafeCells?"
              if allLayoutInhab then
                knownTaglessCells? := some sized
          | none =>
            if knownIdx? == some idx && v.fields.isEmpty then
              knownTaglessCells? := some []
        match knownTaglessCells? with
        | some sized => return .Sized (normalizeCellIntervals sized)
        | none => return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay? (allowFloat := allowFloat))
      | .Alias inner => monoUnsafeCells? krate ti (substTy ref.generics inner) (fuel - 1) (allowFloat := allowFloat)
      | .Opaque | .Error _ =>
        -- Known `Freeze` non-generic sized opaques returned `.Sized []` above; any remaining
        -- `!Freeze` or unknown/generic opaque type conservatively marks the full layout as cells.
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1) overrideLay? (allowFloat := allowFloat))
    | other => throw s!"cannot compute unsafe_cells for {repr other}"

  private partial def evalInhabitedPredM (krate : Crate) (ti : TargetInfo)
      (g : GenericArgs) (fuel : Nat) (refDepth : Nat)
      (active : List (Nat × Nat × TypeDeclId × List Ty × List ConstExpr × List TraitRef)) :
      InhabitedPred →
      StateM InhabMemoMap (Option Bool × List Nat)
    | .True => return (some true, [])
    | .False => return (some false, [])
    | .And ps => do
      let mut acc : Option Bool × List Nat := (some true, [])
      for p in ps do
        let r ← evalInhabitedPredM krate ti g fuel refDepth active p
        if r.1 == some false && r.2.isEmpty then
          return (some false, [])
        acc := andInhabRes acc r
      return acc
    | .Or ps => do
      let mut acc : Option Bool × List Nat := (some false, [])
      for p in ps do
        let r ← evalInhabitedPredM krate ti g fuel refDepth active p
        if r.1 == some true && r.2.isEmpty then
          return (some true, [])
        acc := orInhabRes acc r
      return acc
    | .ConstIsZero c =>
      match constIntVal? (substConst g c) with
      | some n => return (some (n == 0), [])
      | none => return (none, [])
    | .GenericType gt =>
      monoInhabitedM krate ti (substTy g gt) (fuel - 1) refDepth active none

  private partial def monoInhabitedM (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat)
      (refDepth : Nat)
      (active : List (Nat × Nat × TypeDeclId × List Ty × List ConstExpr × List TraitRef))
      (overrideLay? : Option RawLayout := none) :
      StateM InhabMemoMap (Option Bool × List Nat) := do
    if fuel == 0 then return (none, [])
    else match normalizeMonoTy krate ty with
      | .Never => return (some false, [])
      | .Ref p _ =>
        if (vtablePointeeTraitId? krate p).isSome then return (some true, [])
        else monoInhabitedM krate ti p (fuel - 1) (refDepth + 1) active none
      | .Pattern b pat =>
        let rBase ← monoInhabitedM krate ti b (fuel - 1) refDepth active none
        if rBase.1 == some false then return rBase
        else
          let patOk := match b, computePrimPattern ti.ptrSize b pat with
            | .Scalar (.Integer it), .ok (some pp) =>
              MiniRust.Ty.isInhabited (.PatternedPrim (.Int (it.toMini ti.ptrSize)) pp)
            | .Scalar .Char, .ok (some pp) =>
              MiniRust.Ty.isInhabited (applyPrimPattern IntType.charType pp)
            | _, _ => true
          return if patOk then rBase else (some false, [])
      | .Array elem len =>
        match constIntVal? len with
        | some n =>
          if n == 0 then return (some true, [])
          else monoInhabitedM krate ti elem (fuel - 1) refDepth active none
        | none =>
          let rElem ← monoInhabitedM krate ti elem (fuel - 1) refDepth active none
          if rElem.1 == some true then return (some true, [])
          else return (none, [])
      | .Slice _ => return (some true, [])
      | .Adt ref =>
        let td? := getTypeDecl? krate ref.id
        let effGen := match td? with
          | some td => effectiveTypeDeclGenerics td ref.generics
          | none => ref.generics
        if ref.builtin == some .Box then
          let ptRes ← match effGen.types.head? with
            | some pt => monoInhabitedM krate ti pt (fuel - 1) (refDepth + 1) active none
            | none => pure (some true, [])
          if ptRes.1 == some false && ptRes.2.isEmpty then return (some false, [])
          let allocRes ← match effGen.types[1]? with
            | some allocTy => monoInhabitedM krate ti allocTy (fuel - 1) refDepth active none
            | none => pure (some true, [])
          return andInhabRes ptRes allocRes
        else if ref.builtin == some .Str then return (some true, [])
        else match td? with
        | some td =>
          if td.isBox then
            let ptRes ← match effGen.types.head? with
              | some pt => monoInhabitedM krate ti pt (fuel - 1) (refDepth + 1) active none
              | none => pure (some true, [])
            if ptRes.1 == some false && ptRes.2.isEmpty then return (some false, [])
            let allocRes ← match effGen.types[1]? with
              | some allocTy => monoInhabitedM krate ti allocTy (fuel - 1) refDepth active none
              | none => pure (some true, [])
            return andInhabRes ptRes allocRes
          else if td.isNonNull || td.isDynMetadata then return (some true, [])
          else match td.kind with
          | .Alias inner =>
            monoInhabitedM krate ti (substTy ref.generics inner) (fuel - 1) refDepth active none
          | .Union _ => return (some true, [])
          | _ =>
            let normArgs := ref.generics.types.map (normalizeMonoTy krate)
            let matchesArgs (tys : List Ty) (cs : List ConstExpr) (trs : List TraitRef) : Bool :=
              sameMonoTyList krate tys normArgs &&
              sameConstArgs cs ref.generics.constGenerics &&
              sameMonoTraitRefList krate trs ref.generics.traitRefs
            if overrideLay?.isNone then
              let memo ← get
              if let some bucket := memo[ref.id]? then
                if let some (_, _, _, cachedVal, cachedDeps) :=
                    bucket.find? (fun (tys, cs, trs, _, _) => matchesArgs tys cs trs) then
                  return (cachedVal, cachedDeps)
            if let some (ancLevel, entryRefDepth, _, _, _, _) :=
                active.find? (fun (_, _, did, tys, cs, trs) => did == ref.id && matchesArgs tys cs trs) then
              -- Coinductive behind `&`/`Box` (`refDepth > entryRefDepth`, e.g. `struct Loop(&'static Loop)`),
              -- inductive without crossing `&`/`Box` (`refDepth == entryRefDepth`, e.g. `struct Infinite(Infinite)`).
              if refDepth > entryRefDepth then
                return (some true, [ancLevel])
              else
                return (some false, [ancLevel])
            let sameDeclAncs := active.filter fun (_, _, did, _, _, _) => did == ref.id
            if sameDeclAncs.length >= 12 then
              return (none, [])
            let myLevel := active.length
            let active' := (myLevel, refDepth, ref.id, normArgs, ref.generics.constGenerics, ref.generics.traitRefs) :: active
            let evalFields (fs : List FieldDecl) :
                StateM InhabMemoMap (Option Bool × List Nat) := do
              let mut acc : Option Bool × List Nat := (some true, [])
              for f in fs do
                let r ← monoInhabitedM krate ti (substTy ref.generics f.ty) (fuel - 1) refDepth active' none
                if r.1 == some false && r.2.isEmpty then
                  return (some false, [])
                acc := andInhabRes acc r
              return acc
            let rawRes ← match td.kind with
              | .Struct fs => evalFields fs
              | .Enum vs => do
                let mut acc : Option Bool × List Nat := (some false, [])
                let mut foundTrue := false
                for v in vs do
                  if !foundTrue then
                    let r ← evalFields v.fields
                    if r.1 == some true && r.2.isEmpty then
                      acc := (some true, [])
                      foundTrue := true
                    else
                      acc := orInhabRes acc r
                pure acc
              | .Opaque | .Error _ =>
                if td.isUnsafeWrapper then
                  match effGen.types.head? with
                  | some inner => monoInhabitedM krate ti inner (fuel - 1) refDepth active' none
                  | none => pure (some true, [])
                else match overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics with
                | some lay => evalInhabitedPredM krate ti ref.generics fuel refDepth active' lay.inhabited
                | none => pure (some true, [])
              | .Union _ | .Alias _ => pure (some true, [])
            let insertMemo (val : Option Bool) (deps : List Nat) :
                StateM InhabMemoMap Unit := do
              if overrideLay?.isNone then
                modify fun m =>
                  let bucket := (m[ref.id]?.getD []).filter fun (tys, cs, trs, _, _) => !matchesArgs tys cs trs
                  m.insert ref.id ((normArgs, ref.generics.constGenerics, ref.generics.traitRefs, val, deps) :: bucket)
            let outerDeps := rawRes.2.filter (· < myLevel)
            if outerDeps.isEmpty && rawRes.1.isSome then
              insertMemo rawRes.1 []
            return (rawRes.1, outerDeps)
        | none => return (some true, [])
      | _ => return (some true, [])

  private partial def evalInhabitedPred? (krate : Crate) (ti : TargetInfo)
      (g : GenericArgs) (fuel : Nat) (p : InhabitedPred) : Option Bool :=
    ((evalInhabitedPredM krate ti g (max fuel 48) 0 [] p).run' {}).1

  partial def monoInhabited? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 48)
      (overrideLay? : Option RawLayout := none) : Option Bool :=
    ((monoInhabitedM krate ti ty fuel 0 [] overrideLay?).run' {}).1

  partial def monoInhabited (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 48)
      (overrideLay? : Option RawLayout := none) : Bool :=
    (monoInhabited? krate ti ty fuel overrideLay?).getD true

  /-- Mirrors `MiniRust.Poly.tyLayoutInhabited` directly on LLBC `Ty` without recursing through
      pointer/reference/Box pointees, matching `monoTy?`'s `sanitizeEnumDiscriminator` check
      without exponential recursion on self-referential single-variant enums (`R26B-H1`). -/
  private partial def monoLayoutInhabited (krate : Crate) (ti : TargetInfo) (ty : Ty)
      (fuel : Nat := 64) (overrideLay? : Option RawLayout := none) : Option Bool :=
    if fuel == 0 then none
    else match normalizeMonoTy krate ty with
      | .Never | .Slice _ | .DynTrait _ _ _ _ => some false
      | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr .. | .PtrMetadata _ => some true
      | .Pattern b pat =>
        match monoLayoutInhabited krate ti b (fuel - 1) with
        | none => none
        | some false => some false
        | some true =>
          some (match b, computePrimPattern ti.ptrSize b pat with
            | .Scalar (.Integer it), .ok (some pp) =>
              MiniRust.Ty.isInhabited (.PatternedPrim (.Int (it.toMini ti.ptrSize)) pp)
            | .Scalar .Char, .ok (some pp) =>
              MiniRust.Ty.isInhabited (applyPrimPattern IntType.charType pp)
            | _, _ => true)
      | .Array elem len =>
        match constIntVal? len with
        | some n => if n == 0 then some true else monoLayoutInhabited krate ti elem (fuel - 1)
        | none => some true
      | .Adt ref =>
        if ref.builtin == some .Str then some false
        else if ref.builtin == some .Box then some true
        else match getTypeDecl? krate ref.id with
        | some td =>
          if td.isBox || td.isNonNull || td.isDynMetadata then some true
          else match td.kind with
          | .Union _ => some true
          | .Struct fs =>
            fs.foldl (fun acc f =>
              match acc with
              | some false => some false
              | none =>
                match monoLayoutInhabited krate ti (substTy ref.generics f.ty) (fuel - 1) with
                | some false => some false
                | _ => none
              | some true => monoLayoutInhabited krate ti (substTy ref.generics f.ty) (fuel - 1)) (some true)
          | .Enum vs =>
            vs.foldl (fun acc v =>
              match acc with
              | some true => some true
              | _ =>
                let vInh := v.fields.foldl (fun a f =>
                  match a with
                  | some false => some false
                  | none =>
                    match monoLayoutInhabited krate ti (substTy ref.generics f.ty) (fuel - 1) with
                    | some false => some false
                    | _ => none
                  | some true => monoLayoutInhabited krate ti (substTy ref.generics f.ty) (fuel - 1)) (some true)
                match acc, vInh with
                | _, some true => some true
                | some false, some false => some false
                | _, _ => none) (some false)
          | .Alias inner =>
            monoLayoutInhabited krate ti (substTy ref.generics inner) (fuel - 1)
          | .Opaque | .Error _ =>
            if td.isUnsafeWrapper then
              match (effectiveTypeDeclGenerics td ref.generics).types.head? with
              | some inner => monoLayoutInhabited krate ti inner (fuel - 1)
              | none => some true
            else match overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics with
            | some lay => evalInhabitedPred? krate ti ref.generics fuel lay.inhabited
            | none => some true
        | none => some true
      | _ => some true

  partial def monoPointeeInfoWithStatus? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) (allowFloat : Bool := false) :
      Except String (PointeeInfo × MarkerTraitStatus) := do
    let layout ← monoLayoutStrategy? krate ti ty fuel overrideLay? (allowFloat := allowFloat)
    let s ← monoMarkerTraits? krate ty fuel
    let unsafe_cells ← monoUnsafeCells? krate ti ty fuel overrideLay? (allowFloat := allowFloat)
    let some inhabited := monoInhabited? krate ti ty (max fuel 48) overrideLay?
      | throw "frontier pointee: inhabitedness depth limit"
    return ({ layout, inhabited, unsafe_cells, freeze := s.freeze, unpin := s.pointeeUnpin }, s)

  partial def monoPointeeInfoWithMarkers? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) (allowFloat : Bool := false) :
      Except String (PointeeInfo × Bool × Bool × Bool) := do
    let (pi, s) ← monoPointeeInfoWithStatus? krate ti ty fuel overrideLay? (allowFloat := allowFloat)
    return (pi, s.pointeeExact, s.unpin, s.unsafeUnpin)

  partial def monoPointeeInfo? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) (allowFloat : Bool := false) :
      Except String (PointeeInfo × Bool) := do
    let (pi, exact, _, _) ← monoPointeeInfoWithMarkers? krate ti ty fuel overrideLay? (allowFloat := allowFloat)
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
      (fuel : Nat) (allowElided : Bool := false) (witnessMode : Bool := false) : Except String MiniRust.Ty := do
    if fields.isEmpty then
      let sz := lay.size.getD 0
      let al ← mkAlign? (lay.align.getD 1)
      return .Tuple [] { «end» := ⟨sz⟩, align := al, packed_align := none } none
    if vl?.isNone then
      if !allowElided then
        throw "missing variant layout for non-empty fields"
      if !fields.any (fun f => monoInhabited? krate ti (substTy g f.ty) (max (fuel - 1) 48) == some false) then
        throw "elided enum variant is not uninhabited"
    let mut sizedFields : List (Offset × MiniRust.Ty) := []
    let mut unsizedField : Option MiniRust.Ty := none
    let mut tailOff : Option Nat := none
    for (f, idx) in fields.zipIdx do
      let fty := substTy g f.ty
      let mty ← monoTy? krate ti fty (fuel - 1) (witnessMode := witnessMode)
      let fLay ← monoLayoutStrategy? krate ti fty (fuel - 1) (allowFloat := witnessMode)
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
        let .Sized _ fal ← monoLayoutStrategy? krate ti (substTy g f.ty) (fuel - 1) (allowFloat := witnessMode)
          | throw "unsized head field"
        let ea := match packed? with | some p => min fal.bytes.toNat p.bytes.toNat | none => fal.bytes.toNat
        headAl := max headAl ea
      return .Tuple sizedFields
        { «end» := ⟨endOff⟩, align := ← mkAlign? headAl, packed_align := packed? }
        (some uty)

  private partial def hasFloatInTyM (krate : Crate) (ty : Ty) (fuel : Nat := 36) :
      StateM (List (Nat × Ty) × List (Nat × TraitRef)) Bool := do
    if fuel == 0 then return false
    let (vTys, vTrs) ← get
    if vTys.any (fun (f, t) => f >= fuel && beqTy t ty) then return false
    if vTys.length < 8192 then
      set ((fuel, ty) :: vTys, vTrs)
    match ty with
    | .Scalar (.Float _) => return true
    | .Array e _ | .Slice e | .Ref e _ | .RawPtr e _ | .Pattern e _ | .PtrMetadata e =>
      hasFloatInTyM krate e (fuel - 1)
    | .DynTrait _ assocs _ aargs =>
      for (_, _, _, y?) in assocs do
        if let some aty := y? then
          if ← hasFloatInTyM krate aty (fuel - 1) then return true
      for p? in aargs do
        if let some (ts, _) := p? then
          for t in ts do
            if ← hasFloatInTyM krate t (fuel - 1) then return true
      return false
    | .TraitType tr _ g =>
      if ← hasFloatInTraitRefM krate tr (fuel - 1) then return true
      for t in g.types do
        if ← hasFloatInTyM krate t (fuel - 1) then return true
      for sub in g.traitRefs do
        if ← hasFloatInTraitRefM krate sub (fuel - 1) then return true
      let norm := normalizeMonoTy krate ty 4
      if norm != ty then
        return (← hasFloatInTyM krate norm (fuel - 1))
      return false
    | .Adt ref =>
      for t in ref.generics.types do
        if ← hasFloatInTyM krate t (fuel - 1) then return true
      for sub in ref.generics.traitRefs do
        if ← hasFloatInTraitRefM krate sub (fuel - 1) then return true
      match getTypeDecl? krate ref.id with
      | some td =>
        if td.isBox || td.isNonNull || td.isDynMetadata || td.isPhantomData || td.isUnsafeWrapper then
          let effGen := effectiveTypeDeclGenerics td ref.generics
          for t in effGen.types do
            if ← hasFloatInTyM krate t (fuel - 1) then return true
          for sub in effGen.traitRefs do
            if ← hasFloatInTraitRefM krate sub (fuel - 1) then return true
        match td.kind with
        | .Alias inner => hasFloatInTyM krate (substTy ref.generics inner) (fuel - 1)
        | _ => return false
      | none => return false
    | _ => return false

  private partial def hasFloatInTraitRefM (krate : Crate) (tr : TraitRef) (fuel : Nat := 36) :
      StateM (List (Nat × Ty) × List (Nat × TraitRef)) Bool := do
    if fuel == 0 then return false
    let (vTys, vTrs) ← get
    if vTrs.any (fun (f, r) => f >= fuel && beqTraitRef r tr) then return false
    if vTrs.length < 8192 then
      set (vTys, (fuel, tr) :: vTrs)
    match tr.kind with
    | .TraitImpl iref =>
      for t in iref.generics.types do
        if ← hasFloatInTyM krate t (fuel - 1) then return true
      for sub in iref.generics.traitRefs do
        if ← hasFloatInTraitRefM krate sub (fuel - 1) then return true
    | .ParentClause b _ =>
      if ← hasFloatInTraitRefM krate b (fuel - 1) then return true
    | .ItemClause b _ _ g =>
      if ← hasFloatInTraitRefM krate b (fuel - 1) then return true
      for t in g.types do
        if ← hasFloatInTyM krate t (fuel - 1) then return true
      for sub in g.traitRefs do
        if ← hasFloatInTraitRefM krate sub (fuel - 1) then return true
    | .BuiltinOrAuto _ ps ts _ =>
      for p in ps do
        if ← hasFloatInTraitRefM krate p (fuel - 1) then return true
      for (_, t) in ts do
        if ← hasFloatInTyM krate t (fuel - 1) then return true
    | _ => pure ()
    for t in tr.traitGenerics.types do
      if ← hasFloatInTyM krate t (fuel - 1) then return true
    for sub in tr.traitGenerics.traitRefs do
      if ← hasFloatInTraitRefM krate sub (fuel - 1) then return true
    return false

  partial def hasFloatInTy (krate : Crate) (ty : Ty) (fuel : Nat := 36) : Bool :=
    (hasFloatInTyM krate ty fuel).run' ([], [])

  partial def hasFloatInTraitRef (krate : Crate) (tr : TraitRef) (fuel : Nat := 36) : Bool :=
    (hasFloatInTraitRefM krate tr fuel).run' ([], [])

  private partial def liftFloatTyCheck (krate : Crate) (ty : Ty) (fuel : Nat := 36) :
      StateT (List (Bool × TypeDeclId × List Ty × List ConstExpr × List TraitRef) ×
              (List (Nat × Ty) × List (Nat × TraitRef))) (Except String) Bool := do
    let (vis, fMemo) ← get
    let (res, fMemo') := (hasFloatInTyM krate ty fuel).run fMemo
    set (vis, fMemo')
    return res

  private partial def liftFloatTraitRefCheck (krate : Crate) (tr : TraitRef) (fuel : Nat := 36) :
      StateT (List (Bool × TypeDeclId × List Ty × List ConstExpr × List TraitRef) ×
              (List (Nat × Ty) × List (Nat × TraitRef))) (Except String) Bool := do
    let (vis, fMemo) ← get
    let (res, fMemo') := (hasFloatInTraitRefM krate tr fuel).run fMemo
    set (vis, fMemo')
    return res

  private partial def checkRefPointeeValidM (krate : Crate) (ti : TargetInfo)
      (pointee : Ty) (byValue : Bool) (fuel : Nat := 36) :
      StateT (List (Bool × TypeDeclId × List Ty × List ConstExpr × List TraitRef) ×
              (List (Nat × Ty) × List (Nat × TraitRef))) (Except String) Unit := do
    if fuel == 0 then
      throw "frontier pointee: cannot compute mono layout for deeply nested type"
    match normalizeMonoTy krate pointee with
    | .Scalar (.Float f) =>
      throw s!"frontier pointee: unsupported float {f}"
    | .Array e len =>
      let isZero := constIntVal? len == some 0
      checkRefPointeeValidM krate ti e (byValue && !isZero) (fuel - 1)
    | .Slice e | .Pattern e _ =>
      checkRefPointeeValidM krate ti e byValue (fuel - 1)
    | .Ref inner _ | .RawPtr inner _ =>
      if (vtablePointeeTraitId? krate inner).isNone then
        checkRefPointeeValidM krate ti inner false (fuel - 1)
    | .FnPtr abi recvTy? isVariadic .. =>
      liftM (checkFnPtrAbi? krate abi recvTy? isVariadic)
    | .DynTrait none _ _ _ =>
      throw "frontier pointee: out-of-scope: dyn-auto-trait"
    | .DynTrait (some _) _ _ _ | .TraitType _ _ _ =>
      if ← liftFloatTyCheck krate pointee then
        throw "frontier pointee: unsupported float in pointee"
    | .Adt ref =>
      if ref.builtin == some .Str then return ()
      for subTr in ref.generics.traitRefs do
        if ← liftFloatTraitRefCheck krate subTr then
          throw "frontier pointee: unsupported float in pointee"
      let some td := getTypeDecl? krate ref.id
        | throw s!"frontier pointee: missing TypeDecl #{ref.id}"
      let effGen := effectiveTypeDeclGenerics td ref.generics
      if ref.builtin == some .Box || td.isBox then
        match checkBoxAlloc? krate ti effGen fuel with
        | .ok () => pure ()
        | .error e => throw s!"frontier pointee: {e}"
        if let some pt := effGen.types.head? then
          checkRefPointeeValidM krate ti pt false (fuel - 1)
        return ()
      if td.isNonNull then
        if let some pt := effGen.types.head? then
          checkRefPointeeValidM krate ti pt false (fuel - 1)
        return ()
      if td.isDynMetadata then return ()
      if td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc then
        for argT in ref.generics.types do
          checkRefPointeeValidM krate ti argT false (fuel - 1)
        return ()
      let isNonStruct := match td.kind with | .Union _ | .Enum _ => true | _ => false
      if isNonStruct && (td.rawReprOptions ti.triple).reprAlgo == .Simd then
        throw "frontier pointee: out-of-scope: simd: #[repr(simd)] types are not modeled"
      if typeDeclHasComplexCustomMarkerImpl krate td then
        throw s!"frontier pointee: out-of-scope: complex-marker-impl: unsupported custom marker trait impl for `{td.itemMeta.name}` (#{ref.id})"
      let normArgs := ref.generics.types.map (normalizeMonoTy krate)
      let key := (byValue, ref.id, normArgs, ref.generics.constGenerics, ref.generics.traitRefs)
      let (vis, fMemoCur) ← get
      if vis.any (fun p =>
        p.1 == byValue && p.2.1 == ref.id &&
        sameMonoTyList krate p.2.2.1 normArgs &&
        sameConstArgs p.2.2.2.1 ref.generics.constGenerics &&
        sameMonoTraitRefList krate p.2.2.2.2 ref.generics.traitRefs) then
        return ()
      if vis.length >= 1024 then
        throw "frontier pointee: cannot compute mono layout for deeply nested type"
      let prevSameDecl := (vis.filter fun p => p.1 == byValue && p.2.1 == ref.id).length
      set (key :: vis, fMemoCur)
      let canRetryPo := !byValue && match td.kind with
        | .Struct _ | .Union _ | .Enum _ => true
        | .Opaque => !td.isUnsafeWrapper
        | _ => false
      for (argT, idx) in ref.generics.types.zipIdx do
        let argByVal :=
          if !byValue && td.isOpaque && td.isUnsafeWrapper then false
          else !canRetryPo && llbcAdtUsesTypeVarByValue krate td idx
        checkRefPointeeValidM krate ti argT argByVal (fuel - 1)
      let isTup := td.itemMeta.isBuiltinTuple || (match ref.builtin with | some (.Tuple _) => true | _ => false)
      let needsRawLayout :=
        !td.isUnsafeWrapper && !isTup &&
        (match td.kind with | .Struct _ | .Union _ | .Enum _ | .Opaque => true | _ => false)
      if needsRawLayout && (lookupRawLayout krate ti.triple td ref.generics).isNone then
        throw s!"frontier pointee: missing layout for TypeDecl `{td.itemMeta.name}` (#{ref.id})"
      if !byValue && prevSameDecl == 0 && needsRawLayout then
        if !(ref.generics.constGenerics.all fun c => (constIntVal? c).isSome) then
          throw "frontier pointee: non-integer const arg"
      match td.kind with
      | .Struct fs | .Union fs =>
        if !byValue && prevSameDecl == 0 && !isTup then
          if let .error wErr := monoTy? krate ti (.Adt ref) (min (fuel - 1) 16) (witnessMode := true) then
            throw s!"frontier pointee: {wErr}"
        if byValue || prevSameDecl < 2 then
          for f in fs do
            checkRefPointeeValidM krate ti (substTy ref.generics f.ty) byValue (fuel - 1)
      | .Enum vs =>
        if !byValue && prevSameDecl == 0 && !isTup then
          if let .error wErr := monoTy? krate ti (.Adt ref) (min (fuel - 1) 16) (witnessMode := true) then
            throw s!"frontier pointee: {wErr}"
        if byValue || prevSameDecl < 2 then
          for v in vs do
            for f in v.fields do
              checkRefPointeeValidM krate ti (substTy ref.generics f.ty) byValue (fuel - 1)
      | .Opaque =>
        if td.isUnsafeWrapper then
          if let some inner := effGen.types.head? then
            checkRefPointeeValidM krate ti inner byValue (fuel - 1)
        else if td.isRealStdJoinHandle krate then
          if !byValue && prevSameDecl == 0 then
            if let .error jErr := monoTy? krate ti (.Adt ref) (min (fuel - 1) 16) then
              throw s!"frontier pointee: {jErr}"
        else if byValue then
          throw s!"frontier pointee: cannot lower opaque TypeDecl `{td.itemMeta.name}`"
      | .Alias inner =>
        checkRefPointeeValidM krate ti (substTy ref.generics inner) byValue (fuel - 1)
      | .Error msg =>
        throw s!"frontier pointee: type error: {msg}"
    | _ => return ()

  private partial def checkRefPointeeValid? (krate : Crate) (ti : TargetInfo)
      (pointee : Ty) (byValue : Bool := false) (fuel : Nat := 36) : Except String Unit := do
    let (hasTopFloat, fMemo0) := (hasFloatInTyM krate pointee).run ([], [])
    if hasTopFloat then
      throw "frontier pointee: unsupported float in pointee"
    (checkRefPointeeValidM krate ti pointee byValue (max fuel 36)).run' ([], fMemo0)

  private partial def hasCustomBoxAllocInKey? (nk : NominalTyKey) (fuel : Nat := 32) : Option String :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match nk with
      | .box _ (some ak) =>
        some s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got {repr ak})"
      | .box p none => hasCustomBoxAllocInKey? p fuel'
      | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p
      | .array p _ | .slice p | .pattern p _ | .ptrMetadata p => hasCustomBoxAllocInKey? p fuel'
      | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
        ts.findSome? (hasCustomBoxAllocInKey? · fuel')
      | .fnDef (.trait _ _ sk ts _) =>
        (sk.bind (hasCustomBoxAllocInKey? · fuel')) <|> ts.findSome? (hasCustomBoxAllocInKey? · fuel')
      | .fnPtr _ ins out? _ =>
        ins.findSome? (hasCustomBoxAllocInKey? · fuel') <|> (out?.bind (hasCustomBoxAllocInKey? · fuel'))
      | .dynTrait _ _ _ _ _ _ assocs ata =>
        assocs.findSome? (fun (_, _, _, nk?) => nk?.bind (hasCustomBoxAllocInKey? · fuel')) <|>
        ata.findSome? (fun a? => a?.bind fun (ts, _) => ts.findSome? (hasCustomBoxAllocInKey? · fuel'))
      | .adt _ ts _ => ts.findSome? (hasCustomBoxAllocInKey? · fuel')
      | _ => none

  private partial def hasCustomBoxAllocInTraitKey? (tk : TraitArgKey) (fuel : Nat := 32) : Option String :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match tk with
      | .impl _ ts _ trs =>
        ts.findSome? (hasCustomBoxAllocInKey? ·) <|>
        trs.findSome? (fun t? => t?.bind (hasCustomBoxAllocInTraitKey? · fuel'))
      | .builtin _ assocs =>
        assocs.findSome? (fun (_, nk) => hasCustomBoxAllocInKey? nk)
      | .dyn _ _ nsa? =>
        nsa?.bind fun (ts, _) => ts.findSome? (hasCustomBoxAllocInKey? ·)

  private partial def keyHasUnsupportedOrUnknown (nk : NominalTyKey) (fuel : Nat := 32) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match nk with
      | .unsupported _ | .unknown => true
      | .int _ _ | .bool | .char | .rawByte | .never | .str | .vtablePtr _ | .float _ => false
      | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p
      | .array p _ | .slice p | .pattern p _ | .ptrMetadata p => keyHasUnsupportedOrUnknown p fuel'
      | .box p a? =>
        keyHasUnsupportedOrUnknown p fuel' || (a?.map (keyHasUnsupportedOrUnknown · fuel') |>.getD false)
      | .fnDef .generic => false
      | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
        ts.any (keyHasUnsupportedOrUnknown · fuel')
      | .fnDef (.trait _ _ sk ts _) =>
        (sk.map (keyHasUnsupportedOrUnknown · fuel') |>.getD false) ||
        ts.any (keyHasUnsupportedOrUnknown · fuel')
      | .fnPtr _ ins out? _ =>
        ins.any (keyHasUnsupportedOrUnknown · fuel') ||
        (out?.map (keyHasUnsupportedOrUnknown · fuel') |>.getD false)
      | .dynTrait _ _ _ _ _ _ assocs ata =>
        assocs.any (fun (_, _, _, nk?) => nk?.map (keyHasUnsupportedOrUnknown · fuel') |>.getD false) ||
        ata.any (fun a? => match a? with | some (ts, _) => ts.any (keyHasUnsupportedOrUnknown · fuel') | none => false)
      | .adt _ ts _ => ts.any (keyHasUnsupportedOrUnknown · fuel')

  private partial def traitKeyHasUnsupportedOrUnknown (tk : TraitArgKey) (fuel : Nat := 32) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tk with
      | .impl _ ts _ trs =>
        ts.any (keyHasUnsupportedOrUnknown ·) ||
        trs.any (fun t? => match t? with | some t => traitKeyHasUnsupportedOrUnknown t fuel' | none => false)
      | .builtin _ assocs =>
        assocs.any (fun (_, nk) => keyHasUnsupportedOrUnknown nk)
      | .dyn _ _ nsa? =>
        match nsa? with
        | some (ts, _) => ts.any (keyHasUnsupportedOrUnknown ·)
        | none => false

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
        if td.isBox || td.isNonNull || td.isDynMetadata || typeDeclHasComplexCustomMarkerImpl krate td then false
        else match td.kind with
        | .Alias inner => zeroLenElemCanBePointeeOnly? krate ti (substTy ref.generics inner) (fuel - 1)
        | .Error _ => false
        | .Opaque =>
          !td.isUnsafeWrapper && !td.hasNonLtParams && td.generics.numRegions == 0 &&
          td.markerTraits.isSome && (lookupRawLayout krate ti.triple td ref.generics).isSome &&
          (match monoPointeeInfo? krate ti ty (fuel - 1) with | .ok (_, true) => true | _ => false)
        | .Struct _ | .Union _ =>
          !(ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate)) &&
          !(ref.generics.types.any fun t => (hasCustomBoxAllocInKey? (llbcNominalTyKey krate ti.ptrSize t)).isSome) &&
          (lookupRawLayout krate ti.triple td ref.generics).isSome &&
          (match monoPointeeInfo? krate ti ty (fuel - 1) with | .ok (_, true) => true | _ => false) &&
          (ref.generics.constGenerics.all fun c => (constIntVal? c).isSome) &&
          (ref.generics.traitRefs.all fun tr =>
            match llbcTraitArgKey? krate ti.ptrSize tr (fuel - 1) with
            | .ok (some tk) => (hasCustomBoxAllocInTraitKey? tk).isNone
            | .ok none => true
            | .error _ => false) &&
          (ref.generics.types.all fun t =>
            (monoTy? krate ti t (fuel - 1)).isOk || zeroLenElemCanBePointeeOnly? krate ti t (fuel - 1))
        | .Enum _ =>
          !(ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate)) &&
          !(ref.generics.types.any fun t => (hasCustomBoxAllocInKey? (llbcNominalTyKey krate ti.ptrSize t)).isSome) &&
          (lookupRawLayout krate ti.triple td ref.generics).isSome &&
          (match monoPointeeInfo? krate ti ty (fuel - 1) with | .ok (_, true) => true | _ => false) &&
          (ref.generics.constGenerics.all fun c => (constIntVal? c).isSome) &&
          (ref.generics.traitRefs.all fun tr =>
            match llbcTraitArgKey? krate ti.ptrSize tr (fuel - 1) with
            | .ok (some tk) => (hasCustomBoxAllocInTraitKey? tk).isNone
            | .ok none => true
            | .error _ => false) &&
          (ref.generics.types.all fun t => (monoTy? krate ti t (fuel - 1)).isOk)
    | _ => false

  private partial def tyHasUnbackedOpaqueInhab (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 24) : Bool :=
    if fuel == 0 then false
    else match normalizeMonoTy krate ty with
      | .Array elem len =>
        if constIntVal? len == some 0 then false
        else tyHasUnbackedOpaqueInhab krate ti elem (fuel - 1)
      | .Pattern base _ => tyHasUnbackedOpaqueInhab krate ti base (fuel - 1)
      | .Ref pt _ =>
        if (vtablePointeeTraitId? krate pt).isSome then false
        else tyHasUnbackedOpaqueInhab krate ti pt (fuel - 1)
      | .Adt ref =>
        if ref.builtin == some .Str then false
        else
          let td? := getTypeDecl? krate ref.id
          let effGen := match td? with
            | some td => effectiveTypeDeclGenerics td ref.generics
            | none => ref.generics
          if ref.builtin == some .Box then
            let ptBad := match effGen.types.head? with
              | some pt => tyHasUnbackedOpaqueInhab krate ti pt (fuel - 1)
              | none => false
            let allocBad := match effGen.types[1]? with
              | some al => tyHasUnbackedOpaqueInhab krate ti al (fuel - 1)
              | none => false
            ptBad || allocBad
          else match td? with
            | none => true
            | some td =>
              if td.isBox then
                let ptBad := match effGen.types.head? with
                  | some pt => tyHasUnbackedOpaqueInhab krate ti pt (fuel - 1)
                  | none => false
                let allocBad := match effGen.types[1]? with
                  | some al => tyHasUnbackedOpaqueInhab krate ti al (fuel - 1)
                  | none => false
                ptBad || allocBad
              else if td.isNonNull || td.isDynMetadata || td.isPhantomPinned || td.isGlobalAlloc then
                false
              else if td.isUnsafeWrapper || td.isPhantomData then
                match effGen.types.head? with
                | some inner => tyHasUnbackedOpaqueInhab krate ti inner (fuel - 1)
                | none => false
              else if typeDeclHasComplexCustomMarkerImpl krate td then
                true
              else match td.kind with
                | .Union _ => false
                | .Alias inner => tyHasUnbackedOpaqueInhab krate ti (substTy ref.generics inner) (fuel - 1)
                | .Struct fs =>
                  fs.any fun f => tyHasUnbackedOpaqueInhab krate ti (substTy ref.generics f.ty) (fuel - 1)
                | .Enum vs =>
                  !(vs.any (·.fields.isEmpty)) &&
                  vs.any fun v => v.fields.any fun f => tyHasUnbackedOpaqueInhab krate ti (substTy ref.generics f.ty) (fuel - 1)
                | .Opaque =>
                  let hasEntry :=
                    !typeDeclHasComplexCustomMarkerImpl krate td &&
                    !(ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate)) &&
                    !(ref.generics.types.any fun t => (hasCustomBoxAllocInKey? (llbcNominalTyKey krate ti.ptrSize t)).isSome) &&
                    (ref.generics.constGenerics.all fun c => (constIntVal? c).isSome) &&
                    (ref.generics.traitRefs.all fun tr =>
                      match llbcTraitArgKey? krate ti.ptrSize tr (fuel - 1) with
                      | .ok (some tk) => (hasCustomBoxAllocInTraitKey? tk).isNone
                      | .ok none => true
                      | .error _ => false) &&
                    (ref.generics.types.all fun argT =>
                      (monoTy? krate ti argT (fuel - 1) (witnessMode := true)).isOk ||
                      (monoPointeeInfo? krate ti argT (fuel - 1) (allowFloat := true)).isOk) &&
                    match lookupRawLayout krate ti.triple td ref.generics with
                    | none => false
                    | some rawLay =>
                      if td.isRealStdJoinHandle krate then
                        (monoTy? krate ti (.Adt ref) (fuel - 1) (overrideLay? := some rawLay)).isOk &&
                        (monoPointeeInfoWithStatus? krate ti (.Adt ref) (fuel - 1) (overrideLay? := some rawLay)).isOk
                      else
                        (monoPointeeInfoWithStatus? krate ti (.Adt ref) (fuel - 1) (overrideLay? := some rawLay)).isOk
                  !hasEntry
                | .Error _ => true
      | .TypeVar _ | .Error _ => true
      | _ => false

  private partial def tyHasUnbackedOpaqueCutoff (krate : Crate) (ti : TargetInfo) (ty : Ty)
      (needInhab : Bool := true) (needMarkers : Bool := true) (fuel : Nat := 24) : Bool :=
    if !needInhab && !needMarkers then false
    else if fuel == 0 then true
    else match normalizeMonoTy krate ty with
      | .Array elem len =>
        let nextInhab := needInhab && !(constIntVal? len == some 0)
        tyHasUnbackedOpaqueCutoff krate ti elem nextInhab needMarkers (fuel - 1)
      | .Slice elem | .Pattern elem _ =>
        tyHasUnbackedOpaqueCutoff krate ti elem needInhab needMarkers (fuel - 1)
      | .Ref pt _ =>
        if (vtablePointeeTraitId? krate pt).isSome || !needInhab then false
        else tyHasUnbackedOpaqueCutoff krate ti pt true false (fuel - 1)
      | .PtrMetadata pt =>
        if !needInhab then false
        else tyHasUnbackedOpaqueCutoff krate ti pt true false (fuel - 1)
      | .Adt ref =>
        if ref.builtin == some .Str then false
        else
          let td? := getTypeDecl? krate ref.id
          let effGen := match td? with
            | some td => effectiveTypeDeclGenerics td ref.generics
            | none => ref.generics
          if ref.builtin == some .Box then
            if !needInhab then false
            else
              let ptBad := match effGen.types.head? with
                | some pt => tyHasUnbackedOpaqueCutoff krate ti pt true false (fuel - 1)
                | none => true
              let allocBad := match effGen.types[1]? with
                | some al => tyHasUnbackedOpaqueCutoff krate ti al true false (fuel - 1)
                | none => false
              ptBad || allocBad
          else match td? with
            | none => true
            | some td =>
              if td.isBox then
                if !needInhab then false
                else
                  let ptBad := match effGen.types.head? with
                    | some pt => tyHasUnbackedOpaqueCutoff krate ti pt true false (fuel - 1)
                    | none => true
                  let allocBad := match effGen.types[1]? with
                    | some al => tyHasUnbackedOpaqueCutoff krate ti al true false (fuel - 1)
                    | none => false
                  ptBad || allocBad
              else if td.isNonNull || td.isDynMetadata || td.isPhantomPinned || td.isGlobalAlloc then
                false
              else if td.isPhantomData then
                if !needMarkers then false
                else match effGen.types.head? with
                  | some inner => tyHasUnbackedOpaqueCutoff krate ti inner false true (fuel - 1)
                  | none => false
              else if td.isUnsafeWrapper then
                match effGen.types.head? with
                | some inner => tyHasUnbackedOpaqueCutoff krate ti inner needInhab needMarkers (fuel - 1)
                | none => true
              else if typeDeclHasComplexCustomMarkerImpl krate td then
                true
              else match td.kind with
                | .Alias inner =>
                  tyHasUnbackedOpaqueCutoff krate ti (substTy ref.generics inner) needInhab needMarkers (fuel - 1)
                | .Struct fs | .Union fs =>
                  fs.any fun f =>
                    tyHasUnbackedOpaqueCutoff krate ti (substTy ref.generics f.ty) needInhab needMarkers (fuel - 1)
                | .Enum vs =>
                  let nextInhab := needInhab && !(vs.any (·.fields.isEmpty))
                  if !nextInhab && !needMarkers then false
                  else
                    vs.any fun v => v.fields.any fun f =>
                      tyHasUnbackedOpaqueCutoff krate ti (substTy ref.generics f.ty) nextInhab needMarkers (fuel - 1)
                | .Opaque =>
                  tyHasUnbackedOpaqueInhab krate ti (.Adt ref) fuel
                | .Error _ => true
      | .Scalar (.Float _) | .TypeVar _ | .Error _ | .DynTrait .. | .TraitType .. => true
      | _ => false

  partial def monoTy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
      (overrideLay? : Option RawLayout := none) (witnessMode : Bool := false) :
      Except String MiniRust.Ty := do
    if fuel == 0 then throw "monoTy? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Scalar (.Integer it) => return .Int (it.toMini ti.ptrSize)
    | .Scalar .Bool => return .Bool
    | .Scalar .Char => return IntType.charType
    | .Scalar (.Float f) =>
      if witnessMode then
        match witnessFloatSizeAlign? ti f with
        | some (sz, al) =>
          let u8IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }
          return .Tuple [(Size.ZERO, .Array (.Int u8IntTy) sz)]
            { «end» := ⟨sz⟩, align := ← mkAlign? al, packed_align := none } none
        | none => throw s!"unsupported float {f}"
      else throw s!"unsupported float {f}"
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array len"
      match monoTy? krate ti elem (fuel - 1) (witnessMode := witnessMode) with
      | .ok mElem => return .Array mElem n
      | .error err =>
        if !witnessMode && n == 0 && zeroLenElemCanBePointeeOnly? krate ti elem (min (fuel - 1) 16) then
          -- `[T; 0]` holds zero elements, so a `pointeeOnly` element with exact marker traits
          -- and an emitted oracle entry (e.g. `[FloatPhant<RC>; 0]`) is valid by value.
          let (mElem, _) ← monoTyOrPointee? krate ti elem true (fuel - 1)
          return .Array mElem 0
        else
          throw err
    | .Slice elem => return .Slice (← monoTy? krate ti elem (fuel - 1) (witnessMode := witnessMode))
    | .Ref pointee rk =>
      if let some vtTid := vtablePointeeTraitId? krate pointee then
        return .Ptr (.VTablePtr ⟨⟨UInt32.ofNat vtTid⟩⟩)
      if witnessMode then
        if tyHasUnbackedOpaqueInhab krate ti pointee 24 then
          throw "frontier pointee: unbacked opaque in witness pointer target"
        match monoPointeeInfo? krate ti pointee (fuel - 1) with
        | .ok (pi, _) => return .Ptr (.Ref rk.toMini pi)
        | .error err =>
          if (isSkippableMonoErr err || err.startsWith "frontier pointee: ") &&
              !tyHasUnbackedOpaqueInhab krate ti pointee 24 then
            let mk ← monoMetaKind? krate pointee (triple := ti.triple)
            let some inh := monoInhabited? krate ti pointee 48
              | throw "frontier pointee: inhabitedness depth limit"
            return .Ptr (.Ref rk.toMini (cutoffStubPointeeInfo mk inh))
          else if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            throw s!"frontier pointee: {err}"
          else
            throw err
      else
        checkRefPointeeValid? krate ti pointee false (fuel - 1)
        let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pointee (fuel - 1))
        return .Ptr (.Ref rk.toMini pi)
    | .RawPtr pointee _ =>
      if let some vtTid := vtablePointeeTraitId? krate pointee then
        return .Ptr (.VTablePtr ⟨⟨UInt32.ofNat vtTid⟩⟩)
      let mk ← monoMetaKind? krate pointee (triple := ti.triple)
      return .Ptr (.Raw mk)
    | .FnDef _ => return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
    | .FnPtr abi recvTy? isVariadic .. =>
      checkFnPtrAbi? krate abi recvTy? isVariadic
      return .Ptr .FnPtr
    | .Never =>
      return .Enum SpecMap.empty { signed := .Unsigned, size := ⟨1⟩ } .Invalid Size.ZERO Align.ONE
    | .DynTrait (some tid) _ _ _ => return .TraitObject ⟨⟨UInt32.ofNat tid⟩⟩
    | .DynTrait none _ _ _ => throw "out-of-scope: dyn-auto-trait: DynTrait without principal trait"
    | .PtrMetadata pointee =>
      match ← monoMetaKind? krate pointee (triple := ti.triple) with
      | .None => return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
      | .ElementCount => return .Int { signed := .Unsigned, size := ⟨ti.ptrSize⟩ }
      | .VTablePointer _ => return .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
    | .Pattern base pat =>
      let mBase ← monoTy? krate ti base (fuel - 1) (witnessMode := witnessMode)
      match ← computePrimPattern ti.ptrSize base pat with
      | some pp => return applyPrimPattern mBase pp
      | none => return mBase
    | .Adt ref =>
      if !witnessMode && (ref.generics.types.any (hasFloatInTy krate) || ref.generics.traitRefs.any (hasFloatInTraitRef krate)) then
        throw "unsupported float in generic args"
      if ref.builtin == some .Str then
        return .Slice (.Int { signed := .Unsigned, size := ⟨1⟩ })
      let td? := getTypeDecl? krate ref.id
      let effGen := match td? with
        | some td => effectiveTypeDeclGenerics td ref.generics
        | none => ref.generics
      if ref.builtin == some .Box then
        if let some pt := effGen.types.head? then
          checkBoxAlloc? krate ti effGen fuel
          if witnessMode then
            if tyHasUnbackedOpaqueInhab krate ti pt 24 then
              throw "frontier pointee: unbacked opaque in witness pointer target"
            match monoPointeeInfo? krate ti pt (fuel - 1) with
            | .ok (pi, _) => return .Ptr (.Box pi)
            | .error err =>
              if (isSkippableMonoErr err || err.startsWith "frontier pointee: ") &&
                  !tyHasUnbackedOpaqueInhab krate ti pt 24 then
                let mk ← monoMetaKind? krate pt (triple := ti.triple)
                let some inh := monoInhabited? krate ti pt 48
                  | throw "frontier pointee: inhabitedness depth limit"
                return .Ptr (.Box (cutoffStubPointeeInfo mk inh))
              else if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
                throw s!"frontier pointee: {err}"
              else
                throw err
          else
            checkRefPointeeValid? krate ti pt false (fuel - 1)
            let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pt (fuel - 1))
            return .Ptr (.Box pi)
      let some td := td? | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        if let some pt := effGen.types.head? then
          checkBoxAlloc? krate ti effGen fuel
          if witnessMode then
            if tyHasUnbackedOpaqueInhab krate ti pt 24 then
              throw "frontier pointee: unbacked opaque in witness pointer target"
            match monoPointeeInfo? krate ti pt (fuel - 1) with
            | .ok (pi, _) => return .Ptr (.Box pi)
            | .error err =>
              if (isSkippableMonoErr err || err.startsWith "frontier pointee: ") &&
                  !tyHasUnbackedOpaqueInhab krate ti pt 24 then
                let mk ← monoMetaKind? krate pt (triple := ti.triple)
                let some inh := monoInhabited? krate ti pt 48
                  | throw "frontier pointee: inhabitedness depth limit"
                return .Ptr (.Box (cutoffStubPointeeInfo mk inh))
              else if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
                throw s!"frontier pointee: {err}"
              else
                throw err
          else
            checkRefPointeeValid? krate ti pt false (fuel - 1)
            let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pt (fuel - 1))
            return .Ptr (.Box pi)
      if td.isNonNull then
        if let some pt := effGen.types.head? then
          let mk ← monoMetaKind? krate pt (triple := ti.triple)
          return .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
      if td.isDynMetadata then
        return .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
      if td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc then
        return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
      if typeDeclHasComplexCustomMarkerImpl krate td then
        throw s!"out-of-scope: complex-marker-impl: unsupported custom marker trait impl for `{td.itemMeta.name}` (#{ref.id})"
      if !witnessMode then
        for (argT, idx) in ref.generics.types.zipIdx do
          checkRefPointeeValid? krate ti argT (llbcAdtUsesTypeVarByValue krate td idx) (fuel - 1)
      let lay ← match overrideLay? <|> lookupRawLayout krate ti.triple td ref.generics with
        | some l => pure l
        | none =>
          let isTup := td.itemMeta.isBuiltinTuple || (match ref.builtin with | some (.Tuple _) => true | _ => false)
          match isTup || td.isUnsafeWrapper, td.kind with
          | true, .Struct fs =>
            let mut off : Nat := 0
            let mut maxAl : Nat := 1
            let mut fieldOffsets : List (Option Nat) := []
            let mut isUnsized : Bool := false
            for (f, idx) in fs.zipIdx do
              let fty := substTy ref.generics f.ty
              match ← monoLayoutStrategy? krate ti fty (fuel - 1) (allowFloat := witnessMode) with
              | .Sized fsz fal =>
                let al := fal.bytes.toNat
                let fOff := if al == 0 then off else ((off + al - 1) / al) * al
                fieldOffsets := fieldOffsets ++ [some fOff]
                off := fOff + fsz.bytes.toNat
                maxAl := max maxAl al
              | tail =>
                if idx + 1 == fs.length then
                  let tal := staticTailAlign tail
                  let alignedOff := if tal == 0 then off else ((off + tal - 1) / tal) * tal
                  fieldOffsets := fieldOffsets ++ [some alignedOff]
                  isUnsized := true
                else
                  throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
            let totalSz := if maxAl == 0 then off else ((off + maxAl - 1) / maxAl) * maxAl
            pure {
              size := if isUnsized then none else some totalSz
              align := if isUnsized then none else some maxAl
              discriminator := none
              inhabited := .True
              variantLayouts := [some { fieldOffsets, inhabited := .True, tagger := [] }]
              unionChunks := none
              repr := {}
            }
          | _, _ =>
            if td.isUnsafeWrapper && td.isOpaque then
              let some inner := effGen.types.head?
                | throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
              let innerMono ← monoTy? krate ti inner (fuel - 1) (witnessMode := witnessMode)
              match ← monoLayoutStrategy? krate ti inner (fuel - 1) (allowFloat := witnessMode) with
              | .Sized isz ial =>
                return .Tuple [(⟨0⟩, innerMono)]
                  { «end» := isz, align := ial, packed_align := none } none
              | _ =>
                return .Tuple []
                  { «end» := Size.ZERO, align := Align.ONE, packed_align := none } (some innerMono)
            else
              throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
      let isNonStruct := match td.kind with | .Union _ | .Enum _ => true | _ => false
      if isNonStruct && (lay.repr.reprAlgo == .Simd || (td.rawReprOptions ti.triple).reprAlgo == .Simd) then
        throw "out-of-scope: simd: #[repr(simd)] types are not modeled"
      match td.kind with
      | .Struct fs =>
        monoTupleTy? krate ti fs ((lay.variantLayouts[0]?).join) lay ref.generics fuel (witnessMode := witnessMode)
      | .Union fs =>
        let some vl := (lay.variantLayouts[0]?).join | throw "union missing variant layout"
        let some chunks := lay.unionChunks | throw "union missing chunks"
        let some sz := lay.size | throw "union missing size"
        let some al := lay.align | throw "union missing align"
        let mut ufields : List (Offset × MiniRust.Ty) := []
        for (f, idx) in fs.zipIdx do
          let some off := (vl.fieldOffsets[idx]?).join | throw "union missing field offset"
          let fty ← monoTy? krate ti (substTy ref.generics f.ty) (fuel - 1) (witnessMode := witnessMode)
          ufields := ufields ++ [(⟨off⟩, fty)]
        let mchunks :=
          if witnessMode then
            normalizeCellIntervals (ufields.foldl (fun acc (off, fty) =>
              acc ++ (witnessTyDataChunks ti.ptrSize fty).map (fun (o, s) => (⟨off.raw + o.raw⟩, s))) [])
          else
            chunks.map fun (o, s) => (⟨o⟩, ⟨s⟩)
        return .Union ufields mchunks ⟨sz⟩ (← mkAlign? al)
      | .Enum vs =>
        let some sz := lay.size | throw "enum missing size"
        let some al := lay.align | throw "enum missing align"
        let discTy : IntType := match vs.head? with
          | some v => v.discriminant.ty.toMini ti.ptrSize
          | none => { signed := .Signed, size := ⟨ti.ptrSize⟩ }
        let rawDisc ← match lay.discriminator with
          | some d => convertDiscriminator? ti.ptrSize vs d
          | none => pure .Invalid
        let mut vmap : SpecMap Int Variant := SpecMap.empty
        let mut inhabDiscs : List Int := []
        for (v, idx) in vs.zipIdx do
          let vl? := (lay.variantLayouts[idx]?).join
          let vty ← monoTupleTy? krate ti v.fields vl? lay ref.generics fuel (allowElided := true) (witnessMode := witnessMode)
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
        let enumTy : MiniRust.Ty := .Enum vmap discTy disc ⟨sz⟩ (← mkAlign? al)
        if witnessMode && ti.ptrSize == 8 && ti.isLittleEndian then
          let stubProg : MiniRust.Program := Id.run do
            let mut traitsMap : SpecMap MiniRust.TraitName (SpecSet MiniRust.TraitMethodName) := SpecMap.empty
            for tr? in krate.traitDecls do
              if let some tr := tr? then
                traitsMap := (traitsMap.insert ⟨⟨UInt32.ofNat tr.id⟩⟩ SpecSet.empty).2
            return {
              functions := SpecMap.empty
              start := ⟨⟨0⟩⟩
              globals := SpecMap.empty
              traits := traitsMap
              vtables := SpecMap.empty
            }
          if !(enumTy.checkWf MiniRust.X86_64 stubProg).isOk then
            throw s!"frontier pointee: opaque niche erased in witnessMode for `{td.itemMeta.name}` (#{ref.id})"
        return enumTy
      | .Alias inner => monoTy? krate ti (substTy ref.generics inner) (fuel - 1) (witnessMode := witnessMode)
      | .Opaque =>
        if td.isUnsafeWrapper then
          let some inner := effGen.types.head? | throw s!"{td.itemMeta.name} missing type arg"
          let innerMono ← monoTy? krate ti inner (fuel - 1) (witnessMode := witnessMode)
          match lay.size, lay.align, innerMono.metaKind == .None with
          | some sz, some al, true =>
            return .Tuple [(⟨0⟩, innerMono)]
              { «end» := ⟨sz⟩, align := ← mkAlign? al, packed_align := none } none
          | _, _, _ =>
            return .Tuple []
              { «end» := Size.ZERO, align := Align.ONE, packed_align := none } (some innerMono)
        else if td.isRealStdJoinHandle krate then
          match lay.size, lay.align with
          | some sz, some al =>
            if sz >= 2 * ti.ptrSize && al >= ti.ptrSize then
              let usizeIntTy : IntType := { signed := .Unsigned, size := ⟨ti.ptrSize⟩ }
              let u8IntTy : IntType := { signed := .Unsigned, size := ⟨1⟩ }
              let jhAl ← mkAlign? al
              return .Tuple [
                (Size.ZERO, .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull),
                (⟨ti.ptrSize⟩, .Int usizeIntTy),
                (⟨2 * ti.ptrSize⟩, .Array (.Int u8IntTy) (Int.ofNat (sz - 2 * ti.ptrSize)))
              ] { «end» := ⟨sz⟩, align := jhAl, packed_align := none } none
            else
              throw s!"std::thread::JoinHandle layout too small (size={sz}, align={al})"
          | _, _ =>
            throw s!"std::thread::JoinHandle missing concrete size/align"
        else if witnessMode then
          let (opi, _) ← monoPointeeInfo? krate ti ty (fuel - 1) (overrideLay? := overrideLay?)
          return opaqueWitnessTy opi
        else
          throw s!"cannot lower opaque TypeDecl `{td.itemMeta.name}`"
      | .Error _ => throw s!"cannot lower error TypeDecl `{td.itemMeta.name}`"
    | other => throw s!"cannot lower non-monomorphic Ty {repr other}"

  private partial def isDirectCutoffTargetAdt (krate : Crate) (ty : Ty) : Bool :=
    match normalizeMonoTy krate ty with
    | .Adt ref =>
      if ref.builtin.isSome then false
      else match getTypeDecl? krate ref.id with
        | none => true
        | some a =>
          !a.isBox && !a.isNonNull && !a.isDynMetadata && !a.isUnsafeWrapper &&
          !a.isPhantomData && !a.isPhantomPinned && !a.isGlobalAlloc &&
          !a.itemMeta.isBuiltinTuple
    | _ => false

  partial def monoTyOrPointee? (krate : Crate) (ti : TargetInfo) (ty : Ty)
      (allowPointeeOnly : Bool) (fuel : Nat := 32)
      (allowTopOmittedStub : Bool := false) : Except String (MiniRust.Ty × Bool) := do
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
      | some pp => return (applyPrimPattern bTy pp, bPo)
      | none => return (bTy, bPo)
    | .Ref pointee rk =>
      match monoTy? krate ti ty fuel with
      | .ok mty => return (mty, false)
      | .error err =>
        if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
          if let some vtTid := vtablePointeeTraitId? krate pointee then
            return (.Ptr (.VTablePtr ⟨⟨UInt32.ofNat vtTid⟩⟩), false)
          match monoPointeeInfo? krate ti pointee (fuel - 1) with
          | .ok (pi, _) => return (.Ptr (.Ref rk.toMini pi), false)
          | .error _ => return (← monoTy? krate ti ty fuel (witnessMode := true), true)
        else
          throw err
    | .Adt ref =>
      let isBox := ref.builtin == some .Box ||
        ((getTypeDecl? krate ref.id).map (·.isBox)).getD false
      if isBox then
        match monoTy? krate ti ty fuel with
        | .ok mty => return (mty, false)
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            let td? := getTypeDecl? krate ref.id
            let effGen := match td? with
              | some td => effectiveTypeDeclGenerics td ref.generics
              | none => ref.generics
            if let some pt := effGen.types.head? then
              if let .ok () := checkBoxAlloc? krate ti effGen fuel then
                if !tyHasUnbackedOpaqueInhab krate ti pt 24 then
                  match monoPointeeInfo? krate ti pt (fuel - 1) with
                  | .ok (pi, _) => return (.Ptr (.Box pi), false)
                  | .error _ => pure ()
            return (← monoTy? krate ti ty fuel (witnessMode := true), true)
          else
            throw err
      let isStrOrScalarBuiltin := ref.builtin == some .Str ||
        ((getTypeDecl? krate ref.id).map fun td => td.isNonNull || td.isDynMetadata).getD false
      if isStrOrScalarBuiltin then
        return (← monoTy? krate ti ty fuel, false)
      match monoTy? krate ti ty fuel with
      | .ok mty => return (mty, false)
      | .error err =>
        if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
          match monoTy? krate ti ty fuel (witnessMode := true) with
          | .ok wty => return (wty, true)
          | .error wErr =>
            if allowTopOmittedStub && isDirectCutoffTargetAdt krate ty &&
                !tyHasUnbackedOpaqueCutoff krate ti ty true true 24 then
              let (pi, _) ← monoPointeeInfo? krate ti ty fuel
              return (opaqueWitnessTy pi, true)
            else
              throw wErr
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
    | .FnDef _ | .FnPtr .. | .Never | .PtrMetadata _ => true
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
end

def oracleEntryRawMarkersEq (a b : OracleEntry) : Bool :=
  match a.pointeeInfo, b.pointeeInfo with
  | some pia, some pib =>
    a.rawUnpin?.getD pia.unpin == b.rawUnpin?.getD pib.unpin &&
    a.rawUnsafeUnpin?.getD pia.unpin == b.rawUnsafeUnpin?.getD pib.unpin
  | none, none =>
    a.rawUnpin? == b.rawUnpin? && a.rawUnsafeUnpin? == b.rawUnsafeUnpin?
  | _, _ => false

/-- Extract concrete `rustc` field byte offsets for a struct or tagless single-active-variant
    enum from its `RawLayout`, returning `none` otherwise (`R39C-H2`, `R40C-H4`). -/
def rawStructFieldOffsets? (td : TypeDecl) (rawLay : RawLayout) : Option (List Nat) :=
  match td.kind with
  | .Struct fs =>
    if fs.isEmpty then some []
    else ((rawLay.variantLayouts[0]?).join).bind fun vl =>
      if vl.fieldOffsets.length == fs.length then vl.fieldOffsets.mapM id else none
  | .Enum vs =>
    match rawLay.discriminator with
    | some (.Known vIdx) =>
      (vs[vIdx]?).bind fun v =>
        if v.fields.isEmpty then
          match (rawLay.variantLayouts[vIdx]?).join with
          | some vl => if vl.tagger.isEmpty then some [] else none
          | none => some []
        else ((rawLay.variantLayouts[vIdx]?).join).bind fun vl =>
          if vl.tagger.isEmpty && vl.fieldOffsets.length == v.fields.length then
            vl.fieldOffsets.mapM id
          else none
    | _ => none
  | _ => none

private def insertOracleEntryChecked {m : Type → Type} [Monad m] [MonadExcept String m]
    (entries : List OracleEntry) (e : OracleEntry) : m (List OracleEntry) := do
  let sameKey (cur : OracleEntry) : Bool :=
    cur.matchesKey e.declId e.typeArgKeys e.constArgs e.traitArgKeys
  match entries.find? sameKey with
  | none => return entries ++ [e]
  | some prev =>
    let sameRaw := oracleEntryRawMarkersEq prev e &&
      prev.markerTraitsExact == e.markerTraitsExact &&
      prev.isFreezeExact == e.isFreezeExact &&
      prev.isUnpinExact == e.isUnpinExact &&
      prev.isUnsafeUnpinExact == e.isUnsafeUnpinExact
    if prev.monoTy == e.monoTy && prev.pointeeInfo == e.pointeeInfo && prev.pointeeOnly == e.pointeeOnly &&
        (!prev.pointeeOnly || prev.pointeeFieldOffsets? == e.pointeeFieldOffsets?) && sameRaw then
      return entries
    else if prev.pointeeOnly && !e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
      return entries.map fun cur => if sameKey cur then e else cur
    else if !prev.pointeeOnly && e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo && sameRaw then
      return entries
    else
      throw s!"conflicting duplicate oracle entry for `{e.name}` (#{e.declId})"

/-- Lower `ty` into a concrete witness `MiniRust.Ty`, breaking recursion at `&`/`Box`
    boundaries with `cutoffStubPointeeInfo` and lowering truly `.Opaque` types to `opaqueWitnessTy`. -/
def monoWitnessTy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32)
    (overrideLay? : Option RawLayout := none) : Except String MiniRust.Ty :=
  monoTy? krate ti ty fuel overrideLay? (witnessMode := true)

private def synthTupleRawLayout? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (g : GenericArgs) (fuel : Nat := 32) (allowFloat : Bool := false) : Option RawLayout :=
  match td.kind with
  | .Struct fs =>
    match (do
      let mut off : Nat := 0
      let mut maxAl : Nat := 1
      let mut fieldOffsets : List (Option Nat) := []
      let mut isUnsized : Bool := false
      for (f, idx) in fs.zipIdx do
        let fty := substTy g f.ty
        match ← monoLayoutStrategy? krate ti fty fuel (allowFloat := allowFloat) with
        | .Sized fsz fal =>
          let al := fal.bytes.toNat
          let fOff := if al == 0 then off else ((off + al - 1) / al) * al
          fieldOffsets := fieldOffsets ++ [some fOff]
          off := fOff + fsz.bytes.toNat
          maxAl := max maxAl al
        | tail =>
          if idx + 1 == fs.length then
            let tal := staticTailAlign tail
            let alignedOff := if tal == 0 then off else ((off + tal - 1) / tal) * tal
            fieldOffsets := fieldOffsets ++ [some alignedOff]
            isUnsized := true
          else
            throw "unsized non-last field"
      let totalSz := if maxAl == 0 then off else ((off + maxAl - 1) / maxAl) * maxAl
      return {
        size := if isUnsized then none else some totalSz
        align := if isUnsized then none else some maxAl
        discriminator := none
        inhabited := .True
        variantLayouts := [some { fieldOffsets, inhabited := .True, tagger := [] }]
        unionChunks := none
        repr := {}
      } : Except String RawLayout) with
    | .ok lay => some lay
    | .error _ => none
  | _ => none

private def synthUnsafeWrapperRawLayout? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (g : GenericArgs) (fuel : Nat := 32) (allowFloat : Bool := false) : Option RawLayout :=
  if td.isOpaque then
    let effGen := effectiveTypeDeclGenerics td g
    match effGen.types.head? with
    | none => none
    | some inner =>
      match (monoLayoutStrategy? krate ti inner fuel (allowFloat := allowFloat)).toOption with
      | some (.Sized isz ial) =>
        some {
          size := some isz.bytes.toNat
          align := some ial.bytes.toNat
          discriminator := none
          inhabited := .True
          variantLayouts := [some { fieldOffsets := [some 0], inhabited := .True, tagger := [] }]
          unionChunks := none
          repr := { transparent := true }
        }
      | some _ =>
        some {
          size := none
          align := none
          discriminator := none
          inhabited := .True
          variantLayouts := [some { fieldOffsets := [some 0], inhabited := .True, tagger := [] }]
          unionChunks := none
          repr := { transparent := true }
        }
      | none => none
  else
    synthTupleRawLayout? krate ti td g fuel allowFloat

private def isConcreteConstExpr (c : ConstExpr) : Bool :=
  match c.kind with
  | .Var _ | .TraitConst _ _ => false
  | _ => true

mutual
  private def isConcreteTraitRef (tr : TraitRef) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      tr.traitGenerics.types.all (isConcreteTy · fuel') &&
      tr.traitGenerics.constGenerics.all isConcreteConstExpr &&
      tr.traitGenerics.traitRefs.all (isConcreteTraitRef · fuel') &&
      match tr.kind with
      | .Clause _ | .SelfId | .Unknown _ => false
      | .ParentClause b _ => isConcreteTraitRef b fuel'
      | .ItemClause b _ _ gatG =>
        isConcreteTraitRef b fuel' &&
        gatG.types.all (isConcreteTy · fuel') &&
        gatG.constGenerics.all isConcreteConstExpr &&
        gatG.traitRefs.all (isConcreteTraitRef · fuel')
      | .TraitImpl r =>
        r.generics.types.all (isConcreteTy · fuel') &&
        r.generics.constGenerics.all isConcreteConstExpr &&
        r.generics.traitRefs.all (isConcreteTraitRef · fuel')
      | .BuiltinOrAuto _ ps ts _ =>
        ps.all (isConcreteTraitRef · fuel') &&
        ts.all (fun (_, t) => isConcreteTy t fuel')
      | .Dyn => true
  termination_by structural fuel

  private def isConcreteTy (ty : Ty) (fuel : Nat := 16) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match ty with
      | .Scalar _ | .Never => true
      | .TypeVar _ | .TraitType _ _ _ | .Error _ => false
      | .Array elem len => isConcreteTy elem fuel' && isConcreteConstExpr len
      | .Slice p | .Ref p _ | .RawPtr p _ | .Pattern p _ | .PtrMetadata p => isConcreteTy p fuel'
      | .Adt ref =>
        ref.generics.types.all (isConcreteTy · fuel') &&
        ref.generics.constGenerics.all isConcreteConstExpr &&
        ref.generics.traitRefs.all (isConcreteTraitRef · fuel')
      | .FnDef fp =>
        fp.generics.types.all (isConcreteTy · fuel') &&
        fp.generics.constGenerics.all isConcreteConstExpr &&
        fp.generics.traitRefs.all (isConcreteTraitRef · fuel')
      | .FnPtr _ recvTy? _ inputs output? _ =>
        (match recvTy? with | some r => isConcreteTy r fuel' | none => true) &&
        inputs.all (isConcreteTy · fuel') &&
        (match output? with | some o => isConcreteTy o fuel' | none => true)
      | .DynTrait _ assocs _ _ =>
        assocs.all fun (_, _, _, t?) => match t? with | some t => isConcreteTy t fuel' | none => true
  termination_by structural fuel
end

private def collectConcreteInstsTy {α : Type}
    (onAdt : TypeDeclId → TypeDecl → GenericArgs → Ty → Option α)
    (krate : Crate) (ty : Ty) (fuel : Nat := 12) (recurseThroughPtr : Bool := true) : List α :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match ty with
    | .Adt ref =>
      let sub := ref.generics.types.flatMap (collectConcreteInstsTy onAdt krate · fuel' recurseThroughPtr)
      match getTypeDecl? krate ref.id with
      | some td =>
        match onAdt ref.id td ref.generics ty with
        | some hit => hit :: sub
        | none => sub
      | none => sub
    | .Slice p | .Array p _ | .Pattern p _ =>
      collectConcreteInstsTy onAdt krate p fuel' recurseThroughPtr
    | .Ref p _ | .RawPtr p _ | .PtrMetadata p =>
      if recurseThroughPtr then collectConcreteInstsTy onAdt krate p fuel' true else []
    | .FnPtr _ recvTy? _ inputs output? _ =>
      let rSub := match recvTy? with
        | some r => collectConcreteInstsTy onAdt krate r fuel' recurseThroughPtr
        | none => []
      let iSub := inputs.flatMap (collectConcreteInstsTy onAdt krate · fuel' recurseThroughPtr)
      let oSub := match output? with
        | some o => collectConcreteInstsTy onAdt krate o fuel' recurseThroughPtr
        | none => []
      rSub ++ iSub ++ oSub
    | _ => []

/-- Collect concrete built-in tuple and `PhantomData<T>` instantiations embedded inside `ty`. -/
def collectConcretePhantomAndTuplesTy (krate : Crate) (ty : Ty) (fuel : Nat := 12) :
    List (TypeDeclId × GenericArgs × Bool) :=
  collectConcreteInstsTy (fun id td g fullTy =>
    if td.itemMeta.isBuiltinTuple && !g.types.isEmpty && isConcreteTy fullTy then
      some (id, g, false)
    else if td.isPhantomData && td.hasNonLtParams && !g.types.isEmpty && isConcreteTy fullTy then
      some (id, g, true)
    else none) krate ty fuel true

/-- Collect concrete `UnsafeCell<T>` / `UnsafePinned<T>` instantiations embedded inside `ty`. -/
private def collectConcreteUnsafeWrappersTy (krate : Crate) (ty : Ty) (fuel : Nat := 12) :
    List (TypeDeclId × GenericArgs) :=
  collectConcreteInstsTy (fun id td g fullTy =>
    if td.isUnsafeWrapper && td.hasNonLtParams && !g.types.isEmpty && isConcreteTy fullTy then
      some (id, g)
    else none) krate ty fuel true

/-- Collect concrete `.Adt` instantiations whose `TypeDecl` has a polymorphic-invariant concrete
    `rustc` layout in `td.layouts` (such as `JoinHandle<T>` or pointer-indirected `DropGuard<T, A>`). -/
def collectConcretePolyInvariantTy (krate : Crate) (triple : String) (ty : Ty) (fuel : Nat := 12) :
    List (TypeDeclId × GenericArgs) :=
  collectConcreteInstsTy (fun id td g fullTy =>
    if (td.concretePolyInvariantLayout? krate triple).isSome && isConcreteTy fullTy then
      some (id, g)
    else none) krate ty fuel true

private def collectDirectPolyInvariantTy (krate : Crate) (triple : String) (ty : Ty) (fuel : Nat := 12) :
    List (TypeDeclId × GenericArgs) :=
  collectConcreteInstsTy (fun id td g fullTy =>
    if (td.concretePolyInvariantLayout? krate triple).isSome && isConcreteTy fullTy then
      some (id, g)
    else none) krate ty fuel false

/-- For a polymorphic-invariant struct `td` (such as `alloc::slice::...::to_vec::DropGuard<'a, T, A>`),
    if a pointer/ref field `&Inner<T0, ..., Tn>` forwards all of `td`'s type/const/trait parameters
    to `Inner`, collect concrete `GenericArgs` from `Inner.monoLayouts` so `td.layouts` can be reused
    without guessing any layout. -/
def collectFieldProjectedPolyInvInstances (krate : Crate) (td : TypeDecl) : List GenericArgs :=
  match td.kind with
  | .Struct fs =>
    fs.flatMap fun f =>
      let innerTy := match f.ty with
        | .Ref p _ | .RawPtr p _ => p
        | other => other
      match innerTy with
      | .Adt innerRef =>
        let tysMatch := innerRef.generics.types.length == td.generics.numTypes &&
          (innerRef.generics.types.zipIdx).all fun (t, i) =>
            match t with | .TypeVar v => v.depth == 0 && v.id == i | _ => false
        let constsMatch := innerRef.generics.constGenerics.length == td.generics.numConsts &&
          (innerRef.generics.constGenerics.zipIdx).all fun (c, i) =>
            match c.kind with | .Var v => v.depth == 0 && v.id == i | _ => false
        let clausesMatch := innerRef.generics.traitRefs.length == td.generics.numTraitClauses &&
          (innerRef.generics.traitRefs.zipIdx).all fun (tr, i) =>
            match tr.kind with | .Clause v => v.depth == 0 && v.id == i | _ => false
        if tysMatch && constsMatch && clausesMatch then
          match getTypeDecl? krate innerRef.id with
          | some innerTd =>
            innerTd.monoLayouts.filterMap fun (mg, _) =>
              if mg.types.length == td.generics.numTypes &&
                 mg.constGenerics.length == td.generics.numConsts &&
                 mg.traitRefs.length == td.generics.numTraitClauses &&
                 mg.types.all (isConcreteTy ·) then
                some mg
              else none
          | none => []
        else []
      | _ => []
  | _ => []

/-- True iff a synthesized tuple layout is uniquely determined by `rustc` (0-tuple, 1-tuple,
    or 1-ZST tuple), so declaration-order synthesis cannot disagree with `rustc`-baked CTFE/`RawMemory`. -/
def isDeterministicSynthTuple (td : TypeDecl) (lay : RawLayout) : Bool :=
  (match td.kind with | .Struct fs => fs.length <= 1 | _ => false) ||
  (lay.size == some 0 && lay.align == some 1)

mutual
  private def constExprHasRawMem (c : ConstExpr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      tyHasRawMem c.ty fuel' ||
      match c.kind with
      | .RawMemory _ _ => true
      | .FnDef fp | .FnPtr fp => fnPtrHasRawMem fp fuel'
      | .Global _ g | .RefGlobal _ g => genericArgsHasRawMem g fuel'
      | .SizeOf t | .AlignOf t | .TypeId t => tyHasRawMem t fuel'
      | .OffsetOf tref _ _ | .Discriminant tref _ => genericArgsHasRawMem tref.generics fuel'
      | .VTableRef tr | .TraitConst tr _ => traitRefHasRawMem tr fuel'
      | .Adt _ fs => fs.any (constExprHasRawMem · fuel')
      | .Repeat v cnt => constExprHasRawMem v fuel' || constExprHasRawMem cnt fuel'
      | .Call fp args => fnPtrHasRawMem fp fuel' || args.any (constExprHasRawMem · fuel')
      | .Cast inner => constExprHasRawMem inner fuel'
      | _ => false
  termination_by structural fuel

  private def tyHasRawMem (t : Ty) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match t with
      | .Adt ref => genericArgsHasRawMem ref.generics fuel'
      | .Array elem len => tyHasRawMem elem fuel' || constExprHasRawMem len fuel'
      | .Slice p | .Ref p _ | .RawPtr p _ | .Pattern p _ | .PtrMetadata p => tyHasRawMem p fuel'
      | .TraitType tr _ gatArgs => traitRefHasRawMem tr fuel' || genericArgsHasRawMem gatArgs fuel'
      | .FnDef fp => fnPtrHasRawMem fp fuel'
      | .FnPtr _ recvTy? _ inputs output? _ =>
        (match recvTy? with | some r => tyHasRawMem r fuel' | none => false) ||
        inputs.any (tyHasRawMem · fuel') ||
        (match output? with | some o => tyHasRawMem o fuel' | none => false)
      | .DynTrait _ assocs _ _ =>
        assocs.any fun (_, _, _, t?) => match t? with | some t' => tyHasRawMem t' fuel' | none => false
      | _ => false
  termination_by structural fuel

  private def genericArgsHasRawMem (g : GenericArgs) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      g.types.any (tyHasRawMem · fuel') ||
      g.constGenerics.any (constExprHasRawMem · fuel') ||
      g.traitRefs.any (traitRefHasRawMem · fuel')
  termination_by structural fuel

  private def traitRefHasRawMem (tr : TraitRef) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      genericArgsHasRawMem tr.traitGenerics fuel' ||
      match tr.kind with
      | .TraitImpl ref => genericArgsHasRawMem ref.generics fuel'
      | .ParentClause inner _ => traitRefHasRawMem inner fuel'
      | .ItemClause inner _ _ gatArgs => traitRefHasRawMem inner fuel' || genericArgsHasRawMem gatArgs fuel'
      | .BuiltinOrAuto _ parentTrs assocs _ =>
        parentTrs.any (traitRefHasRawMem · fuel') || assocs.any (fun p => tyHasRawMem p.2 fuel')
      | _ => false
  termination_by structural fuel

  private def fnPtrHasRawMem (fp : FnPtr) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      genericArgsHasRawMem fp.generics fuel' ||
      match fp.kind with
      | .Trait tr _ => traitRefHasRawMem tr fuel'
      | _ => false
  termination_by structural fuel
end

private def unsizeMetaHasRawMem (um : UnsizingMetadata) (fuel : Nat := 64) : Bool :=
  match um with
  | .Length c => constExprHasRawMem c fuel
  | .VTable tr c => traitRefHasRawMem tr fuel || constExprHasRawMem c fuel
  | .UnsizeClause tr | .CoerceUnsizedClause tr => traitRefHasRawMem tr fuel
  | _ => false

mutual
  private def placeHasRawMem (p : Place) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      tyHasRawMem p.ty fuel' ||
      match p.kind with
      | .Local _ => false
      | .Global _ g => genericArgsHasRawMem g fuel'
      | .Projection base elem =>
        placeHasRawMem base fuel' ||
        match elem with
        | .Index off _ => operandHasRawMem off fuel'
        | .Subslice f t _ => operandHasRawMem f fuel' || operandHasRawMem t fuel'
        | .Offset b _ => operandHasRawMem b fuel'
        | _ => false
  termination_by structural fuel

  private def operandHasRawMem (op : Operand) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match op with
      | .Copy p | .Move p => placeHasRawMem p fuel'
      | .Const c => constExprHasRawMem c fuel'
  termination_by structural fuel
end

private def rvalueHasRawMem (rv : Rvalue) (fuel : Nat := 64) : Bool :=
  match rv with
  | .Use op _ => operandHasRawMem op fuel
  | .Ref p _ | .RawPtr p _ | .Discriminant p => placeHasRawMem p fuel
  | .BinaryOp _ l r => operandHasRawMem l fuel || operandHasRawMem r fuel
  | .UnaryOp uo op =>
    operandHasRawMem op fuel ||
    match uo with
    | .Cast (.RawPtr t) | .Cast (.FnPtr t) | .Cast (.Transmute t) | .Cast (.Concretize t _) =>
      tyHasRawMem t fuel
    | .Cast (.Unsize t um _) => tyHasRawMem t fuel || unsizeMetaHasRawMem um fuel
    | .VTableLookup tref _ => genericArgsHasRawMem tref.generics fuel
    | _ => false
  | .NullaryOp _ t => tyHasRawMem t fuel
  | .Aggregate kind ops =>
    ops.any (operandHasRawMem · fuel) ||
    match kind with
    | .Adt tref _ _ => genericArgsHasRawMem tref.generics fuel
    | .Array elem len => tyHasRawMem elem fuel || constExprHasRawMem len fuel
    | .RawPtr elem _ => tyHasRawMem elem fuel
  | .Len p t sz? =>
    placeHasRawMem p fuel || tyHasRawMem t fuel ||
    (match sz? with | some c => constExprHasRawMem c fuel | none => false)
  | .Repeat v elem cnt =>
    operandHasRawMem v fuel || tyHasRawMem elem fuel || constExprHasRawMem cnt fuel
  | .ShallowInitBox op t => operandHasRawMem op fuel || tyHasRawMem t fuel
  | .Unsupported _ => false

private def callHasRawMem (c : Call) (fuel : Nat := 64) : Bool :=
  c.args.any (operandHasRawMem · fuel) ||
  match c.func with
  | .Regular fp => fnPtrHasRawMem fp fuel
  | .Move p => placeHasRawMem p fuel
  | .Const ce => constExprHasRawMem ce fuel

private def blockHasRawMem (b : Block) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    b.statements.any fun s =>
      match s with
      | .Assign dest rv => placeHasRawMem dest 64 || rvalueHasRawMem rv 64
      | .SetDiscriminant dest _ | .PlaceMention dest => placeHasRawMem dest 64
      | .Drop p fp _ uw => placeHasRawMem p 64 || fnPtrHasRawMem fp 64 || blockHasRawMem uw fuel'
      | .Assert d uw => operandHasRawMem d.cond 64 || blockHasRawMem uw fuel'
      | .Call c dest uw => callHasRawMem c 64 || placeHasRawMem dest 64 || blockHasRawMem uw fuel'
      | .Panic c uw => callHasRawMem c 64 || blockHasRawMem uw fuel'
      | .Switch d bs =>
        operandHasRawMem d.scrutinee 64 ||
        d.branches.any (fun p => constExprHasRawMem p.1 64) ||
        bs.any (blockHasRawMem · fuel')
      | .Loop body => blockHasRawMem body fuel'
      | _ => false
termination_by structural fuel

/-- Returns `true` iff any `GlobalDecl` in `krate` is CTFE/`RawMemory`-backed (`isCtfeOrRawMem`)
    or any `ConstExpr` anywhere in `krate` contains `ConstExprKind.RawMemory`. -/
def krateHasCtfeOrRawMem (krate : Crate) : Bool :=
  krate.globalDecls.any (fun gdOpt =>
    match gdOpt with
    | none => false
    | some gd =>
      gd.isCtfeOrRawMem ||
      tyHasRawMem gd.ty 64 ||
      (match gd.ptrMetadata with | some c => constExprHasRawMem c 64 | none => false) ||
      (match gd.value? with | some c => constExprHasRawMem c 64 | none => false) ||
      (match gd.initGenerics? with | some g => genericArgsHasRawMem g 64 | none => false) ||
      (match gd.vtableSelfTy with | some t => tyHasRawMem t 64 | none => false)) ||
  krate.funDecls.any (fun fdOpt =>
    match fdOpt with
    | none => false
    | some fd =>
      fd.signature.inputs.any (tyHasRawMem · 64) ||
      tyHasRawMem fd.signature.output 64 ||
      (match fd.intrinsicFallback? with | some (_, g) => genericArgsHasRawMem g 64 | none => false) ||
      (match fd.body with
       | none => false
       | some b => b.locals.any (fun l => tyHasRawMem l.ty 64) || blockHasRawMem b.body 128)) ||
  krate.typeDecls.any (fun tdOpt =>
    match tdOpt with
    | none => false
    | some td =>
      td.monoLayouts.any (fun (g, _) => genericArgsHasRawMem g 64) ||
      td.traitClauses.any (fun tc => genericArgsHasRawMem tc.generics 64) ||
      (match td.instantiatedGenerics? with | some g => genericArgsHasRawMem g 64 | none => false) ||
      match td.kind with
      | .Struct fs | .Union fs => fs.any (fun f => tyHasRawMem f.ty 64)
      | .Enum vs => vs.any (fun v => v.fields.any (fun f => tyHasRawMem f.ty 64))
      | .Alias inner => tyHasRawMem inner 64
      | _ => false) ||
  krate.traitDecls.any (fun tdOpt =>
    match tdOpt with
    | none => false
    | some td =>
      td.traitClauses.any (fun tc => genericArgsHasRawMem tc.generics 64) ||
      td.impliedClauses.any (fun tc => genericArgsHasRawMem tc.generics 64) ||
      td.methodSigs.any (fun msOpt =>
        match msOpt with
        | none => false
        | some ms => ms.inputs.any (tyHasRawMem · 64) || tyHasRawMem ms.output 64)) ||
  krate.traitImpls.any (fun tiOpt =>
    match tiOpt with
    | none => false
    | some ti =>
      ti.implTypeArgs.any (tyHasRawMem · 64) ||
      ti.implConstArgs.any (constExprHasRawMem · 64) ||
      ti.traitClauses.any (fun tc => genericArgsHasRawMem tc.generics 64) ||
      ti.impliedTraitRefs.any (traitRefHasRawMem · 64) ||
      ti.types.any (fun p => tyHasRawMem p.2 64) ||
      ti.typeClauses.any (fun p => p.2.any (traitRefHasRawMem · 64)) ||
      ti.consts.any (fun (_, _, g) => genericArgsHasRawMem g 64) ||
      ti.methods.any (fun p => fnPtrHasRawMem p.2 64)) ||
  krate.synthConstPtrs.any (fun sp =>
    tyHasRawMem sp.rootTy 64 ||
    (match sp.unsizeMeta? with | some um => unsizeMetaHasRawMem um 64 | none => false) ||
    sp.projs.any (fun p => tyHasRawMem p.2 64) ||
    match sp.root with
    | .global _ g => genericArgsHasRawMem g 64
    | .value c => constExprHasRawMem c 64
    | .fnPtr fp t => fnPtrHasRawMem fp 64 || tyHasRawMem t 64) ||
  krate.synthConstUnsizeCasts.any (fun su =>
    constExprHasRawMem su.inner 64 || tyHasRawMem su.srcTy 64 ||
    tyHasRawMem su.dstTy 64 || unsizeMetaHasRawMem su.unsizeMeta 64)

/-- Extract a concrete `LayoutOracle` from Charon's `TypeDecl.layouts` and `TypeDecl.monoLayouts`.
    `internTraitRef` maps each concrete `LLBC.TraitRef` attached to a monomorphic instantiation
    into the caller's `PolyBundle.traitRefs` table (for `HasRepr` associated-type checks). -/
def buildConcreteOracle {m : Type → Type} [Monad m] [MonadExcept String m]
    (krate : Crate) (ti : TargetInfo)
    (internTraitRef : TraitRef → m TraitRefId) : m LayoutOracle := do
  let hasCtfeOrRawMem := krateHasCtfeOrRawMem krate
  let addFromTy (allowPtrPolyInv : Bool) (t : Ty)
      (tm : Std.HashMap TypeDeclId (List GenericArgs))
      (pm : Std.HashMap TypeDeclId (List GenericArgs))
      (wm : Std.HashMap TypeDeclId (List GenericArgs))
      (im : Std.HashMap TypeDeclId (List GenericArgs)) :
      Bool × Std.HashMap TypeDeclId (List GenericArgs) × Std.HashMap TypeDeclId (List GenericArgs) ×
      Std.HashMap TypeDeclId (List GenericArgs) × Std.HashMap TypeDeclId (List GenericArgs) :=
    let (chTP, tm1, pm1) := (collectConcretePhantomAndTuplesTy krate t).foldl
      (fun (ch, accT, accP) (id, g, isPhantom) =>
        if isPhantom then
          let prev := accP.getD id []
          if !prev.any (fun pg => pg.types == g.types) then
            (true, accT, accP.insert id (prev ++ [g]))
          else (ch, accT, accP)
        else
          let prev := accT.getD id []
          if !prev.any (fun pg => pg.types == g.types) then
            (true, accT.insert id (prev ++ [g]), accP)
          else (ch, accT, accP)) (false, tm, pm)
    let (chW, wm1) := (collectConcreteUnsafeWrappersTy krate t).foldl
      (fun (ch, accW) (id, g) =>
        let prev := accW.getD id []
        if !prev.any (fun pg => pg.types == g.types) then
          (true, accW.insert id (prev ++ [g]))
        else (ch, accW)) (chTP, wm)
    let polyList :=
      if allowPtrPolyInv then collectConcretePolyInvariantTy krate ti.triple t
      else collectDirectPolyInvariantTy krate ti.triple t
    let (chI, im1) := polyList.foldl (fun (ch, accI) (id, g) =>
      let prev := accI.getD id []
      if !prev.any (fun pg => pg.types == g.types && pg.constGenerics == g.constGenerics) then
        (true, accI.insert id (prev ++ [g]))
      else (ch, accI)) (chW, im)
    (chI, tm1, pm1, wm1, im1)
  let mut maps : Std.HashMap TypeDeclId (List GenericArgs) ×
      Std.HashMap TypeDeclId (List GenericArgs) ×
      Std.HashMap TypeDeclId (List GenericArgs) ×
      Std.HashMap TypeDeclId (List GenericArgs) := ({}, {}, {}, {})
  let recordTy (allowPtrPolyInv : Bool) (t : Ty)
      (st : Bool × Std.HashMap TypeDeclId (List GenericArgs) ×
        Std.HashMap TypeDeclId (List GenericArgs) ×
        Std.HashMap TypeDeclId (List GenericArgs) ×
        Std.HashMap TypeDeclId (List GenericArgs)) :=
    let (ch, tm', pm', wm', im') := addFromTy allowPtrPolyInv t st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
    (st.1 || ch, tm', pm', wm', im')
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    for (g, _) in td.monoLayouts do
      for t in g.types do
        maps := (recordTy true t (false, maps)).2
      match td.kind with
      | .Struct fs | .Union fs =>
        for f in fs do
          maps := (recordTy true (substTy g f.ty) (false, maps)).2
      | .Enum vs =>
        for v in vs do
          for f in v.fields do
            maps := (recordTy true (substTy g f.ty) (false, maps)).2
      | _ => pure ()
    if !td.hasNonLtParams then
      match td.kind with
      | .Struct fs | .Union fs =>
        for f in fs do
          maps := (recordTy true f.ty (false, maps)).2
      | .Enum vs =>
        for v in vs do
          for f in v.fields do
            maps := (recordTy true f.ty (false, maps)).2
      | _ => pure ()
  for fdOpt in krate.funDecls do
    let some fd := fdOpt | continue
    if fd.generics.numTypes == 0 && fd.generics.numConsts == 0 && fd.generics.numTraitClauses == 0 then
      for t in fd.signature.inputs do
        maps := (recordTy true t (false, maps)).2
      maps := (recordTy true fd.signature.output (false, maps)).2
      if let some b := fd.body then
        for loc in b.locals do
          maps := (recordTy true loc.ty (false, maps)).2
  for gdOpt in krate.globalDecls do
    let some gd := gdOpt | continue
    if gd.generics.numTypes == 0 && gd.generics.numConsts == 0 && gd.generics.numTraitClauses == 0 then
      maps := (recordTy true gd.ty (false, maps)).2
  for tiOpt in krate.traitImpls do
    let some timpl := tiOpt | continue
    if timpl.generics.numTypes == 0 && timpl.generics.numConsts == 0 && timpl.generics.numTraitClauses == 0 then
      for t in timpl.implTypeArgs do
        maps := (recordTy true t (false, maps)).2
      for (_, t) in timpl.types do
        maps := (recordTy true t (false, maps)).2
  for round in [:4] do
    let allowPtrPolyInv := round == 0
    let mut changed := false
    for tdOpt in krate.typeDecls do
      let some td := tdOpt | continue
      let (extraTupleMap, _, extraWrapperMap, extraPolyInvMap) := maps
      let instLists : List GenericArgs :=
        (if (td.concretePolyInvariantLayout? krate ti.triple).isSome then
          (extraPolyInvMap.getD td.id []) ++ collectFieldProjectedPolyInvInstances krate td
        else []) ++
        (if td.itemMeta.isBuiltinTuple then extraTupleMap.getD td.id [] else []) ++
        (if td.isUnsafeWrapper && td.hasNonLtParams then extraWrapperMap.getD td.id [] else [])
      for eg in instLists do
        match td.kind with
        | .Struct fs | .Union fs =>
          for f in fs do
            let res := recordTy allowPtrPolyInv (substTy eg f.ty) (false, maps)
            if res.1 then changed := true
            maps := res.2
        | .Enum vs =>
          for v in vs do
            for f in v.fields do
              let res := recordTy allowPtrPolyInv (substTy eg f.ty) (false, maps)
              if res.1 then changed := true
              maps := res.2
        | .Opaque =>
          if td.isUnsafeWrapper then
            for t in eg.types do
              let res := recordTy allowPtrPolyInv t (false, maps)
              if res.1 then changed := true
              maps := res.2
        | _ => pure ()
    if !changed && round >= 1 then break
  let (extraTupleMap, extraPhantomMap, extraWrapperMap, extraPolyInvMap) := maps
  let unitRawLayout : RawLayout := {
    size := some 0
    align := some 1
    discriminator := none
    inhabited := .True
    variantLayouts := [some { fieldOffsets := [], inhabited := .True, tagger := [] }]
    unionChunks := none
    repr := {}
  }
  let mut entries : List OracleEntry := []
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isSkippableKind := match td.kind with
      | .Alias _ | .Error _ => true
      | _ => false
    let isDirectBuiltinPtr :=
      (td.isBox || td.isNonNull || td.isDynMetadata) &&
      (td.generics.numTypes > 0 ||
        (effectiveTypeDeclGenerics td { types := [], constGenerics := [], traitRefs := [] }).types.head?.isSome)
    if isDirectBuiltinPtr || isSkippableKind || typeDeclHasComplexCustomMarkerImpl krate td then
      continue
    let isNonCellOpaque := match td.kind with
      | .Opaque => !td.isUnsafeWrapper && !td.isRealStdJoinHandle krate
      | _ => false
    let baseInstances : List (GenericArgs × RawLayout) :=
      if !td.hasNonLtParams then
        match td.layouts.find? (fun p => p.1 == ti.triple) with
        | some (_, lay) => [({ types := [], constGenerics := [], traitRefs := [] }, lay)]
        | none => []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          (ls.find? (fun p => p.1 == ti.triple)).map fun (_, lay) => (g, lay)
    let instances : List (GenericArgs × RawLayout × Bool) :=
      let baseMarked := baseInstances.map fun (g, lay) => (g, lay, false)
      if td.itemMeta.isBuiltinTuple then
        let extras := (extraTupleMap.getD td.id []).filterMap fun eg =>
          if baseInstances.any (fun (bg, _) => bg.types == eg.types) then none
          else match synthTupleRawLayout? krate ti td eg with
            | some lay =>
              if !hasCtfeOrRawMem || isDeterministicSynthTuple td lay then some (eg, lay, true)
              else none
            | none => none
        baseMarked ++ extras
      else if td.isPhantomData && td.hasNonLtParams then
        let extras := (extraPhantomMap.getD td.id []).filterMap fun eg =>
          if baseInstances.any (fun (bg, _) => bg.types == eg.types) then none
          else some (eg, unitRawLayout, true)
        baseMarked ++ extras
      else if td.isUnsafeWrapper && td.hasNonLtParams then
        let extras := (extraWrapperMap.getD td.id []).filterMap fun eg =>
          if baseInstances.any (fun (bg, _) => bg.types == eg.types) then none
          else (synthUnsafeWrapperRawLayout? krate ti td eg).map fun lay => (eg, lay, true)
        baseMarked ++ extras
      else if (td.isPhantomData || td.isPhantomPinned || td.isGlobalAlloc) && !td.hasNonLtParams && baseInstances.isEmpty then
        [({ types := [], constGenerics := [], traitRefs := [] }, unitRawLayout, true)]
      else match td.concretePolyInvariantLayout? krate ti.triple with
        | some polyLay =>
          let directExtras := extraPolyInvMap.getD td.id []
          let projExtras := collectFieldProjectedPolyInvInstances krate td
          let allExtras := (directExtras ++ projExtras).foldl (fun (acc : List GenericArgs) eg =>
            if baseInstances.any (fun (bg, _) => bg.types == eg.types && bg.constGenerics == eg.constGenerics) ||
               acc.any (fun pg => pg.types == eg.types && pg.constGenerics == eg.constGenerics) then acc
            else acc ++ [eg]) []
          baseMarked ++ allExtras.map fun eg => (eg, polyLay, false)
        | none => baseMarked
    for (g, rawLay, _isSynth) in instances do
      let isNonStruct := match td.kind with | .Union _ | .Enum _ => true | _ => false
      if isNonStruct && (rawLay.repr.reprAlgo == .Simd || (td.rawReprOptions ti.triple).reprAlgo == .Simd) then
        continue
      let selfTy : Ty := .Adt { id := td.id, generics := g }
      if g.types.any (hasFloatInTy krate) || g.traitRefs.any (hasFloatInTraitRef krate) then
        continue
      let typeArgKeys := g.types.map (llbcNominalTyKey krate ti.ptrSize)
      if typeArgKeys.any (fun nk => (hasCustomBoxAllocInKey? nk).isSome || keyHasUnsupportedOrUnknown nk) then
        continue
      let constArgs? : Except String (List Int) := g.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => Except.ok v
        | none => Except.error "non-integer const arg"
      let constArgs ← match constArgs? with
        | .ok v => pure v
        | .error err =>
          if isSkippableMonoErr err then continue
          else throw s!"failed to lower const args for `{td.itemMeta.name}` (#{td.id}): {err}"
      let traitArgKeys ←
        match g.traitRefs.mapM (llbcTraitArgKey? krate ti.ptrSize) with
        | .ok keys => pure (normTraitArgKeys keys)
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " ||
             err.startsWith "unsupported ItemClause" || err.startsWith "unsupported ParentClause" ||
             err.startsWith "unsupported TraitRef:" || err.startsWith "cannot use negative TraitImpl" then
            continue
          else
            throw s!"failed to resolve trait args for `{td.itemMeta.name}` (#{td.id}): {err}"
      if traitArgKeys.any (fun k? => match k? with | some k => (hasCustomBoxAllocInTraitKey? k).isSome || traitKeyHasUnsupportedOrUnknown k | none => false) then
        continue
      let trIds ← g.traitRefs.mapM internTraitRef
      if isNonCellOpaque then
        -- Emit a `pointeeOnly` entry for opaque types that have a concrete `rustc` layout so
        -- declared `&Opaque<..>` / `Box<Opaque<..>>` fields resolve without allowing by-value use.
        match monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok (pi, ms) =>
          let witnessTy := opaqueWitnessTy pi
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            typeArgKeys
            constArgs
            traitArgKeys
            name := td.itemMeta.name
            traitRefs := trIds
            monoTy := witnessTy
            pointeeInfo := some pi
            rawUnpin? := some ms.unpin
            rawUnsafeUnpin? := some ms.unsafeUnpin
            markerTraitsExact := ms.pointeeExact
            freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
            unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
            unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
            pointeeOnly := true
            pointeeFieldOffsets? := rawStructFieldOffsets? td rawLay
          }
        | .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then pure ()
          else throw s!"failed to compute PointeeInfo for opaque `{td.itemMeta.name}` (#{td.id}): {err}"
      else
        match monoTy? krate ti selfTy (overrideLay? := some rawLay),
              monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) with
        | .ok mty, .ok (pi, ms) =>
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            typeArgKeys
            constArgs
            traitArgKeys
            name := td.itemMeta.name
            traitRefs := trIds
            monoTy := mty
            pointeeInfo := some pi
            rawUnpin? := some ms.unpin
            rawUnsafeUnpin? := some ms.unsafeUnpin
            markerTraitsExact := ms.pointeeExact
            freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
            unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
            unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
            pointeeOnly := false
          }
        | .error err, .ok (pi, ms) =>
          -- Emit a `pointeeOnly` frontier entry with a concrete `witnessTy` when `monoTy?` stopped
          -- behind `&`/`Box` (polymorphic recursion cutoff) or on an opaque field while `PointeeInfo`
          -- is known. Never downgrade malformed layouts or unexpected errors.
          if err.startsWith "frontier pointee: " || isSkippableMonoErr err then
            match monoWitnessTy? krate ti selfTy (overrideLay? := some rawLay) with
            | .ok witnessTy =>
              entries ← insertOracleEntryChecked entries {
                declId := td.id
                typeArgKeys
                constArgs
                traitArgKeys
                name := td.itemMeta.name
                traitRefs := trIds
                monoTy := witnessTy
                pointeeInfo := some pi
                rawUnpin? := some ms.unpin
                rawUnsafeUnpin? := some ms.unsafeUnpin
                markerTraitsExact := ms.pointeeExact
                freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
                unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
                unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
                pointeeOnly := true
                pointeeFieldOffsets? := rawStructFieldOffsets? td rawLay
              }
            | .error wErr =>
              if isSkippableMonoErr wErr || wErr.startsWith "frontier pointee: " then
                pure ()
              else
                throw s!"failed to lower witness layout for `{td.itemMeta.name}` (#{td.id}): {wErr}"
          else
            throw s!"failed to lower layout for `{td.itemMeta.name}` (#{td.id}): {err}"
        | _, .error err =>
          if isSkippableMonoErr err || err.startsWith "frontier pointee: " then
            match monoWitnessTy? krate ti selfTy (overrideLay? := some rawLay),
                  monoPointeeInfoWithStatus? krate ti selfTy (overrideLay? := some rawLay) (allowFloat := true) with
            | .ok witnessTy, .ok (pi, ms) =>
              entries ← insertOracleEntryChecked entries {
                declId := td.id
                typeArgKeys
                constArgs
                traitArgKeys
                name := td.itemMeta.name
                traitRefs := trIds
                monoTy := witnessTy
                pointeeInfo := some pi
                rawUnpin? := some ms.unpin
                rawUnsafeUnpin? := some ms.unsafeUnpin
                markerTraitsExact := ms.pointeeExact
                freezeExact? := if ms.freezeExact == ms.pointeeExact then none else some ms.freezeExact
                unpinExact? := if ms.unpinExact == ms.pointeeExact then none else some ms.unpinExact
                unsafeUnpinExact? := if ms.unsafeUnpinExact == ms.pointeeExact then none else some ms.unsafeUnpinExact
                pointeeOnly := true
                pointeeFieldOffsets? := rawStructFieldOffsets? td rawLay
              }
            | _, _ => pure ()
          else
            throw s!"failed to compute PointeeInfo for `{td.itemMeta.name}` (#{td.id}): {err}"
  return { entries }

end MiniRust.LLBC
