import MiniRust.LLBC.Syntax
import MiniRust.Poly.Syntax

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
open MiniRust.Poly (OracleEntry LayoutOracle ReprOptions TraitRefId ResolvedTy ResolvedTraitRef)

def getTypeDecl? (krate : Crate) (id : TypeDeclId) : Option TypeDecl :=
  (krate.typeDecls[id]?).join

def getTraitImpl? (krate : Crate) (id : TraitImplId) : Option TraitImpl :=
  (krate.traitImpls[id]?).join

def getFunDecl? (krate : Crate) (id : FunDeclId) : Option FunDecl :=
  (krate.funDecls[id]?).join

def getTraitDecl? (krate : Crate) (id : TraitDeclId) : Option TraitDecl :=
  (krate.traitDecls[id]?).join

def TypeDecl.isBox (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox" || td.itemMeta.name == "alloc::boxed::Box"

def TypeDecl.isNonNull (td : TypeDecl) : Bool :=
  td.itemMeta.name == "core::ptr::non_null::NonNull"

def TypeDecl.isUnsafeCell (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "UnsafeCell"

def TypeDecl.isPhantomPinned (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "PhantomPinned" || td.itemMeta.name == "core::marker::PhantomPinned"

def TypeDecl.isGlobalAlloc (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "Global" || td.itemMeta.name == "alloc::alloc::Global"

def TypeDecl.hasNonLtParams (td : TypeDecl) : Bool :=
  td.generics.numTypes > 0 || td.generics.numConsts > 0 || td.generics.numTraitClauses > 0

def TypeDecl.reprOptions (td : TypeDecl) (triple : String) : ReprOptions :=
  match td.layouts.find? (fun p => p.1 == triple) with
  | some (_, lay) => lay.repr
  | none =>
    match td.layouts.head? with
    | some (_, lay) => lay.repr
    | none =>
      match td.monoLayouts.head? with
      | some (_, ls) => (ls.head?.map (fun p => p.2.repr)).getD {}
      | none => {}

/-! ## Concrete Generic Substitution & Normalization -/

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
    | .FnPtr abi => .FnPtr abi
    | .DynTrait tid => .DynTrait tid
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
    | .ItemClause b aid cid => .ItemClause (substTraitRef env b) aid cid
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts =>
      .BuiltinOrAuto b (ps.map (substTraitRef env)) (ts.map fun (aid, t) => (aid, substTy env t))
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
    | .BuiltinOrAuto _ ps _ =>
      match ps[cid]? with
      | some p => expandConcreteTraitRef krate p (fuel - 1)
      | none => tr
    | _ => tr
  | .ItemClause base assocId cid =>
    let expBase := expandConcreteTraitRef krate base (fuel - 1)
    match expBase.kind with
    | .TraitImpl iref =>
      match getTraitImpl? krate iref.id with
      | some timpl =>
        match timpl.typeClauses.find? (fun p => p.1 == assocId) with
        | some (_, clauses) =>
          match clauses[cid]? with
          | some p => expandConcreteTraitRef krate (substTraitRef iref.generics p) (fuel - 1)
          | none => tr
        | none => tr
      | none => tr
    | _ => tr
  | _ => tr

partial def normalizeMonoTy (krate : Crate) (ty : Ty) (fuel : Nat := 16) : Ty :=
  if fuel == 0 then ty
  else match ty with
  | .TraitType tr assocId _ =>
    let tr := expandConcreteTraitRef krate tr
    match tr.kind with
    | .TraitImpl implRef =>
      match getTraitImpl? krate implRef.id with
      | some timpl =>
        match timpl.types.find? (fun p => p.1 == assocId) with
        | some (_, assocTy) =>
          normalizeMonoTy krate (substTy implRef.generics assocTy) (fuel - 1)
        | none => ty
      | none => ty
    | .BuiltinOrAuto _ _ assocTypes =>
      match assocTypes.find? (fun p => p.1 == assocId) with
      | some (_, assocTy) => normalizeMonoTy krate assocTy (fuel - 1)
      | none =>
        if assocId == 0 &&
           ((getTraitDecl? krate tr.traitDeclId).map (·.itemMeta.name)) == some "core::ptr::metadata::Pointee" then
          match tr.traitGenerics.types.head? with
          | some selfTy => .PtrMetadata (normalizeMonoTy krate selfTy (fuel - 1))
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
  | other => other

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

/-- Compute MiniRust's `PrimPattern` (half-open invalid/niche ranges) from a Charon `TypePattern`. -/
def computePrimPattern (ptrSize : Nat) (base : Ty) (pat : TypePattern) : Option PrimPattern :=
  match pat with
  | .NotNull =>
    match base with
    | .Ref _ _ | .RawPtr _ _ | .FnPtr _ => some .PatternedPtrNonNull
    | _ => none
  | _ =>
    match base with
    | .Scalar (.Integer it) =>
      let bits := it.byteSize ptrSize * 8
      let (minV, maxV) : Int × Int := match it with
        | .Unsigned _ => (0, (2 ^ bits : Nat) - 1)
        | .Signed _ => (-((2 ^ (bits - 1) : Nat) : Int), ((2 ^ (bits - 1) : Nat) : Int) - 1)
      let upper := maxV + 1
      match collectValidIntRanges minV maxV pat with
      | none => none
      | some raw =>
        let sorted := raw.foldr insertRangeSorted []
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
          if niches.isEmpty then none else some (.PatternedInt niches)
    | _ => none

/-! ## Raw Layout Lookup & Monomorphic Lowering -/

private def constIntVal? (c : ConstExpr) : Option Int :=
  match c.kind with
  | .Integer iv => some iv.value
  | .Bool b => some (if b then 1 else 0)
  | _ => none

private def sameConstArg (a b : ConstExpr) : Bool :=
  match constIntVal? a, constIntVal? b with
  | some x, some y => x == y
  | _, _ => a == b

private def sameConstArgs : List ConstExpr → List ConstExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => sameConstArg a b && sameConstArgs as bs
  | _, _ => false

mutual
  private partial def sameMonoTyList (ts1 ts2 : List Ty) (fuel : Nat := 32) : Bool :=
    match ts1, ts2 with
    | [], [] => true
    | t1 :: rest1, t2 :: rest2 =>
      sameMonoTy t1 t2 fuel && sameMonoTyList rest1 rest2 fuel
    | _, _ => false

  private partial def sameMonoTy (t1 t2 : Ty) (fuel : Nat := 32) : Bool :=
    if fuel == 0 then t1 == t2
    else
      match t1, t2 with
      | .Adt r1, .Adt r2 =>
        r1.id == r2.id && r1.builtin == r2.builtin &&
        sameMonoTyList r1.generics.types r2.generics.types (fuel - 1) &&
        sameConstArgs r1.generics.constGenerics r2.generics.constGenerics
      | .Array e1 l1, .Array e2 l2 =>
        sameMonoTy e1 e2 (fuel - 1) && sameConstArg l1 l2
      | .Slice e1, .Slice e2 => sameMonoTy e1 e2 (fuel - 1)
      | .Ref p1 k1, .Ref p2 k2 => k1 == k2 && sameMonoTy p1 p2 (fuel - 1)
      | .RawPtr p1 k1, .RawPtr p2 k2 => k1 == k2 && sameMonoTy p1 p2 (fuel - 1)
      | .Pattern b1 p1, .Pattern b2 p2 => sameMonoTy b1 b2 (fuel - 1) && beqPattern p1 p2
      | .PtrMetadata p1, .PtrMetadata p2 => sameMonoTy p1 p2 (fuel - 1)
      | .Scalar s1, .Scalar s2 => s1 == s2
      | .FnPtr a1, .FnPtr a2 => a1 == a2
      | .DynTrait d1, .DynTrait d2 => d1 == d2
      | .Never, .Never => true
      | _, _ => t1 == t2
end

private def lookupRawLayout (krate : Crate) (triple : String) (td : TypeDecl)
    (g : GenericArgs) : Option RawLayout :=
  if !td.hasNonLtParams then
    (td.layouts.find? (fun p => p.1 == triple)).map Prod.snd
  else
    let normTarget := g.types.map (normalizeMonoTy krate)
    let found := td.monoLayouts.find? fun (key, _) =>
      sameMonoTyList (key.types.map (normalizeMonoTy krate)) normTarget &&
      sameConstArgs key.constGenerics g.constGenerics
    found.bind fun (_, ls) => (ls.find? (fun p => p.1 == triple)).map Prod.snd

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
  msg.startsWith "unsupported Box with non-1-ZST allocator"

mutual
  private partial def checkBoxAlloc? (krate : Crate) (ti : TargetInfo) (g : GenericArgs)
      (fuel : Nat) : Except String Unit := do
    if let some allocTy := g.types[1]? then
      let isStdGlobal := match normalizeMonoTy krate allocTy with
        | .Adt aref => ((getTypeDecl? krate aref.id).map TypeDecl.isGlobalAlloc).getD false
        | _ => false
      if !isStdGlobal then
        let lay ← monoLayoutStrategy? krate ti allocTy (fuel - 1)
        if lay != .Sized Size.ZERO Align.ONE then
          throw s!"unsupported Box with non-1-ZST allocator layout {repr lay}"

  partial def monoMetaKind? (krate : Crate) (ty : Ty) (fuel : Nat := 32) :
      Except String PointerMetaKind := do
    if fuel == 0 then throw "monoMetaKind? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Slice _ => return .ElementCount
    | .DynTrait tid? => return .VTablePointer ⟨⟨UInt32.ofNat (tid?.getD 0)⟩⟩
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
    | .Scalar _ | .Array _ _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _
    | .Never | .PtrMetadata _ => return .None
    | other => throw s!"cannot lower non-monomorphic Ty {repr other}"

  partial def monoLayoutStrategy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32) :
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
    | .FnPtr _ => return .Sized ⟨ti.ptrSize⟩ ptrAl
    | .Pattern b _ => monoLayoutStrategy? krate ti b (fuel - 1)
    | .PtrMetadata pointee =>
      match ← monoMetaKind? krate pointee with
      | .None => return .Sized Size.ZERO Align.ONE
      | _ => return .Sized ⟨ti.ptrSize⟩ ptrAl
    | .DynTrait tid? => return .TraitObject ⟨⟨UInt32.ofNat (tid?.getD 0)⟩⟩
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
      let some lay := lookupRawLayout krate ti.triple td ref.generics
        | throw s!"missing layout for `{td.itemMeta.name}` (#{ref.id})"
      match lay.size, lay.align with
      | some sz, some al => return .Sized ⟨sz⟩ (← mkAlign? al)
      | _, _ =>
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
          if td.isUnsafeCell then
            let some inner := ref.generics.types.head? | throw "UnsafeCell missing type arg"
            let tail ← monoLayoutStrategy? krate ti inner (fuel - 1)
            return .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } tail
          else
            throw s!"unsized opaque non-struct `{td.itemMeta.name}` (#{ref.id})"
        | _ => throw s!"unsized non-struct `{td.itemMeta.name}` (#{ref.id})"
    | other => throw s!"cannot compute mono layout for {repr other}"

  partial def monoFreezeAndUnpin? (krate : Crate) (ty : Ty) (fuel : Nat := 32) :
      Except String (Bool × Bool × Bool) := do
    if fuel == 0 then return (true, true, false)
    match normalizeMonoTy krate ty with
    | .Array e _ | .Slice e | .Pattern e _ => monoFreezeAndUnpin? krate e (fuel - 1)
    | .DynTrait _ => return (false, false, false)
    | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ | .Never | .PtrMetadata _ =>
      return (true, true, true)
    | .Adt ref =>
      if ref.builtin == some .Str || ref.builtin == some .Box then
        return (true, true, true)
      let some td := getTypeDecl? krate ref.id | return (true, true, false)
      if td.isBox || td.isNonNull then return (true, true, true)
      if !td.hasNonLtParams then
        if let some mt := td.markerTraits then
          return (mt.isFreeze, mt.isUnpin, true)
      if td.isUnsafeCell then
        let (_, u, exact) ← match ref.generics.types.head? with
          | some inner => monoFreezeAndUnpin? krate inner (fuel - 1)
          | none => pure (true, true, true)
        return (false, u, exact)
      if td.isPhantomPinned then
        return (true, false, true)
      let foldFields (fs : List FieldDecl) : Except String (Bool × Bool × Bool) := do
        let mut fr := true
        let mut up := true
        let mut ex := true
        for f in fs do
          let (ff, fu, fe) ← monoFreezeAndUnpin? krate (substTy ref.generics f.ty) (fuel - 1)
          fr := fr && ff
          up := up && fu
          ex := ex && fe
        return (fr, up, ex)
      match td.kind with
      | .Struct fs | .Union fs => foldFields fs
      | .Enum vs =>
        let mut fr := true
        let mut up := true
        let mut ex := true
        for v in vs do
          let (vf, vu, ve) ← foldFields v.fields
          fr := fr && vf
          up := up && vu
          ex := ex && ve
        return (fr, up, ex)
      | .Alias inner => monoFreezeAndUnpin? krate (substTy ref.generics inner) (fuel - 1)
      | .Opaque | .Error _ => return (true, true, false)
    | _ => return (true, true, false)

  partial def monoUnsafeCells? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32) :
      Except String UnsafeCellStrategy := do
    if fuel == 0 then throw "monoUnsafeCells? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ | .Never | .PtrMetadata _ =>
      return .Sized []
    | .DynTrait _ => return .TraitObject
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
      if ref.builtin == some .Box then return .Sized []
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox || td.isNonNull then return .Sized []
      if td.isUnsafeCell then
        return allCellsStrategy (← monoLayoutStrategy? krate ti ty (fuel - 1))
      match monoFreezeAndUnpin? krate ty (fuel - 1) with
      | .ok (true, _, true) =>
        match td.kind with
        | .Enum _ | .Union _ => return .Sized []
        | .Struct _ =>
          if let .ok .None := monoMetaKind? krate ty (fuel - 1) then
            return .Sized []
        | _ => pure ()
      | _ => pure ()
      let some lay := lookupRawLayout krate ti.triple td ref.generics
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
      | .Struct fs | .Union fs =>
        let (sized, tail) ← addVariantFields fs ((lay.variantLayouts[0]?).join) []
        let normSized := normalizeCellIntervals sized
        match tail with
        | none => return .Sized normSized
        | some tc => return .Tuple normSized tc
      | .Enum vs =>
        let mut sized : List (Offset × Size) := []
        for (v, idx) in vs.zipIdx do
          let vl? := (lay.variantLayouts[idx]?).join
          if vl?.isSome then
            let (s', _) ← addVariantFields v.fields vl? sized
            sized := s'
        return .Sized (normalizeCellIntervals sized)
      | .Alias inner => monoUnsafeCells? krate ti (substTy ref.generics inner) (fuel - 1)
      | .Opaque | .Error _ => return .Sized []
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

  partial def monoInhabited (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32) : Bool :=
    if fuel == 0 then true
    else match normalizeMonoTy krate ty with
      | .Never => false
      | .Pattern b _ => monoInhabited krate ti b (fuel - 1)
      | .Array elem len =>
        match constIntVal? len with
        | some n => n == 0 || monoInhabited krate ti elem (fuel - 1)
        | none => true
      | .Slice _ => true
      | .Adt ref =>
        match getTypeDecl? krate ref.id with
        | some td =>
          if td.isBox || td.isNonNull || ref.builtin == some .Str || ref.builtin == some .Box then true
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
            match lookupRawLayout krate ti.triple td ref.generics with
            | some lay => evalInhabitedPred krate ti ref.generics fuel lay.inhabited
            | none => true
        | none => true
      | _ => true

  partial def monoPointeeInfo? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32) :
      Except String (PointeeInfo × Bool) := do
    let layout ← monoLayoutStrategy? krate ti ty fuel
    let (freeze, unpin, exact) ← monoFreezeAndUnpin? krate ty fuel
    let unsafe_cells ← monoUnsafeCells? krate ti ty fuel
    let inhabited := monoInhabited krate ti ty fuel
    return ({ layout, inhabited, unsafe_cells, freeze, unpin }, exact)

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

  partial def monoTy? (krate : Crate) (ti : TargetInfo) (ty : Ty) (fuel : Nat := 32) :
      Except String MiniRust.Ty := do
    if fuel == 0 then throw "monoTy? fuel exhausted"
    match normalizeMonoTy krate ty with
    | .Scalar (.Integer it) => return .Int (it.toMini ti.ptrSize)
    | .Scalar .Bool => return .Bool
    | .Scalar .Char => return IntType.charType
    | .Scalar (.Float f) => throw s!"unsupported float {f}"
    | .Array elem len =>
      let some n := constIntVal? len | throw "non-constant array len"
      return .Array (← monoTy? krate ti elem (fuel - 1)) n
    | .Slice elem => return .Slice (← monoTy? krate ti elem (fuel - 1))
    | .Ref pointee rk =>
      let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pointee (fuel - 1))
      return .Ptr (.Ref rk.toMini pi)
    | .RawPtr pointee _ =>
      let mk ← monoMetaKind? krate pointee
      return .Ptr (.Raw mk)
    | .FnDef _ => return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
    | .FnPtr _ => return .Ptr .FnPtr
    | .Never =>
      return .Enum SpecMap.empty { signed := .Unsigned, size := ⟨1⟩ } .Invalid Size.ZERO Align.ONE
    | .DynTrait tid? => return .TraitObject ⟨⟨UInt32.ofNat (tid?.getD 0)⟩⟩
    | .PtrMetadata pointee =>
      match ← monoMetaKind? krate pointee with
      | .None => return .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
      | .ElementCount => return .Int { signed := .Unsigned, size := ⟨ti.ptrSize⟩ }
      | .VTablePointer tid => return .Ptr (.VTablePtr tid)
    | .Pattern base pat =>
      let mBase ← monoTy? krate ti base (fuel - 1)
      match computePrimPattern ti.ptrSize base pat with
      | some pp => return .PatternedPrim mBase pp
      | none => return mBase
    | .Adt ref =>
      if ref.builtin == some .Str then
        return .Slice (.Int { signed := .Unsigned, size := ⟨1⟩ })
      if ref.builtin == some .Box then
        if let some pt := ref.generics.types.head? then
          checkBoxAlloc? krate ti ref.generics fuel
          let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pt (fuel - 1))
          return .Ptr (.Box pi)
      let some td := getTypeDecl? krate ref.id | throw s!"missing TypeDecl #{ref.id}"
      if td.isBox then
        if let some pt := ref.generics.types.head? then
          checkBoxAlloc? krate ti ref.generics fuel
          let (pi, _) ← tagFrontierPointeeErr (monoPointeeInfo? krate ti pt (fuel - 1))
          return .Ptr (.Box pi)
      if td.isNonNull then
        if let some pt := ref.generics.types.head? then
          let mk ← monoMetaKind? krate pt
          return .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
      let some lay := lookupRawLayout krate ti.triple td ref.generics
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
        let disc ← match lay.discriminator with
          | some d => convertDiscriminator? ti.ptrSize vs d
          | none => pure .Invalid
        let mut vmap : SpecMap Int Variant := SpecMap.empty
        for (v, idx) in vs.zipIdx do
          let vl? := (lay.variantLayouts[idx]?).join
          let vty ← monoTupleTy? krate ti v.fields vl? lay ref.generics fuel (allowElided := true)
          let mut tagger : SpecMap Offset (IntType × Int) := SpecMap.empty
          if let some vl := vl? then
            for (toff, iv) in vl.tagger do
              tagger := (tagger.insert ⟨toff⟩ (iv.ty.toMini ti.ptrSize, iv.value)).2
          vmap := (vmap.insert v.discriminant.value { ty := vty, tagger }).2
        return .Enum vmap discTy disc ⟨sz⟩ (← mkAlign? al)
      | .Alias inner => monoTy? krate ti (substTy ref.generics inner) (fuel - 1)
      | .Opaque =>
        if td.isUnsafeCell then
          let some inner := ref.generics.types.head? | throw "UnsafeCell missing type arg"
          let innerMono ← monoTy? krate ti inner (fuel - 1)
          match lay.size, lay.align with
          | some sz, some al =>
            return .Tuple [(⟨0⟩, innerMono)]
              { «end» := ⟨sz⟩, align := ← mkAlign? al, packed_align := none } none
          | _, _ =>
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
      return (.Array eTy n, ePo)
    | .Slice elem =>
      let (eTy, ePo) ← monoTyOrPointee? krate ti elem true (fuel - 1)
      return (.Slice eTy, ePo)
    | .Pattern base pat =>
      let (bTy, bPo) ← monoTyOrPointee? krate ti base true (fuel - 1)
      match computePrimPattern ti.ptrSize base pat with
      | some pp => return (.PatternedPrim bTy pp, bPo)
      | none => return (bTy, bPo)
    | .Adt ref =>
      let isStrOrBox := ref.builtin == some .Str || ref.builtin == some .Box ||
        ((getTypeDecl? krate ref.id).map fun td => td.isBox || td.isNonNull).getD false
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

  partial def monoResolvedTraitRef? (krate : Crate) (ti : TargetInfo) (tr : TraitRef)
      (fuel : Nat := 32) : Except String ResolvedTraitRef := do
    if fuel == 0 then throw "monoResolvedTraitRef? fuel exhausted"
    let tr := expandConcreteTraitRef krate tr
    match tr.kind with
    | .TraitImpl iref =>
      let rTys ← iref.generics.types.mapM fun t => do
        let (mty, isPo) ← monoTyOrPointee? krate ti t true (fuel - 1)
        let (pi, _) ← monoPointeeInfo? krate ti t (fuel - 1)
        return { ty := mty, pointee := pi, isPointeeOnly := isPo }
      let mConsts ← iref.generics.constGenerics.mapM fun c =>
        match constIntVal? c with
        | some v => pure v
        | none => throw "non-integer const arg"
      let rTrs ← iref.generics.traitRefs.mapM (monoResolvedTraitRef? krate ti · (fuel - 1))
      return .Impl iref.id rTys mConsts rTrs
    | .BuiltinOrAuto isNoop _ assocTypes =>
      if isNoop then return .NoopDestruct
      else
        let mut resolvedAssoc := assocTypes.filterMap fun (aid, aty) =>
          match monoTyOrPointee? krate ti aty true (fuel - 1), monoPointeeInfo? krate ti aty (fuel - 1) with
          | .ok (mty, isPo), .ok (pi, _) =>
            some (aid, { ty := mty, pointee := pi, isPointeeOnly := isPo })
          | _, _ => none
        if !(resolvedAssoc.any (·.1 == 0)) &&
           ((getTraitDecl? krate tr.traitDeclId).map (·.itemMeta.name)) == some "core::ptr::metadata::Pointee" then
          if let some selfTy := tr.traitGenerics.types.head? then
            let pmTy : Ty := .PtrMetadata selfTy
            match monoTyOrPointee? krate ti pmTy true (fuel - 1), monoPointeeInfo? krate ti pmTy (fuel - 1) with
            | .ok (mty, isPo), .ok (pi, _) =>
              resolvedAssoc := (0, { ty := mty, pointee := pi, isPointeeOnly := isPo }) :: resolvedAssoc
            | _, _ => pure ()
        return .Builtin tr.traitDeclId resolvedAssoc
    | .SelfId => return .Builtin tr.traitDeclId
    | .Dyn => return .Dyn tr.traitDeclId
    | .ParentClause base _ =>
      match (expandConcreteTraitRef krate base).kind with
      | .Dyn => return .Dyn tr.traitDeclId
      | _ => return .Builtin tr.traitDeclId
    | .Clause v => throw s!"cannot lower non-monomorphic TraitClause {repr v}"
    | .ItemClause base _ _ =>
      match (expandConcreteTraitRef krate base).kind with
      | .Dyn => return .Dyn tr.traitDeclId
      | _ => return .Builtin tr.traitDeclId
    | .Unknown msg => throw s!"unsupported TraitRef: {msg}"
end

mutual
  def llbcTyUsesTypeVarByValue (krate : Crate) (vid : Nat) (ty : Ty)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .TypeVar v => v.depth == 0 && v.id == vid
      | .Scalar _ | .Ref _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _
      | .Never | .DynTrait _ | .PtrMetadata _ => false
      | .Array e _ | .Slice e | .Pattern e _ =>
        llbcTyUsesTypeVarByValue krate vid e fuel'
      | .TraitType _ _ _ | .Error _ => true
      | .Adt ref =>
        if ref.builtin == some .Str || ref.builtin == some .Box then false
        else match getTypeDecl? krate ref.id with
        | none => true
        | some td => llbcTyArgListUsesByValue krate td vid ref.generics.types 0 fuel'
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
      if td.isBox || td.isNonNull then false
      else if td.isUnsafeCell then paramIdx == 0
      else match td.kind with
      | .Struct fs | .Union fs => llbcFieldListUsesTypeVarByValue krate paramIdx fs fuel'
      | .Enum vs => llbcVariantListUsesTypeVarByValue krate paramIdx vs fuel'
      | .Alias inner => llbcTyUsesTypeVarByValue krate paramIdx inner fuel'
      | .Opaque | .Error _ => true
  termination_by structural fuel
end

private def lowerInstanceTypeArgs? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (tys : List Ty) (forcePointeeOnly : Bool := false) :
    Except String (List MiniRust.Ty × List PointeeInfo × List Bool) := do
  let mut typeArgs : List MiniRust.Ty := []
  let mut typeArgPointees : List PointeeInfo := []
  let mut typeArgPo : List Bool := []
  for (t, idx) in tys.zipIdx do
    let allowPo := forcePointeeOnly || !llbcAdtUsesTypeVarByValue krate td idx
    let (mty, isPo) ← monoTyOrPointee? krate ti t allowPo
    let (pi, _) ← monoPointeeInfo? krate ti t
    typeArgs := typeArgs ++ [mty]
    typeArgPointees := typeArgPointees ++ [pi]
    typeArgPo := typeArgPo ++ [isPo]
  return (typeArgs, typeArgPointees, typeArgPo)

private def lowerInstanceTypeArgsWithRetry? (krate : Crate) (ti : TargetInfo) (td : TypeDecl)
    (tys : List Ty) (allowPointeeFrontier : Bool) :
    Except String (List MiniRust.Ty × List PointeeInfo × List Bool × Option String) :=
  -- Never retry enums with `forcePointeeOnly := true`: enum niche/discriminant layout depends on
  -- inner type niches that `PointeeInfo` erases, which would alias distinct enum instances.
  let canRetry := allowPointeeFrontier && match td.kind with
    | .Struct _ | .Union _ => true
    | _ => false
  match lowerInstanceTypeArgs? krate ti td tys false with
  | .ok (a, b, c) => .ok (a, b, c, none)
  | .error err =>
    if canRetry && (isSkippableMonoErr err || err.startsWith "frontier pointee: ") then
      match lowerInstanceTypeArgs? krate ti td tys true with
      | .ok (a, b, c) => .ok (a, b, c, some err)
      | .error err2 =>
        if isSkippableMonoErr err2 || err2.startsWith "frontier pointee: " then
          .error err
        else
          .error err2
    else
      .error err

private def insertOracleEntryChecked {m : Type → Type} [Monad m] [MonadExcept String m]
    (entries : List OracleEntry) (e : OracleEntry) : m (List OracleEntry) := do
  let sameKey (cur : OracleEntry) : Bool :=
    cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly
  match entries.find? sameKey with
  | none => return entries ++ [e]
  | some prev =>
    if prev.monoTy == e.monoTy && prev.pointeeInfo == e.pointeeInfo && prev.pointeeOnly == e.pointeeOnly then
      return entries
    else if prev.pointeeOnly && !e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo then
      return entries.map fun cur => if sameKey cur then e else cur
    else if !prev.pointeeOnly && e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo then
      return entries
    else
      throw s!"conflicting duplicate oracle entry for `{e.name}` (#{e.declId})"

/-- Extract a concrete `LayoutOracle` from Charon's `TypeDecl.layouts` and `TypeDecl.monoLayouts`.
    `internTraitRef` maps each concrete `LLBC.TraitRef` attached to a monomorphic instantiation
    into the caller's `PolyBundle.traitRefs` table (for `HasRepr` associated-type checks). -/
def buildConcreteOracle {m : Type → Type} [Monad m] [MonadExcept String m]
    (krate : Crate) (ti : TargetInfo)
    (internTraitRef : TraitRef → m TraitRefId) : m LayoutOracle := do
  let mut entries : List OracleEntry := []
  for tdOpt in krate.typeDecls do
    let some td := tdOpt | continue
    let isSkippableKind := match td.kind with
      | .Alias _ | .Error _ => true
      | _ => false
    if ((td.isBox || td.isNonNull) && td.generics.numTypes > 0) || isSkippableKind then
      continue
    let isNonCellOpaque := match td.kind with
      | .Opaque => !td.isUnsafeCell
      | _ => false
    let allowPointeeFrontier := match td.kind with
      | .Struct _ | .Union _ => true
      | _ => false
    let instances : List GenericArgs :=
      if !td.hasNonLtParams then
        if td.layouts.any (fun p => p.1 == ti.triple) then
          [{ types := [], constGenerics := [], traitRefs := [] }]
        else []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          if ls.any (fun p => p.1 == ti.triple) then some g else none
    for g in instances do
      let selfTy : Ty := .Adt { id := td.id, generics := g }
      let (typeArgs, typeArgPointees, typeArgPo, forcedErr?) ←
        match lowerInstanceTypeArgsWithRetry? krate ti td g.types allowPointeeFrontier with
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
        match monoPointeeInfo? krate ti selfTy with
        | .ok (pi, exact) =>
          let placeholder := placeholderTyForLayout pi.layout
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            name := td.itemMeta.name
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
            markerTraitsExact := exact
            pointeeOnly := true
          }
        | .error err =>
          if isSkippableMonoErr err then pure ()
          else throw s!"failed to compute PointeeInfo for opaque `{td.itemMeta.name}` (#{td.id}): {err}"
      else if forcedErr?.isSome then
        match monoPointeeInfo? krate ti selfTy with
        | .ok (pi, exact) =>
          let placeholder := placeholderTyForLayout pi.layout
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            name := td.itemMeta.name
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
            markerTraitsExact := exact
            pointeeOnly := true
          }
        | .error err =>
          if isSkippableMonoErr err then
            pure ()
          else
            throw s!"failed to compute PointeeInfo for `{td.itemMeta.name}` (#{td.id}): {err}"
      else
        match monoTy? krate ti selfTy, monoPointeeInfo? krate ti selfTy with
        | .ok mty, .ok (pi, exact) =>
          entries ← insertOracleEntryChecked entries {
            declId := td.id
            name := td.itemMeta.name
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := mty
            pointeeInfo := some pi
            markerTraitsExact := exact
            pointeeOnly := false
          }
        | .error err, .ok (pi, exact) =>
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
              constArgs
              traitRefs := trIds
              resolvedTraitArgs
              monoTy := placeholder
              pointeeInfo := some pi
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
  let mut entriesRev : List OracleEntry := []
  let mut stats : OracleAuditStats := {}
  let insertEntry (isLoc : Bool) (nm : String) (e : OracleEntry)
      (rev : List OracleEntry) (st : OracleAuditStats) :
      List OracleEntry × OracleAuditStats :=
    let sameKey (cur : OracleEntry) : Bool :=
      cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly
    match rev.find? sameKey with
    | none => (e :: rev, st)
    | some prev =>
      if prev.monoTy == e.monoTy && prev.pointeeInfo == e.pointeeInfo && prev.pointeeOnly == e.pointeeOnly then
        (rev, st)
      else if prev.pointeeOnly && !e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo then
        (rev.map fun cur => if sameKey cur then e else cur, st)
      else if !prev.pointeeOnly && e.pointeeOnly && prev.pointeeInfo == e.pointeeInfo then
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
    if (td.isBox || td.isNonNull) && td.generics.numTypes > 0 then
      stats := { stats with skippedTypeDeclsBox := stats.skippedTypeDeclsBox + 1 }
      continue
    if isSkippableKind then
      stats := { stats with skippedTypeDeclsAliasOrErr := stats.skippedTypeDeclsAliasOrErr + 1 }
      continue
    let isNonCellOpaque := match td.kind with
      | .Opaque => !td.isUnsafeCell
      | _ => false
    let allowPointeeFrontier := match td.kind with
      | .Struct _ | .Union _ => true
      | _ => false
    let instances : List GenericArgs :=
      if !td.hasNonLtParams then
        if td.layouts.any (fun p => p.1 == ti.triple) then
          [{ types := [], constGenerics := [], traitRefs := [] }]
        else []
      else
        td.monoLayouts.filterMap fun (g, ls) =>
          if ls.any (fun p => p.1 == ti.triple) then some g else none
    if instances.isEmpty then
      stats := { stats with
        skippedTypeDeclsNoLayout := stats.skippedTypeDeclsNoLayout + 1
        localSkippedTypeDeclsNoLayout := stats.localSkippedTypeDeclsNoLayout + (if isLoc then 1 else 0) }
      continue
    for g in instances do
      stats := { stats with
        candidateInstances := stats.candidateInstances + 1
        localCandidateInstances := stats.localCandidateInstances + (if isLoc then 1 else 0) }
      let selfTy : Ty := .Adt { id := td.id, generics := g }
      let (typeArgs, typeArgPointees, typeArgPo, forcedErr?) ←
        match lowerInstanceTypeArgsWithRetry? krate ti td g.types allowPointeeFrontier with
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
        match monoPointeeInfo? krate ti selfTy with
        | .ok (pi, exact) =>
          let placeholder := placeholderTyForLayout pi.layout
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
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
        match monoPointeeInfo? krate ti selfTy with
        | .ok (pi, exact) =>
          let placeholder := placeholderTyForLayout pi.layout
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := placeholder
            pointeeInfo := some pi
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
        match monoTy? krate ti selfTy, monoPointeeInfo? krate ti selfTy with
        | .ok mty, .ok (pi, exact) =>
          let (rev', st') := insertEntry isLoc nm {
            declId := td.id
            name := nm
            typeArgs
            typeArgPointees
            typeArgPointeeOnly := typeArgPo
            constArgs
            traitRefs := trIds
            resolvedTraitArgs
            monoTy := mty
            pointeeInfo := some pi
            markerTraitsExact := exact
            pointeeOnly := false
          } entriesRev stats
          entriesRev := rev'
          stats := { st' with
            fullEntries := st'.fullEntries + 1
            localFullEntries := st'.localFullEntries + (if isLoc then 1 else 0) }
        | .error err, .ok (pi, exact) =>
          if err.startsWith "frontier pointee: " || isSkippableMonoErr err then
            let placeholder := placeholderTyForLayout pi.layout
            let (rev', st') := insertEntry isLoc nm {
              declId := td.id
              name := nm
              typeArgs
              typeArgPointees
              typeArgPointeeOnly := typeArgPo
              constArgs
              traitRefs := trIds
              resolvedTraitArgs
              monoTy := placeholder
              pointeeInfo := some pi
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
