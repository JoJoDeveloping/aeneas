import Proofs.Aeneas.Sym.State
import Proofs.Aeneas.ITree.Effects

/-!
# Symbolic Borrow Reorganization (`ReorgStep`, `Reorg`, & Computable Runner) (`Aeneas.Sym.Reorg`)

Ports `LLBC#` symbolic borrow reorganization (`ReorgOne`, `Reorg`, `ReorgStep`, `applyReorgStep?`,
`applyReorgStep?_sound`, `runReorgTrace?`, `runReorgTrace?_sound`) over `SymState`:

1. **Loan & Borrow Ending / Activation Steps**:
   - `endMutLoan`: ends `.loanMut ℓ ty` at `h_loan` paired with unique `.borrowMut ℓ v_in` at `h_bor`,
     writing `v_in` back into `h_loan` and erasing `h_bor` to `.bot (.ref .erased ty .Mut)`.
   - `endShrLoan`: ends `.loanShr ℓ snap` at `h_loan` when `!Ω.containsBorrowShrRes ℓ`, restoring `snap`.
   - `endShrBorHole` (`[AU-2]`): hole-targeted ending of a dead `.borrowShr ℓ ty`, `.borrowRes ℓ ty`,
     or `.borrowFake ty` at an exact `h_bor : SymHole` (`h_bor ↦ .bot _`), never clobbering
     alphabetically earlier live copies.
   - `activateResBor`: two-phase borrow activation turning `.borrowRes ℓ ty` at `h_bor` and
     `.loanShr ℓ v` (or unborrowed `v`) at `h_loan` into `.borrowMut ℓ v` and `.loanMut ℓ ty`.
2. **Symbolic Value Expansion Steps**:
   - `expandSymTuple` / `expandSymBTuple`, `expandSymStruct` / `expandSymBStruct` (via `MiniRust.LLBC.Crate`),
     `expandSymBox` / `expandSymBBox`, `expandSymRefMut`, and `expandSymRefShr`.
3. **Pending Mutable-Borrow Splitting & Flat/DAG Abstraction Ending**:
   - `splitPendingMutBorrow` & `splitPendingMutBorrowMulti` splitting nested borrows inside
     `.borrowMut ℓ v_inner` across `A_outer` and `A_pipe` DAG abstractions, including Stage 3b-1
     linear `.borrowShr` transfer into `A_pipe`.
   - `endAbsFlat` & `endAbsDag` ending `A` with `A.canEndNow = true`, converting borrow outputs to
     fresh anonymous borrows/symbolics, releasing `projBorrows` / `symProj` links, removing `A`, and
     calling `Ω.removeParentAll A.id` (in `endAbsDag`) to unlock child DAG abstractions.
   - Note: `'static` region abstractions remain out-of-scope (`staticLoans` is immutable).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: `SymTy` / `SymVal` Reorganization Helpers & `SymState` Containment -/

section Helpers

mutual
  /-- Structural equality of `SymTraitRef` up to region annotations. -/
  def SymTraitRef.eqUpToRegions : SymTraitRef → SymTraitRef → Bool
    | .clause c1, .clause c2 => c1 == c2
    | .parentClause b1 c1, .parentClause b2 c2 => b1.eqUpToRegions b2 && (c1 == c2)
    | .itemClause b1 a1 c1, .itemClause b2 a2 c2 =>
      b1.eqUpToRegions b2 && (a1 == a2) && (c1 == c2)
    | .traitImpl i1 _ ts1 cs1 trs1, .traitImpl i2 _ ts2 cs2 trs2 =>
      (i1 == i2) && (cs1 == cs2) &&
      eqUpToRegionsTyList ts1 ts2 && eqUpToRegionsTrList trs1 trs2
    | .builtinOrAuto t1 as1, .builtinOrAuto t2 as2 =>
      (t1 == t2) && eqUpToRegionsAssocList as1 as2
    | .selfId, .selfId => true
    | _, _ => false
  termination_by tr => sizeOf tr

  /-- Structural equality of `SymTy` up to region annotations. -/
  def SymTy.eqUpToRegions : SymTy → SymTy → Bool
    | .scalar s1, .scalar s2 => s1 == s2
    | .tuple es1, .tuple es2 => eqUpToRegionsTyList es1 es2
    | .array e1 l1, .array e2 l2 => e1.eqUpToRegions e2 && (l1 == l2)
    | .slice e1, .slice e2 => e1.eqUpToRegions e2
    | .adt i1 _ ts1 cs1 trs1, .adt i2 _ ts2 cs2 trs2 =>
      (i1 == i2) && (cs1 == cs2) &&
      eqUpToRegionsTyList ts1 ts2 && eqUpToRegionsTrList trs1 trs2
    | .box e1, .box e2 => e1.eqUpToRegions e2
    | .ref _ e1 k1, .ref _ e2 k2 => (k1 == k2) && e1.eqUpToRegions e2
    | .rawPtr e1 k1, .rawPtr e2 k2 => (k1 == k2) && e1.eqUpToRegions e2
    | .pattern b1 p1, .pattern b2 p2 => b1.eqUpToRegions b2 && (p1 == p2)
    | .fnDef f1 _, .fnDef f2 _ => f1 == f2
    | .fnPtr in1 o1, .fnPtr in2 o2 => eqUpToRegionsTyList in1 in2 && o1.eqUpToRegions o2
    | .typeVar v1, .typeVar v2 => v1 == v2
    | .traitType tr1 a1, .traitType tr2 a2 => tr1.eqUpToRegions tr2 && (a1 == a2)
    | .never, .never => true
    | _, _ => false
  termination_by t => sizeOf t

  private def eqUpToRegionsTyList : List SymTy → List SymTy → Bool
    | [], [] => true
    | t1 :: ts1, t2 :: ts2 => t1.eqUpToRegions t2 && eqUpToRegionsTyList ts1 ts2
    | _, _ => false
  termination_by xs => sizeOf xs

  private def eqUpToRegionsTrList : List SymTraitRef → List SymTraitRef → Bool
    | [], [] => true
    | r1 :: rs1, r2 :: rs2 => r1.eqUpToRegions r2 && eqUpToRegionsTrList rs1 rs2
    | _, _ => false
  termination_by xs => sizeOf xs

  private def eqUpToRegionsAssocList : List (AssocTypeId × SymTy) → List (AssocTypeId × SymTy) → Bool
    | [], [] => true
    | (a1, t1) :: xs1, (a2, t2) :: xs2 =>
      (a1 == a2) && t1.eqUpToRegions t2 && eqUpToRegionsAssocList xs1 xs2
    | _, _ => false
  termination_by xs => sizeOf xs
end

/-- Strip outer `.pattern` wrappers from a `SymTy`. -/
def SymTy.stripPatterns : SymTy → SymTy
  | .pattern base _ => base.stripPatterns
  | ty => ty

mutual
  /-- Whether a `SymTraitRef` mentions any `.ref .erased _ _` inside its type/trait arguments. -/
  def SymTraitRef.hasErasedRefRegion : SymTraitRef → Bool
    | .clause _ | .selfId => false
    | .parentClause b _ | .itemClause b _ _ => b.hasErasedRefRegion
    | .traitImpl id rs ts cs trs =>
      (ts.attach.any fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.hasErasedRefRegion) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        r.hasErasedRefRegion)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.any fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.hasErasedRefRegion
  termination_by tr => sizeOf tr

  /-- Whether a `SymTy` contains any `.ref .erased _ _` node. -/
  def SymTy.hasErasedRefRegion : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => false
    | .tuple elems =>
      elems.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.hasErasedRefRegion
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.hasErasedRefRegion
    | .ref ρ inner _ => ρ == .erased || inner.hasErasedRefRegion
    | .adt id rs ts cs trs =>
      (ts.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        e.hasErasedRefRegion) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        r.hasErasedRefRegion)
    | .traitType tr _ => tr.hasErasedRefRegion
  termination_by t => sizeOf t
end

/-- Region-position membership bitmask of `t : SymTy` relative to `R`. -/
def SymTy.projPosMask (R : List RegionVar) : SymTy → List Bool
  | .ref ρ inner _ => R.contains ρ :: inner.projPosMask R
  | .tuple elems =>
    elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.projPosMask R
  | .array e _ | .slice e | .box e | .pattern e _ => e.projPosMask R
  | .adt id rs ts cs trs =>
    rs.map (R.contains ·) ++
    ts.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      e.projPosMask R
  | _ => []
termination_by t => sizeOf t

/-- Whether two symbolic projector heads `(τ, R)` and `(τ', R')` match in shape and `R`-bitmask. -/
def projMaskMatch (ty : SymTy) (R : List RegionVar) (ty' : SymTy) (R' : List RegionVar) : Bool :=
  ty.eqUpToRegions ty' && R.all (R'.contains ·) && R'.all (R.contains ·) && (ty.projPosMask R == ty'.projPosMask R')

/-- Whether any region of `t` belongs to `R`. -/
def SymTy.containsAnyRegion (R : List RegionVar) (t : SymTy) : Bool :=
  R.any (fun r => t.containsRegion r)

namespace SymVal

/-- Whether `v` contains any reserved borrow `.borrowRes _ _`. -/
def hasResBorrow : SymVal → Bool
  | .borrowRes _ _ => true
  | .box inner | .borrowMut _ inner | .loanShr _ inner => inner.hasResBorrow
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasResBorrow
  | _ => false
termination_by v => sizeOf v

/-- Whether `v` contains any `.ignored _` placeholder. -/
def hasIgnored : SymVal → Bool
  | .ignored _ => true
  | .box inner | .borrowMut _ inner | .loanShr _ inner => inner.hasIgnored
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasIgnored
  | _ => false
termination_by v => sizeOf v

/-- `loan^{s,m}, borrow^r, ignored ∉ v`: condition for ending a mutable borrow or activating a reserved borrow. -/
def canEndMutBor : SymVal → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => false
  | .box inner | .borrowMut _ inner => inner.canEndMutBor
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.canEndMutBor
  | _ => true
termination_by v => sizeOf v

/-- `⊥, loan^s, borrow^r, ignored ∉ v`: condition for `splitPendingMutBorrow` (permits `loan^m`, `borrow^s`). -/
def canSplitPendingMut : SymVal → Bool
  | .bot _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => false
  | .box inner | .borrowMut _ inner => inner.canSplitPendingMut
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.canSplitPendingMut
  | _ => true
termination_by v => sizeOf v

theorem canEndMutBor_imp_hasLoans_false (v : SymVal) (h : v.canEndMutBor = true) :
    v.hasLoans = false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ =>
    simp [SymVal.hasLoans]
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [SymVal.canEndMutBor] at h
  | box inner ih =>
    simp only [SymVal.canEndMutBor] at h
    simp [SymVal.hasLoans, ih h]
  | borrowMut _ inner ih =>
    simp only [SymVal.canEndMutBor] at h
    simp [SymVal.hasLoans, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.canEndMutBor, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩
    exact ih f hf (h ⟨f, hf⟩)

theorem canEndMutBor_imp_hasResBorrow_false (v : SymVal) (h : v.canEndMutBor = true) :
    v.hasResBorrow = false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ =>
    simp [SymVal.hasResBorrow]
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [SymVal.canEndMutBor] at h
  | box inner ih =>
    simp only [SymVal.canEndMutBor] at h
    simp [SymVal.hasResBorrow, ih h]
  | borrowMut _ inner ih =>
    simp only [SymVal.canEndMutBor] at h
    simp [SymVal.hasResBorrow, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.canEndMutBor, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩
    exact ih f hf (h ⟨f, hf⟩)

/-- Recover the inner pointee type of a `.borrowMut` entry inside `RegionAbs` (handling `.ignored ty`). -/
def absBorrowMutPointeeTy? : SymVal → Option SymTy
  | .ignored ty => some ty
  | v => v.ty?

end SymVal

private def mapMOptionLocal {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do let y ← f x; let ys ← mapMOptionLocal f xs; return y :: ys

private def intToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

private def substLLBCConsts (cs : List Int) (ty : Ty) : Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map intToConstExpr, traitRefs := [], regions := [] } ty

def isReorgPackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

def isReorgOpaqueOrPackedAdt (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox" ||
  td.itemMeta.langItem == some "owned_box" ||
  td.itemMeta.langItem == some "UnsafeCell" ||
  td.itemMeta.langItem == some "unsafe_cell" ||
  td.itemMeta.langItem == some "UnsafePinned" ||
  td.itemMeta.langItem == some "unsafe_pinned" ||
  (!td.itemMeta.isLocal &&
    (td.itemMeta.name == "alloc::boxed::Box" ||
     td.itemMeta.name == "core::cell::UnsafeCell" ||
     td.itemMeta.name == "core::pin::UnsafePinned")) ||
  isReorgPackedTypeDecl td

/-- Resolve field types for a `Struct` or single-variant `Enum` ADT in `krate`, rejecting
    `opaqueAdts`, `Box`/`UnsafeCell`/`UnsafePinned`/`#[repr(packed)]`, and generic arity mismatches,
    and substituting const generics `consts : List Int` before translating and instantiating
    `(regions, types, traitRefs)`. Returns `some (none, fieldTys)` for a struct and
    `some (some (0, disc), fieldTys)` for a single-variant enum. -/
def structAdtFields? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (id : TypeDeclId) (regions : List RegionVar) (types : List SymTy)
    (consts : List Int) (traitRefs : List SymTraitRef) (aliasFuel : Nat := 16) :
    Option (Option (VariantId × Int) × List SymTy) := do
  if opaqueAdts.contains id then none
  let td ← (krate.typeDecls[id]?).join
  if isReorgOpaqueOrPackedAdt td then none
  if regions.length != td.generics.numRegions || types.length != td.generics.numTypes ||
     consts.length != td.generics.numConsts || traitRefs.length != td.generics.numTraitClauses then
    none
  match td.kind with
  | .Struct fields =>
    let rawTys ← mapMOptionLocal
      (fun f => SymTy.ofLLBCTy? krate aliasFuel (substLLBCConsts consts f.ty)) fields
    let fieldTys := rawTys.map (SymTy.substGenerics regions types traitRefs)
    if fieldTys.any (fun ft => match ft.stripPatterns with | .slice _ => true | _ => false) then
      none
    else
      return (none, fieldTys)
  | .Enum [vd] =>
    let rawTys ← mapMOptionLocal
      (fun f => SymTy.ofLLBCTy? krate aliasFuel (substLLBCConsts consts f.ty)) vd.fields
    let fieldTys := rawTys.map (SymTy.substGenerics regions types traitRefs)
    if fieldTys.any (fun ft => match ft.stripPatterns with | .slice _ => true | _ => false) then
      none
    else
      return (some (0, vd.discriminant.value), fieldTys)
  | _ => none

def eqErasedRegionsB (t₁ t₂ : SymTy) : Bool :=
  t₁.substRegion (fun _ => .erased) == t₂.substRegion (fun _ => .erased)

theorem eqErasedRegionsB_refl (t : SymTy) :
    (t.substRegion (fun _ => .erased) == t.substRegion (fun _ => .erased)) = true :=
  beq_self_eq_true _

/-- Fuel-bounded structural compatibility check between `v : SymVal` and `ty : SymTy` up to
    erased regions (handles `.variant`, `.tuple`, `.array`, `.slice`, `.box`, `.borrowMut`,
    `.loanShr`, `.pattern`, and all leaf values). -/
def valMatchesErasedTy (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (v : SymVal) (ty : SymTy) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .pattern base _ =>
      let direct := match v with
        | .bot t | .loanMut _ t | .sym _ t | .symB _ t | .ignored t => eqErasedRegionsB t ty
        | _ => false
      direct || valMatchesErasedTy krate opaqueAdts v base fuel'
    | _ =>
      match v, ty with
      | .bool _, .scalar .Bool => true
      | .int it _, .scalar (.Integer it') => it == it'
      | .char _, .scalar .Char => true
      | .fnDef fp, .fnDef fp' _ => fp == fp'
      | .tuple fs, .tuple ts =>
        fs.length == ts.length &&
        (fs.zip ts).all fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel'
      | .tuple fs, .adt tyId rs ts cs trs =>
        if opaqueAdts.contains tyId then false
        else match (krate.typeDecls[tyId]?).join with
          | none => false
          | some td =>
            if isReorgOpaqueOrPackedAdt td then false
            else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                    cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then false
            else match td.kind with
              | .Struct fields =>
                match SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConsts cs f.ty) 0 with
                | none => false
                | some rawTys =>
                  let fieldTys := rawTys.map (SymTy.substGenerics rs ts trs)
                  fs.length == fieldTys.length &&
                  (fs.zip fieldTys).all fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel'
              | _ => false
      | .array et es, .array et' len =>
        es.length == len && eqErasedRegionsB et et' &&
        es.all fun e => valMatchesErasedTy krate opaqueAdts e et' fuel'
      | .slice et es, .slice et' =>
        eqErasedRegionsB et et' &&
        es.all fun e => valMatchesErasedTy krate opaqueAdts e et' fuel'
      | .box inner, .box innerTy =>
        valMatchesErasedTy krate opaqueAdts inner innerTy fuel'
      | .boxDerefPtr _ innerTy, .rawPtr innerTy' _ =>
        eqErasedRegionsB innerTy innerTy'
      | .bot t, _ | .loanMut _ t, _ | .sym _ t, _ | .symB _ t, _ | .ignored t, _ =>
        eqErasedRegionsB t ty
      | .borrowShr _ t, .ref _ t' .Shared | .borrowFake t, .ref _ t' .Shared
      | .borrowRes _ t, .ref _ t' .Mut => eqErasedRegionsB t t'
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        valMatchesErasedTy krate opaqueAdts inner innerTy fuel'
      | .loanShr _ snap, _ =>
        valMatchesErasedTy krate opaqueAdts snap ty fuel'
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId != tyId' || opaqueAdts.contains tyId then false
        else match (krate.typeDecls[tyId]?).join with
          | none => false
          | some td =>
            if isReorgOpaqueOrPackedAdt td then false
            else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                    cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then false
            else
              let fields? : Option (List FieldDecl) := match td.kind with
                | .Enum variants =>
                  match variants[vid]? with
                  | some vd => if vd.discriminant.value == disc then some vd.fields else none
                  | none => none
                | _ => none
              match fields? with
              | none => false
              | some fields =>
                match SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConsts cs f.ty) 0 with
                | none => false
                | some rawTys =>
                  let fieldTys := rawTys.map (SymTy.substGenerics rs ts trs)
                  fs.length == fieldTys.length &&
                  (fs.zip fieldTys).all fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel'
      | _, _ => false

/-- Leaf constructors of `SymVal` whose `ty?` is exact without container recursion. -/
def SymVal.isErasedTyLeaf : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
  | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _
  | .sym _ _ | .symB _ _ | .ignored _ => true
  | _ => false

theorem valMatchesErasedTy_of_ty?_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {v : SymVal} {ty₀ ty : SymTy} {fuel : Nat}
    (hleaf : v.isErasedTyLeaf = true)
    (hty : v.ty? = some ty₀)
    (heq : ty₀.substRegion (fun _ => .erased) = ty.substRegion (fun _ => .erased)) :
    valMatchesErasedTy krate opaqueAdts v ty (fuel + 1) = true := by
  have heqB : eqErasedRegionsB ty₀ ty = true := by simp [eqErasedRegionsB, heq]
  cases v <;> simp only [SymVal.isErasedTyLeaf] at hleaf <;> try cases hleaf
  all_goals simp only [SymVal.ty?, Option.some.injEq] at hty
  all_goals subst hty
  · cases ty <;> simp [SymTy.substRegion] at heq
    subst heq; simp [valMatchesErasedTy]
  · cases ty <;> simp [SymTy.substRegion] at heq
    subst heq; simp only [valMatchesErasedTy]
    rename_i it _
    cases it with | Signed s => cases s <;> rfl | Unsigned u => cases u <;> rfl
  · cases ty <;> simp [SymTy.substRegion] at heq
    subst heq; simp [valMatchesErasedTy]
  · cases ty <;> simp [SymTy.substRegion] at heq
    simp [valMatchesErasedTy, heq]
  · cases ty with
    | rawPtr inner' kind =>
      cases kind <;> simp [SymTy.substRegion] at heq
      simp [valMatchesErasedTy, eqErasedRegionsB, heq]
    | _ => simp [SymTy.substRegion] at heq
  · cases ty <;> simp [valMatchesErasedTy, heqB]
  · cases ty <;> simp [valMatchesErasedTy, heqB]
  · cases ty with
    | ref _ t' kind =>
      cases kind <;> simp [SymTy.substRegion] at heq
      simp [valMatchesErasedTy, eqErasedRegionsB, heq]
    | _ => simp [SymTy.substRegion] at heq
  · cases ty with
    | ref _ t' kind =>
      cases kind <;> simp [SymTy.substRegion] at heq
      simp [valMatchesErasedTy, eqErasedRegionsB, heq]
    | _ => simp [SymTy.substRegion] at heq
  · cases ty with
    | ref _ t' kind =>
      cases kind <;> simp [SymTy.substRegion] at heq
      simp [valMatchesErasedTy, eqErasedRegionsB, heq]
    | _ => simp [SymTy.substRegion] at heq
  · cases ty <;> simp [valMatchesErasedTy, heqB]
  · cases ty <;> simp [valMatchesErasedTy, heqB]
  · cases ty <;> simp [valMatchesErasedTy, heqB]

mutual
  /-- Convert a `SymVal` written at top level of a `RegionAbs` into `AbsProjEntry`s
      (plain / `.bot` / `.ignored` values carry no borrows or loans and vanish to `[]`). -/
  def valToAbsEntries? : SymVal → Option (List AbsProjEntry)
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
    | .bot _ | .sym _ _ | .ignored _ | .borrowFake _ => some []
    | .loanMut ℓ ty => some [.loanMut ℓ ty]
    | .borrowMut ℓ val => some [.borrowMut ℓ val]
    | .loanShr ℓ snap => some [.loanShr ℓ snap]
    | .borrowShr ℓ ty => some [.borrowShr ℓ ty]
    | .symB σ ty =>
      let regs := ty.allRegions.eraseDups.filter (· != .erased)
      if regs.isEmpty then some [] else some [.projBorrows σ ty regs]
    | .box inner => valToAbsEntries? inner
    | .tuple fs => valListToAbsEntries? fs
    | .variant _ _ _ fs => valListToAbsEntries? fs
    | .array _ fs => valListToAbsEntries? fs
    | .slice _ fs => valListToAbsEntries? fs
    | .borrowRes _ _ => none
  termination_by v => sizeOf v

  def valListToAbsEntries? : List SymVal → Option (List AbsProjEntry)
    | [] => some []
    | x :: xs => do
      let ex ← valToAbsEntries? x
      let exs ← valListToAbsEntries? xs
      return ex ++ exs
  termination_by xs => sizeOf xs
end

/-- Rewrite `.projLoans σ (.tuple _)` in `entries` when expanding `.symB σ (.tuple elemTys)`. -/
def expandSymTupleInEntries (σ : SymId) (σs : List SymId) (elemTys : List SymTy) :
    List AbsProjEntry → List AbsProjEntry :=
  List.flatMap fun
    | .projLoans σ' (.tuple ts') R =>
      if σ' == σ then
        (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) =>
          let Rᵢ := R.filter (tᵢ.containsRegion ·)
          if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      else [.projLoans σ' (.tuple ts') R]
    | e => [e]

/-- Rewrite `.projLoans σ (.adt _ ...)` in `entries` when expanding `.symB σ (.adt id ...)` into fields. -/
def expandSymStructInEntries (σ : SymId) (σs : List SymId) (fieldTys : List SymTy) :
    List AbsProjEntry → List AbsProjEntry :=
  List.flatMap fun
    | .projLoans σ' (.adt id rs ts cs trs) R =>
      if σ' == σ then
        (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
          let Rᵢ := R.filter (tᵢ.containsRegion ·)
          if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      else [.projLoans σ' (.adt id rs ts cs trs) R]
    | e => [e]

/-- Rewrite `.projLoans σ (.box _)` in `entries` when expanding `.symB σ (.box innerTy)`. -/
def expandSymBoxInEntries (σ σ' : SymId) (innerTy : SymTy) :
    List AbsProjEntry → List AbsProjEntry :=
  List.flatMap fun
    | .projLoans σ₀ (.box bt) R =>
      if σ₀ == σ then
        let Rᵢ := R.filter (innerTy.containsRegion ·)
        if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else []
      else [.projLoans σ₀ (.box bt) R]
    | e => [e]

/-- Rewrite `.projLoans σ` (and `.symProj σ ... true`) in `entries` when expanding
    `.symB σ (.ref ρ innerTy .Shared)` into `.borrowShr ℓ innerTy` + `[ρ]` abstraction:
    keeps `.projLoans σ ty_e [ρ]` when `ρ ∈ R` and, if `innerTy.hasBorrows`, emits
    `.projLoans σ_in innerTy R_in` for non-empty `R_in := R.filter (fun r => innerTy.containsRegion r)`. -/
def expandSymRefShrInEntries (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) :
    List AbsProjEntry → List AbsProjEntry :=
  List.flatMap fun
    | .projLoans σ' ty_e R =>
      if σ' == σ then
        let outer := if R.contains ρ then [.projLoans σ ty_e [ρ]] else []
        let inner :=
          if innerTy.hasBorrows then
            let R_in := R.filter (fun r => innerTy.containsRegion r)
            if R_in.isEmpty then [] else [.projLoans σ_in innerTy R_in]
          else []
        outer ++ inner
      else [.projLoans σ' ty_e R]
    | .symProj σ' ty_e R true =>
      if σ' == σ then
        let outer := if R.contains ρ then [.symProj σ ty_e [ρ] true] else []
        let inner :=
          if innerTy.hasBorrows then
            let R_in := R.filter (fun r => innerTy.containsRegion r)
            if R_in.isEmpty then [] else [.symProj σ_in innerTy R_in true]
          else []
        outer ++ inner
      else [.symProj σ' ty_e R true]
    | e => [e]

namespace SymState

/-- Computable check for `SymState.containsLoan`. -/
def hasLoan (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  Ω.locals.toList.any (fun (_, s) => match s with | .dead _ => false | .live v => v.containsLoan ℓ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsLoan ℓ) ||
  (Ω.getStaticLoan? ℓ).isSome ||
  Ω.abs.any (fun A => A.containsLoan ℓ)

/-- Computable check for `SymState.containsLoanShr`. -/
def hasLoanShr (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsLoanShr ℓ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsLoanShr ℓ) ||
  (Ω.getStaticLoan? ℓ).isSome ||
  Ω.abs.any (fun A => A.containsLoanShr ℓ)

/-- Computable check for `SymState.containsBorrowMut`. -/
def hasBorrowMut (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsBorrowMut ℓ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsBorrowMut ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowMut ℓ)

/-- Computable check for `SymState.containsBorrowShrRes`. -/
def hasBorrowShrRes (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsBorrowShrRes ℓ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsBorrowShrRes ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowShrRes ℓ)

theorem hasLoan_eq_true_iff (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasLoan ℓ = true ↔ Ω.containsLoan ℓ := by
  simp only [hasLoan, containsLoan, Bool.or_eq_true, List.any_eq_true,
    getLocal?_eq_some_iff_mem_toList, getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro (((⟨⟨x, s⟩, hm, hs⟩ | ⟨⟨u, v⟩, hm, hv⟩) | hst) | ⟨A, hA, hAl⟩)
    · cases s with
      | dead _ => simp at hs
      | live v => exact Or.inl ⟨x, v, hm, hs⟩
    · exact Or.inr (Or.inl ⟨u, v, hm, hv⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAl⟩))
  · rintro (⟨x, v, hm, hv⟩ | ⟨u, v, hm, hv⟩ | hst | ⟨A, hA, hAl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(x, .live v), hm, hv⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(u, v), hm, hv⟩))
    · exact Or.inl (Or.inr hst)
    · exact Or.inr ⟨A, hA, hAl⟩

theorem hasLoanShr_eq_true_iff (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasLoanShr ℓ = true ↔ Ω.containsLoanShr ℓ := by
  simp only [hasLoanShr, containsLoanShr, Bool.or_eq_true, List.any_eq_true,
    getLocal?_eq_some_iff_mem_toList, getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro (((⟨⟨x, s⟩, hm, hs⟩ | ⟨⟨u, v⟩, hm, hv⟩) | hst) | ⟨A, hA, hAs⟩)
    · cases s with
      | dead _ => simp [LocalSlot.containsLoanShr] at hs
      | live v => exact Or.inl ⟨x, v, hm, hs⟩
    · exact Or.inr (Or.inl ⟨u, v, hm, hv⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAs⟩))
  · rintro (⟨x, v, hm, hv⟩ | ⟨u, v, hm, hv⟩ | hst | ⟨A, hA, hAs⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(x, .live v), hm, hv⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(u, v), hm, hv⟩))
    · exact Or.inl (Or.inr hst)
    · exact Or.inr ⟨A, hA, hAs⟩

theorem hasBorrowMut_eq_true_iff (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasBorrowMut ℓ = true ↔ Ω.containsBorrowMut ℓ := by
  simp only [hasBorrowMut, containsBorrowMut, Bool.or_eq_true, List.any_eq_true,
    getLocal?_eq_some_iff_mem_toList, getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hm, hs⟩ | ⟨⟨u, v⟩, hm, hv⟩) | ⟨A, hA, hAb⟩)
    · cases s with
      | dead _ => simp [LocalSlot.containsBorrowMut] at hs
      | live v => exact Or.inl ⟨x, v, hm, hs⟩
    · exact Or.inr (Or.inl ⟨u, v, hm, hv⟩)
    · exact Or.inr (Or.inr ⟨A, hA, hAb⟩)
  · rintro (⟨x, v, hm, hv⟩ | ⟨u, v, hm, hv⟩ | ⟨A, hA, hAb⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hm, hv⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hm, hv⟩)
    · exact Or.inr ⟨A, hA, hAb⟩

theorem hasBorrowShrRes_eq_true_iff (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasBorrowShrRes ℓ = true ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [hasBorrowShrRes, containsBorrowShrRes, Bool.or_eq_true, List.any_eq_true,
    getLocal?_eq_some_iff_mem_toList, getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hm, hs⟩ | ⟨⟨u, v⟩, hm, hv⟩) | ⟨A, hA, hAb⟩)
    · cases s with
      | dead _ => simp [LocalSlot.containsBorrowShrRes] at hs
      | live v => exact Or.inl ⟨x, v, hm, hs⟩
    · exact Or.inr (Or.inl ⟨u, v, hm, hv⟩)
    · exact Or.inr (Or.inr ⟨A, hA, hAb⟩)
  · rintro (⟨x, v, hm, hv⟩ | ⟨u, v, hm, hv⟩ | ⟨A, hA, hAb⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hm, hv⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hm, hv⟩)
    · exact Or.inr ⟨A, hA, hAb⟩

theorem loanFresh_of_hasLoan_false {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.hasLoan ℓ = false) : Ω.LoanFresh ℓ := by
  intro hc; rw [← hasLoan_eq_true_iff] at hc; rw [h] at hc; cases hc

theorem not_containsBorrowMut_of_hasBorrowMut_false {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.hasBorrowMut ℓ = false) : ¬ Ω.containsBorrowMut ℓ := by
  intro hc; rw [← hasBorrowMut_eq_true_iff] at hc; rw [h] at hc; cases hc

theorem not_containsBorrowShrRes_of_hasBorrowShrRes_false {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.hasBorrowShrRes ℓ = false) : ¬ Ω.containsBorrowShrRes ℓ := by
  intro hc; rw [← hasBorrowShrRes_eq_true_iff] at hc; rw [h] at hc; cases hc

theorem containsLoanShr_of_hasLoanShr {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.hasLoanShr ℓ = true) : Ω.containsLoanShr ℓ :=
  (hasLoanShr_eq_true_iff Ω ℓ).mp h

/-- Allocate `n` pairwise distinct fresh `SymId`s starting at `Ω.freshSym`. -/
def freshSymsList (Ω : SymState) (n : Nat) : List SymId :=
  List.range' Ω.freshSym n

theorem freshSymsList_length (Ω : SymState) (n : Nat) : (Ω.freshSymsList n).length = n :=
  List.length_range'

theorem freshSymsList_nodup (Ω : SymState) (n : Nat) : (Ω.freshSymsList n).Nodup :=
  List.nodup_range'

theorem freshSymsList_isFresh (Ω : SymState) (n : Nat) :
    ∀ σ ∈ Ω.freshSymsList n, Ω.SymFresh σ := by
  intro σ hmem
  obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hmem
  have hlt : listMaxNat Ω.allSyms < Ω.freshSym + 1 * i := by
    have : listMaxNat Ω.allSyms < Ω.freshSym := Nat.lt_succ_self _
    omega
  exact (SymFresh_iff_not_mem_allSyms Ω (Ω.freshSym + 1 * i)).mpr (not_mem_of_listMaxNat_lt hlt)

end SymState

end Helpers

/-! ## Section 2: `SymLoanTarget` (`SymHole` + `RegionAbs` Entry Holes) & Read/Write Algebra -/

section LoanTargets

/-- Value view of an `AbsProjEntry` carrying concrete or nested loan/borrow values. -/
def AbsProjEntry.loanVal? : AbsProjEntry → Option SymVal
  | .loanMut ℓ ty => some (.loanMut ℓ ty)
  | .borrowMut ℓ v => some (.borrowMut ℓ v)
  | .loanShr ℓ snap => some (.loanShr ℓ snap)
  | .borrowShr ℓ ty => some (.borrowShr ℓ ty)
  | _ => none

/-- State-level hole target for loans/borrows across `locals`/`anons` (`symHole`) and `abs` (`absHole`). -/
inductive SymLoanTarget where
  | symHole (h : SymHole)
  | absHole (aid : AbsId) (entryIdx : Nat) (C : SymValCtx)
  deriving DecidableEq, Repr, Inhabited

namespace SymLoanTarget

def insideAbs : SymLoanTarget → Bool
  | .symHole _ => false
  | .absHole _ _ _ => true

def absId? : SymLoanTarget → Option AbsId
  | .symHole _ => none
  | .absHole aid _ _ => some aid

def insideBorrowMut : SymLoanTarget → Bool
  | .symHole h => h.insideBorrowMut
  | .absHole _ _ C => C.insideBorrowMut

def insideLoanShr : SymLoanTarget → Bool
  | .symHole h => h.insideLoanShr
  | .absHole _ _ C => C.insideLoanShr

def isNonTopAbsHole : SymLoanTarget → Bool
  | .symHole _ => true
  | .absHole _ _ .hole => false
  | .absHole _ _ _ => true

theorem isNonTopAbsHole_iff {t : SymLoanTarget} :
    t.isNonTopAbsHole = true ↔ ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole := by
  cases t with
  | symHole _ => simp [isNonTopAbsHole]
  | absHole aid idx C => cases C <;> simp [isNonTopAbsHole]

def notAbsBorrowMutTarget : SymLoanTarget → Bool
  | .absHole _ _ (.borrowMut _ _) => false
  | _ => true

theorem notAbsBorrowMutTarget_iff {t : SymLoanTarget} :
    t.notAbsBorrowMutTarget = true ↔ ∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in) := by
  cases t with
  | symHole _ => simp [notAbsBorrowMutTarget]
  | absHole aid idx C => cases C <;> simp [notAbsBorrowMutTarget]

end SymLoanTarget

def SymValCtx.hasNoSlice : SymValCtx → Bool
  | .hole => true
  | .box c | .borrowMut _ c | .loanShr _ c => c.hasNoSlice
  | .tuple _ c _ | .variant _ _ _ _ c _ | .array _ _ c _ => c.hasNoSlice
  | .slice _ _ _ _ => false

namespace SymLoanTarget

def read? (Ω : SymState) : SymLoanTarget → Option SymVal
  | .symHole h => h.read? Ω
  | .absHole aid idx C =>
    match Ω.findAbs? aid with
    | some A =>
      match A.entries[idx]? with
      | some e => e.loanVal?.bind C.extract?
      | none => none
    | none => none

/-- Replace the value at `t : SymLoanTarget` with `w`:
    - for `.symHole h`, writes `w` in-place via `h.write? Ω w`;
    - for `.absHole aid idx .hole`, converts `w` via `valToAbsEntries?` into `A.entries`;
    - for `.absHole aid idx C` (`C ≠ .hole`), plugs `w` into `C` inside entry `idx`. -/
def replaceWithVal? (Ω : SymState) (t : SymLoanTarget) (w : SymVal) : Option SymState :=
  match t with
  | .symHole h => h.write? Ω w
  | .absHole aid idx C =>
    match Ω.findAbs? aid with
    | none => none
    | some A =>
      match A.entries[idx]? with
      | none => none
      | some e =>
        match e.loanVal? with
        | none => none
        | some v_root =>
          if (C.extract? v_root).isSome then
            match C with
            | .hole =>
              (valToAbsEntries? w).map fun es =>
                Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))
            | _ =>
              let v' := C.plug w
              let e'? : Option AbsProjEntry :=
                match e, v' with
                | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
                | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
                | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
                | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
                | _, _ => none
              e'?.map fun e' => Ω.updateAbsEntries aid (A.entries.set idx e')
          else none

theorem replaceWithVal?_staticLoans_eq {Ω Ω' : SymState} {t : SymLoanTarget} {w : SymVal}
    (h : t.replaceWithVal? Ω w = some Ω') : Ω'.staticLoans = Ω.staticLoans := by
  cases t with
  | symHole h₀ => exact SymHole.write?_staticLoans_eq h
  | absHole aid idx C =>
    simp only [replaceWithVal?] at h
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at h <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at h <;> try contradiction
    rename_i e; cases hv : e.loanVal? <;> simp only [hv] at h <;> try contradiction
    split at h <;> try contradiction
    cases C <;> simp only [Option.map_eq_some_iff] at h
    · rcases h with ⟨es, _, rfl⟩; rfl
    all_goals (rcases h with ⟨e', _, rfl⟩; rfl)

theorem replaceWithVal?_abs_eq_of_symHole {Ω Ω' : SymState} {h₀ : SymHole} {w : SymVal}
    (h : (SymLoanTarget.symHole h₀).replaceWithVal? Ω w = some Ω') : Ω'.abs = Ω.abs :=
  SymHole.write?_abs_eq h

end SymLoanTarget

end LoanTargets

/-! ## Section 3: Pending Mutable-Borrow Splitting (`splitPendingByTy`, `splitPendingByTyDag`) -/

section PendingSplit

/-- Target `pipe_ρ` entry for `splitPendingMutBorrowMulti`. -/
structure SplitPendingTarget where
  pipeId : AbsId
  R_reg  : List RegionVar
  deriving DecidableEq, Repr, Inhabited

/-- Structural well-formedness of `v_gb : ty` for single-region `splitPendingMutBorrow`
    (permits Stage 3b-1 shared borrows `&'a U`, nested `&'a mut U`, `.loanMut`, `.symB`,
    tuples, boxes, arrays, and slices). -/
def splitPendingArgOK (R : List RegionVar) : SymVal → SymTy → Bool
  | .bool _, .scalar .Bool => true
  | .int _ _, .scalar (.Integer _) => true
  | .char _, .scalar .Char => true
  | .fnDef _, .fnDef _ _ => true
  | .sym _ ty_s, ty' => (ty_s == ty') && !ty_s.hasBorrows
  | .loanMut _ ty_r, ty' => (ty_r == ty') && !ty_r.hasBorrows
  | .borrowMut _ w, .ref ρ' ty' .Mut =>
    R.contains ρ' && !ty'.hasBorrows && splitPendingArgOK R w ty'
  | .borrowShr _ ty_v, .ref ρ' ty' .Shared =>
    R.contains ρ' && ty_v.eqUpToRegions ty' && ty'.flatMut
  | .symB _ ty_s, ty' =>
    (ty_s == ty') &&
      (ty_s.allRegions.all (fun r => r == .erased || R.contains r) ||
       (!ty_s.containsAnyRegion R && !ty_s.hasShrBorrow))
  | .box w, .box ty' => splitPendingArgOK R w ty'
  | .tuple vs, .tuple ts =>
    (vs.length == ts.length) &&
    (vs.attach.zip ts).all fun (⟨vᵢ, hv⟩, tᵢ) =>
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingArgOK R vᵢ tᵢ
  | .array elemTy vs, .array ty' len =>
    (vs.length == len) &&
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingArgOK R vᵢ ty'
  | .slice elemTy vs, .slice ty' =>
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingArgOK R vᵢ ty'
  | _, _ => false
termination_by v _ => sizeOf v

/-- Depth-unbounded DAG structural well-formedness of `v_gb : ty` for `splitPendingMutBorrowMulti`. -/
def splitPendingArgOKDag (R : List RegionVar) : SymVal → SymTy → Bool
  | .bool _, .scalar .Bool => true
  | .int _ _, .scalar (.Integer _) => true
  | .char _, .scalar .Char => true
  | .fnDef _, .fnDef _ _ => true
  | .sym _ ty_s, ty' => (ty_s == ty') && !ty_s.hasBorrows
  | .loanMut _ ty_r, ty' =>
    (ty_r == ty') &&
    (!ty_r.hasBorrows ||
      match ty' with
      | .ref ρ' _ .Mut => R.contains ρ' && ty_r.hasBorrows && !ty_r.hasShrBorrow && ty_r.nestedMutShapeOk
      | _ => false)
  | .borrowMut _ w, .ref ρ' ty' .Mut =>
    R.contains ρ' && ty'.nestedMutShapeOk && splitPendingArgOKDag R w ty'
  | .borrowShr _ ty_v, .ref ρ' ty' .Shared =>
    R.contains ρ' && ty_v.eqUpToRegions ty' && ty'.flatMut
  | .symB _ ty_s, ty' =>
    (ty_s == ty') &&
      (ty_s.allRegions.all (fun r => r == .erased || R.contains r) ||
       (!ty_s.containsAnyRegion R && !ty_s.hasShrBorrow))
  | .box w, .box ty' => splitPendingArgOKDag R w ty'
  | .tuple vs, .tuple ts =>
    (vs.length == ts.length) &&
    (vs.attach.zip ts).all fun (⟨vᵢ, hv⟩, tᵢ) =>
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingArgOKDag R vᵢ tᵢ
  | .array elemTy vs, .array ty' len =>
    (vs.length == len) &&
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingArgOKDag R vᵢ ty'
  | .slice elemTy vs, .slice ty' =>
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingArgOKDag R vᵢ ty'
  | _, _ => false
termination_by v _ => sizeOf v

/-- Ensures `R` contains no nested inner region of an outer mutable borrow inside `v_gb : ty`. -/
def splitPendingTargetNoOverlap (R : List RegionVar) : SymVal → SymTy → Bool
  | .borrowMut _ w, .ref ρ' ty' .Mut =>
    !(R.contains ρ' && ty'.containsAnyRegion R) && splitPendingTargetNoOverlap R w ty'
  | .box w, .box ty' => splitPendingTargetNoOverlap R w ty'
  | .tuple vs, .tuple ts =>
    (vs.attach.zip ts).all fun (⟨vᵢ, hv⟩, tᵢ) =>
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingTargetNoOverlap R vᵢ tᵢ
  | .array elemTy vs, .array ty' _ =>
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingTargetNoOverlap R vᵢ ty'
  | .slice elemTy vs, .slice ty' =>
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingTargetNoOverlap R vᵢ ty'
  | _, _ => true
termination_by v _ => sizeOf v

/-- Split a nested give-back value `v : ty` w.r.t. inner regions `R` into `(v_outer, pipeEntries)`:
    - `.borrowMut ℓ_in w` at `.ref ρ' ty' .Mut` (`ρ' ∈ R`) moves `.borrowMut ℓ_in (.ignored ty')` into `pipeEntries`;
    - **Stage 3b-1**: `.borrowShr ℓ_s ty_v` at `.ref ρ' ty' .Shared` (`ρ' ∈ R`) linearly moves
      `.borrowShr ℓ_s ty_v` into `pipeEntries` and leaves `.ignored (.ref ρ' ty' .Shared)` in `v_outer`;
    - `.symB σ _` (`ty.containsAnyRegion R`) moves `.projBorrows σ ty (R.filter ty.containsRegion)` into `pipeEntries` and leaves `.ignored ty`. -/
def splitPendingByTy (R : List RegionVar) : SymVal → SymTy → SymVal × List AbsProjEntry
  | .tuple vs, .tuple ts =>
    let res := (vs.attach.zip ts).map fun (⟨vᵢ, hv⟩, tᵢ) =>
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingByTy R vᵢ tᵢ
    (.tuple (res.map Prod.fst), (res.map Prod.snd).flatten)
  | .box w, .box ty' =>
    let (wo, es) := splitPendingByTy R w ty'
    (.box wo, es)
  | .array elemTy vs, .array ty' _ =>
    let res := vs.attach.map fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingByTy R vᵢ ty'
    (.array elemTy (res.map Prod.fst), (res.map Prod.snd).flatten)
  | .slice elemTy vs, .slice ty' =>
    let res := vs.attach.map fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingByTy R vᵢ ty'
    (.slice elemTy (res.map Prod.fst), (res.map Prod.snd).flatten)
  | .borrowMut ℓ w, .ref ρ' ty' .Mut =>
    let (wo, ws) := splitPendingByTy R w ty'
    if R.contains ρ' then (wo, [.borrowMut ℓ (.ignored ty')])
    else (.borrowMut ℓ wo, ws)
  | .borrowShr ℓ ty_v, .ref ρ' ty' .Shared =>
    if R.contains ρ' then (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v])
    else (.borrowShr ℓ ty_v, [])
  | .symB σ _, ty =>
    if ty.containsAnyRegion R then (.ignored ty, [.projBorrows σ ty (R.filter ty.containsRegion)])
    else (.symB σ ty, [])
  | v, _ => (v, [])
termination_by v _ => sizeOf v

/-- Depth-unbounded DAG generalization of `splitPendingByTy` (recurses into nested `.borrowMut`
    entries even when the outer `.borrowMut` matches `R`). -/
def splitPendingByTyDag (R : List RegionVar) : SymVal → SymTy → SymVal × List AbsProjEntry
  | .tuple vs, .tuple ts =>
    let res := (vs.attach.zip ts).map fun (⟨vᵢ, hv⟩, tᵢ) =>
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingByTyDag R vᵢ tᵢ
    (.tuple (res.map Prod.fst), (res.map Prod.snd).flatten)
  | .box w, .box ty' =>
    let (wo, es) := splitPendingByTyDag R w ty'
    (.box wo, es)
  | .array elemTy vs, .array ty' _ =>
    let res := vs.attach.map fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingByTyDag R vᵢ ty'
    (.array elemTy (res.map Prod.fst), (res.map Prod.snd).flatten)
  | .slice elemTy vs, .slice ty' =>
    let res := vs.attach.map fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      splitPendingByTyDag R vᵢ ty'
    (.slice elemTy (res.map Prod.fst), (res.map Prod.snd).flatten)
  | .borrowMut ℓ w, .ref ρ' ty' .Mut =>
    let (wo, ws) := splitPendingByTyDag R w ty'
    if R.contains ρ' then (wo, [.borrowMut ℓ (.ignored ty')] ++ ws)
    else (.borrowMut ℓ wo, ws)
  | .borrowShr ℓ ty_v, .ref ρ' ty' .Shared =>
    if R.contains ρ' then (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v])
    else (.borrowShr ℓ ty_v, [])
  | .symB σ _, ty =>
    if ty.containsAnyRegion R then (.ignored ty, [.projBorrows σ ty (R.filter ty.containsRegion)])
    else (.symB σ ty, [])
  | v, _ => (v, [])
termination_by v _ => sizeOf v

/-- Apply `splitPendingByTyDag t.R_reg v_gb ty_in` entries onto every target `pipe_ρ` abstraction. -/
def updateAbsListMultiSplit (Ω : SymState) (targets : List SplitPendingTarget)
    (v_gb : SymVal) (ty_in : SymTy) : SymState :=
  { Ω with
    abs := Ω.abs.map fun A =>
      match targets.find? (fun t => t.pipeId == A.id) with
      | some t =>
        let (_, pipeEntries) := splitPendingByTyDag t.R_reg v_gb ty_in
        { A with entries := A.entries ++ pipeEntries }
      | none => A }

theorem splitPendingByTy_borrowShr_mem (R : List RegionVar) (v : SymVal) (ty : SymTy)
    {ℓ : LLBC.Loan} {ty_v : SymTy}
    (hmem : AbsProjEntry.borrowShr ℓ ty_v ∈ (splitPendingByTy R v ty).2) :
    v.containsBorrowShrRes ℓ = true := by
  cases v with
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTy] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨vo, es'⟩, hzip, hmk⟩, hm⟩
      rcases hzip with ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, _, heq_pair⟩
      have hsub : (splitPendingByTy R vᵢ tᵢ).2 = es := (congrArg Prod.snd heq_pair).trans hmk
      rw [← hsub] at hm
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      have ih := splitPendingByTy_borrowShr_mem R vᵢ tᵢ hm
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨vᵢ, hv, ih⟩
    | _ => simp [splitPendingByTy] at hmem
  | box w =>
    cases ty with
    | box ty' =>
      rw [splitPendingByTy] at hmem
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      have ih := splitPendingByTy_borrowShr_mem R w ty' hmem
      simpa [SymVal.containsBorrowShrRes] using ih
    | _ => simp [splitPendingByTy] at hmem
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingByTy] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨vo, es'⟩, hmap, hmk⟩, hm⟩
      rcases hmap with ⟨⟨vᵢ, hv⟩, _, heq_pair⟩
      have hsub : (splitPendingByTy R vᵢ ty').2 = es := (congrArg Prod.snd heq_pair).trans hmk
      rw [← hsub] at hm
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      have ih := splitPendingByTy_borrowShr_mem R vᵢ ty' hm
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨vᵢ, hv, ih⟩
    | _ => simp [splitPendingByTy] at hmem
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTy] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨vo, es'⟩, hmap, hmk⟩, hm⟩
      rcases hmap with ⟨⟨vᵢ, hv⟩, _, heq_pair⟩
      have hsub : (splitPendingByTy R vᵢ ty').2 = es := (congrArg Prod.snd heq_pair).trans hmk
      rw [← hsub] at hm
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      have ih := splitPendingByTy_borrowShr_mem R vᵢ ty' hm
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨vᵢ, hv, ih⟩
    | _ => simp [splitPendingByTy] at hmem
  | borrowMut ℓ' w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingByTy] at hmem
      | Mut =>
        simp only [splitPendingByTy] at hmem
        split at hmem
        · simp at hmem
        · have : sizeOf w < sizeOf (SymVal.borrowMut ℓ' w) := by simp_wf; omega
          have ih := splitPendingByTy_borrowShr_mem R w ty' hmem
          simpa [SymVal.containsBorrowShrRes] using ih
    | _ => simp [splitPendingByTy] at hmem
  | borrowShr ℓ' ty_v' =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingByTy] at hmem
      | Shared =>
        simp only [splitPendingByTy] at hmem
        split at hmem
        · simp only [List.mem_singleton, AbsProjEntry.borrowShr.injEq] at hmem
          simp [SymVal.containsBorrowShrRes, hmem.1]
        · simp at hmem
    | _ => simp [splitPendingByTy] at hmem
  | symB σ _ =>
    simp only [splitPendingByTy] at hmem
    split at hmem <;> simp at hmem
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [splitPendingByTy] at hmem
termination_by sizeOf v

end PendingSplit

/-! ## Section 4: Abstraction Entry Release, `ReorgOne`, & `Reorg` -/

section ReorgJudgments

/-- Non-erased regions of `A_c` occurring in `ty` (for DAG child `.projLoans` deposit). -/
def childProjRegs (ty : SymTy) (A_c : RegionAbs) : List RegionVar :=
  (A_c.regions.filter (fun ρ => ρ != .erased && ty.containsRegion ρ)).eraseDups

/-- Whether every non-erased region of `ty` is covered by a unique surviving child
    abstraction `A_c ∈ abs` with `aid ∈ A_c.parents`. -/
def childProjLoansCover (aid : AbsId) (ty : SymTy) (abs : List RegionAbs) : Bool :=
  !ty.hasErasedRefRegion &&
  ty.allRegions.all fun ρ =>
    ρ == .erased ||
    abs.countP (fun A_c => A_c.parents.contains aid && A_c.regions.contains ρ) == 1

/-- Deposit `.projLoans σ ty R_c` into every child abstraction `A_c ∈ abs` with
    `aid ∈ A_c.parents` and non-empty `R_c := childProjRegs ty A_c`. -/
def depositChildProjLoans (aid : AbsId) (σ : SymId) (ty : SymTy) (abs : List RegionAbs) :
    List RegionAbs :=
  abs.map fun A_c =>
    if A_c.parents.contains aid then
      let R_c := childProjRegs ty A_c
      if R_c.isEmpty then A_c
      else { A_c with entries := A_c.entries ++ [.projLoans σ ty R_c] }
    else A_c

/-- Relational release of `RegionAbs.entries` when ending abstraction `releasingAid`
    (`allowNested = false` for `endAbsFlat`, `allowNested = true` for `endAbsDag`). -/
inductive ReleaseAbsEntries (allowNested : Bool) (releasingAid : AbsId) :
    SymState → List AbsProjEntry → SymState → Prop where
  | nil (Ω : SymState) :
      ReleaseAbsEntries allowNested releasingAid Ω [] Ω
  | borrowShr {Ω Ω' : SymState} {ℓ : LLBC.Loan} {ty : SymTy}
      {es : List AbsProjEntry} {u : LLBC.Unnamed}
      (hfresh : Ω.AnonFresh u)
      (hrest : ReleaseAbsEntries allowNested releasingAid (Ω.setAnon u (.borrowShr ℓ ty)) es Ω') :
      ReleaseAbsEntries allowNested releasingAid Ω (.borrowShr ℓ ty :: es) Ω'
  | borrowMut {Ω Ω' : SymState} {ℓ : LLBC.Loan} {v' : SymVal} {ty : SymTy}
      {es : List AbsProjEntry} {u : LLBC.Unnamed} {σ : SymId}
      (hty : v'.absBorrowMutPointeeTy? = some ty)
      (hclean : v'.hasLoans = false ∧ v'.hasBorrows = false)
      (hflat : allowNested = false → ty.hasBorrows = false)
      (hfreshAnon : Ω.AnonFresh u)
      (hfreshSym : Ω.SymFresh σ)
      (hcover : ty.hasBorrows = true → childProjLoansCover releasingAid ty Ω.abs = true)
      (hrest : ReleaseAbsEntries allowNested releasingAid
        (let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
         if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans releasingAid σ ty Ω₁.abs }
         else Ω₁) es Ω') :
      ReleaseAbsEntries allowNested releasingAid Ω (.borrowMut ℓ v' :: es) Ω'
  | projBorrows {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.projLoans σ ty' R'] ++ suf)
      (huniqSlot : ∀ e ∈ pre ++ suf, ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'))
      (huniqLender : ∀ B ∈ Ω.abs, B.id ≠ ancId → ∀ e ∈ B.entries,
        ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'))
      (hmask : projMaskMatch ty R ty' R' = true)
      (hrest : ReleaseAbsEntries allowNested releasingAid (Ω.updateAbsEntries ancId (pre ++ suf)) es Ω') :
      ReleaseAbsEntries allowNested releasingAid Ω (.projBorrows σ ty R :: es) Ω'
  | symProjBorrow {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.symProj σ ty' R' true] ++ suf)
      (huniqSlot : ∀ e ∈ pre ++ suf,
        ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R' ∧ e.isActiveLoan = true))
      (huniqLender : ∀ B ∈ Ω.abs, B.id ≠ ancId → ∀ e ∈ B.entries,
        ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R' ∧ e.isActiveLoan = true))
      (hmask : projMaskMatch ty R ty' R' = true)
      (hrest : ReleaseAbsEntries allowNested releasingAid (Ω.updateAbsEntries ancId (pre ++ suf)) es Ω') :
      ReleaseAbsEntries allowNested releasingAid Ω (.symProj σ ty R false :: es) Ω'

/-- Coerce an unsized `&mut [T]` payload `.slice _ es` (`es.length = len`) back to `.array elemTy len es`
    when ending a mutable loan of type `.array elemTy len` (`RV3-P0-3a`). -/
def coerceEndedMutVal (loanTy : SymTy) (v_in : SymVal) : Option SymVal :=
  match loanTy, v_in with
  | .array elemTy len, .slice _ es =>
    if es.length == len then some (.array elemTy es) else none
  | _, _ => some v_in

@[simp] theorem coerceEndedMutVal_array_slice (elemTy elemTy' : SymTy) (len : Nat) (es : List SymVal) :
    coerceEndedMutVal (.array elemTy len) (.slice elemTy' es) =
      if es.length == len then some (.array elemTy es) else none := rfl

private theorem coerceEndedMutVal_elim {ty : SymTy} {v_in v_out : SymVal}
    (h : coerceEndedMutVal ty v_in = some v_out) :
    v_out = v_in ∨
    ∃ elemTy elemTy' len es, ty = .array elemTy len ∧ v_in = .slice elemTy' es ∧
      es.length = len ∧ v_out = .array elemTy es := by
  cases ty with
  | array elemTy len =>
    cases v_in with
    | slice elemTy' es =>
      simp only [coerceEndedMutVal] at h
      split at h
      · rename_i hlen
        injection h with hEq
        exact Or.inr ⟨elemTy, elemTy', len, es, rfl, rfl, beq_iff_eq.mp hlen, hEq.symm⟩
      · contradiction
    | _ => simp only [coerceEndedMutVal, Option.some.injEq] at h; exact Or.inl h.symm
  | _ => simp only [coerceEndedMutVal, Option.some.injEq] at h; exact Or.inl h.symm

theorem coerceEndedMutVal_isPlain {ty : SymTy} {v_in v_out : SymVal}
    (h : coerceEndedMutVal ty v_in = some v_out) : v_out.isPlain = v_in.isPlain := by
  rcases coerceEndedMutVal_elim h with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩ <;> simp [SymVal.isPlain]

theorem coerceEndedMutVal_canEndMutBor {ty : SymTy} {v_in v_out : SymVal}
    (h : coerceEndedMutVal ty v_in = some v_out) : v_out.canEndMutBor = v_in.canEndMutBor := by
  rcases coerceEndedMutVal_elim h with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩ <;> simp [SymVal.canEndMutBor]

theorem coerceEndedMutVal_hasLoans {ty : SymTy} {v_in v_out : SymVal}
    (h : coerceEndedMutVal ty v_in = some v_out) : v_out.hasLoans = v_in.hasLoans := by
  rcases coerceEndedMutVal_elim h with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩ <;> simp [SymVal.hasLoans]

theorem coerceEndedMutVal_hasBorrows {ty : SymTy} {v_in v_out : SymVal}
    (h : coerceEndedMutVal ty v_in = some v_out) : v_out.hasBorrows = v_in.hasBorrows := by
  rcases coerceEndedMutVal_elim h with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩ <;> simp [SymVal.hasBorrows]

theorem coerceEndedMutVal_containsLoan {ty : SymTy} {v_in v_out : SymVal} {ℓ : LLBC.Loan}
    (h : coerceEndedMutVal ty v_in = some v_out) : v_out.containsLoan ℓ = v_in.containsLoan ℓ := by
  rcases coerceEndedMutVal_elim h with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩ <;> simp [SymVal.containsLoan]

/-- Single-step symbolic borrow-reorganization judgment `ReorgOne krate opaqueAdts Ω Ω'`. -/
inductive ReorgOne (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → SymState → Prop where
  | endMutLoan {Ω Ω₁ Ω' : SymState} {h_loan : SymLoanTarget} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
      (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v_in.canEndMutBor = true)
      (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
      (hplainAbs : h_loan.insideAbs = true → v_in.isPlain = true)
      (hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | endShrLoan {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
      (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hnoSelf : snap.containsLoan ℓ = false)
      (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
      (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | endShrBorHole {Ω Ω' : SymState} {h_bor : SymHole} {v v_bot : SymVal}
      (hlook : h_bor.read? Ω = some v)
      (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
            (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
            (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hupd : h_bor.write? Ω v_bot = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | activateResBor {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
      (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
      (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
      (hcompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
        ∃ elemTy elemTy' elemTy₀ es,
          ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
          v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
          elemTy'.eqUpToRegions elemTy = true)
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v.canEndMutBor = true)
      (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
      (hclear₂ : h_loan.write? Ω₁ v = some Ω₂)
      (hfresh : Ω₂.LoanFresh ℓ)
      (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
      (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | expandSymTuple {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId}
      (hlook : t.read? Ω = some (.sym σ (.tuple elemTys)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hnoBor : ∀ ty ∈ elemTys, ty.hasBorrows = false)
      (hlen : σs.length = elemTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | expandSymBTuple {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {elemTys : List SymTy} {σs : List SymId}
      (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hlen : σs.length = elemTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true))
      (hupd : t.replaceWithVal? Ω
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁) :
      ReorgOne krate opaqueAdts Ω { Ω₁ with abs := Ω₁.abs.map fun A =>
        { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
  | expandSymStruct {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId}
      (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
      (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs = some (var?, fieldTys))
      (hnoBor : ∀ ty ∈ fieldTys, ty.hasBorrows = false)
      (hlen : σs.length = fieldTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (hupd : t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
         match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | expandSymBStruct {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
      {σs : List SymId}
      (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
        (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
      (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs = some (var?, fieldTys))
      (hlen : σs.length = fieldTys.length)
      (hnodup : σs.Nodup)
      (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
      (hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true)
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true))
      (hupd : t.replaceWithVal? Ω
        (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
         match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁) :
      ReorgOne krate opaqueAdts Ω { Ω₁ with abs := Ω₁.abs.map fun A =>
        { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
  | expandSymBox {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
      (hlook : t.read? Ω = some (.sym σ (.box innerTy)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hnoBor : innerTy.hasBorrows = false)
      (hfresh : Ω.SymFresh σ')
      (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | expandSymBBox {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
      (hlook : t.read? Ω = some (.symB σ (.box innerTy)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
      (hfresh : Ω.SymFresh σ')
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true))
      (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁) :
      ReorgOne krate opaqueAdts Ω { Ω₁ with abs := Ω₁.abs.map fun A =>
        { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
  | expandSymRefMut {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId}
      {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
      (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
      (hnotInShr : h.insideLoanShr = false)
      (hnoBor : innerTy.hasBorrows = false)
      (hreg : ρ ≠ .erased)
      (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
      (hfreshLoan : Ω.LoanFresh ℓ)
      (hfreshSym : Ω.SymFresh σ_in)
      (hfreshAbs : Ω.AbsIdFresh aid)
      (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
      ReorgOne krate opaqueAdts Ω (Ω₁.pushAbs
        { id := aid
          regions := [ρ]
          parents := []
          entries := [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy]
          canEnd := true })
  | expandSymRefShr {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId}
      {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
      (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
      (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
      (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
      (hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
      (hreg : ρ ≠ .erased)
      (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
      (hfreshLoan : Ω.LoanFresh ℓ)
      (hfreshSym : Ω.SymFresh σ_in)
      (hfreshAbs : Ω.AbsIdFresh aid)
      (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
      ReorgOne krate opaqueAdts Ω
        (SymState.pushAbs
          { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
              { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
          { id := aid
            regions := [ρ]
            parents := []
            entries := [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
                        .loanShr ℓ (SymVal.mkSym σ_in innerTy)]
            canEnd := true })
  | splitPendingMutBorrow {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId}
      {idx : Nat} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
      {R_reg : List RegionVar} {A_pipe : RegionAbs}
      (hne : outerId ≠ pipeId)
      (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
      (huniqOuter : Ω.UniqueAbsAt outerId)
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hborTy : ty_in.hasBorrows = true ∧ ty_in.flatMut = true)
      (hvalid : v_inner.canSplitPendingMut = true)
      (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
      (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
        (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
      (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
      (huniqPipe : Ω₂.UniqueAbsAt pipeId)
      (hparent : outerId ∈ A_pipe.parents)
      (huniqPipeReg : ∀ r ∈ R_reg,
        (Ω.abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1) :
      ReorgOne krate opaqueAdts Ω (Ω₂.updateAbsEntries pipeId
        (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2))
  | splitPendingMutBorrowMulti {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId}
      {idx : Nat} {h_bor : SymHole}
      {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
      {targets : List SplitPendingTarget}
      (htargets_ne : targets ≠ [])
      (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (htargets_reg : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg)
      (hnes : ∀ t ∈ targets, outerId ≠ t.pipeId)
      (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
      (huniqOuter : Ω.UniqueAbsAt outerId)
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hborTy : ty_in.hasBorrows = true ∧ ty_in.nestedMutShapeOk = true)
      (hvalid : v_inner.canSplitPendingMut = true)
      (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
      (htargetNoOverlap : ∀ t ∈ targets, splitPendingTargetNoOverlap t.R_reg v_inner ty_in = true)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
        (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
      (hpipes : ∀ t ∈ targets, ∃ A_pipe,
        Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents)
      (huniqPipeReg : ∀ t ∈ targets, ∀ r ∈ t.R_reg,
        (Ω.abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1) :
      ReorgOne krate opaqueAdts Ω (updateAbsListMultiSplit Ω₂ targets v_inner ty_in)
  | endAbsFlat {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      (hA : Ω.findAbs? aid = some A)
      (huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
      (hrel : ReleaseAbsEntries false aid (Ω.removeAbs aid) A.entries Ω') :
      ReorgOne krate opaqueAdts Ω Ω'
  | endAbsDag {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      (hA : Ω.findAbs? aid = some A)
      (huniq : Ω.UniqueAbsAt aid)
      (hcanEnd : A.canEndNow = true)
      (hrel : ReleaseAbsEntries true aid (Ω.removeAbs aid) A.entries Ω_mid) :
      ReorgOne krate opaqueAdts Ω (Ω_mid.removeParentAll aid)

/-- Reflexive-transitive closure of `ReorgOne` (`nil`, `cons`). -/
inductive Reorg (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → SymState → Prop where
  | nil (Ω : SymState) : Reorg krate opaqueAdts Ω Ω
  | cons {Ω₀ Ω₁ Ω₂ : SymState}
      (hstep : ReorgOne krate opaqueAdts Ω₀ Ω₁) (hrest : Reorg krate opaqueAdts Ω₁ Ω₂) :
      Reorg krate opaqueAdts Ω₀ Ω₂

theorem Reorg.single {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω₀ Ω₁ : SymState}
    (h : ReorgOne krate opaqueAdts Ω₀ Ω₁) : Reorg krate opaqueAdts Ω₀ Ω₁ :=
  .cons h (.nil Ω₁)

theorem Reorg.trans {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω₀ Ω₁ Ω₂ : SymState}
    (h₁ : Reorg krate opaqueAdts Ω₀ Ω₁) (h₂ : Reorg krate opaqueAdts Ω₁ Ω₂) :
    Reorg krate opaqueAdts Ω₀ Ω₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

end ReorgJudgments

/-! ## Section 5: `ReorgStep`, Computable Validators/Appliers (`applyReorgStep?`, `runReorgTrace?`), & Soundness -/

section ComputableReorg

/-- Symbolic reorganization step descriptor for `Checker/*` and proof automation. -/
inductive ReorgStep where
  | endMutLoan (h_loan : SymLoanTarget) (h_bor : SymHole)
  | endShrLoan (h_loan : SymLoanTarget)
  | endShrBorHole (h_bor : SymHole)
  | activateResBor (h_loan h_bor : SymHole)
  | expandSymTuple (t : SymLoanTarget)
  | expandSymBTuple (t : SymLoanTarget)
  | expandSymStruct (t : SymLoanTarget)
  | expandSymBStruct (t : SymLoanTarget)
  | expandSymBox (t : SymLoanTarget)
  | expandSymBBox (t : SymLoanTarget)
  | expandSymRefMut (h : SymHole)
  | expandSymRefShr (t : SymLoanTarget)
  | splitPendingMutBorrow (h_loan : SymLoanTarget) (h_bor : SymHole)
      (pipeId : AbsId) (R_reg : List RegionVar)
  | splitPendingMutBorrowMulti (h_loan : SymLoanTarget) (h_bor : SymHole)
      (targets : List SplitPendingTarget)
  | endAbsFlat (aid : AbsId)
  | endAbsDag (aid : AbsId)
  deriving DecidableEq, Repr

private def uniqAbsTargetBool (Ω : SymState) (t : SymLoanTarget) : Bool :=
  match t.absId? with
  | some aid => decide (Ω.UniqueAbsAt aid)
  | none => true

private theorem uniqAbsTarget_of_bool {Ω : SymState} {t : SymLoanTarget}
    (h : uniqAbsTargetBool Ω t = true) :
    ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid := by
  intro aid ha
  simp only [uniqAbsTargetBool, ha, decide_eq_true_eq] at h
  exact h

/-- Computable `endMutLoan` validator and applier. -/
def reorgEndMutLoan? (Ω : SymState) (h_loan : SymLoanTarget) (h_bor : SymHole) : Option SymState :=
  match h_loan.read? Ω, h_bor.read? Ω with
  | some (.loanMut ℓ ty), some (.borrowMut ℓ' v_in) =>
    if ℓ == ℓ' && !h_loan.insideLoanShr && !h_bor.insideBorrowMut && !h_bor.insideLoanShr &&
       v_in.canEndMutBor && uniqAbsTargetBool Ω h_loan &&
       (!h_loan.insideAbs || v_in.isPlain) then
      match coerceEndedMutVal ty v_in with
      | some v_out =>
        match h_bor.write? Ω (.bot (.ref .erased ty .Mut)) with
        | some Ω₁ =>
          if !Ω₁.hasBorrowMut ℓ then
            h_loan.replaceWithVal? Ω₁ v_out
          else none
        | none => none
      | none => none
    else none
  | _, _ => none

/-- Computable `endShrLoan` validator and applier. -/
def reorgEndShrLoan? (Ω : SymState) (h_loan : SymLoanTarget) : Option SymState :=
  match h_loan.read? Ω with
  | some (.loanShr ℓ snap) =>
    if !Ω.hasBorrowShrRes ℓ && !snap.containsLoan ℓ && uniqAbsTargetBool Ω h_loan then
      h_loan.replaceWithVal? Ω snap
    else none
  | _ => none

/-- Computable `[AU-2]` hole-targeted `endShrBorHole` validator and applier. -/
def reorgEndShrBorHole? (Ω : SymState) (h_bor : SymHole) : Option SymState :=
  if h_bor.insideBorrowMut || h_bor.insideLoanShr then none
  else
    match h_bor.read? Ω with
    | some (.borrowShr ℓ ty) =>
      if Ω.hasLoanShr ℓ then h_bor.write? Ω (.bot (.ref .erased ty .Shared)) else none
    | some (.borrowRes ℓ ty) =>
      if Ω.hasLoanShr ℓ then h_bor.write? Ω (.bot (.ref .erased ty .Mut)) else none
    | some (.borrowFake ty) =>
      h_bor.write? Ω (.bot (.ref .erased ty .Shared))
    | _ => none

private def activateResBorPair? (ty_bor : SymTy) (v : SymVal) : Option (SymTy × SymVal) :=
  match ty_bor, v with
  | .slice elemTy', .array elemTy₀ es =>
    if elemTy'.eqUpToRegions elemTy₀ then some (.array elemTy₀ es.length, .slice elemTy₀ es)
    else none
  | _, _ => some (ty_bor, v)

theorem activateResBorPair?_spec {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hp : activateResBorPair? ty_bor v = some (ty_loan, v_bor)) :
    (ty_loan = ty_bor ∧ v_bor = v) ∨
    ∃ elemTy elemTy' elemTy₀ es,
      ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
      v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
      elemTy'.eqUpToRegions elemTy = true := by
  cases ty_bor with
  | slice elemTy' =>
    cases v with
    | array elemTy₀ es =>
      dsimp only [activateResBorPair?] at hp
      split at hp <;> try contradiction
      rename_i heq
      injection hp with hpEq; injection hpEq with htl hvb
      subst htl hvb
      exact Or.inr ⟨elemTy₀, elemTy', elemTy₀, es, rfl, rfl, rfl, rfl, heq⟩
    | _ =>
      simp only [activateResBorPair?, Option.some.injEq, Prod.mk.injEq] at hp
      exact Or.inl ⟨hp.1.symm, hp.2.symm⟩
  | _ =>
    simp only [activateResBorPair?, Option.some.injEq, Prod.mk.injEq] at hp
    exact Or.inl ⟨hp.1.symm, hp.2.symm⟩

/-- Computable `activateResBor` validator and applier. -/
def reorgActivateResBor? (Ω : SymState) (h_loan h_bor : SymHole) : Option SymState :=
  if h_loan.insideLoanShr || h_bor.insideBorrowMut || h_bor.insideLoanShr then none
  else
    match h_loan.read? Ω, h_bor.read? Ω with
    | some (.loanShr ℓ v), some (.borrowRes ℓ' ty_bor) =>
      if ℓ == ℓ' && v.canEndMutBor then
        match activateResBorPair? ty_bor v with
        | none => none
        | some (ty_loan, v_bor) =>
          match h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) with
          | some Ω₁ =>
            match h_loan.write? Ω₁ v with
            | some Ω₂ =>
              if !Ω₂.hasLoan ℓ then
                match h_bor.write? Ω (.borrowMut ℓ v_bor) with
                | some Ω₃ => h_loan.write? Ω₃ (.loanMut ℓ ty_loan)
                | none => none
              else none
            | none => none
          | none => none
      else none
    | _, _ => none

/-- Computable `expandSymTuple` validator and applier. -/
def reorgExpandSymTuple? (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && t.isNonTopAbsHole then
    match t.read? Ω with
    | some (.sym _ (.tuple elemTys)) =>
      if elemTys.all (fun ty => !ty.hasBorrows) then
        let σs := Ω.freshSymsList elemTys.length
        t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty))
      else none
    | _ => none
  else none

/-- Computable `expandSymBTuple` validator and applier. -/
def reorgExpandSymBTuple? (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && t.isNonTopAbsHole then
    match t.read? Ω with
    | some (.symB σ (.tuple elemTys)) =>
      let alignOk := Ω.abs.all fun A => A.entries.all fun e =>
        !(e.symId? == some σ && e.isActiveLoan) ||
        match e with
        | .projLoans _ (.tuple _) R => R.all (fun ρ => (SymTy.tuple elemTys).containsRegion ρ)
        | _ => false
      if alignOk then
        let σs := Ω.freshSymsList elemTys.length
        (t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty))).map
          fun Ω₁ =>
            { Ω₁ with abs := Ω₁.abs.map fun A =>
              { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } }
      else none
    | _ => none
  else none

/-- Computable `expandSymStruct` validator and applier. -/
def reorgExpandSymStruct? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && (t.isNonTopAbsHole && t.notAbsBorrowMutTarget) then
    match t.read? Ω with
    | some (.sym _ (.adt id rs ts cs trs)) =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs with
      | some (var?, fieldTys) =>
        if fieldTys.all (fun ty => !ty.hasBorrows) then
          let σs := Ω.freshSymsList fieldTys.length
          let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty
          let v_new := match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs
          t.replaceWithVal? Ω v_new
        else none
      | none => none
    | _ => none
  else none

/-- Computable `expandSymBStruct` validator and applier. -/
def reorgExpandSymBStruct? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && (t.isNonTopAbsHole && t.notAbsBorrowMutTarget) then
    match t.read? Ω with
    | some (.symB σ (.adt id rs ts cs trs)) =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs with
      | some (var?, fieldTys) =>
        let subOk := fieldTys.all fun tᵢ =>
          tᵢ.allRegions.all fun ρ => ρ == .erased || (SymTy.adt id rs ts cs trs).containsRegion ρ
        let alignOk := Ω.abs.all fun A => A.entries.all fun e =>
          !(e.symId? == some σ && e.isActiveLoan) ||
          match e with
          | .projLoans _ (.adt _ _ _ _ _) R => R.all (fun ρ => (SymTy.tuple fieldTys).containsRegion ρ)
          | _ => false
        if subOk && alignOk then
          let σs := Ω.freshSymsList fieldTys.length
          let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
          let v_new := match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs
          (t.replaceWithVal? Ω v_new).map fun Ω₁ =>
            { Ω₁ with abs := Ω₁.abs.map fun A =>
              { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } }
        else none
      | none => none
    | _ => none
  else none

/-- Computable `expandSymBox` validator and applier. -/
def reorgExpandSymBox? (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && t.isNonTopAbsHole then
    match t.read? Ω with
    | some (.sym _ (.box innerTy)) =>
      if !innerTy.hasBorrows then
        t.replaceWithVal? Ω (.box (.sym Ω.freshSym innerTy))
      else none
    | _ => none
  else none

/-- Computable `expandSymBBox` validator and applier. -/
def reorgExpandSymBBox? (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && t.isNonTopAbsHole then
    match t.read? Ω with
    | some (.symB σ (.box innerTy)) =>
      let alignOk := Ω.abs.all fun A => A.entries.all fun e =>
        !(e.symId? == some σ && e.isActiveLoan) ||
        match e with
        | .projLoans _ (.box _) R => R.all (fun ρ => innerTy.containsRegion ρ)
        | _ => false
      if alignOk then
        let σ' := Ω.freshSym
        (t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy))).map fun Ω₁ =>
          { Ω₁ with abs := Ω₁.abs.map fun A =>
            { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } }
      else none
    | _ => none
  else none

/-- Computable `expandSymRefMut` validator and applier. -/
def reorgExpandSymRefMut? (Ω : SymState) (h : SymHole) : Option SymState :=
  if h.insideLoanShr then none
  else
    match h.read? Ω with
    | some (.symB σ (.ref ρ innerTy .Mut)) =>
      if !innerTy.hasBorrows && ρ != .erased &&
         innerTy.allRegions.all (fun r => r == .erased || r == ρ) then
        let ℓ := Ω.freshLoan
        let σ_in := Ω.freshSym
        let aid := Ω.freshAbsId
        (h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy))).map fun Ω₁ =>
          Ω₁.pushAbs
            { id := aid
              regions := [ρ]
              parents := []
              entries := [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy]
              canEnd := true }
      else none
    | _ => none

/-- Computable `expandSymRefShr` validator and applier. -/
def reorgExpandSymRefShr? (Ω : SymState) (t : SymLoanTarget) : Option SymState :=
  if uniqAbsTargetBool Ω t && t.isNonTopAbsHole then
    match t.read? Ω with
    | some (.symB σ (.ref ρ innerTy .Shared)) =>
      if innerTy.flatMut && !innerTy.hasMutBorrow && ρ != .erased &&
         Ω.abs.all (fun A => A.entries.all (fun e =>
           !(e.symId? == some σ && e.isActiveLoan) ||
           (e.regions.all (fun ρ' => ρ' == ρ || innerTy.containsRegion ρ') &&
            match e.ty? with | some (.ref _ _ .Shared) => true | _ => false))) then
        let ℓ := Ω.freshLoan
        let σ_in := Ω.freshSym
        let aid := Ω.freshAbsId
        (t.replaceWithVal? Ω (.borrowShr ℓ innerTy)).map fun Ω₁ =>
          SymState.pushAbs
            { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
            { id := aid
              regions := [ρ]
              parents := []
              entries := [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
                          .loanShr ℓ (SymVal.mkSym σ_in innerTy)]
              canEnd := true }
      else none
    | _ => none
  else none

/-- Computable `splitPendingMutBorrow` validator and applier. -/
def reorgSplitPendingMutBorrow? (Ω : SymState) (h_loan : SymLoanTarget) (h_bor : SymHole)
    (pipeId : AbsId) (R_reg : List RegionVar) : Option SymState :=
  match h_loan with
  | .absHole outerId idx .hole =>
    match (SymLoanTarget.absHole outerId idx .hole).read? Ω, h_bor.read? Ω with
    | some (.loanMut ℓ ty_in), some (.borrowMut ℓ' v_inner) =>
      if outerId != pipeId && ℓ == ℓ' && decide (Ω.UniqueAbsAt outerId) &&
         !h_bor.insideBorrowMut && !h_bor.insideLoanShr &&
         ty_in.hasBorrows && ty_in.flatMut && v_inner.canSplitPendingMut &&
         splitPendingArgOK R_reg v_inner ty_in &&
         decide R_reg.Nodup && !R_reg.contains .erased &&
         R_reg.all (fun r => Ω.abs.countP (fun P => P.parents.contains outerId && P.regions.contains r) == 1) then
        match h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) with
        | some Ω₁ =>
          if !Ω₁.hasBorrowMut ℓ then
            let (v_outer, pipeEntries) := splitPendingByTy R_reg v_inner ty_in
            match (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ v_outer with
            | some Ω₂ =>
              match Ω₂.findAbs? pipeId with
              | some A_pipe =>
                if decide (Ω₂.UniqueAbsAt pipeId) && A_pipe.parents.contains outerId then
                  some (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ pipeEntries))
                else none
              | none => none
            | none => none
          else none
        | none => none
      else none
    | _, _ => none
  | _ => none

private def targetsDisjointBool : List SplitPendingTarget → Bool
  | [] => true
  | t₁ :: ts =>
    ts.all (fun t₂ => t₁.R_reg.all (fun r => !t₂.R_reg.contains r)) &&
    targetsDisjointBool ts

private theorem targetsDisjoint_of_bool {targets : List SplitPendingTarget}
    (h : targetsDisjointBool targets = true) :
    targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) := by
  induction targets with
  | nil => exact .nil
  | cons t₁ ts ih =>
    simp only [targetsDisjointBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.pairwise_cons.mpr ⟨fun t₂ ht₂ => ?_, ih h.2⟩
    intro r hr₁ hr₂
    have hf := h.1 t₂ ht₂ r hr₁
    rw [List.contains_iff_mem.mpr hr₂] at hf
    exact Bool.noConfusion hf

private def splitPendingPipesBool (Ω₂ : SymState) (outerId : AbsId)
    (targets : List SplitPendingTarget) : Bool :=
  targets.all fun t =>
    t.pipeId != outerId &&
    match Ω₂.findAbs? t.pipeId with
    | some A_pipe => decide (Ω₂.UniqueAbsAt t.pipeId) && A_pipe.parents.contains outerId
    | none => false

private theorem splitPendingPipes_of_bool {Ω₂ : SymState} {outerId : AbsId}
    {targets : List SplitPendingTarget} (h : splitPendingPipesBool Ω₂ outerId targets = true) :
    (∀ t ∈ targets, outerId ≠ t.pipeId) ∧
    (∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents) := by
  constructor
  · intro t ht hEq
    have ht' := List.all_eq_true.mp h t ht
    simp only [Bool.and_eq_true, bne_iff_ne] at ht'
    exact ht'.1 hEq.symm
  · intro t ht
    have ht' := List.all_eq_true.mp h t ht
    simp only [Bool.and_eq_true, bne_iff_ne] at ht'
    cases hf : Ω₂.findAbs? t.pipeId with
    | none => simp [hf] at ht'
    | some A_pipe =>
      have ht'' := ht'.2
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at ht''
      exact ⟨A_pipe, rfl, ht''.1, ht''.2⟩

/-- Computable `splitPendingMutBorrowMulti` validator and applier. -/
def reorgSplitPendingMutBorrowMulti? (Ω : SymState) (h_loan : SymLoanTarget) (h_bor : SymHole)
    (targets : List SplitPendingTarget) : Option SymState :=
  match h_loan with
  | .absHole outerId idx .hole =>
    let R_all := targets.flatMap SplitPendingTarget.R_reg
    match (SymLoanTarget.absHole outerId idx .hole).read? Ω, h_bor.read? Ω with
    | some (.loanMut ℓ ty_in), some (.borrowMut ℓ' v_inner) =>
      if !targets.isEmpty && decide ((targets.map SplitPendingTarget.pipeId).Nodup) &&
         targetsDisjointBool targets &&
         targets.all (fun t => decide t.R_reg.Nodup && !t.R_reg.contains .erased) &&
         ℓ == ℓ' && decide (Ω.UniqueAbsAt outerId) &&
         !h_bor.insideBorrowMut && !h_bor.insideLoanShr &&
         ty_in.hasBorrows && ty_in.nestedMutShapeOk && v_inner.canSplitPendingMut &&
         splitPendingArgOKDag R_all v_inner ty_in &&
         targets.all (fun t => splitPendingTargetNoOverlap t.R_reg v_inner ty_in) &&
         targets.all (fun t => t.R_reg.all fun r =>
           Ω.abs.countP (fun P => P.parents.contains outerId && P.regions.contains r) == 1) then
        match h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) with
        | some Ω₁ =>
          if !Ω₁.hasBorrowMut ℓ then
            let v_outer := (splitPendingByTyDag R_all v_inner ty_in).1
            match (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ v_outer with
            | some Ω₂ =>
              if splitPendingPipesBool Ω₂ outerId targets then
                some (updateAbsListMultiSplit Ω₂ targets v_inner ty_in)
              else none
            | none => none
          else none
        | none => none
      else none
    | _, _ => none
  | _ => none

/-- Computable `ReleaseAbsEntries` runner. -/
def releaseAbsEntries? (allowNested : Bool) (releasingAid : AbsId) (Ω : SymState) :
    List AbsProjEntry → Option SymState
  | [] => some Ω
  | .borrowShr ℓ ty :: es =>
    let u := Ω.freshAnon
    releaseAbsEntries? allowNested releasingAid (Ω.setAnon u (.borrowShr ℓ ty)) es
  | .borrowMut ℓ v' :: es =>
    match v'.absBorrowMutPointeeTy? with
    | some ty =>
      if !v'.hasLoans && !v'.hasBorrows && (allowNested || !ty.hasBorrows) &&
         (!ty.hasBorrows || childProjLoansCover releasingAid ty Ω.abs) then
        let u := Ω.freshAnon
        let σ := Ω.freshSym
        let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
        let Ω₂ := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans releasingAid σ ty Ω₁.abs } else Ω₁
        releaseAbsEntries? allowNested releasingAid Ω₂ es
      else none
    | none => none
  | .projBorrows σ ty R :: es =>
    let match? := Ω.abs.findSome? fun A_anc =>
      (List.range A_anc.entries.length).findSome? fun idx =>
        match (A_anc.entries[idx]? : Option AbsProjEntry) with
        | some (.projLoans σ' ty' R') =>
          if σ' == σ && projMaskMatch ty R ty' R' then
            let pre := A_anc.entries.take idx
            let suf := A_anc.entries.drop (idx + 1)
            if Ω.findAbs? A_anc.id == some A_anc &&
               decide (Ω.UniqueAbsAt A_anc.id) &&
               A_anc.entries == pre ++ [.projLoans σ ty' R'] ++ suf &&
               (pre ++ suf).all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R')) &&
               Ω.abs.all (fun B => B.id == A_anc.id ||
                 B.entries.all (fun e => !(e.kind == .projLoans && e.symId? == some σ && e.regions == R'))) then
              some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
            else none
          else none
        | _ => none
    match match? with
    | some Ω₁ => releaseAbsEntries? allowNested releasingAid Ω₁ es
    | none => none
  | .symProj σ ty R false :: es =>
    let match? := Ω.abs.findSome? fun A_anc =>
      (List.range A_anc.entries.length).findSome? fun idx =>
        match (A_anc.entries[idx]? : Option AbsProjEntry) with
        | some (.symProj σ' ty' R' true) =>
          if σ' == σ && projMaskMatch ty R ty' R' then
            let pre := A_anc.entries.take idx
            let suf := A_anc.entries.drop (idx + 1)
            if Ω.findAbs? A_anc.id == some A_anc &&
               decide (Ω.UniqueAbsAt A_anc.id) &&
               A_anc.entries == pre ++ [.symProj σ ty' R' true] ++ suf &&
               (pre ++ suf).all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan)) &&
               Ω.abs.all (fun B => B.id == A_anc.id ||
                 B.entries.all (fun e => !(e.kind == .symProj && e.symId? == some σ && e.regions == R' && e.isActiveLoan))) then
              some (Ω.updateAbsEntries A_anc.id (pre ++ suf))
            else none
          else none
        | _ => none
    match match? with
    | some Ω₁ => releaseAbsEntries? allowNested releasingAid Ω₁ es
    | none => none
  | .loanMut _ _ :: _ | .loanShr _ _ :: _ | .projLoans _ _ _ :: _ | .symProj _ _ _ true :: _ => none

/-- Computable `endAbsFlat` validator and applier. -/
def reorgEndAbsFlat? (Ω : SymState) (aid : AbsId) : Option SymState :=
  match Ω.findAbs? aid with
  | some A =>
    if decide (Ω.UniqueAbsAt aid) && A.canEndNow &&
       Ω.abs.all (fun C => !C.parents.contains aid) then
      releaseAbsEntries? false aid (Ω.removeAbs aid) A.entries
    else none
  | none => none

/-- Computable `endAbsDag` validator and applier. -/
def reorgEndAbsDag? (Ω : SymState) (aid : AbsId) : Option SymState :=
  match Ω.findAbs? aid with
  | some A =>
    if decide (Ω.UniqueAbsAt aid) && A.canEndNow then
      (releaseAbsEntries? true aid (Ω.removeAbs aid) A.entries).map (·.removeParentAll aid)
    else none
  | none => none

/-- Computable single-step reorganization validator & applier for Wave-2 `Checker/*`. -/
def applyReorgStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) : ReorgStep → Option SymState
  | .endMutLoan h_loan h_bor => reorgEndMutLoan? Ω h_loan h_bor
  | .endShrLoan h_loan => reorgEndShrLoan? Ω h_loan
  | .endShrBorHole h_bor => reorgEndShrBorHole? Ω h_bor
  | .activateResBor h_loan h_bor => reorgActivateResBor? Ω h_loan h_bor
  | .expandSymTuple t => reorgExpandSymTuple? Ω t
  | .expandSymBTuple t => reorgExpandSymBTuple? Ω t
  | .expandSymStruct t => reorgExpandSymStruct? krate opaqueAdts Ω t
  | .expandSymBStruct t => reorgExpandSymBStruct? krate opaqueAdts Ω t
  | .expandSymBox t => reorgExpandSymBox? Ω t
  | .expandSymBBox t => reorgExpandSymBBox? Ω t
  | .expandSymRefMut h => reorgExpandSymRefMut? Ω h
  | .expandSymRefShr t => reorgExpandSymRefShr? Ω t
  | .splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    reorgSplitPendingMutBorrow? Ω h_loan h_bor pipeId R_reg
  | .splitPendingMutBorrowMulti h_loan h_bor targets =>
    reorgSplitPendingMutBorrowMulti? Ω h_loan h_bor targets
  | .endAbsFlat aid => reorgEndAbsFlat? Ω aid
  | .endAbsDag aid => reorgEndAbsDag? Ω aid

/-- Computable multi-step reorganization trace runner. -/
def runReorgTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) : List ReorgStep → Option SymState
  | [] => some Ω
  | step :: rest =>
    match applyReorgStep? krate opaqueAdts Ω step with
    | some Ω₁ => runReorgTrace? krate opaqueAdts Ω₁ rest
    | none => none

private theorem findSome?_eq_some_mem_reorg {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => simp only [fx, Option.some.injEq] at h; subst h; exact ⟨x, .head _, fx⟩
    | none => simp only [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

private theorem releaseAbsEntries?_sound {allowNested : Bool} {releasingAid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry}
    (h : releaseAbsEntries? allowNested releasingAid Ω es = some Ω') :
    ReleaseAbsEntries allowNested releasingAid Ω es Ω' := by
  induction es generalizing Ω Ω' with
  | nil => simp only [releaseAbsEntries?, Option.some.injEq] at h; subst h; exact .nil Ω
  | cons e es ih =>
    cases e with
    | borrowShr ℓ ty =>
      simp only [releaseAbsEntries?] at h
      exact .borrowShr Ω.freshAnon_isFresh (ih h)
    | borrowMut ℓ v' =>
      simp only [releaseAbsEntries?] at h
      cases hty : v'.absBorrowMutPointeeTy? with
      | none => simp [hty] at h
      | some ty =>
        simp only [hty] at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨hnl, hnb⟩, hflatB⟩, hcovB⟩
        have hflat : allowNested = false → ty.hasBorrows = false := by
          intro hf; subst hf; simpa using hflatB
        have hcover : ty.hasBorrows = true → childProjLoansCover releasingAid ty Ω.abs = true := by
          intro htb
          rcases hcovB with hfb | hc
          · rw [htb] at hfb; cases hfb
          · exact hc
        exact .borrowMut hty ⟨hnl, hnb⟩ hflat Ω.freshAnon_isFresh Ω.freshSym_isFresh hcover (ih h)
    | projBorrows σ ty R =>
      simp only [releaseAbsEntries?] at h
      split at h <;> try contradiction
      rename_i Ω₁ hm
      obtain ⟨A_anc, _, hA⟩ := findSome?_eq_some_mem_reorg hm
      obtain ⟨idx, _, hidx⟩ := findSome?_eq_some_mem_reorg hA
      split at hidx <;> try contradiction
      rename_i σ' ty' R' _
      split at hidx <;> try contradiction
      rename_i hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, hmask⟩
      split at hidx <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at hcond hidx
      rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
      subst hidx
      have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R') := by
        intro e he ⟨hk, hs, hr⟩
        have he' := List.all_eq_true.mp hslot e he
        simp [hk, hs, hr] at he'
      have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R') := by
        intro B hB hne e he ⟨hk, hs, hr⟩
        have hB' := List.all_eq_true.mp hall B hB
        simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
        have he' := List.all_eq_true.mp hB' e he
        simp [hk, hs, hr] at he'
      exact .projBorrows hanc huniq hentries huniqSlot huniqLender hmask (ih h)
    | symProj σ ty R isLoan =>
      cases isLoan with
      | true => simp [releaseAbsEntries?] at h
      | false =>
        simp only [releaseAbsEntries?] at h
        split at h <;> try contradiction
        rename_i Ω₁ hm
        obtain ⟨A_anc, _, hA⟩ := findSome?_eq_some_mem_reorg hm
        obtain ⟨idx, _, hidx⟩ := findSome?_eq_some_mem_reorg hA
        split at hidx <;> try contradiction
        rename_i σ' ty' R' _
        split at hidx <;> try contradiction
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, hmask⟩
        split at hidx <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at hcond hidx
        rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
        subst hidx
        have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R' ∧ e.isActiveLoan = true) := by
          intro e he ⟨hk, hs, hr, ha⟩
          have he' := List.all_eq_true.mp hslot e he
          simp [hk, hs, hr, ha] at he'
        have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R' ∧ e.isActiveLoan = true) := by
          intro B hB hne e he ⟨hk, hs, hr, ha⟩
          have hB' := List.all_eq_true.mp hall B hB
          simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
          have he' := List.all_eq_true.mp hB' e he
          simp [hk, hs, hr, ha] at he'
        exact .symProjBorrow hanc huniq hentries huniqSlot huniqLender hmask (ih h)
    | loanMut _ _ | loanShr _ _ | projLoans _ _ _ => simp [releaseAbsEntries?] at h

theorem applyReorgStep?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {step : ReorgStep}
    (h : applyReorgStep? krate opaqueAdts Ω step = some Ω') : ReorgOne krate opaqueAdts Ω Ω' := by
  cases step with
  | endMutLoan h_loan h_bor =>
    simp only [applyReorgStep?, reorgEndMutLoan?] at h
    split at h <;> try contradiction
    rename_i ℓ ty ℓ' v_in hloan hbor
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hnsL⟩, hnb⟩, hns⟩, hvalid⟩, huniqL⟩, hpl⟩
    split at h <;> try contradiction
    rename_i v_out hcoerce
    split at h <;> try contradiction
    rename_i Ω₁ hupd₁
    split at h <;> try contradiction
    rename_i hnbm
    simp only [Bool.not_eq_true'] at hnbm
    exact .endMutLoan hloan hbor hnsL ⟨hnb, hns⟩ hvalid (uniqAbsTarget_of_bool huniqL)
      (fun hi => by simpa [hi] using hpl) hcoerce hupd₁
      (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) h
  | endShrLoan h_loan =>
    simp only [applyReorgStep?, reorgEndShrLoan?] at h
    split at h <;> try contradiction
    rename_i ℓ snap hloan
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact .endShrLoan hloan (SymState.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1.1)
      hcond.1.2 (uniqAbsTarget_of_bool hcond.2) h
  | endShrBorHole h_bor =>
    simp only [applyReorgStep?, reorgEndShrBorHole?] at h
    split at h
    · contradiction
    · rename_i hnb
      simp only [Bool.or_eq_true] at hnb
      have hnb' : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false :=
        ⟨Bool.eq_false_iff.mpr fun ht => hnb (Or.inl ht),
         Bool.eq_false_iff.mpr fun ht => hnb (Or.inr ht)⟩
      split at h
      · rename_i ℓ ty hlook
        split at h <;> try contradiction
        rename_i hls
        exact .endShrBorHole hlook (Or.inl ⟨ℓ, ty, rfl, SymState.containsLoanShr_of_hasLoanShr hls, rfl⟩) hnb' h
      · rename_i ℓ ty hlook
        split at h <;> try contradiction
        rename_i hls
        exact .endShrBorHole hlook (Or.inr (Or.inl ⟨ℓ, ty, rfl, SymState.containsLoanShr_of_hasLoanShr hls, rfl⟩)) hnb' h
      · rename_i ty hlook
        exact .endShrBorHole hlook (Or.inr (Or.inr ⟨ty, rfl, rfl⟩)) hnb' h
      · contradiction
  | activateResBor h_loan h_bor =>
    simp only [applyReorgStep?, reorgActivateResBor?] at h
    split at h
    · contradiction
    · rename_i hnb
      simp only [Bool.or_eq_true] at hnb
      have hnSl : h_loan.insideLoanShr = false :=
        Bool.eq_false_iff.mpr fun ht => hnb (Or.inl (Or.inl ht))
      have hnBb : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false :=
        ⟨Bool.eq_false_iff.mpr fun ht => hnb (Or.inl (Or.inr ht)),
         Bool.eq_false_iff.mpr fun ht => hnb (Or.inr ht)⟩
      split at h <;> try contradiction
      rename_i ℓ v ℓ' ty_bor hloan hbor
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hvalid⟩
      split at h <;> try contradiction
      rename_i ty_loan v_bor hpair
      have hcompat := activateResBorPair?_spec hpair
      split at h <;> try contradiction
      rename_i Ω₁ hc₁
      split at h <;> try contradiction
      rename_i Ω₂ hc₂
      split at h <;> try contradiction
      rename_i hfr
      simp only [Bool.not_eq_true'] at hfr
      split at h <;> try contradiction
      rename_i Ω₃ hu₁
      exact .activateResBor hloan hbor hcompat hnSl hnBb hvalid hc₁ hc₂
        (SymState.loanFresh_of_hasLoan_false hfr) hu₁ h
  | expandSymTuple t =>
    simp only [applyReorgStep?, reorgExpandSymTuple?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := SymLoanTarget.isNonTopAbsHole_iff.mp htg.2
    split at h <;> try contradiction
    rename_i σ elemTys hlook
    split at h <;> try contradiction
    rename_i hnoBor
    simp only [List.all_eq_true, Bool.not_eq_true'] at hnoBor
    exact .expandSymTuple hlook huniq hnh hnoBor (SymState.freshSymsList_length _ _)
      (SymState.freshSymsList_nodup _ _) (SymState.freshSymsList_isFresh _ _) h
  | expandSymBTuple t =>
    simp only [applyReorgStep?, reorgExpandSymBTuple?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := SymLoanTarget.isNonTopAbsHole_iff.mp htg.2
    split at h <;> try contradiction
    rename_i σ elemTys hlook
    split at h <;> try contradiction
    rename_i halignB
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | tuple ts' => exact ⟨⟨ts', rfl, rfl⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨Ω₁, hupd, rfl⟩
    exact .expandSymBTuple hlook huniq hnh (SymState.freshSymsList_length _ _)
      (SymState.freshSymsList_nodup _ _) (SymState.freshSymsList_isFresh _ _) halign hupd
  | expandSymStruct t =>
    simp only [applyReorgStep?, reorgExpandSymStruct?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := And.intro (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1)
      (SymLoanTarget.notAbsBorrowMutTarget_iff.mp htg.2.2)
    split at h <;> try contradiction
    rename_i σ id rs ts cs trs hlook
    split at h <;> try contradiction
    rename_i var? fieldTys hadt
    split at h <;> try contradiction
    rename_i hnoBor
    simp only [List.all_eq_true, Bool.not_eq_true'] at hnoBor
    cases var? with
    | none =>
      exact .expandSymStruct hlook huniq hnh hadt hnoBor (SymState.freshSymsList_length _ _)
        (SymState.freshSymsList_nodup _ _) (SymState.freshSymsList_isFresh _ _) h
    | some p =>
      exact .expandSymStruct hlook huniq hnh hadt hnoBor (SymState.freshSymsList_length _ _)
        (SymState.freshSymsList_nodup _ _) (SymState.freshSymsList_isFresh _ _) h
  | expandSymBStruct t =>
    simp only [applyReorgStep?, reorgExpandSymBStruct?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := And.intro (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1)
      (SymLoanTarget.notAbsBorrowMutTarget_iff.mp htg.2.2)
    split at h <;> try contradiction
    rename_i σ id rs ts cs trs hlook
    split at h <;> try contradiction
    rename_i var? fieldTys hadt
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true := by
      intro tᵢ htᵢ ρ hρ
      have hρ' := List.all_eq_true.mp (List.all_eq_true.mp hcond.1 tᵢ htᵢ) ρ hρ
      simpa [Bool.or_eq_true, beq_iff_eq] using hρ'
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | adt id' rs' ts' cs' trs' =>
          exact ⟨⟨id', rs', ts', cs', trs', rfl, rfl⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨Ω₁, hupd, rfl⟩
    cases var? with
    | none =>
      exact .expandSymBStruct hlook huniq hnh hadt (SymState.freshSymsList_length _ _)
        (SymState.freshSymsList_nodup _ _) (SymState.freshSymsList_isFresh _ _) hsub halign hupd
    | some p =>
      exact .expandSymBStruct hlook huniq hnh hadt (SymState.freshSymsList_length _ _)
        (SymState.freshSymsList_nodup _ _) (SymState.freshSymsList_isFresh _ _) hsub halign hupd
  | expandSymBox t =>
    simp only [applyReorgStep?, reorgExpandSymBox?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := SymLoanTarget.isNonTopAbsHole_iff.mp htg.2
    split at h <;> try contradiction
    rename_i σ innerTy hlook
    split at h <;> try contradiction
    rename_i hnoBor
    simp only [Bool.not_eq_true'] at hnoBor
    exact .expandSymBox hlook huniq hnh hnoBor Ω.freshSym_isFresh h
  | expandSymBBox t =>
    simp only [applyReorgStep?, reorgExpandSymBBox?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := SymLoanTarget.isNonTopAbsHole_iff.mp htg.2
    split at h <;> try contradiction
    rename_i σ innerTy hlook
    split at h <;> try contradiction
    rename_i halignB
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he'
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | box bt => exact ⟨⟨bt, rfl, rfl⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨Ω₁, hupd, rfl⟩
    exact .expandSymBBox hlook huniq hnh Ω.freshSym_isFresh halign hupd
  | expandSymRefMut h_hole =>
    simp only [applyReorgStep?, reorgExpandSymRefMut?] at h
    split at h
    · contradiction
    · rename_i hns
      split at h <;> try contradiction
      rename_i σ ρ innerTy hlook
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
      have hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ := fun r hr => by
        simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hcond.2 r hr
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨Ω₁, hupd, rfl⟩
      exact .expandSymRefMut hlook (Bool.eq_false_iff.mpr hns) hcond.1.1 hcond.1.2 hinnerRegs
        Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd
  | expandSymRefShr t =>
    simp only [applyReorgStep?, reorgExpandSymRefShr?] at h
    split at h <;> try contradiction
    rename_i htg
    simp only [Bool.and_eq_true] at htg
    have huniq := uniqAbsTarget_of_bool htg.1
    have hnh := SymLoanTarget.isNonTopAbsHole_iff.mp htg.2
    split at h <;> try contradiction
    rename_i σ ρ innerTy hlook
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at he'
      refine ⟨fun ρ' hρ' => by simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp he'.1 ρ' hρ', ?_⟩
      cases hty : e.ty? with
      | none => simp [hty] at he'
      | some ty₀ =>
        cases ty₀ with
        | ref ρ₀ inner₀ rk =>
          cases rk with
          | Shared => exact ⟨ρ₀, inner₀, rfl⟩
          | Mut => simp [hty] at he'
        | _ => simp [hty] at he'
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨Ω₁, hupd, rfl⟩
    exact .expandSymRefShr hlook huniq hnh ⟨hcond.1.1.1, hcond.1.1.2⟩ hcond.1.2 halign
      Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd
  | splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    simp only [applyReorgStep?, reorgSplitPendingMutBorrow?] at h
    cases h_loan with
    | symHole _ => simp at h
    | absHole outerId idx C =>
      cases C with
      | hole =>
        simp only at h
        split at h <;> try contradiction
        rename_i ℓ ty_in ℓ' v_inner hloan hbor
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
          decide_eq_true_eq, List.all_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, rfl⟩, huniqO⟩, hnb⟩, hns⟩, hbt⟩, hfm⟩, hv⟩, hok⟩, hnd⟩, hner⟩, huniqPipeReg⟩
        have hner' : .erased ∉ R_reg := fun hm => by rw [List.contains_iff_mem.mpr hm] at hner; cases hner
        split at h <;> try contradiction
        rename_i Ω₁ hupd₁
        split at h <;> try contradiction
        rename_i hnbm
        simp only [Bool.not_eq_true'] at hnbm
        split at h <;> try contradiction
        rename_i Ω₂ hupd₂
        split at h <;> try contradiction
        rename_i A_pipe hpipe
        split at h <;> try contradiction
        rename_i hcond₂
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hcond₂
        injection h with hEq; subst hEq
        exact .splitPendingMutBorrow hne hloan huniqO hbor ⟨hnb, hns⟩ ⟨hbt, hfm⟩ hv hok ⟨hnd, hner'⟩
          hupd₁ (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) hupd₂
          hpipe hcond₂.1 hcond₂.2 (fun r hr => beq_iff_eq.mpr (huniqPipeReg r hr))
      | _ => simp at h
  | splitPendingMutBorrowMulti h_loan h_bor targets =>
    simp only [applyReorgStep?, reorgSplitPendingMutBorrowMulti?] at h
    cases h_loan with
    | symHole _ => simp at h
    | absHole outerId idx C =>
      cases C with
      | hole =>
        simp only at h
        split at h <;> try contradiction
        rename_i ℓ ty_in ℓ' v_inner hloan hbor
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
          List.all_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hnd⟩, hdisj⟩, htreg⟩, rfl⟩, huniqO⟩, hnb⟩, hns⟩, hbt⟩, hnm⟩, hv⟩, hok⟩, hnoov⟩, huniqPipeReg⟩
        have htreg' : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg := fun t ht => by
          have h' := htreg t ht
          exact ⟨h'.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at h'; cases h'.2⟩
        split at h <;> try contradiction
        rename_i Ω₁ hupd₁
        split at h <;> try contradiction
        rename_i hnbm
        simp only [Bool.not_eq_true'] at hnbm
        split at h <;> try contradiction
        rename_i Ω₂ hupd₂
        split at h <;> try contradiction
        rename_i hpipes
        injection h with hEq; subst hEq
        have hps := splitPendingPipes_of_bool hpipes
        exact .splitPendingMutBorrowMulti (fun hnil => by rw [hnil] at hne; cases hne)
          hnd (targetsDisjoint_of_bool hdisj) htreg' hps.1
          hloan huniqO hbor ⟨hnb, hns⟩ ⟨hbt, hnm⟩ hv hok hnoov hupd₁
          (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) hupd₂ hps.2
          (fun t ht r hr => beq_iff_eq.mpr (huniqPipeReg t ht r hr))
      | _ => simp at h
  | endAbsFlat aid =>
    simp only [applyReorgStep?, reorgEndAbsFlat?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hcond
    exact .endAbsFlat hA hcond.1.1 hcond.1.2 hcond.2 (releaseAbsEntries?_sound h)
  | endAbsDag aid =>
    simp only [applyReorgStep?, reorgEndAbsDag?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨Ω_mid, hrel, rfl⟩
    exact .endAbsDag hA hcond.1 hcond.2 (releaseAbsEntries?_sound hrel)

theorem runReorgTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {trace : List ReorgStep}
    (h : runReorgTrace? krate opaqueAdts Ω trace = some Ω') : Reorg krate opaqueAdts Ω Ω' := by
  induction trace generalizing Ω with
  | nil => simp only [runReorgTrace?, Option.some.injEq] at h; subst h; exact .nil Ω
  | cons step rest ih =>
    simp only [runReorgTrace?] at h
    split at h <;> try contradiction
    rename_i Ω₁ hstep
    exact .cons (applyReorgStep?_sound hstep) (ih h)

end ComputableReorg

/-! ## Section 6: Preserved Invariants & Kernel-Checked Unit Canaries -/

section InvariantsAndCanaries

private theorem releaseAbsEntries_staticLoans_eq {allowNested : Bool} {releasingAid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry}
    (h : ReleaseAbsEntries allowNested releasingAid Ω es Ω') :
    Ω'.staticLoans = Ω.staticLoans := by
  induction h with
  | nil _ => rfl
  | borrowShr _ _ ih => exact ih
  | borrowMut _ _ _ _ _ _ _ ih =>
    refine ih.trans ?_
    split <;> rfl
  | projBorrows _ _ _ _ _ _ _ ih => exact ih
  | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

theorem ReorgOne.staticLoans_eq {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω Ω' : SymState}
    (h : ReorgOne krate opaqueAdts Ω Ω') : Ω'.staticLoans = Ω.staticLoans := by
  cases h with
  | endMutLoan _ _ _ _ _ _ _ _ hupd₁ _ hupd₂ =>
    exact (SymLoanTarget.replaceWithVal?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  | endShrLoan _ _ _ _ hupd => exact SymLoanTarget.replaceWithVal?_staticLoans_eq hupd
  | endShrBorHole _ _ _ hupd => exact SymHole.write?_staticLoans_eq hupd
  | activateResBor _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ =>
    exact (SymHole.write?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  | expandSymTuple _ _ _ _ _ _ _ hupd | expandSymStruct _ _ _ _ _ _ _ _ hupd
  | expandSymBox _ _ _ _ _ hupd =>
    exact SymLoanTarget.replaceWithVal?_staticLoans_eq hupd
  | expandSymBTuple _ _ _ _ _ _ _ hupd | expandSymBStruct _ _ _ _ _ _ _ _ _ hupd
  | expandSymBBox _ _ _ _ _ hupd | expandSymRefShr _ _ _ _ _ _ _ _ _ hupd =>
    simpa using SymLoanTarget.replaceWithVal?_staticLoans_eq hupd
  | expandSymRefMut _ _ _ _ _ _ _ _ hupd =>
    simpa using SymHole.write?_staticLoans_eq hupd
  | splitPendingMutBorrow _ _ _ _ _ _ _ _ _ hupd₁ _ hupd₂ _ _ _ _ =>
    exact (SymLoanTarget.replaceWithVal?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  | splitPendingMutBorrowMulti _ _ _ _ _ _ _ _ _ _ _ _ _ hupd₁ _ hupd₂ _ _ =>
    exact (SymLoanTarget.replaceWithVal?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  | endAbsFlat _ _ _ _ hrel =>
    have hs := releaseAbsEntries_staticLoans_eq hrel
    exact hs
  | endAbsDag _ _ _ hrel =>
    have hs := releaseAbsEntries_staticLoans_eq hrel
    exact hs

theorem Reorg.staticLoans_eq {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω Ω' : SymState}
    (h : Reorg krate opaqueAdts Ω Ω') : Ω'.staticLoans = Ω.staticLoans := by
  induction h with
  | nil _ => rfl
  | cons hstep _ ih => exact ih.trans hstep.staticLoans_eq

private abbrev u64Ty : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev emptyTestCrate : Crate :=
  { crateName := "reorg_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1 (`[AU-2]`): `endShrBorHole` ends ONLY the targeted `.borrowShr 1` at `local 2`,
    preserving an alphabetically earlier live copy at `local 1`. -/
private example :
    let Ω₀ : SymState :=
      (((SymState.empty.setLocal 0 (.live (.loanShr 1 (.int (.Unsigned .U64) 7))))
        |>.setLocal 1 (.live (.borrowShr 1 u64Ty)))
        |>.setLocal 2 (.live (.borrowShr 1 u64Ty)))
    let step := ReorgStep.endShrBorHole (.localHole 2 .hole)
    match applyReorgStep? emptyTestCrate [] Ω₀ step with
    | some Ω₁ =>
      Ω₁.getLocal? 1 = some (.live (.borrowShr 1 u64Ty)) ∧
      Ω₁.getLocal? 2 = some (.live (.bot (.ref .erased u64Ty .Shared)))
    | none => False := by
  cbv

/-- Canary 2 (`Stage 3b-1` + `endAbsDag`): `splitPendingMutBorrow` transfers `&'1 u64`
    linearly into `A_pipe`, and `endAbsDag` removes `A_outer` and unlocks `A_pipe`. -/
private example :
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let innerTy : SymTy := .ref r1 u64Ty .Shared
    let A_outer : RegionAbs :=
      { id := 10, regions := [r0], parents := [], entries := [.loanMut 5 innerTy], canEnd := true }
    let A_pipe : RegionAbs :=
      { id := 11, regions := [r1], parents := [10], entries := [], canEnd := true }
    let Ω₀ : SymState :=
      ((((SymState.empty.setLocal 0 (.live (.loanShr 7 (.int (.Unsigned .U64) 42))))
        |>.setLocal 1 (.live (.borrowMut 5 (.borrowShr 7 u64Ty))))
        |>.pushAbs A_outer)
        |>.pushAbs A_pipe)
    let trace : List ReorgStep :=
      [ .splitPendingMutBorrow (.absHole 10 0 .hole) (.localHole 1 .hole) 11 [r1],
        .endAbsDag 10 ]
    match runReorgTrace? emptyTestCrate [] Ω₀ trace with
    | some Ω₁ =>
      Ω₁.findAbs? 10 = none ∧
      match Ω₁.findAbs? 11 with
      | some A₁ =>
        A₁.parents = [] ∧ A₁.entries = [.borrowShr 7 u64Ty] ∧ A₁.canEndNow = true
      | none => False
    | none => False := by
  cbv

/-- Canary 3 (`activateResBor` + `endMutLoan` + `expandSymRefMut`): two-phase borrow activation
    followed by mutable loan ending and symbolic ref expansion. -/
private example :
    let r0 : RegionVar := .free 0
    let Ω₀ : SymState :=
      ((SymState.empty.setLocal 0 (.live (.loanShr 3 (.int (.Unsigned .U64) 99))))
        |>.setLocal 1 (.live (.borrowRes 3 u64Ty)))
        |>.setLocal 2 (.live (.symB 4 (.ref r0 u64Ty .Mut)))
    let trace : List ReorgStep :=
      [ .activateResBor (.localHole 0 .hole) (.localHole 1 .hole),
        .endMutLoan (.symHole (.localHole 0 .hole)) (.localHole 1 .hole),
        .expandSymRefMut (.localHole 2 .hole) ]
    match runReorgTrace? emptyTestCrate [] Ω₀ trace with
    | some Ω₁ =>
      Ω₁.getLocal? 0 = some (.live (.int (.Unsigned .U64) 99)) ∧
      Ω₁.getLocal? 1 = some (.live (.bot (.ref .erased u64Ty .Mut))) ∧
      Ω₁.abs.length = 1
    | none => False := by
  cbv

/-- Canary 4 (`P1-1`/`P1-2`/`P1-3`/`P1-4`):
    - `endAbsDag` deposits `.projLoans` into surviving child `A_child` when `ty.hasBorrows`;
    - `expandSymRefShr` via `.absHole` inside `.loanShr` rewrites nested `.projLoans` on `&'0 &'1 u64`;
    - `activateResBor` without `.loanShr` and `endMutLoan` inside `.loanShr` are rejected;
    - `valMatchesErasedTy` checks `Enum` `.variant` and respects `opaqueAdts`. -/
private example :
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let mutU64 : SymTy := .ref r1 u64Ty .Mut
    let shrNested : SymTy := .ref r0 (.ref r1 u64Ty .Shared) .Shared
    let Ω_dag : SymState :=
      (SymState.empty.pushAbs
        { id := 10, regions := [r0], parents := [], entries := [.borrowMut 5 (.ignored mutU64)], canEnd := true }).pushAbs
        { id := 11, regions := [r1], parents := [10], entries := [], canEnd := true }
    let Ω_shr : SymState :=
      (SymState.empty.pushAbs
        { id := 1, regions := [r0], parents := [],
          entries := [.loanShr 8 (.symB 20 shrNested), .projLoans 20 shrNested [r0]], canEnd := false }).pushAbs
        { id := 2, regions := [r1], parents := [],
          entries := [.projLoans 20 shrNested [r1]], canEnd := false }
    let Ω_p1 : SymState :=
      ((SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 1)))
        |>.setLocal 1 (.live (.borrowRes 3 u64Ty))
        |>.setLocal 2 (.live (.loanShr 9 (.loanMut 4 u64Ty)))
        |>.setLocal 3 (.live (.borrowMut 4 (.int (.Unsigned .U64) 5))))
    let enumDecl : TypeDecl :=
      { id := 0, itemMeta := { name := "E", shortName := "E" }, generics := {},
        kind := .Enum [{ name := "A", fields := [{ name := "x", ty := .Scalar (.Integer (.Unsigned .U64)) }],
                         discriminant := { ty := .Signed .Isize, value := 0 } }],
        layouts := [], monoLayouts := [] }
    let enumCrate : Crate := { emptyTestCrate with typeDecls := #[some enumDecl] }
    let adtTy : SymTy := .adt 0 [] [] [] []
    let vVar : SymVal := .variant 0 0 0 [.int (.Unsigned .U64) 7]
    (match applyReorgStep? emptyTestCrate [] Ω_dag (.endAbsDag 10) with
     | some Ω₁ =>
       match Ω₁.findAbs? 11 with
       | some A_c => A_c.parents.isEmpty && A_c.entries == [.projLoans 1 mutU64 [r1]]
       | none => false
     | none => false) &&
    (match applyReorgStep? emptyTestCrate [] Ω_shr
        (.expandSymRefShr (.absHole 1 0 (.loanShr 8 .hole))) with
     | some Ω₁ =>
       match Ω₁.findAbs? 2 with
       | some A₂ => A₂.entries == [.projLoans 21 (.ref r1 u64Ty .Shared) [r1]]
       | none => false
     | none => false) &&
    (applyReorgStep? emptyTestCrate [] Ω_p1 (.activateResBor (.localHole 0 .hole) (.localHole 1 .hole))).isNone &&
    (applyReorgStep? emptyTestCrate [] Ω_p1
      (.endMutLoan (.symHole (.localHole 2 (.loanShr 9 .hole))) (.localHole 3 .hole))).isNone &&
    valMatchesErasedTy enumCrate [] vVar adtTy &&
    !valMatchesErasedTy enumCrate [0] vVar adtTy = true := by
  cbv

end InvariantsAndCanaries

end Aeneas.Sym
