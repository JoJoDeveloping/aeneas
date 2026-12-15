import Proofs.Aeneas.Sym.State

/-!
# Mode-2 Generic Syntax, Repeated-Lifetime Flat/Nested-2 Validity, & Pre-Substitution WF (`Aeneas.Sym.Gen.SyntaxAndValid`)

Implements `M27` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4`, `§7.2`, `[AU-3]`) as the pure foundation
for `Proofs/Aeneas/Sym/Gen/*` (`M28..M35`), importing only `Proofs.Aeneas.Sym.State`:

1. **Deduplicated Region Fan-Out Algebra (`dedupRegions`, `mapRegionDedupCore`)**:
   - Order-preserving duplicate removal (`dedupRegions`), flat-map deduplication
     (`mapRegionDedupCore`), and outlives closure / BFS reachability (`outlivesRel`,
     `OutlivesClos`, `outlivesReachable`, `OutlivesList`) lifted across fan-out sets.
2. **Mode-2 Flat Borrow-Bearing Type-Argument Shapes (`ValidTyArgFlat`, NO `allRegions.Nodup`)**:
   - `FlatLeaf`, `ValidTyArgFlat`, computable `checkValidTyArgFlat`, and
     `checkValidTyArgFlat_sound`, supporting repeated lifetimes inside `T` such as
     `(&'2 mut U, &'2 mut V)`, `(&'2 mut U, &'2 V)`, `(&'2 U, &'2 V)`, and
     `((&'2 mut U, &'3 mut V), &'2 mut W)`.
   - Region & leaf extractors (`mutRegionsOf`, `shrRegionsOf`, `activeRegionsOf`,
     `hasMutBorrowLeaf`, `hasShrBorrowLeaf`, `isZeroHiTyLinkShape`).
3. **`GenSubst` & `ValidTySubstMulti`**:
   - Multi- and repeated-lifetime fan-out substitution environment (`GenSubst`,
     `fanoutRegionsOfFree`), `ValidTySubstMulti`, computable `checkValidTySubstMulti`, and
     `checkValidTySubstMulti_sound`, including body-region shift disjointness.
4. **2-Tier Nested Mutable Type Arguments (`ValidTyArgNested2` & `ValidTySubstNested2`, Stage 4)**:
   - `Nested2Spec`, `Mode2TyArgShape`, `ValidTyArgNested2`, `ValidTySubstNested2`,
     `checkValidTySubstNested2`, `checkValidTySubstNested2_sound`, and
     `ValidTySubstMulti.toNested2`.
5. **Polymorphic Pre-Substitution Value / Hole / Abstraction / State WF & Mode-2 Canaries**:
   - `GenRegionWF`, `GenTyWF`, `GenValWF`, `GenValCtxWF`, `GenHoleWF`, `GenAbsEntryWF`,
     `GenAbsWF`, `GenStateWF`, and kernel-checked `private example` canaries covering all 7
     Mode-2 shapes from `§5.4`.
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

/-! ## Shared `SymTy` / `SymTraitRef` Leaf-Region & Type-Variable Extractors -/

section SymTyExtractors

/-- Whether `r` is disjoint from every shifted body region `.body (shift + bid)`. -/
def RegionVar.disjointFromShiftedBody (shift : Nat) : RegionVar → Bool
  | .body k => k < shift
  | _ => true

theorem RegionVar.disjointFromShiftedBody_ne {shift : Nat} {r : RegionVar}
    (h : r.disjointFromShiftedBody shift = true) (bid : Nat) :
    r ≠ .body (shift + bid) := by
  cases r with
  | body k =>
    simp only [RegionVar.disjointFromShiftedBody, decide_eq_true_eq] at h
    intro heq; cases heq; omega
  | free _ | bound _ _ | erased => intro heq; cases heq

mutual
  /-- Collect raw region variables occurring at `.ref ρ _ kindFilter` leaves inside `SymTraitRef`. -/
  def SymTraitRef.refRegionsRaw (kindFilter : RefKind) : SymTraitRef → List RegionVar
    | .clause _ | .selfId => []
    | .parentClause b _ | .itemClause b _ _ => b.refRegionsRaw kindFilter
    | .traitImpl _ _ ts _ trs =>
      (ts.attach.flatMap fun (x : {t // t ∈ ts}) => have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property; x.val.refRegionsRaw kindFilter) ++
      (trs.attach.flatMap fun (x : {r // r ∈ trs}) => have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property; x.val.refRegionsRaw kindFilter)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.flatMap fun (p : {p // p ∈ assocTys}) =>
        have : sizeOf p.val.2 < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) p.property; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        p.val.2.refRegionsRaw kindFilter
  termination_by tr => sizeOf tr
  decreasing_by all_goals simp_wf; all_goals try omega

  /-- Collect raw region variables occurring at `.ref ρ _ kindFilter` leaves inside `SymTy`. -/
  def SymTy.refRegionsRaw (kindFilter : RefKind) : SymTy → List RegionVar
    | .scalar _ | .typeVar _ | .never | .fnDef _ _ | .rawPtr _ _ | .fnPtr _ _ => []
    | .tuple elems => elems.attach.flatMap fun (x : {e // e ∈ elems}) => have : sizeOf x.val < sizeOf elems := list_mem_sizeOf_lt x.property; x.val.refRegionsRaw kindFilter
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.refRegionsRaw kindFilter
    | .ref ρ inner kind => if kind == kindFilter then ρ :: inner.refRegionsRaw kindFilter else inner.refRegionsRaw kindFilter
    | .adt _ _ ts _ trs =>
      (ts.attach.flatMap fun (x : {e // e ∈ ts}) => have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property; x.val.refRegionsRaw kindFilter) ++
      (trs.attach.flatMap fun (x : {r // r ∈ trs}) => have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property; x.val.refRegionsRaw kindFilter)
    | .traitType tr _ => tr.refRegionsRaw kindFilter
  termination_by t => sizeOf t
  decreasing_by all_goals simp_wf; all_goals try omega
end

mutual
  /-- Collect all `TypeVarId`s occurring inside a `SymTraitRef`. -/
  def SymTraitRef.allTypeVars : SymTraitRef → List TypeVarId
    | .clause _ | .selfId => []
    | .parentClause b _ | .itemClause b _ _ => b.allTypeVars
    | .traitImpl _ _ ts _ trs =>
      (ts.attach.flatMap fun (x : {t // t ∈ ts}) => have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property; x.val.allTypeVars) ++
      (trs.attach.flatMap fun (x : {r // r ∈ trs}) => have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property; x.val.allTypeVars)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.flatMap fun (p : {p // p ∈ assocTys}) =>
        have : sizeOf p.val.2 < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) p.property; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        p.val.2.allTypeVars
  termination_by tr => sizeOf tr
  decreasing_by all_goals simp_wf; all_goals try omega

  /-- Collect all `TypeVarId`s occurring anywhere inside a `SymTy`. -/
  def SymTy.allTypeVars : SymTy → List TypeVarId
    | .scalar _ | .never | .fnDef _ _ => []
    | .typeVar vid => [vid]
    | .tuple elems => elems.attach.flatMap fun (x : {e // e ∈ elems}) => have : sizeOf x.val < sizeOf elems := list_mem_sizeOf_lt x.property; x.val.allTypeVars
    | .array elem _ | .slice elem | .box elem | .rawPtr elem _ | .pattern elem _ | .ref _ elem _ => elem.allTypeVars
    | .adt _ _ ts _ trs =>
      (ts.attach.flatMap fun (x : {e // e ∈ ts}) => have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property; x.val.allTypeVars) ++
      (trs.attach.flatMap fun (x : {r // r ∈ trs}) => have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property; x.val.allTypeVars)
    | .fnPtr inputs output =>
      (inputs.attach.flatMap fun (x : {e // e ∈ inputs}) => have : sizeOf x.val < sizeOf inputs := list_mem_sizeOf_lt x.property; x.val.allTypeVars) ++ output.allTypeVars
    | .traitType tr _ => tr.allTypeVars
  termination_by t => sizeOf t
  decreasing_by all_goals simp_wf; all_goals try omega
end

def SymTraitRef.hasTypeVar (tr : SymTraitRef) : Bool := !tr.allTypeVars.isEmpty
def SymTy.hasTypeVar (t : SymTy) : Bool := !t.allTypeVars.isEmpty
def SymTy.hasBoundRegion (t : SymTy) : Bool := t.allRegions.any RegionVar.isBound

mutual
  /-- Collect all `TraitClauseId`s (`.clause cid`) occurring inside a `SymTraitRef`. -/
  def SymTraitRef.allTraitClauses : SymTraitRef → List TraitClauseId
    | .clause cid => [cid]
    | .selfId => []
    | .parentClause b _ | .itemClause b _ _ => b.allTraitClauses
    | .traitImpl _ _ ts _ trs =>
      (ts.attach.flatMap fun (x : {t // t ∈ ts}) => have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property; x.val.allTraitClauses) ++
      (trs.attach.flatMap fun (x : {r // r ∈ trs}) => have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property; x.val.allTraitClauses)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.flatMap fun (p : {p // p ∈ assocTys}) =>
        have : sizeOf p.val.2 < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) p.property; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        p.val.2.allTraitClauses
  termination_by tr => sizeOf tr
  decreasing_by all_goals simp_wf; all_goals try omega

  /-- Collect all `TraitClauseId`s (`.clause cid`) occurring anywhere inside a `SymTy`. -/
  def SymTy.allTraitClauses : SymTy → List TraitClauseId
    | .scalar _ | .typeVar _ | .never | .fnDef _ _ => []
    | .tuple elems => elems.attach.flatMap fun (x : {e // e ∈ elems}) => have : sizeOf x.val < sizeOf elems := list_mem_sizeOf_lt x.property; x.val.allTraitClauses
    | .array elem _ | .slice elem | .box elem | .rawPtr elem _ | .pattern elem _ | .ref _ elem _ => elem.allTraitClauses
    | .adt _ _ ts _ trs =>
      (ts.attach.flatMap fun (x : {e // e ∈ ts}) => have : sizeOf x.val < sizeOf ts := list_mem_sizeOf_lt x.property; x.val.allTraitClauses) ++
      (trs.attach.flatMap fun (x : {r // r ∈ trs}) => have : sizeOf x.val < sizeOf trs := list_mem_sizeOf_lt x.property; x.val.allTraitClauses)
    | .fnPtr inputs output =>
      (inputs.attach.flatMap fun (x : {e // e ∈ inputs}) => have : sizeOf x.val < sizeOf inputs := list_mem_sizeOf_lt x.property; x.val.allTraitClauses) ++ output.allTraitClauses
    | .traitType tr _ => tr.allTraitClauses
  termination_by t => sizeOf t
  decreasing_by all_goals simp_wf; all_goals try omega
end

theorem SymTraitRef.hasTypeVar_eq_false_iff (tr : SymTraitRef) :
    tr.hasTypeVar = false ↔ tr.allTypeVars = [] := by
  simp [SymTraitRef.hasTypeVar, List.isEmpty_iff]

theorem SymTy.hasTypeVar_eq_false_iff (t : SymTy) :
    t.hasTypeVar = false ↔ t.allTypeVars = [] := by
  simp [SymTy.hasTypeVar, List.isEmpty_iff]

mutual
  theorem SymTraitRef.refRegionsRaw_subset_allRegions (k : RefKind) (tr : SymTraitRef) :
      ∀ r ∈ tr.refRegionsRaw k, r ∈ tr.allRegions := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.refRegionsRaw]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; intro r hr
      simp only [SymTraitRef.refRegionsRaw] at hr
      simpa [SymTraitRef.allRegions] using SymTraitRef.refRegionsRaw_subset_allRegions k b r hr
    | traitImpl id rs ts cs trs =>
      subst htr; intro r hr
      simp only [SymTraitRef.refRegionsRaw, SymTraitRef.allRegions, List.mem_append] at hr ⊢
      rcases hr with hts | htrs
      · refine Or.inl (Or.inr ?_)
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hts ⊢
        obtain ⟨t, ht, hrt⟩ := hts
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact ⟨t, ht, SymTy.refRegionsRaw_subset_allRegions k t r hrt⟩
      · refine Or.inr ?_
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at htrs ⊢
        obtain ⟨tr', htr', hrtr⟩ := htrs
        have : sizeOf tr' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt htr'
        exact ⟨tr', htr', SymTraitRef.refRegionsRaw_subset_allRegions k tr' r hrtr⟩
    | builtinOrAuto tid assocTys =>
      subst htr; intro r hr
      simp only [SymTraitRef.refRegionsRaw, SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr ⊢
      obtain ⟨⟨aid, t⟩, hp, hrp⟩ := hr
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
        have h2 := list_mem_sizeOf_lt hp; omega
      exact ⟨(aid, t), hp, SymTy.refRegionsRaw_subset_allRegions k t r hrp⟩
  termination_by sizeOf tr

  theorem SymTy.refRegionsRaw_subset_allRegions (k : RefKind) (t : SymTy) :
      ∀ r ∈ t.refRegionsRaw k, r ∈ t.allRegions := by
    cases ht : t with
    | scalar _ | typeVar _ | never | fnDef _ _ | rawPtr _ _ | fnPtr _ _ =>
      simp [SymTy.refRegionsRaw]
    | tuple elems =>
      subst ht; intro r hr
      simp only [SymTy.refRegionsRaw, SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr ⊢
      obtain ⟨e, he, hre⟩ := hr; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact ⟨e, he, SymTy.refRegionsRaw_subset_allRegions k e r hre⟩
    | array e _ | slice e | box e | pattern e _ =>
      subst ht; intro r hr; simp only [SymTy.refRegionsRaw] at hr
      simpa [SymTy.allRegions] using SymTy.refRegionsRaw_subset_allRegions k e r hr
    | ref ρ inner kind =>
      subst ht; intro r hr; simp only [SymTy.refRegionsRaw] at hr; simp only [SymTy.allRegions, List.mem_cons]
      split at hr
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (SymTy.refRegionsRaw_subset_allRegions k inner r htl)
      · exact Or.inr (SymTy.refRegionsRaw_subset_allRegions k inner r hr)
    | adt id rs ts cs trs =>
      subst ht; intro r hr
      simp only [SymTy.refRegionsRaw, SymTy.allRegions, List.mem_append] at hr ⊢
      rcases hr with hts | htrs
      · refine Or.inl (Or.inr ?_)
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hts ⊢
        obtain ⟨e, he, hre⟩ := hts; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact ⟨e, he, SymTy.refRegionsRaw_subset_allRegions k e r hre⟩
      · refine Or.inr ?_
        simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at htrs ⊢
        obtain ⟨tr, htr, hrtr⟩ := htrs; have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        exact ⟨tr, htr, SymTraitRef.refRegionsRaw_subset_allRegions k tr r hrtr⟩
    | traitType tr _ =>
      subst ht; intro r hr; simp only [SymTy.refRegionsRaw] at hr
      simpa [SymTy.allRegions] using SymTraitRef.refRegionsRaw_subset_allRegions k tr r hr
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.hasMutBorrow_false_imp_refRegionsRaw_nil (tr : SymTraitRef)
      (h : tr.hasMutBorrow = false) : tr.refRegionsRaw .Mut = [] := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.refRegionsRaw]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simpa [SymTraitRef.refRegionsRaw] using SymTraitRef.hasMutBorrow_false_imp_refRegionsRaw_nil b (by simpa [SymTraitRef.hasMutBorrow] using h)
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.refRegionsRaw, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
      refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil t (h.1 ⟨t, ht⟩)
      · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasMutBorrow_false_imp_refRegionsRaw_nil r (h.2 ⟨r, hr⟩)
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.refRegionsRaw, List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
      intro ⟨⟨aid, t⟩, ht⟩; have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil t (h ⟨⟨aid, t⟩, ht⟩)
  termination_by sizeOf tr

  theorem SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil (t : SymTy)
      (h : t.hasMutBorrow = false) : t.refRegionsRaw .Mut = [] := by
    cases ht : t with
    | scalar _ | typeVar _ | never | fnDef _ _ | rawPtr _ _ | fnPtr _ _ => simp [SymTy.refRegionsRaw]
    | tuple elems =>
      subst ht
      simp only [SymTy.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTy.refRegionsRaw, List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
      intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil e (h ⟨e, he⟩)
    | array e _ | slice e | box e | pattern e _ =>
      subst ht; simpa [SymTy.refRegionsRaw] using SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil e (by simpa [SymTy.hasMutBorrow] using h)
    | ref ρ inner kind =>
      subst ht; cases kind with
      | Mut => simp [SymTy.hasMutBorrow] at h
      | Shared =>
        have hne : (RefKind.Shared == RefKind.Mut) = false := rfl
        rw [SymTy.refRegionsRaw, hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil inner (by simpa [SymTy.hasMutBorrow] using h)
    | adt id rs ts cs trs =>
      subst ht
      simp only [SymTy.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTy.refRegionsRaw, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
      refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil e (h.1 ⟨e, he⟩)
      · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasMutBorrow_false_imp_refRegionsRaw_nil r (h.2 ⟨r, hr⟩)
    | traitType tr _ =>
      subst ht; simpa [SymTy.refRegionsRaw] using SymTraitRef.hasMutBorrow_false_imp_refRegionsRaw_nil tr (by simpa [SymTy.hasMutBorrow] using h)
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false (tr : SymTraitRef)
      (h : tr.hasBorrows = false) : tr.hasMutBorrow = false := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.hasMutBorrow]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simpa [SymTraitRef.hasMutBorrow] using SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false b (by simpa [SymTraitRef.hasBorrows] using h)
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.hasBorrows_false_imp_hasMutBorrow_false t (h.1.2 ⟨t, ht⟩)
      · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false r (h.2 ⟨r, hr⟩)
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨⟨aid, t⟩, ht⟩; have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact SymTy.hasBorrows_false_imp_hasMutBorrow_false t (h ⟨⟨aid, t⟩, ht⟩)
  termination_by sizeOf tr

  theorem SymTy.hasBorrows_false_imp_hasMutBorrow_false (t : SymTy)
      (h : t.hasBorrows = false) : t.hasMutBorrow = false := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasMutBorrow]
    | tuple elems =>
      subst ht
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTy.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.hasBorrows_false_imp_hasMutBorrow_false e (h ⟨e, he⟩)
    | array e _ | slice e | box e | pattern e _ =>
      subst ht; simpa [SymTy.hasMutBorrow] using SymTy.hasBorrows_false_imp_hasMutBorrow_false e (by simpa [SymTy.hasBorrows] using h)
    | ref _ _ _ => subst ht; simp [SymTy.hasBorrows] at h
    | adt id rs ts cs trs =>
      subst ht
      simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTy.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.hasBorrows_false_imp_hasMutBorrow_false e (h.1.2 ⟨e, he⟩)
      · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false r (h.2 ⟨r, hr⟩)
    | traitType tr _ =>
      subst ht; unfold SymTy.hasMutBorrow; unfold SymTy.hasBorrows at h
      exact SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false tr h
  termination_by sizeOf t
end

end SymTyExtractors

namespace Gen

open Aeneas.Sym

abbrev ConstGenericVarId := MiniRust.LLBC.ConstVarId

/-! ## Section 1: Deduplicated Region Fan-Out Algebra & Outlives Closure -/

section RegionFanoutAlgebra

/-- Auxiliary accumulator-based order-preserving duplicate removal on `List RegionVar`. -/
def dedupRegionsAux (seen : List RegionVar) : List RegionVar → List RegionVar
  | [] => []
  | r :: rs =>
    if seen.contains r then dedupRegionsAux seen rs
    else r :: dedupRegionsAux (r :: seen) rs

/-- Order-preserving duplicate removal on `List RegionVar`. -/
def dedupRegions (rs : List RegionVar) : List RegionVar :=
  dedupRegionsAux [] rs

/-- Deduplicated region fan-out map over a list of regions. -/
def mapRegionDedupCore (f : RegionVar → List RegionVar) (rs : List RegionVar) : List RegionVar :=
  dedupRegions (rs.flatMap f)

@[simp] theorem dedupRegions_nil : dedupRegions [] = [] := rfl

theorem mem_dedupRegionsAux_iff (seen : List RegionVar) (rs : List RegionVar) (r : RegionVar) :
    r ∈ dedupRegionsAux seen rs ↔ r ∈ rs ∧ r ∉ seen := by
  induction rs generalizing seen with
  | nil => simp [dedupRegionsAux]
  | cons x xs ih =>
    dsimp only [dedupRegionsAux]
    by_cases hseen : seen.contains x = true
    · have hxm : x ∈ seen := List.contains_iff_mem.mp hseen
      simp only [hseen, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun ⟨hx, hnot⟩ => ⟨Or.inr hx, hnot⟩, fun ⟨hm, hnot⟩ => ⟨hm.elim (fun h => absurd (h ▸ hxm) hnot) id, hnot⟩⟩
    · have hsf : seen.contains x = false := Bool.eq_false_iff.mpr hseen
      have hxnm : x ∉ seen := fun h => hseen (List.contains_iff_mem.mpr h)
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun hm => hm.elim (fun h => ⟨Or.inl h, h ▸ hxnm⟩) (fun ⟨hx, hnot⟩ => ⟨Or.inr hx, fun h' => hnot (Or.inr h')⟩),
        fun ⟨hm, hnot⟩ => hm.elim Or.inl (fun hx => if hrx : r = x then Or.inl hrx else Or.inr ⟨hx, fun h' => h'.elim hrx hnot⟩)⟩

@[simp] theorem mem_dedupRegions_iff (rs : List RegionVar) (r : RegionVar) :
    r ∈ dedupRegions rs ↔ r ∈ rs := by simp [dedupRegions, mem_dedupRegionsAux_iff]

theorem dedupRegionsAux_nodup (seen : List RegionVar) (rs : List RegionVar) :
    (dedupRegionsAux seen rs).Nodup := by
  induction rs generalizing seen with
  | nil => exact .nil
  | cons x xs ih =>
    dsimp only [dedupRegionsAux]; split
    · exact ih seen
    · exact List.nodup_cons.mpr ⟨fun hm => ((mem_dedupRegionsAux_iff (x :: seen) xs x).mp hm).2 List.mem_cons_self, ih (x :: seen)⟩

theorem dedupRegions_nodup (rs : List RegionVar) : (dedupRegions rs).Nodup := dedupRegionsAux_nodup [] rs

@[simp] theorem dedupRegions_eq_nil_iff (rs : List RegionVar) : dedupRegions rs = [] ↔ rs = [] := by
  constructor
  · intro h; cases rs with
    | nil => rfl
    | cons r rs' => have hm : r ∈ dedupRegions (r :: rs') := (mem_dedupRegions_iff _ r).mpr List.mem_cons_self; rw [h] at hm; cases hm
  · rintro rfl; rfl

private theorem dedupRegionsAux_eq_self_of_nodup (seen rs : List RegionVar)
    (hnd : rs.Nodup) (hdisj : ∀ r ∈ rs, r ∉ seen) :
    dedupRegionsAux seen rs = rs := by
  induction rs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx_nseen : x ∉ seen := hdisj x List.mem_cons_self
    have hbf : seen.contains x = false := Bool.eq_false_iff.mpr fun hc =>
      hx_nseen (List.contains_iff_mem.mp hc)
    dsimp only [dedupRegionsAux]
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
    exact ih (x :: seen) hnd.2 fun r hr hm =>
      (List.mem_cons.mp hm).elim (fun heq => hnd.1 (heq ▸ hr)) (hdisj r (List.mem_cons_of_mem x hr))

@[simp] theorem dedupRegions_idem (rs : List RegionVar) :
    dedupRegions (dedupRegions rs) = dedupRegions rs :=
  dedupRegionsAux_eq_self_of_nodup [] (dedupRegions rs) (dedupRegions_nodup rs)
    (fun _ _ => List.not_mem_nil)

theorem all_ne_erased_dedupRegions {rs : List RegionVar}
    (h : ∀ r ∈ rs, r ≠ .erased) : ∀ r ∈ dedupRegions rs, r ≠ .erased :=
  fun r hr => h r ((mem_dedupRegions_iff rs r).mp hr)

theorem dedupRegions_no_erased_iff (rs : List RegionVar) :
    .erased ∉ dedupRegions rs ↔ .erased ∉ rs := by
  simp [mem_dedupRegions_iff]

@[simp] theorem mapRegionDedupCore_nil (f : RegionVar → List RegionVar) :
    mapRegionDedupCore f [] = [] := rfl

@[simp] theorem mem_mapRegionDedupCore_iff (f : RegionVar → List RegionVar)
    (rs : List RegionVar) (ρ : RegionVar) :
    ρ ∈ mapRegionDedupCore f rs ↔ ∃ r ∈ rs, ρ ∈ f r := by
  simp [mapRegionDedupCore, List.mem_flatMap]

theorem mapRegionDedupCore_nodup (f : RegionVar → List RegionVar) (rs : List RegionVar) :
    (mapRegionDedupCore f rs).Nodup :=
  dedupRegions_nodup _

theorem mapRegionDedupCore_eq_nil_iff (f : RegionVar → List RegionVar) (rs : List RegionVar) :
    mapRegionDedupCore f rs = [] ↔ ∀ r ∈ rs, f r = [] := by
  simp [mapRegionDedupCore, List.flatMap_eq_nil_iff]

theorem all_ne_erased_mapRegionDedupCore {f : RegionVar → List RegionVar} {rs : List RegionVar}
    (hf : ∀ r ∈ rs, ∀ ρ ∈ f r, ρ ≠ .erased) :
    ∀ ρ ∈ mapRegionDedupCore f rs, ρ ≠ .erased := by
  intro ρ hρ
  obtain ⟨r, hr, hfr⟩ := (mem_mapRegionDedupCore_iff f rs ρ).mp hρ
  exact hf r hr ρ hfr

/-! ### Outlives Relations & Reflexive-Transitive BFS Closure -/

/-- Direct outlives relation `(r_long, r_short) ∈ outlives`. -/
def outlivesRel (outlives : List (RegionVar × RegionVar)) (r_long r_short : RegionVar) : Prop :=
  (r_long, r_short) ∈ outlives

instance instDecidableOutlivesRel (outlives : List (RegionVar × RegionVar))
    (r_long r_short : RegionVar) : Decidable (outlivesRel outlives r_long r_short) :=
  inferInstanceAs (Decidable ((r_long, r_short) ∈ outlives))

/-- Reflexive-transitive closure of `outlivesRel outlives` (`r_long : r_short`). -/
inductive OutlivesClos (outlives : List (RegionVar × RegionVar)) :
    RegionVar → RegionVar → Prop where
  | refl (r : RegionVar) : OutlivesClos outlives r r
  | step {r₁ r₂ r₃ : RegionVar} :
      outlivesRel outlives r₁ r₂ → OutlivesClos outlives r₂ r₃ → OutlivesClos outlives r₁ r₃

theorem OutlivesClos.single {outlives : List (RegionVar × RegionVar)} {r₁ r₂ : RegionVar}
    (h : outlivesRel outlives r₁ r₂) : OutlivesClos outlives r₁ r₂ :=
  .step h (.refl r₂)

theorem OutlivesClos.trans {outlives : List (RegionVar × RegionVar)} {r₁ r₂ r₃ : RegionVar}
    (h₁₂ : OutlivesClos outlives r₁ r₂) (h₂₃ : OutlivesClos outlives r₂ r₃) :
    OutlivesClos outlives r₁ r₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | step h1 _ ih => exact .step h1 (ih h₂₃)

/-- One-hop outlives targets `r_short` directly implied by `r_long`. -/
def outlivesStep (outlives : List (RegionVar × RegionVar)) (r_long : RegionVar) : List RegionVar :=
  outlives.filterMap fun (rl, rs) => if rl == r_long then some rs else none

theorem outlivesRel_of_mem_outlivesStep {outlives : List (RegionVar × RegionVar)}
    {r_long r_short : RegionVar} (h : r_short ∈ outlivesStep outlives r_long) :
    outlivesRel outlives r_long r_short := by
  simp only [outlivesStep, List.mem_filterMap] at h
  rcases h with ⟨⟨rl, rs⟩, hmem, hif⟩
  split at hif
  · rename_i heq
    simp only [Option.some.injEq] at hif
    simp only [beq_iff_eq] at heq
    subst heq hif; exact hmem
  · cases hif

/-- Frontier- and visited-deduplicated BFS reachability for `OutlivesClos outlives r_long r_short`. -/
def outlivesReachableBfs (outlives : List (RegionVar × RegionVar)) (r_short : RegionVar) :
    Nat → List RegionVar → List RegionVar → Bool
  | 0, frontier, _ => frontier.contains r_short
  | n + 1, frontier, visited =>
    if frontier.contains r_short then true
    else
      let visited' := visited ++ frontier
      let next := dedupRegions ((frontier.flatMap (outlivesStep outlives)).filter (!visited'.contains ·))
      if next.isEmpty then false
      else outlivesReachableBfs outlives r_short n next visited'

/-- Computable reflexive-transitive outlives check `r_long : r_short` over `outlives`. -/
def outlivesReachable (outlives : List (RegionVar × RegionVar))
    (r_long r_short : RegionVar) : Bool :=
  if r_long == r_short then true
  else outlivesReachableBfs outlives r_short (outlives.length + 1) [r_long] []

@[simp] theorem outlivesReachable_self (outlives : List (RegionVar × RegionVar)) (r : RegionVar) :
    outlivesReachable outlives r r = true := by
  simp [outlivesReachable]

private theorem outlivesReachableBfs_sound (outlives : List (RegionVar × RegionVar))
    (r_long r_short : RegionVar) :
    ∀ (fuel : Nat) (frontier visited : List RegionVar),
      (∀ x ∈ frontier, OutlivesClos outlives r_long x) →
      outlivesReachableBfs outlives r_short fuel frontier visited = true →
      OutlivesClos outlives r_long r_short
  | 0, frontier, _, hinv, h => hinv r_short (List.contains_iff_mem.mp h)
  | n + 1, frontier, visited, hinv, h => by
    dsimp only [outlivesReachableBfs] at h
    by_cases hhit : frontier.contains r_short = true
    · exact hinv r_short (List.contains_iff_mem.mp hhit)
    · have hbf : frontier.contains r_short = false := Bool.eq_false_iff.mpr hhit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · refine outlivesReachableBfs_sound outlives r_long r_short n _ _ ?_ h
        intro y hy
        rw [mem_dedupRegions_iff, List.mem_filter] at hy
        obtain ⟨x, hx_front, hy_step⟩ := List.mem_flatMap.mp hy.1
        exact OutlivesClos.trans (hinv x hx_front)
          (OutlivesClos.single (outlivesRel_of_mem_outlivesStep hy_step))

theorem outlivesReachable_sound {outlives : List (RegionVar × RegionVar)}
    {r_long r_short : RegionVar} (h : outlivesReachable outlives r_long r_short = true) :
    OutlivesClos outlives r_long r_short := by
  dsimp only [outlivesReachable] at h
  by_cases heq : (r_long == r_short) = true
  · have : r_long = r_short := beq_iff_eq.mp heq
    subst this; exact .refl _
  · have hbf : (r_long == r_short) = false := Bool.eq_false_iff.mpr heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
    refine outlivesReachableBfs_sound outlives r_long r_short (outlives.length + 1) [r_long] [] ?_ h
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .refl _

private inductive OutlivesTrail (outlives : List (RegionVar × RegionVar)) :
    RegionVar → RegionVar → List RegionVar → Prop where
  | nil (r : RegionVar) : OutlivesTrail outlives r r []
  | cons {r₁ r₂ r₃ : RegionVar} {rest : List RegionVar} :
      outlivesRel outlives r₁ r₂ → OutlivesTrail outlives r₂ r₃ rest →
      OutlivesTrail outlives r₁ r₃ (r₂ :: rest)

private theorem outlivesClos_imp_trail {outlives : List (RegionVar × RegionVar)}
    {a b : RegionVar} (h : OutlivesClos outlives a b) : ∃ vs, OutlivesTrail outlives a b vs := by
  induction h with
  | refl r => exact ⟨[], .nil r⟩
  | step h1 _ ih => obtain ⟨vs, hv⟩ := ih; exact ⟨_ :: vs, .cons h1 hv⟩

private theorem outlivesTrail_mem_snd {outlives : List (RegionVar × RegionVar)}
    {a b : RegionVar} {vs : List RegionVar} (h : OutlivesTrail outlives a b vs) :
    ∀ v ∈ vs, v ∈ outlives.map Prod.snd := by
  induction h with
  | nil _ => intro _ hv; cases hv
  | cons h1 _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hrest
    · exact List.mem_map.mpr ⟨(_, _), h1, rfl⟩
    · exact ih v hrest

private theorem outlivesTrail_drop_prefix {outlives : List (RegionVar × RegionVar)}
    {a b v : RegionVar} {vs : List RegionVar} (ht : OutlivesTrail outlives a b vs) (hv : v ∈ vs) :
    ∃ vs', vs'.length < vs.length ∧ OutlivesTrail outlives v b vs' := by
  induction ht with
  | nil _ => cases hv
  | @cons r₁ r₂ r₃ rest _ htrest ih =>
    rcases List.mem_cons.mp hv with rfl | hrest
    · exact ⟨rest, Nat.lt_succ_self _, htrest⟩
    · obtain ⟨vs', hlen, htv⟩ := ih hrest; exact ⟨vs', Nat.lt_trans hlen (Nat.lt_succ_self _), htv⟩

private theorem outlivesTrail_nodup_len (outlives : List (RegionVar × RegionVar)) :
    ∀ (k : Nat) (a b : RegionVar) (vs : List RegionVar),
      vs.length ≤ k → OutlivesTrail outlives a b vs →
      ∃ vs', vs'.Nodup ∧ vs'.length ≤ vs.length ∧ OutlivesTrail outlives a b vs'
  | 0, _, _, vs, hle, ht => by
    cases vs with
    | nil => exact ⟨[], .nil, Nat.le_refl _, ht⟩
    | cons _ _ => simp at hle
  | k + 1, a, b, vs, hle, ht => by
    cases ht with
    | nil => exact ⟨[], .nil, Nat.le_refl _, .nil a⟩
    | @cons _ r₂ _ rest h12 htrest =>
      have hrest_le : rest.length ≤ k := by simp at hle; omega
      obtain ⟨rest', hnd, hlen', htrest'⟩ := outlivesTrail_nodup_len outlives k r₂ b rest hrest_le htrest
      by_cases hmem : r₂ ∈ rest'
      · obtain ⟨vs', hlt, htv⟩ := outlivesTrail_drop_prefix htrest' hmem
        obtain ⟨vs'', hnd'', hlen'', htv''⟩ :=
          outlivesTrail_nodup_len outlives k a b (r₂ :: vs') (by simp only [List.length_cons]; omega) (.cons h12 htv)
        exact ⟨vs'', hnd'', Nat.le_trans hlen'' (by simp only [List.length_cons]; omega), htv''⟩
      · exact ⟨r₂ :: rest', List.nodup_cons.mpr ⟨hmem, hnd⟩, Nat.succ_le_succ hlen', .cons h12 htrest'⟩

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x (.head _)
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      have hne : z ≠ x := fun heq => hnd'.1 (heq ▸ hz)
      (List.mem_erase_of_ne hne).mpr (hsub z (.tail _ hz))
    have hle := nodup_subset_length_le xs (ys.erase x) hnd'.2 hsub'
    have h1 := List.length_erase_of_mem hx
    have h2 := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

private theorem mem_outlivesStep_of_outlivesRel {outlives : List (RegionVar × RegionVar)}
    {r_long r_short : RegionVar} (h : outlivesRel outlives r_long r_short) :
    r_short ∈ outlivesStep outlives r_long := by
  simp only [outlivesStep, List.mem_filterMap]; exact ⟨(r_long, r_short), h, by simp⟩

private theorem exists_frontier_next_of_trail (outlives : List (RegionVar × RegionVar))
    (frontier visited : List RegionVar) (r_short : RegionVar)
    (hclosed : ∀ u ∈ visited, ∀ v, outlivesRel outlives u v → v ∈ visited ∨ v ∈ frontier)
    (hns : r_short ∉ visited) (hnf : r_short ∉ frontier) :
    ∀ {vs : List RegionVar} {x : RegionVar},
      (x ∈ visited ∨ x ∈ frontier) → OutlivesTrail outlives x r_short vs →
      ∃ z ∈ frontier, ∃ y ∉ visited ++ frontier, ∃ vs' : List RegionVar,
        vs'.length < vs.length ∧ outlivesRel outlives z y ∧ OutlivesTrail outlives y r_short vs'
  | _, _, hxm, .nil _ => absurd hxm (fun h => h.elim hns hnf)
  | _, x, hxm, .cons (rest := rest) hxy hys => by
    rename_i y
    by_cases hy : y ∈ visited ∨ y ∈ frontier
    · obtain ⟨z, hz, w, hw, vs', hlt, hzw, hws⟩ :=
        exists_frontier_next_of_trail outlives frontier visited r_short hclosed hns hnf hy hys
      exact ⟨z, hz, w, hw, vs', Nat.lt_trans hlt (Nat.lt_succ_self _), hzw, hws⟩
    · have hxf : x ∈ frontier := hxm.elim (fun hxv => absurd (hclosed x hxv y hxy) hy) id
      exact ⟨x, hxf, y, by rw [List.mem_append]; exact hy, rest, Nat.lt_succ_self _, hxy, hys⟩

private theorem outlivesReachableBfs_complete (outlives : List (RegionVar × RegionVar))
    (r_short : RegionVar) :
    ∀ (fuel : Nat) (frontier visited : List RegionVar),
      (∀ u ∈ visited, ∀ v, outlivesRel outlives u v → v ∈ visited ∨ v ∈ frontier) →
      r_short ∉ visited →
      (∃ x ∈ frontier, ∃ vs, vs.length ≤ fuel ∧ OutlivesTrail outlives x r_short vs) →
      outlivesReachableBfs outlives r_short fuel frontier visited = true
  | 0, frontier, _, _, _, ⟨_, hxf, vs, hk, htrail⟩ => by
    have hnil : vs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    subst hnil; cases htrail; exact List.contains_iff_mem.mpr hxf
  | n + 1, frontier, visited, hclosed, hns, ⟨x, hxf, vs, hk, htrail⟩ => by
    dsimp only [outlivesReachableBfs]
    by_cases hhit : frontier.contains r_short = true
    · simp only [hhit, ↓reduceIte]
    · have hbf : frontier.contains r_short = false := Bool.eq_false_iff.mpr hhit
      have hnf : r_short ∉ frontier := fun hm => hhit (List.contains_iff_mem.mpr hm)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨z, hzf, y, hny, vs', hlt, hzy, hys⟩ :=
        exists_frontier_next_of_trail outlives frontier visited r_short hclosed hns hnf
          (Or.inr hxf) htrail
      let visited' := visited ++ frontier
      let next := dedupRegions ((frontier.flatMap (outlivesStep outlives)).filter (!visited'.contains ·))
      have hynext : y ∈ next := by
        rw [mem_dedupRegions_iff, List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨z, hzf, mem_outlivesStep_of_outlivesRel hzy⟩, ?_⟩
        simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun hc => hny (List.contains_iff_mem.mp hc)
      have hne : next.isEmpty = false := by
        cases hnext : next with
        | nil => rw [hnext] at hynext; cases hynext
        | cons _ _ => rfl
      change (if next.isEmpty then false else outlivesReachableBfs outlives r_short n next visited') = true
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine outlivesReachableBfs_complete outlives r_short n next visited' ?_ ?_
        ⟨y, hynext, vs', Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hk), hys⟩
      · intro u hu v huv
        rw [List.mem_append] at hu
        rcases hu with huvs | hufr
        · exact (hclosed u huvs v huv).elim (fun h => Or.inl (List.mem_append_left frontier h))
            (fun h => Or.inl (List.mem_append_right visited h))
        · by_cases hvv' : v ∈ visited'
          · exact Or.inl hvv'
          · refine Or.inr ?_; rw [mem_dedupRegions_iff, List.mem_filter]
            refine ⟨List.mem_flatMap.mpr ⟨u, hufr, mem_outlivesStep_of_outlivesRel huv⟩, ?_⟩
            simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun hc => hvv' (List.contains_iff_mem.mp hc)
      · rw [List.mem_append]; exact fun hm => hm.elim hns hnf

theorem outlivesReachable_complete {outlives : List (RegionVar × RegionVar)}
    {r_long r_short : RegionVar} (h : OutlivesClos outlives r_long r_short) :
    outlivesReachable outlives r_long r_short = true := by
  dsimp only [outlivesReachable]
  by_cases heq : r_long = r_short
  · subst heq; simp
  · have hbf : (r_long == r_short) = false := beq_false_of_ne heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨vs, htrail⟩ := outlivesClos_imp_trail h
    obtain ⟨vs', hnd, _, htrail'⟩ :=
      outlivesTrail_nodup_len outlives vs.length r_long r_short vs (Nat.le_refl _) htrail
    have hlen : vs'.length ≤ outlives.length := by
      simpa using nodup_subset_length_le vs' (outlives.map Prod.snd) hnd (outlivesTrail_mem_snd htrail')
    exact outlivesReachableBfs_complete outlives r_short (outlives.length + 1) [r_long] []
      (fun _ hm => by cases hm) List.not_mem_nil
      ⟨r_long, .head _, vs', Nat.le_succ_of_le hlen, htrail'⟩

/-- Antisymmetry (DAG acyclicity) of `OutlivesClos outlives` on distinct region variables. -/
def OutlivesAcyclic (outlives : List (RegionVar × RegionVar)) : Prop :=
  ∀ r₁ r₂ : RegionVar, r₁ ≠ r₂ → OutlivesClos outlives r₁ r₂ → ¬ OutlivesClos outlives r₂ r₁

/-- Computable check for `OutlivesAcyclic`: no non-self edge `(r₁, r₂)` has a reverse path `r₂ : r₁`. -/
def checkOutlivesAcyclic (outlives : List (RegionVar × RegionVar)) : Bool :=
  outlives.all fun (r₁, r₂) => r₁ == r₂ || !outlivesReachable outlives r₂ r₁

theorem checkOutlivesAcyclic_sound {outlives : List (RegionVar × RegionVar)}
    (h : checkOutlivesAcyclic outlives = true) : OutlivesAcyclic outlives := by
  have hedge : ∀ p ∈ outlives, p.1 ≠ p.2 → ¬ OutlivesClos outlives p.2 p.1 := by
    intro ⟨r₁, r₂⟩ hp hne h21
    dsimp only at hne h21
    simp only [checkOutlivesAcyclic, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h (r₁, r₂) hp with heq | hfalse
    · exact hne heq
    · rw [outlivesReachable_complete h21] at hfalse; cases hfalse
  intro r₁ r₂ hne h12 h21
  induction h12 with
  | refl _ => exact hne rfl
  | @step x y _ hxy hyz ih =>
    by_cases hxeq : x = y
    · subst hxeq; exact ih hne h21
    · exact hedge (x, y) hxy hxeq (hyz.trans h21)

/-- Lifted outlives obligation over region-list fan-out `R_long × R_short`:
    every `r_l ∈ R_long` outlives every `r_s ∈ R_short`. -/
def OutlivesList (outlives : List (RegionVar × RegionVar))
    (R_long R_short : List RegionVar) : Prop :=
  ∀ r_l ∈ R_long, ∀ r_s ∈ R_short, OutlivesClos outlives r_l r_s

/-- Computable check for `OutlivesList`. -/
def checkOutlivesList (outlives : List (RegionVar × RegionVar))
    (R_long R_short : List RegionVar) : Bool :=
  R_long.all fun r_l => R_short.all fun r_s => outlivesReachable outlives r_l r_s

theorem checkOutlivesList_sound {outlives : List (RegionVar × RegionVar)}
    {R_long R_short : List RegionVar}
    (h : checkOutlivesList outlives R_long R_short = true) :
    OutlivesList outlives R_long R_short := by
  intro r_l hl r_s hs
  simp only [checkOutlivesList, List.all_eq_true] at h
  exact outlivesReachable_sound (h r_l hl r_s hs)

theorem OutlivesList.mono {outlives : List (RegionVar × RegionVar)}
    {R_long₁ R_long₂ R_short₁ R_short₂ : List RegionVar}
    (hsubL : ∀ r ∈ R_long₂, r ∈ R_long₁)
    (hsubS : ∀ r ∈ R_short₂, r ∈ R_short₁)
    (h : OutlivesList outlives R_long₁ R_short₁) :
    OutlivesList outlives R_long₂ R_short₂ :=
  fun r_l hl r_s hs => h r_l (hsubL r_l hl) r_s (hsubS r_s hs)

theorem OutlivesList.dedup_iff {outlives : List (RegionVar × RegionVar)}
    (R_long R_short : List RegionVar) :
    OutlivesList outlives (dedupRegions R_long) (dedupRegions R_short) ↔
      OutlivesList outlives R_long R_short := by
  simp [OutlivesList]

theorem OutlivesList.of_single {outlives : List (RegionVar × RegionVar)}
    {r_l r_s : RegionVar} (h : OutlivesClos outlives r_l r_s) :
    OutlivesList outlives [r_l] [r_s] := by
  intro a ha b hb
  simp only [List.mem_singleton] at ha hb
  subst ha hb; exact h

end RegionFanoutAlgebra

/-! ## Section 2: Mode-2 Flat Borrow-Bearing Type-Argument Shapes (`ValidTyArgFlat`) -/

section FlatTyArgs

/-- Leaf classification inside an instantiated Mode-2 flat type argument `τ : SymTy`. -/
inductive FlatLeaf where
  | plain  (ty : SymTy)
  | mutRef (ρ : RegionVar) (inner : SymTy)
  | shrRef (ρ : RegionVar) (inner : SymTy)
  deriving DecidableEq, Repr, Inhabited

namespace FlatLeaf

def toSymTy : FlatLeaf → SymTy
  | .plain ty => ty
  | .mutRef ρ inner => .ref ρ inner .Mut
  | .shrRef ρ inner => .ref ρ inner .Shared

def region? : FlatLeaf → Option RegionVar
  | .plain _ => none
  | .mutRef ρ _ | .shrRef ρ _ => some ρ

def isMut : FlatLeaf → Bool
  | .mutRef _ _ => true
  | _ => false

def isShr : FlatLeaf → Bool
  | .shrRef _ _ => true
  | _ => false

def WF : FlatLeaf → Prop
  | .plain ty => ty.hasNoRegions = true ∧ ty.hasBorrows = false
  | .mutRef ρ inner => ρ ≠ .erased ∧ inner.hasNoRegions = true ∧ inner.hasBorrows = false
  | .shrRef ρ inner => ρ ≠ .erased ∧ inner.hasNoRegions = true ∧ inner.hasBorrows = false

def wf : FlatLeaf → Bool
  | .plain ty => ty.hasNoRegions && !ty.hasBorrows
  | .mutRef ρ inner | .shrRef ρ inner => ρ != .erased && inner.hasNoRegions && !inner.hasBorrows

theorem wf_iff (lf : FlatLeaf) : lf.wf = true ↔ lf.WF := by
  cases lf <;> simp [wf, WF, and_assoc]

end FlatLeaf

/-- Whether a `TypeDecl` has a `#[repr(packed)]` layout modifier in `layouts` or `monoLayouts`. -/
def isPackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

private def isDisallowedLangItem : Option String → Bool
  | some "owned_box" | some "OwnedBox"
  | some "unsafe_cell" | some "UnsafeCell"
  | some "unsafe_pinned" | some "UnsafePinned" => true
  | _ => false

/-- Whether `id` is a non-opaque, non-packed single-variant structural `Struct` or `Enum`
    declaration in `krate` (rejecting `OwnedBox`, `UnsafeCell`, `UnsafePinned`). -/
def isStructuralNonPackedAdt (krate : Crate) (id : TypeDeclId) : Bool :=
  match (krate.typeDecls[id]?).join with
  | none => false
  | some td =>
    !isPackedTypeDecl td &&
    !isDisallowedLangItem td.itemMeta.langItem &&
    match td.kind with
    | .Struct _ => true
    | .Enum [_] => true
    | _ => false

private def mapMOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do let y ← f x; let ys ← mapMOpt f xs; return y :: ys

private theorem mapMOpt_eq_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, mapMOpt f xs = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by simp [mapMOpt] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [mapMOpt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨z, hz, zs, hzs, rfl⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, .head _, hz⟩
    · obtain ⟨a, ha, hfa⟩ := mapMOpt_eq_some_mem hzs y hy'
      exact ⟨a, .tail _ ha, hfa⟩

private def intToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }
    ty := .Scalar (.Integer (.Unsigned .Usize)) }

private def substLLBCConsts (cs : List Int) (ty : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map intToConstExpr, traitRefs := [], regions := [] } ty

/-- Instantiate field types of a non-opaque structural `Struct` or single-variant `Enum` in `krate`,
    enforcing exact generic arities, no phantom type parameters, and const-generic substitution. -/
def adtStructFieldTys? (krate : Crate) (id : TypeDeclId) (regions : List RegionVar)
    (types : List SymTy) (consts : List Int) (traitRefs : List SymTraitRef)
    (aliasFuel : Nat := 16) : Option (List SymTy) := do
  let td ← (krate.typeDecls[id]?).join
  if regions.length != td.generics.numRegions || types.length != td.generics.numTypes ||
     consts.length != td.generics.numConsts || traitRefs.length != td.generics.numTraitClauses then
    none
  let fields ← match td.kind with
    | .Struct fields => some fields
    | .Enum [vd] => some vd.fields
    | _ => none
  let rawTys ← mapMOpt (fun f => SymTy.ofLLBCTy? krate aliasFuel (substLLBCConsts consts f.ty)) fields
  let usedTVs := rawTys.flatMap SymTy.allTypeVars
  if !(List.range td.generics.numTypes).all (fun vid => usedTVs.contains vid) ||
     !usedTVs.all (· < td.generics.numTypes) ||
     !rawTys.all (fun rt => rt.hasNoRegions && !rt.hasBorrows) then none
  return rawTys.map (SymTy.substGenerics regions types traitRefs)

/-- Mode-2 flat borrow-bearing type-argument validity (`[AU-3]`):
    permits repeated lifetimes across distinct leaves (NO `(τ.allRegions).Nodup` requirement!). -/
inductive ValidTyArgFlat (krate : Crate) (opaqueAdts : List TypeDeclId := []) : SymTy → Prop where
  | plain {τ : SymTy} :
      τ.hasNoRegions = true → τ.hasBorrows = false → ValidTyArgFlat krate opaqueAdts τ
  | mutRef {ρ : RegionVar} {inner : SymTy} :
      ρ ≠ .erased → inner.hasNoRegions = true → inner.hasBorrows = false →
      ValidTyArgFlat krate opaqueAdts (.ref ρ inner .Mut)
  | shrRef {ρ : RegionVar} {inner : SymTy} :
      ρ ≠ .erased → inner.hasNoRegions = true → inner.hasBorrows = false →
      ValidTyArgFlat krate opaqueAdts (.ref ρ inner .Shared)
  | box {inner : SymTy} :
      ValidTyArgFlat krate opaqueAdts inner → ValidTyArgFlat krate opaqueAdts (.box inner)
  | tuple {elems : List SymTy} :
      (∀ e ∈ elems, ValidTyArgFlat krate opaqueAdts e) → ValidTyArgFlat krate opaqueAdts (.tuple elems)
  | adt {id : TypeDeclId} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {fieldTys : List SymTy} :
      id ∉ opaqueAdts →
      isStructuralNonPackedAdt krate id = true →
      (∀ tr ∈ trs, tr.hasNoRegions = true ∧ tr.hasBorrows = false) →
      (∀ t ∈ ts, ValidTyArgFlat krate opaqueAdts t) →
      adtStructFieldTys? krate id [] ts cs trs = some fieldTys →
      (∀ f ∈ fieldTys, ValidTyArgFlat krate opaqueAdts f) →
      ValidTyArgFlat krate opaqueAdts (.adt id [] ts cs trs)

/-- Computable fuel-bounded checker for `ValidTyArgFlat`. -/
def checkValidTyArgFlat (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    (fuel : Nat := 32) → SymTy → Bool
  | 0, τ => τ.hasNoRegions && !τ.hasBorrows
  | fuel' + 1, τ =>
    if τ.hasNoRegions && !τ.hasBorrows then true
    else match τ with
    | .ref ρ inner .Mut => ρ != .erased && inner.hasNoRegions && !inner.hasBorrows
    | .ref ρ inner .Shared => ρ != .erased && inner.hasNoRegions && !inner.hasBorrows
    | .box inner => checkValidTyArgFlat krate opaqueAdts fuel' inner
    | .tuple elems => elems.all (checkValidTyArgFlat krate opaqueAdts fuel')
    | .adt id rs ts cs trs =>
      !opaqueAdts.contains id &&
      isStructuralNonPackedAdt krate id &&
      rs.isEmpty &&
      trs.all (fun tr => tr.hasNoRegions && !tr.hasBorrows) &&
      ts.all (checkValidTyArgFlat krate opaqueAdts fuel') &&
      match adtStructFieldTys? krate id rs ts cs trs with
      | some fieldTys => fieldTys.all (checkValidTyArgFlat krate opaqueAdts fuel')
      | none => false
    | _ => false

theorem checkValidTyArgFlat_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fuel : Nat} {τ : SymTy} (h : checkValidTyArgFlat krate opaqueAdts fuel τ = true) :
    ValidTyArgFlat krate opaqueAdts τ := by
  induction fuel generalizing τ with
  | zero => simp only [checkValidTyArgFlat, Bool.and_eq_true, Bool.not_eq_true'] at h; exact .plain h.1 h.2
  | succ fuel' ih =>
    dsimp only [checkValidTyArgFlat] at h
    by_cases hplain : (τ.hasNoRegions && !τ.hasBorrows) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hplain; exact .plain hplain.1 hplain.2
    · have hbf : (τ.hasNoRegions && !τ.hasBorrows) = false := Bool.eq_false_iff.mpr hplain
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | ref ρ inner kind =>
        cases kind <;> simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
        · exact .mutRef h.1.1 h.1.2 h.2
        · exact .shrRef h.1.1 h.1.2 h.2
      | box inner => exact .box (ih h)
      | tuple elems => simp only [List.all_eq_true] at h; exact .tuple (fun e he => ih (h e he))
      | adt id rs ts cs trs =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff] at h
        rcases h with ⟨⟨⟨⟨⟨hnmem, hadt⟩, rfl⟩, htrs⟩, hts⟩, hfields⟩
        have hnop : id ∉ opaqueAdts := fun hm => by rw [List.contains_iff_mem.mpr hm] at hnmem; cases hnmem
        cases hf : adtStructFieldTys? krate id [] ts cs trs with
        | none => simp [hf] at hfields
        | some fieldTys =>
          rw [hf] at hfields; simp only [List.all_eq_true] at hfields
          exact .adt hnop hadt (fun tr htr => htrs tr htr) (fun t ht => ih (hts t ht)) hf (fun f hf' => ih (hfields f hf'))
      | scalar _ | array _ _ | slice _ | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => simp at h

/-- Extract the flat leaf list of a `ValidTyArgFlat` type (fuel-bounded for `.adt` unfolding). -/
def extractFlatLeaves? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    (fuel : Nat := 32) → SymTy → Option (List FlatLeaf)
  | 0, τ => if τ.hasNoRegions && !τ.hasBorrows then some [.plain τ] else none
  | fuel' + 1, τ =>
    if τ.hasNoRegions && !τ.hasBorrows then some [.plain τ]
    else match τ with
    | .ref ρ inner .Mut =>
      if ρ != .erased && inner.hasNoRegions && !inner.hasBorrows then some [.mutRef ρ inner]
      else none
    | .ref ρ inner .Shared =>
      if ρ != .erased && inner.hasNoRegions && !inner.hasBorrows then some [.shrRef ρ inner]
      else none
    | .box inner => extractFlatLeaves? krate opaqueAdts fuel' inner
    | .tuple elems =>
      (mapMOpt (extractFlatLeaves? krate opaqueAdts fuel') elems).map List.flatten
    | .adt id rs ts cs trs =>
      if !opaqueAdts.contains id && isStructuralNonPackedAdt krate id &&
          rs.isEmpty && trs.all (fun tr => tr.hasNoRegions && !tr.hasBorrows) then
        match adtStructFieldTys? krate id rs ts cs trs with
        | some fieldTys =>
          (mapMOpt (extractFlatLeaves? krate opaqueAdts fuel') fieldTys).map List.flatten
        | none => none
      else none
    | _ => none

theorem extractFlatLeaves?_wf {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fuel : Nat} {τ : SymTy} {leaves : List FlatLeaf}
    (h : extractFlatLeaves? krate opaqueAdts fuel τ = some leaves) : ∀ lf ∈ leaves, lf.WF := by
  induction fuel generalizing τ leaves with
  | zero =>
    dsimp only [extractFlatLeaves?] at h; split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      intro lf hlf; simp only [List.mem_singleton] at hlf; subst hlf; simpa [FlatLeaf.WF] using hc
    · cases h
  | succ fuel' ih =>
    dsimp only [extractFlatLeaves?] at h; split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      intro lf hlf; simp only [List.mem_singleton] at hlf; subst hlf; simpa [FlatLeaf.WF] using hc
    · cases τ with
      | ref ρ inner kind =>
        cases kind <;> dsimp only at h <;> split at h <;> try contradiction
        · rename_i hc; simp only [Option.some.injEq] at h; subst h
          intro lf hlf; simp only [List.mem_singleton] at hlf; subst hlf
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
        · rename_i hc; simp only [Option.some.injEq] at h; subst h
          intro lf hlf; simp only [List.mem_singleton] at hlf; subst hlf
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
      | box inner => exact ih h
      | tuple elems =>
        simp only [Option.map_eq_some_iff] at h; rcases h with ⟨lls, hmap, rfl⟩
        intro lf hlf; obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hlf
        obtain ⟨e, _, he⟩ := mapMOpt_eq_some_mem hmap l hl; exact ih he lf hmem
      | adt id rs ts cs trs =>
        dsimp only at h; split at h
        · cases hf : adtStructFieldTys? krate id rs ts cs trs with
          | none => simp [hf] at h
          | some fieldTys =>
            rw [hf] at h; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨lls, hmap, rfl⟩
            intro lf hlf; obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hlf
            obtain ⟨f, _, hf'⟩ := mapMOpt_eq_some_mem hmap l hl; exact ih hf' lf hmem
        · cases h
      | scalar _ | array _ _ | slice _ | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => simp at h

/-! ### Region & Leaf Extractors on `SymTy` -/

/-- Deduplicated non-`.erased` regions of `.ref ρ _ .Mut` leaves in `τ`. -/
def mutRegionsOf (τ : SymTy) : List RegionVar :=
  dedupRegions ((τ.refRegionsRaw .Mut).filter (· != .erased))

/-- Deduplicated non-`.erased` regions of `.ref ρ _ .Shared` leaves in `τ`. -/
def shrRegionsOf (τ : SymTy) : List RegionVar :=
  dedupRegions ((τ.refRegionsRaw .Shared).filter (· != .erased))

/-- Deduplicated non-`.erased` regions occurring anywhere in `τ`. -/
def activeRegionsOf (τ : SymTy) : List RegionVar :=
  dedupRegions (τ.allRegions.filter (· != .erased))

/-- Whether `τ` contains any mutable reference leaf `&'ρ mut _`. -/
def hasMutBorrowLeaf (τ : SymTy) : Bool := τ.hasMutBorrow

/-- Whether `τ` contains any shared reference leaf `&'ρ _`. -/
def hasShrBorrowLeaf (τ : SymTy) : Bool := τ.hasShrBorrow

/-- Whether `τ` produces 0-`HiTy` `.symProj` links under mutable generic signatures
    (e.g., `(&'2 U, &'2 V)` shared pairs and borrow-free types). -/
def isZeroHiTyLinkShape (τ : SymTy) : Bool := !τ.hasMutBorrow

theorem erased_not_mem_activeRegionsOf (τ : SymTy) : .erased ∉ activeRegionsOf τ := by
  simp [activeRegionsOf]

theorem erased_not_mem_mutRegionsOf (τ : SymTy) : .erased ∉ mutRegionsOf τ := by
  simp [mutRegionsOf]

theorem erased_not_mem_shrRegionsOf (τ : SymTy) : .erased ∉ shrRegionsOf τ := by
  simp [shrRegionsOf]

theorem activeRegionsOf_nodup (τ : SymTy) : (activeRegionsOf τ).Nodup := dedupRegions_nodup _
theorem mutRegionsOf_nodup (τ : SymTy) : (mutRegionsOf τ).Nodup := dedupRegions_nodup _
theorem shrRegionsOf_nodup (τ : SymTy) : (shrRegionsOf τ).Nodup := dedupRegions_nodup _

theorem mutRegionsOf_subset_activeRegionsOf (τ : SymTy) :
    ∀ r ∈ mutRegionsOf τ, r ∈ activeRegionsOf τ := by
  intro r hr
  simp only [mutRegionsOf, activeRegionsOf, mem_dedupRegions_iff, List.mem_filter] at hr ⊢
  exact ⟨SymTy.refRegionsRaw_subset_allRegions .Mut τ r hr.1, hr.2⟩

theorem shrRegionsOf_subset_activeRegionsOf (τ : SymTy) :
    ∀ r ∈ shrRegionsOf τ, r ∈ activeRegionsOf τ := by
  intro r hr
  simp only [shrRegionsOf, activeRegionsOf, mem_dedupRegions_iff, List.mem_filter] at hr ⊢
  exact ⟨SymTy.refRegionsRaw_subset_allRegions .Shared τ r hr.1, hr.2⟩

/-- Combined subset theorem: both `mutRegionsOf τ` and `shrRegionsOf τ` are subsets of
    `activeRegionsOf τ`. -/
theorem subset_activeRegionsOf (τ : SymTy) :
    (∀ r ∈ mutRegionsOf τ, r ∈ activeRegionsOf τ) ∧
    (∀ r ∈ shrRegionsOf τ, r ∈ activeRegionsOf τ) :=
  ⟨mutRegionsOf_subset_activeRegionsOf τ, shrRegionsOf_subset_activeRegionsOf τ⟩

theorem hasNoRegions_imp_activeRegionsOf_nil {τ : SymTy} (h : τ.hasNoRegions = true) :
    activeRegionsOf τ = [] := by
  rw [SymTy.hasNoRegions_iff_allRegions_nil] at h
  simp [activeRegionsOf, h]

theorem hasNoRegions_iff_activeRegionsOf_nil {τ : SymTy} (hno : .erased ∉ τ.allRegions) :
    τ.hasNoRegions = true ↔ activeRegionsOf τ = [] := by
  rw [SymTy.hasNoRegions_iff_allRegions_nil]
  constructor
  · intro h; simp [activeRegionsOf, h]
  · intro h
    cases hall : τ.allRegions with
    | nil => rfl
    | cons r _ =>
      have hr : r ∈ τ.allRegions := by simp [hall]
      have hne : r ≠ .erased := fun heq => hno (heq ▸ hr)
      have hact : r ∈ activeRegionsOf τ := by simp [activeRegionsOf, hr, hne]
      rw [h] at hact; cases hact

theorem ValidTyArgFlat.no_erased_allRegions {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) : .erased ∉ τ.allRegions := by
  induction hv with
  | plain hno _ =>
    rw [SymTy.hasNoRegions_iff_allRegions_nil] at hno; simp [hno]
  | mutRef hne hno _ | shrRef hne hno _ =>
    rw [SymTy.hasNoRegions_iff_allRegions_nil] at hno
    simp [SymTy.allRegions, hno, Ne.symm hne]
  | box _ ih => simpa [SymTy.allRegions] using ih
  | tuple _ ih =>
    simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rintro ⟨e, he, hm⟩; exact ih e he hm
  | @adt id ts cs trs fieldTys _ _ htrs _ _ _ ih_ts _ =>
    simp only [SymTy.allRegions, List.nil_append, List.mem_append, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists]
    rintro (⟨t, ht, hmt⟩ | ⟨tr, htr, hmtr⟩)
    · exact ih_ts t ht hmt
    · have hno := (htrs tr htr).1
      rw [SymTraitRef.hasNoRegions_iff_allRegions_nil] at hno
      simp [hno] at hmtr

theorem ValidTyArgFlat.hasNoRegions_iff_activeRegionsOf_nil {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) :
    τ.hasNoRegions = true ↔ activeRegionsOf τ = [] :=
  _root_.Aeneas.Sym.Gen.hasNoRegions_iff_activeRegionsOf_nil hv.no_erased_allRegions

theorem isZeroHiTyLinkShape_imp_mutRegionsOf_nil {τ : SymTy}
    (h : isZeroHiTyLinkShape τ = true) : mutRegionsOf τ = [] := by
  simp only [isZeroHiTyLinkShape, Bool.not_eq_true'] at h
  simp [mutRegionsOf, SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil τ h]

theorem ValidTyArgFlat.mutRegionsOf_nil_imp_isZeroHiTyLinkShape {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ)
    (h : mutRegionsOf τ = []) : isZeroHiTyLinkShape τ = true := by
  simp only [isZeroHiTyLinkShape, Bool.not_eq_true']
  induction hv with
  | plain _ hnb => exact SymTy.hasBorrows_false_imp_hasMutBorrow_false _ hnb
  | @mutRef ρ inner hne _ _ =>
    have hbeq : (RefKind.Mut == RefKind.Mut) = true := rfl
    have hm : ρ ∈ mutRegionsOf (.ref ρ inner .Mut) := by
      simp [mutRegionsOf, SymTy.refRegionsRaw, hbeq, hne]
    rw [h] at hm; cases hm
  | shrRef _ _ hnb =>
    simpa [SymTy.hasMutBorrow] using SymTy.hasBorrows_false_imp_hasMutBorrow_false _ hnb
  | box _ ih =>
    simpa [SymTy.hasMutBorrow] using ih (by simpa [mutRegionsOf, SymTy.refRegionsRaw] using h)
  | @tuple elems _ ih =>
    simp only [SymTy.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨e, he⟩
    refine ih e he ?_
    rw [mutRegionsOf, dedupRegions_eq_nil_iff, List.filter_eq_nil_iff] at h ⊢
    intro r hr hne
    have hre : r ∈ (SymTy.tuple elems).refRegionsRaw .Mut := by
      simp only [SymTy.refRegionsRaw, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      exact ⟨e, he, hr⟩
    exact h r hre hne
  | @adt id ts cs trs fieldTys _ _ htrs _ _ _ ih_ts _ =>
    simp only [SymTy.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach,
      true_implies, Bool.not_eq_true]
    refine ⟨fun ⟨t, ht⟩ => ih_ts t ht ?_, fun ⟨tr, htr⟩ =>
      SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false tr (htrs tr htr).2⟩
    rw [mutRegionsOf, dedupRegions_eq_nil_iff, List.filter_eq_nil_iff] at h ⊢
    intro r hr hne
    have hrt : r ∈ (SymTy.adt id [] ts cs trs).refRegionsRaw .Mut := by
      simp only [SymTy.refRegionsRaw, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      exact Or.inl ⟨t, ht, hr⟩
    exact h r hrt hne

theorem ValidTyArgFlat.isZeroHiTyLinkShape_iff_mutRegionsOf_nil {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) :
    isZeroHiTyLinkShape τ = true ↔ mutRegionsOf τ = [] :=
  ⟨isZeroHiTyLinkShape_imp_mutRegionsOf_nil, hv.mutRegionsOf_nil_imp_isZeroHiTyLinkShape⟩

end FlatTyArgs

/-! ## Section 3: `GenSubst` & `ValidTySubstMulti` (Multi- & Repeated-Lifetime Fan-Out) -/

section GenSubstAndValidMulti

/-- Generic instantiation environment mapping polymorphic generic parameters and body-local
    regions into concrete caller types, regions, constants, and trait references. -/
structure GenSubst where
  numRegions      : Nat := 0
  numTypes        : Nat := 0
  numConsts       : Nat := 0
  numTraitClauses : Nat := 0
  bodyRegBound    : Nat := 0
  regSubst        : Nat → RegionVar := fun rid => .free rid
  tySubst         : TypeVarId → SymTy := fun vid => .typeVar vid
  constSubst      : ConstGenericVarId → Int := fun _ => 0
  traitSubst      : TraitClauseId → SymTraitRef := fun cid => .clause cid
  bodyRegShift    : Nat := 0
  deriving Inhabited

namespace GenSubst

def regArgs (gs : GenSubst) : List RegionVar := (List.range gs.numRegions).map gs.regSubst
def tyArgs (gs : GenSubst) : List SymTy := (List.range gs.numTypes).map gs.tySubst
def trArgs (gs : GenSubst) (n : Nat) : List SymTraitRef := (List.range n).map gs.traitSubst

/-- Injective body-region shift `.body bid ↦ .body (bodyRegShift + bid)`. -/
def substBodyRegion (gs : GenSubst) : RegionVar → RegionVar
  | .body bid => .body (gs.bodyRegShift + bid)
  | r => r

theorem substBodyRegion_inj (gs : GenSubst) {r₁ r₂ : RegionVar}
    (h : gs.substBodyRegion r₁ = gs.substBodyRegion r₂) : r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp [substBodyRegion] at h
  · exact congrArg RegionVar.free h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · exact congrArg RegionVar.body h
  · rfl

/-- Single-region mapping (without type-argument fan-out) induced by `gs`. -/
def mapRegionSingle (gs : GenSubst) : RegionVar → RegionVar
  | .free rid => if rid < gs.numRegions then gs.regSubst rid else .free rid
  | .bound 0 rid => if rid < gs.numRegions then gs.regSubst rid else .bound 0 rid
  | .body bid => .body (gs.bodyRegShift + bid)
  | r => r

/-- Derived fan-out region list for a base region `base` across type parameters `tyVarsInAbs`:
    `dedupRegions (base :: tyVarsInAbs.flatMap (fun vid => activeRegionsOf (tySubst vid)))`. -/
def fanoutRegionsOfBase (gs : GenSubst) (base : RegionVar) (tyVarsInAbs : List TypeVarId) :
    List RegionVar :=
  dedupRegions (base :: tyVarsInAbs.flatMap (fun vid => activeRegionsOf (gs.tySubst vid)))

/-- Derived fan-out region list for free region `rid` across type parameters `tyVarsInAbs`:
    `dedupRegions (regSubst rid :: tyVarsInAbs.flatMap (fun vid => activeRegionsOf (tySubst vid)))`. -/
def fanoutRegionsOfFree (gs : GenSubst) (rid : Nat) (tyVarsInAbs : List TypeVarId) :
    List RegionVar :=
  gs.fanoutRegionsOfBase (gs.regSubst rid) tyVarsInAbs

/-- Fan-out region map over `RegionVar` for `M28` (`mapRegionDedup`). -/
def fanoutRegion (gs : GenSubst) (tyVarsInAbs : List TypeVarId) : RegionVar → List RegionVar
  | .free rid => if rid < gs.numRegions then gs.fanoutRegionsOfFree rid tyVarsInAbs else [.free rid]
  | .bound 0 rid =>
    if rid < gs.numRegions then gs.fanoutRegionsOfFree rid tyVarsInAbs else [.bound 0 rid]
  | .body bid => gs.fanoutRegionsOfBase (.body (gs.bodyRegShift + bid)) tyVarsInAbs
  | .erased => []
  | r => [r]

/-- Apply `gs` to a polymorphic `SymTy`, shifting body regions by `gs.bodyRegShift` and
    instantiating free/top-level regions, type variables, and trait clauses. -/
def substSymTy (gs : GenSubst) (numTraitClauses : Nat := 0) (τ : SymTy) : SymTy :=
  (τ.substRegion gs.substBodyRegion).substGenerics gs.regArgs gs.tyArgs (gs.trArgs numTraitClauses)

theorem fanoutRegionsOfFree_nodup (gs : GenSubst) (rid : Nat) (tyVarsInAbs : List TypeVarId) :
    (gs.fanoutRegionsOfFree rid tyVarsInAbs).Nodup := dedupRegions_nodup _

theorem regSubst_mem_fanoutRegionsOfFree (gs : GenSubst) (rid : Nat)
    (tyVarsInAbs : List TypeVarId) :
    gs.regSubst rid ∈ gs.fanoutRegionsOfFree rid tyVarsInAbs := by
  simp [fanoutRegionsOfFree, fanoutRegionsOfBase]

theorem activeRegionsOf_subset_fanoutRegionsOfFree (gs : GenSubst) (rid : Nat)
    (tyVarsInAbs : List TypeVarId) {vid : TypeVarId} (hvid : vid ∈ tyVarsInAbs)
    {ρ : RegionVar} (hρ : ρ ∈ activeRegionsOf (gs.tySubst vid)) :
    ρ ∈ gs.fanoutRegionsOfFree rid tyVarsInAbs := by
  simp only [fanoutRegionsOfFree, fanoutRegionsOfBase, mem_dedupRegions_iff, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨vid, hvid, hρ⟩

theorem erased_not_mem_fanoutRegionsOfBase (gs : GenSubst) {base : RegionVar}
    (hbase : base ≠ .erased) (tyVarsInAbs : List TypeVarId) :
    .erased ∉ gs.fanoutRegionsOfBase base tyVarsInAbs := by
  simp only [fanoutRegionsOfBase, mem_dedupRegions_iff, List.mem_cons, List.mem_flatMap, not_or]
  exact ⟨Ne.symm hbase, fun ⟨vid, _, hm⟩ => erased_not_mem_activeRegionsOf _ hm⟩

theorem erased_not_mem_fanoutRegionsOfFree (gs : GenSubst) {rid : Nat}
    (hreg : gs.regSubst rid ≠ .erased) (tyVarsInAbs : List TypeVarId) :
    .erased ∉ gs.fanoutRegionsOfFree rid tyVarsInAbs :=
  gs.erased_not_mem_fanoutRegionsOfBase hreg tyVarsInAbs

end GenSubst

/-- Extract `TypeVarId`s mentioned in a `MiniRust.LLBC.Ty` (for `GenericParams.typesOutlive`). -/
def extractTypeVarsOfLLBCTy (krate : Crate) (ty : MiniRust.LLBC.Reg.Ty) : List TypeVarId :=
  match SymTy.ofLLBCTy? krate 16 ty with
  | some st => st.allTypeVars
  | none =>
    match ty with
    | .TypeVar v => if v.depth == 0 then [v.id] else []
    | _ => []

/-- Trait-clause substitution validity: every substituted trait reference up to `generics.numTraitClauses`
    is type-var-free, bound-region-free, `.erased`-free, disjoint from shifted body regions, and
    only mentions caller regions already in the region or type-argument images. -/
def ValidTraitSubstCore (generics : GenericParams) (gs : GenSubst) : Prop :=
  generics.numTraitClauses ≤ gs.numTraitClauses ∧
  ∀ cid < generics.numTraitClauses,
    let tr := gs.traitSubst cid
    tr.hasTypeVar = false ∧
    (tr.allRegions.any RegionVar.isBound) = false ∧
    ∀ ρ ∈ tr.allRegions,
      ρ ≠ .erased ∧
      ρ.disjointFromShiftedBody gs.bodyRegShift = true ∧
      (ρ ∈ (List.range generics.numRegions).map gs.regSubst ∨
        ∃ vid < generics.numTypes, ρ ∈ activeRegionsOf (gs.tySubst vid))

/-- Computable checker for `ValidTraitSubstCore`. -/
def checkValidTraitSubstCore (generics : GenericParams) (gs : GenSubst) : Bool :=
  let regImage := (List.range generics.numRegions).map gs.regSubst
  let tyActives := (List.range generics.numTypes).flatMap (fun vid => activeRegionsOf (gs.tySubst vid))
  decide (generics.numTraitClauses ≤ gs.numTraitClauses) &&
  (List.range generics.numTraitClauses).all fun cid =>
    let tr := gs.traitSubst cid
    !tr.hasTypeVar &&
    !(tr.allRegions.any RegionVar.isBound) &&
    tr.allRegions.all fun ρ =>
      ρ != .erased &&
      ρ.disjointFromShiftedBody gs.bodyRegShift &&
      (regImage.contains ρ || tyActives.contains ρ)

theorem checkValidTraitSubstCore_sound {generics : GenericParams} {gs : GenSubst}
    (h : checkValidTraitSubstCore generics gs = true) :
    ValidTraitSubstCore generics gs := by
  simp only [checkValidTraitSubstCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', bne_iff_ne, Bool.or_eq_true, List.contains_iff_mem,
    List.mem_flatMap] at h
  refine ⟨h.1, fun cid hcid => ?_⟩
  have hc := h.2 cid hcid
  refine ⟨hc.1.1, hc.1.2, fun ρ hρ => ?_⟩
  have hρc := hc.2 ρ hρ
  exact ⟨hρc.1.1, hρc.1.2, hρc.2.imp id (fun ⟨vid, hvid, hact⟩ => ⟨vid, hvid, hact⟩)⟩

/-- Parametric core predicate for `ValidTySubstMulti` and `ValidTySubstNested2`. -/
def ValidTySubstCore (tyArgOk : SymTy → Prop) (krate : Crate)
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := []) : Prop :=
  generics.numRegions ≤ gs.numRegions ∧
  generics.numTypes ≤ gs.numTypes ∧
  (∀ vid < generics.numTypes,
    tyArgOk (gs.tySubst vid) ∧
    (gs.tySubst vid).hasTypeVar = false ∧
    (gs.tySubst vid).hasBoundRegion = false ∧
    ∀ ρ ∈ activeRegionsOf (gs.tySubst vid), ρ.disjointFromShiftedBody gs.bodyRegShift = true) ∧
  (∀ rid < generics.numRegions,
    gs.regSubst rid ≠ .erased ∧
    (gs.regSubst rid).isBound = false ∧
    (gs.regSubst rid).disjointFromShiftedBody gs.bodyRegShift = true) ∧
  (∀ p ∈ generics.regionsOutlive,
    RegionVar.normalizeSig (RegionVar.ofLLBCRegion p.1) ≠ .erased →
    RegionVar.normalizeSig (RegionVar.ofLLBCRegion p.2) ≠ .erased →
    ∃ rid_l rid_s, rid_l < generics.numRegions ∧ rid_s < generics.numRegions ∧
      RegionVar.normalizeSig (RegionVar.ofLLBCRegion p.1) = .free rid_l ∧
      RegionVar.normalizeSig (RegionVar.ofLLBCRegion p.2) = .free rid_s ∧
      OutlivesClos callerOutlives (gs.regSubst rid_l) (gs.regSubst rid_s)) ∧
  (∀ p ∈ generics.typesOutlive,
    RegionVar.normalizeSig (RegionVar.ofLLBCRegion p.2) ≠ .erased →
    ∃ rid, rid < generics.numRegions ∧
      RegionVar.normalizeSig (RegionVar.ofLLBCRegion p.2) = .free rid ∧
      ∀ vid ∈ extractTypeVarsOfLLBCTy krate p.1,
        vid < generics.numTypes ∧
        OutlivesList callerOutlives (activeRegionsOf (gs.tySubst vid)) [gs.regSubst rid]) ∧
  (∀ p ∈ carrierPairs,
    p.1 < generics.numRegions ∧ p.2 < generics.numTypes ∧
    OutlivesList callerOutlives (activeRegionsOf (gs.tySubst p.2)) [gs.regSubst p.1]) ∧
  OutlivesAcyclic callerOutlives ∧
  ValidTraitSubstCore generics gs

/-- Parametric computable checker for `ValidTySubstCore`. -/
def checkValidTySubstCore (checkTyArg : SymTy → Bool) (krate : Crate)
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := []) : Bool :=
  decide (generics.numRegions ≤ gs.numRegions) &&
  decide (generics.numTypes ≤ gs.numTypes) &&
  ((List.range generics.numTypes).all fun vid =>
    let τ := gs.tySubst vid
    checkTyArg τ &&
    !τ.hasTypeVar &&
    !τ.hasBoundRegion &&
    (activeRegionsOf τ).all (RegionVar.disjointFromShiftedBody gs.bodyRegShift)) &&
  ((List.range generics.numRegions).all fun rid =>
    let r := gs.regSubst rid
    r != .erased && !r.isBound && r.disjointFromShiftedBody gs.bodyRegShift) &&
  (generics.regionsOutlive.all fun (rl, rs) =>
    let rl' := RegionVar.normalizeSig (RegionVar.ofLLBCRegion rl)
    let rs' := RegionVar.normalizeSig (RegionVar.ofLLBCRegion rs)
    if rl' == .erased || rs' == .erased then true
    else match rl', rs' with
      | .free rid_l, .free rid_s =>
        decide (rid_l < generics.numRegions) &&
        decide (rid_s < generics.numRegions) &&
        outlivesReachable callerOutlives (gs.regSubst rid_l) (gs.regSubst rid_s)
      | _, _ => false) &&
  (generics.typesOutlive.all fun (ty_g, r_g) =>
    let r' := RegionVar.normalizeSig (RegionVar.ofLLBCRegion r_g)
    if r' == .erased then true
    else match r' with
      | .free rid =>
        decide (rid < generics.numRegions) &&
        (extractTypeVarsOfLLBCTy krate ty_g).all fun vid =>
          decide (vid < generics.numTypes) &&
          checkOutlivesList callerOutlives (activeRegionsOf (gs.tySubst vid)) [gs.regSubst rid]
      | _ => false) &&
  (carrierPairs.all fun (rid, vid) =>
    decide (rid < generics.numRegions) &&
    decide (vid < generics.numTypes) &&
    checkOutlivesList callerOutlives (activeRegionsOf (gs.tySubst vid)) [gs.regSubst rid]) &&
  checkOutlivesAcyclic callerOutlives &&
  checkValidTraitSubstCore generics gs

theorem checkValidTySubstCore_sound {tyArgOk : SymTy → Prop} {checkTyArg : SymTy → Bool}
    (htySound : ∀ τ, checkTyArg τ = true → tyArgOk τ)
    {krate : Crate} {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (h : checkValidTySubstCore checkTyArg krate generics callerOutlives gs carrierPairs = true) :
    ValidTySubstCore tyArgOk krate generics callerOutlives gs carrierPairs := by
  simp only [checkValidTySubstCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true', bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hnr, hnt⟩, htys⟩, hregs⟩, hrout⟩, htout⟩, hcar⟩, hacyc⟩, htrait⟩
  refine ⟨hnr, hnt, ?_, ?_, ?_, ?_, ?_, checkOutlivesAcyclic_sound hacyc, checkValidTraitSubstCore_sound htrait⟩
  · intro vid hvid; have h1 := htys vid hvid; exact ⟨htySound _ h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  · intro rid hrid; have h1 := hregs rid hrid; exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · intro ⟨rl, rs⟩ hp hrl hrs
    have h1 := hrout (rl, rs) hp; dsimp only at h1; rw [beq_false_of_ne hrl, beq_false_of_ne hrs] at h1
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h1
    cases hrl' : RegionVar.normalizeSig (RegionVar.ofLLBCRegion rl) <;> cases hrs' : RegionVar.normalizeSig (RegionVar.ofLLBCRegion rs) <;>
      simp only [hrl', hrs'] at h1 <;> try contradiction
    rename_i rid_l rid_s; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨rid_l, rid_s, h1.1.1, h1.1.2, rfl, rfl, outlivesReachable_sound h1.2⟩
  · intro ⟨ty_g, r_g⟩ hp hr
    have h1 := htout (ty_g, r_g) hp; dsimp only at h1; rw [beq_false_of_ne hr] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    cases hr' : RegionVar.normalizeSig (RegionVar.ofLLBCRegion r_g) <;> simp only [hr'] at h1 <;> try contradiction
    rename_i rid; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
    refine ⟨rid, h1.1, rfl, fun vid hvid => let h2 := h1.2 vid hvid; ⟨h2.1, checkOutlivesList_sound h2.2⟩⟩
  · intro ⟨rid, vid⟩ hp; have h1 := hcar (rid, vid) hp; exact ⟨h1.1.1, h1.1.2, checkOutlivesList_sound h1.2⟩

/-- Mode-2 multi- and repeated-lifetime generic substitution validity predicate (`[AU-3]`). -/
def ValidTySubstMulti (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := []) : Prop :=
  ValidTySubstCore (ValidTyArgFlat krate opaqueAdts) krate generics callerOutlives gs carrierPairs

/-- Computable checker for `ValidTySubstMulti`. -/
def checkValidTySubstMulti (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := [])
    (fuel : Nat := 32) : Bool :=
  checkValidTySubstCore (checkValidTyArgFlat krate opaqueAdts fuel)
    krate generics callerOutlives gs carrierPairs

theorem checkValidTySubstMulti_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)} {fuel : Nat}
    (h : checkValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs fuel = true) :
    ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs :=
  checkValidTySubstCore_sound (fun _ => checkValidTyArgFlat_sound) h

theorem ValidTySubstMulti.bodyReg_disjoint_regSubst {krate : Crate}
    {opaqueAdts : List TypeDeclId} {generics : GenericParams}
    {callerOutlives : List (RegionVar × RegionVar)} {gs : GenSubst}
    {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs)
    {rid : Nat} (hrid : rid < generics.numRegions) (bid : Nat) :
    gs.regSubst rid ≠ .body (gs.bodyRegShift + bid) :=
  RegionVar.disjointFromShiftedBody_ne (hv.2.2.2.1 rid hrid).2.2 bid

theorem ValidTySubstMulti.bodyReg_disjoint_tySubst {krate : Crate}
    {opaqueAdts : List TypeDeclId} {generics : GenericParams}
    {callerOutlives : List (RegionVar × RegionVar)} {gs : GenSubst}
    {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs)
    {vid : TypeVarId} (hvid : vid < generics.numTypes)
    {ρ : RegionVar} (hρ : ρ ∈ activeRegionsOf (gs.tySubst vid)) (bid : Nat) :
    ρ ≠ .body (gs.bodyRegShift + bid) :=
  RegionVar.disjointFromShiftedBody_ne ((hv.2.2.1 vid hvid).2.2.2 ρ hρ) bid

theorem ValidTySubstMulti.bodyReg_disjoint_fanout {krate : Crate}
    {opaqueAdts : List TypeDeclId} {generics : GenericParams}
    {callerOutlives : List (RegionVar × RegionVar)} {gs : GenSubst}
    {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs)
    {rid : Nat} (hrid : rid < generics.numRegions)
    {tyVars : List TypeVarId} (htv : ∀ vid ∈ tyVars, vid < generics.numTypes)
    {ρ : RegionVar} (hρ : ρ ∈ gs.fanoutRegionsOfFree rid tyVars) (bid : Nat) :
    ρ ≠ .body (gs.bodyRegShift + bid) := by
  simp only [GenSubst.fanoutRegionsOfFree, GenSubst.fanoutRegionsOfBase, mem_dedupRegions_iff, List.mem_cons,
    List.mem_flatMap] at hρ
  rcases hρ with rfl | ⟨vid, hvid, hact⟩
  · exact hv.bodyReg_disjoint_regSubst hrid bid
  · exact hv.bodyReg_disjoint_tySubst (htv vid hvid) hact bid

end GenSubstAndValidMulti

/-! ## Section 4: 2-Tier Nested Mutable Type Arguments (`ValidTyArgNested2` & `ValidTySubstNested2`, Stage 4) -/

section Nested2TyArgs

/-- Stage-4 specification for a 2-tier nested mutable reference `&'ρ_out mut (&'ρ_in mut innerTy)`,
    lowering `A_{r_tp}` to `[main_{ρ_out}, pipe_{ρ_in}, main_{ρ_in}]` in `M35`. -/
structure Nested2Spec where
  ρ_out   : RegionVar
  ρ_in    : RegionVar
  innerTy : SymTy
  deriving DecidableEq, Repr, Inhabited

namespace Nested2Spec

def toSymTy (s : Nested2Spec) : SymTy :=
  .ref s.ρ_out (.ref s.ρ_in s.innerTy .Mut) .Mut

def absRegions (s : Nested2Spec) : List RegionVar := [s.ρ_out, s.ρ_in]

def WF (s : Nested2Spec) : Prop :=
  s.ρ_out ≠ .erased ∧ s.ρ_in ≠ .erased ∧ s.ρ_out ≠ s.ρ_in ∧
  s.ρ_out.isBound = false ∧ s.ρ_in.isBound = false ∧
  s.innerTy.hasNoRegions = true ∧ s.innerTy.hasBorrows = false

def wf (s : Nested2Spec) : Bool :=
  s.ρ_out != .erased && s.ρ_in != .erased && s.ρ_out != s.ρ_in &&
  !s.ρ_out.isBound && !s.ρ_in.isBound &&
  s.innerTy.hasNoRegions && !s.innerTy.hasBorrows

theorem wf_iff (s : Nested2Spec) : s.wf = true ↔ s.WF := by
  simp [wf, WF, and_assoc]

theorem WF.no_erased_allRegions {s : Nested2Spec} (hw : s.WF) :
    .erased ∉ s.toSymTy.allRegions := by
  rcases hw with ⟨ho, hi, _, _, _, hno, _⟩
  rw [SymTy.hasNoRegions_iff_allRegions_nil] at hno
  simp [toSymTy, SymTy.allRegions, hno, Ne.symm ho, Ne.symm hi]

/-- Outlives well-formedness on `Nested2Spec`: inner lifetime `ρ_in` outlives outer lifetime
    `ρ_out`, and `ρ_out` does NOT outlive `ρ_in` (preventing 3-node cycles in `M35`). -/
def ValidOutlives (callerOutlives : List (RegionVar × RegionVar)) (s : Nested2Spec) : Prop :=
  OutlivesClos callerOutlives s.ρ_in s.ρ_out ∧ ¬ OutlivesClos callerOutlives s.ρ_out s.ρ_in

/-- Computable checker for `Nested2Spec.ValidOutlives`. -/
def checkOutlives (callerOutlives : List (RegionVar × RegionVar)) (s : Nested2Spec) : Bool :=
  outlivesReachable callerOutlives s.ρ_in s.ρ_out &&
  !outlivesReachable callerOutlives s.ρ_out s.ρ_in

theorem checkOutlives_sound {callerOutlives : List (RegionVar × RegionVar)} {s : Nested2Spec}
    (h : s.checkOutlives callerOutlives = true) : s.ValidOutlives callerOutlives := by
  simp only [checkOutlives, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨outlivesReachable_sound h.1, fun ho => by rw [outlivesReachable_complete ho] at h; cases h.2⟩

end Nested2Spec

/-- Mode-2 type-argument structural shape witness supporting flat types, 2-tier nested mutable
    references (`&'2 mut (&'3 mut U)`), and tuples thereof (e.g. `id<T>` and `pair_swap<T, U>`). -/
inductive Mode2TyArgShape where
  | flat    (τ : SymTy)
  | nested2 (spec : Nested2Spec)
  | tupleOf (elems : List Mode2TyArgShape)
  deriving Repr, Inhabited

mutual
  private def mode2ShapeListEqB : List Mode2TyArgShape → List Mode2TyArgShape → Bool
    | [], [] => true
    | x :: xs, y :: ys => mode2ShapeEqB x y && mode2ShapeListEqB xs ys
    | _, _ => false
  termination_by xs => sizeOf xs

  private def mode2ShapeEqB : Mode2TyArgShape → Mode2TyArgShape → Bool
    | .flat τ₁, .flat τ₂ => decide (τ₁ = τ₂)
    | .nested2 s₁, .nested2 s₂ => decide (s₁ = s₂)
    | .tupleOf es₁, .tupleOf es₂ => mode2ShapeListEqB es₁ es₂
    | _, _ => false
  termination_by s => sizeOf s
end

mutual
  private theorem mode2ShapeListEqB_sound :
      ∀ xs ys, mode2ShapeListEqB xs ys = true → xs = ys
    | [], [], _ => rfl
    | _ :: _, [], h | [], _ :: _, h => by simp [mode2ShapeListEqB] at h
    | x :: xs, y :: ys, h => by
      simp only [mode2ShapeListEqB, Bool.and_eq_true] at h
      rw [mode2ShapeEqB_sound x y h.1, mode2ShapeListEqB_sound xs ys h.2]
  termination_by xs => sizeOf xs

  private theorem mode2ShapeEqB_sound :
      ∀ a b : Mode2TyArgShape, mode2ShapeEqB a b = true → a = b
    | .flat _, .flat _, h => by
      simp only [mode2ShapeEqB, decide_eq_true_eq] at h; rw [h]
    | .nested2 _, .nested2 _, h => by
      simp only [mode2ShapeEqB, decide_eq_true_eq] at h; rw [h]
    | .tupleOf es₁, .tupleOf es₂, h => by
      simp only [mode2ShapeEqB] at h
      rw [mode2ShapeListEqB_sound es₁ es₂ h]
    | .flat _, .nested2 _, h | .flat _, .tupleOf _, h | .nested2 _, .flat _, h
    | .nested2 _, .tupleOf _, h | .tupleOf _, .flat _, h | .tupleOf _, .nested2 _, h => by
      simp [mode2ShapeEqB] at h
  termination_by a => sizeOf a
end

mutual
  private theorem mode2ShapeListEqB_refl :
      ∀ xs : List Mode2TyArgShape, mode2ShapeListEqB xs xs = true
    | [] => by simp [mode2ShapeListEqB]
    | x :: xs => by
      simp only [mode2ShapeListEqB, Bool.and_eq_true]
      exact ⟨mode2ShapeEqB_refl x, mode2ShapeListEqB_refl xs⟩

  private theorem mode2ShapeEqB_refl : ∀ a : Mode2TyArgShape, mode2ShapeEqB a a = true
    | .flat _ => by simp [mode2ShapeEqB]
    | .nested2 _ => by simp [mode2ShapeEqB]
    | .tupleOf es => by simp [mode2ShapeEqB, mode2ShapeListEqB_refl es]
end

instance : DecidableEq Mode2TyArgShape := fun a b =>
  if h : mode2ShapeEqB a b = true then isTrue (mode2ShapeEqB_sound a b h)
  else isFalse (fun heq => h (heq ▸ mode2ShapeEqB_refl a))

namespace Mode2TyArgShape

def toSymTy : Mode2TyArgShape → SymTy
  | .flat τ => τ
  | .nested2 spec => spec.toSymTy
  | .tupleOf elems => .tuple (elems.map Mode2TyArgShape.toSymTy)

/-- Stage-4 Mode-2 validity allowing top-level or tuple-nested `&'ρ_out mut (&'ρ_in mut U)`
    alongside arbitrary `ValidTyArgFlat` shapes. -/
inductive Valid (krate : Crate) (opaqueAdts : List TypeDeclId := []) : SymTy → Prop where
  | flat {τ : SymTy} :
      ValidTyArgFlat krate opaqueAdts τ → Valid krate opaqueAdts τ
  | nested2 {spec : Nested2Spec} :
      spec.WF → Valid krate opaqueAdts spec.toSymTy
  | tupleOf {elems : List SymTy} :
      (∀ e ∈ elems, Valid krate opaqueAdts e) → Valid krate opaqueAdts (.tuple elems)

private def mapMOptAttach {α β : Type} (xs : List α) (f : ∀ x ∈ xs, Option β) : Option (List β) :=
  match xs with
  | [] => some []
  | x :: xs' => do
    let y ← f x (.head _)
    let ys ← mapMOptAttach xs' (fun z hz => f z (.tail _ hz))
    return y :: ys

/-- Infer a `Mode2TyArgShape` witness for `τ`, prioritizing `flat` then `nested2` then `tupleOf`. -/
def infer? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (fuel : Nat := 32)
    (τ : SymTy) : Option Mode2TyArgShape :=
  if checkValidTyArgFlat krate opaqueAdts fuel τ then some (.flat τ)
  else match τ with
  | .ref ρ_out (.ref ρ_in innerTy .Mut) .Mut =>
    let spec : Nested2Spec := { ρ_out, ρ_in, innerTy }
    if spec.wf then some (.nested2 spec) else none
  | .tuple elems =>
    (mapMOptAttach elems fun e he =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      infer? krate opaqueAdts fuel e).map .tupleOf
  | _ => none
termination_by sizeOf τ

end Mode2TyArgShape

/-- Stage-4 type-argument validity (`ValidTyArgNested2`). -/
abbrev ValidTyArgNested2 (krate : Crate) (opaqueAdts : List TypeDeclId := []) (τ : SymTy) : Prop :=
  Mode2TyArgShape.Valid krate opaqueAdts τ

/-- Computable checker for `ValidTyArgNested2`. -/
def checkValidTyArgNested2 (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fuel : Nat := 32) (τ : SymTy) : Bool :=
  if checkValidTyArgFlat krate opaqueAdts fuel τ then true
  else match τ with
  | .ref ρ_out (.ref ρ_in innerTy .Mut) .Mut =>
    ({ ρ_out, ρ_in, innerTy } : Nested2Spec).wf
  | .tuple elems =>
    elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      checkValidTyArgNested2 krate opaqueAdts fuel e
  | _ => false
termination_by sizeOf τ

theorem checkValidTyArgNested2_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fuel : Nat} {τ : SymTy}
    (h : checkValidTyArgNested2 krate opaqueAdts fuel τ = true) :
    ValidTyArgNested2 krate opaqueAdts τ := by
  unfold checkValidTyArgNested2 at h
  by_cases hflat : checkValidTyArgFlat krate opaqueAdts fuel τ = true
  · exact .flat (checkValidTyArgFlat_sound hflat)
  · simp only [hflat, Bool.false_eq_true, ↓reduceIte] at h
    cases hτ : τ with
    | ref ρ_out inner kind =>
      subst hτ; cases kind with
      | Shared => simp at h
      | Mut =>
        cases inner with
        | ref ρ_in innerTy k_in =>
          cases k_in with
          | Shared => simp at h
          | Mut => exact .nested2 ((Nested2Spec.wf_iff _).mp h)
        | _ => simp at h
    | tuple elems =>
      subst hτ
      simp only [List.all_eq_true, List.mem_attach, true_implies] at h
      refine .tupleOf fun e he => ?_
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact checkValidTyArgNested2_sound (h ⟨e, he⟩)
    | scalar _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | rawPtr _ _
    | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
      subst hτ; simp at h
termination_by sizeOf τ

private theorem mapMOptAttach_infer_sound
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    (elems : List SymTy) (f : ∀ e ∈ elems, Option Mode2TyArgShape)
    (hf : ∀ e (he : e ∈ elems) sh, f e he = some sh →
      sh.toSymTy = e ∧ ValidTyArgNested2 krate opaqueAdts e)
    {shapes : List Mode2TyArgShape}
    (hm : Mode2TyArgShape.mapMOptAttach elems f = some shapes) :
    shapes.map Mode2TyArgShape.toSymTy = elems ∧
    ∀ e ∈ elems, ValidTyArgNested2 krate opaqueAdts e := by
  induction elems generalizing shapes with
  | nil =>
    simp [Mode2TyArgShape.mapMOptAttach] at hm
    subst hm; exact ⟨rfl, fun _ h => by cases h⟩
  | cons e es ih =>
    simp only [Mode2TyArgShape.mapMOptAttach, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hm
    rcases hm with ⟨sh, hsh, shs, hshs, rfl⟩
    obtain ⟨rfl, hve⟩ := hf e (.head _) sh hsh
    obtain ⟨hm_tl, hv_tl⟩ := ih (fun z hz => f z (.tail _ hz))
      (fun z hz => hf z (.tail _ hz)) hshs
    exact ⟨congrArg (sh.toSymTy :: ·) hm_tl, fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ hve) (hv_tl x)⟩

theorem Mode2TyArgShape.infer?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fuel : Nat} {τ : SymTy} {shape : Mode2TyArgShape}
    (h : Mode2TyArgShape.infer? krate opaqueAdts fuel τ = some shape) :
    shape.toSymTy = τ ∧ ValidTyArgNested2 krate opaqueAdts τ := by
  unfold Mode2TyArgShape.infer? at h
  by_cases hflat : checkValidTyArgFlat krate opaqueAdts fuel τ = true
  · simp only [hflat, ↓reduceIte, Option.some.injEq] at h; subst h
    exact ⟨by simp [Mode2TyArgShape.toSymTy], .flat (checkValidTyArgFlat_sound hflat)⟩
  · simp only [hflat, Bool.false_eq_true, ↓reduceIte] at h
    cases hτ : τ with
    | ref ρ_out inner kind =>
      subst hτ; cases kind with
      | Shared => simp at h
      | Mut =>
        cases inner with
        | ref ρ_in innerTy k_in =>
          cases k_in with
          | Shared => simp at h
          | Mut =>
            dsimp only at h
            split at h
            · rename_i hw; simp only [Option.some.injEq] at h; subst h
              exact ⟨by simp [Mode2TyArgShape.toSymTy, Nested2Spec.toSymTy],
                .nested2 ((Nested2Spec.wf_iff _).mp hw)⟩
            · cases h
        | _ => simp at h
    | tuple elems =>
      subst hτ
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨shapes, hmap, rfl⟩
      have hsub := mapMOptAttach_infer_sound elems _ (fun e he sh hsh => by
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        exact Mode2TyArgShape.infer?_sound hsh) hmap
      exact ⟨by simp [Mode2TyArgShape.toSymTy, hsub.1], .tupleOf hsub.2⟩
    | scalar _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | rawPtr _ _
    | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
      subst hτ; simp at h
termination_by sizeOf τ

/-- Stage-4 Mode-2 type-argument validity with caller-outlives enforcement on every `.nested2` leaf. -/
inductive ValidTyArgNested2WithOutlives (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (callerOutlives : List (RegionVar × RegionVar)) : SymTy → Prop where
  | flat {τ : SymTy} :
      ValidTyArgFlat krate opaqueAdts τ →
      ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives τ
  | nested2 {spec : Nested2Spec} :
      spec.WF → spec.ValidOutlives callerOutlives →
      ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives spec.toSymTy
  | tupleOf {elems : List SymTy} :
      (∀ e ∈ elems, ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives e) →
      ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives (.tuple elems)

theorem ValidTyArgNested2WithOutlives.toValidTyArgNested2 {krate : Crate}
    {opaqueAdts : List TypeDeclId} {callerOutlives : List (RegionVar × RegionVar)} {τ : SymTy}
    (h : ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives τ) :
    ValidTyArgNested2 krate opaqueAdts τ := by
  induction h with
  | flat hf => exact .flat hf
  | nested2 hwf _ => exact .nested2 hwf
  | tupleOf _ ih => exact .tupleOf ih

/-- Computable checker for `ValidTyArgNested2WithOutlives`. -/
def checkValidTyArgNested2WithOutlives (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (callerOutlives : List (RegionVar × RegionVar)) (fuel : Nat := 32) (τ : SymTy) : Bool :=
  if checkValidTyArgFlat krate opaqueAdts fuel τ then true
  else match τ with
  | .ref ρ_out (.ref ρ_in innerTy .Mut) .Mut =>
    let spec : Nested2Spec := { ρ_out, ρ_in, innerTy }
    spec.wf && spec.checkOutlives callerOutlives
  | .tuple elems =>
    elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      checkValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives fuel e
  | _ => false
termination_by sizeOf τ

theorem checkValidTyArgNested2WithOutlives_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {callerOutlives : List (RegionVar × RegionVar)} {fuel : Nat} {τ : SymTy}
    (h : checkValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives fuel τ = true) :
    ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives τ := by
  unfold checkValidTyArgNested2WithOutlives at h
  by_cases hflat : checkValidTyArgFlat krate opaqueAdts fuel τ = true
  · exact .flat (checkValidTyArgFlat_sound hflat)
  · simp only [hflat, Bool.false_eq_true, ↓reduceIte] at h
    cases hτ : τ with
    | ref ρ_out inner kind =>
      subst hτ; cases kind with
      | Shared => simp at h
      | Mut =>
        cases inner with
        | ref ρ_in innerTy k_in =>
          cases k_in with
          | Shared => simp at h
          | Mut =>
            dsimp only at h
            simp only [Bool.and_eq_true] at h
            exact .nested2 ((Nested2Spec.wf_iff _).mp h.1) (Nested2Spec.checkOutlives_sound h.2)
        | _ => simp at h
    | tuple elems =>
      subst hτ
      simp only [List.all_eq_true, List.mem_attach, true_implies] at h
      refine .tupleOf fun e he => ?_
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact checkValidTyArgNested2WithOutlives_sound (h ⟨e, he⟩)
    | scalar _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | rawPtr _ _
    | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
      subst hτ; simp at h
termination_by sizeOf τ

/-- Stage-4 Mode-2 substitution validity predicate (`ValidTySubstNested2`), generalizing
    `ValidTySubstMulti` from `ValidTyArgFlat` to `ValidTyArgNested2WithOutlives` (enforcing
    `OutlivesClos callerOutlives spec.ρ_in spec.ρ_out ∧ ¬ OutlivesClos callerOutlives spec.ρ_out spec.ρ_in`
    and `OutlivesAcyclic callerOutlives`). -/
def ValidTySubstNested2 (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := []) : Prop :=
  ValidTySubstCore (ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives)
    krate generics callerOutlives gs carrierPairs

/-- Computable checker for `ValidTySubstNested2`. -/
def checkValidTySubstNested2 (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := [])
    (fuel : Nat := 32) : Bool :=
  checkValidTySubstCore (checkValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives fuel)
    krate generics callerOutlives gs carrierPairs

theorem checkValidTySubstNested2_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)} {fuel : Nat}
    (h : checkValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs fuel = true) :
    ValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs :=
  checkValidTySubstCore_sound (fun _ => checkValidTyArgNested2WithOutlives_sound) h

/-- Embed any flat Mode-2 valid substitution into `ValidTySubstNested2`. -/
theorem ValidTySubstMulti.toNested2 {krate : Crate} {opaqueAdts : List TypeDeclId}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (h : ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs) :
    ValidTySubstNested2 krate opaqueAdts generics callerOutlives gs carrierPairs :=
  ⟨h.1, h.2.1, fun vid hvid => let ht := h.2.2.1 vid hvid; ⟨.flat ht.1, ht.2⟩, h.2.2.2⟩

end Nested2TyArgs

/-! ## Section 5: Polymorphic Pre-Substitution Value / Hole / Abstraction / State WF & Canaries -/

section GenWF

/-- Well-scoped region variable in a polymorphic derivation (`free < nr`, `body < bb`,
    `.erased` allowed, `.bound` disallowed). -/
def GenRegionWF (nr bb : Nat) : RegionVar → Bool
  | .free id => id < nr
  | .body bid => bid < bb
  | .erased => true
  | .bound _ _ => false

@[simp] theorem GenRegionWF_free (nr bb id : Nat) : GenRegionWF nr bb (.free id) = decide (id < nr) := rfl
@[simp] theorem GenRegionWF_body (nr bb bid : Nat) : GenRegionWF nr bb (.body bid) = decide (bid < bb) := rfl
@[simp] theorem GenRegionWF_erased (nr bb : Nat) : GenRegionWF nr bb .erased = true := rfl
@[simp] theorem GenRegionWF_bound (nr bb d id : Nat) : GenRegionWF nr bb (.bound d id) = false := rfl

/-- Computable pre-substitution well-formedness on `SymTy`. -/
def symTyGenWF (nr nt bb : Nat) (ntc : Nat := 0) (τ : SymTy) : Bool :=
  τ.allRegions.all (GenRegionWF nr bb) && τ.allTypeVars.all (· < nt) && τ.allTraitClauses.all (· < ntc)

/-- Pre-substitution type well-formedness relative to `gs`. -/
def GenTyWF (gs : GenSubst) (τ : SymTy) : Prop :=
  symTyGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses τ = true

instance instDecidableGenTyWF (gs : GenSubst) (τ : SymTy) : Decidable (GenTyWF gs τ) :=
  inferInstanceAs (Decidable (symTyGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses τ = true))

/-- Computable pre-substitution structural well-formedness on `SymVal`. -/
def symValGenWF (nr nt bb : Nat) (ntc : Nat := 0) : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ => true
  | .boxDerefPtr p ty => p.isLocal && symTyGenWF nr nt bb ntc ty
  | .bot ty | .loanMut _ ty | .borrowShr _ ty | .borrowRes _ ty
  | .borrowFake ty | .sym _ ty | .ignored ty => symTyGenWF nr nt bb ntc ty
  | .symB _ ty => ty.hasBorrows && symTyGenWF nr nt bb ntc ty
  | .box inner | .borrowMut _ inner | .loanShr _ inner => symValGenWF nr nt bb ntc inner
  | .tuple fs | .variant _ _ _ fs =>
    fs.attach.all fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      symValGenWF nr nt bb ntc f
  | .array elemTy es | .slice elemTy es =>
    symTyGenWF nr nt bb ntc elemTy &&
    es.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      symValGenWF nr nt bb ntc e
termination_by v => sizeOf v

/-- Pre-substitution symbolic value well-formedness relative to `gs`. -/
def GenValWF (gs : GenSubst) (v : SymVal) : Prop :=
  symValGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses v = true

instance instDecidableGenValWF (gs : GenSubst) (v : SymVal) : Decidable (GenValWF gs v) :=
  inferInstanceAs (Decidable (symValGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses v = true))

section GenValWFLemmas

variable {gs : GenSubst}

@[simp] theorem GenValWF.bool (b : Bool) : GenValWF gs (.bool b) := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.int (it : IntegerTy) (n : Int) : GenValWF gs (.int it n) := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.char (c : Char) : GenValWF gs (.char c) := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.fnDef (fp : TcbFnPtr) : GenValWF gs (.fnDef fp) := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.boxDerefPtr_iff (p : SymPlace) (ty : SymTy) : GenValWF gs (.boxDerefPtr p ty) ↔ p.isLocal = true ∧ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.bot_iff (ty : SymTy) : GenValWF gs (.bot ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.loanMut_iff (ℓ : LLBC.Loan) (ty : SymTy) : GenValWF gs (.loanMut ℓ ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.borrowShr_iff (ℓ : LLBC.Loan) (ty : SymTy) : GenValWF gs (.borrowShr ℓ ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.borrowRes_iff (ℓ : LLBC.Loan) (ty : SymTy) : GenValWF gs (.borrowRes ℓ ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.borrowFake_iff (ty : SymTy) : GenValWF gs (.borrowFake ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.sym_iff (σ : SymId) (ty : SymTy) : GenValWF gs (.sym σ ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.ignored_iff (ty : SymTy) : GenValWF gs (.ignored ty) ↔ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.symB_iff (σ : SymId) (ty : SymTy) : GenValWF gs (.symB σ ty) ↔ ty.hasBorrows = true ∧ GenTyWF gs ty := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.box_iff (inner : SymVal) : GenValWF gs (.box inner) ↔ GenValWF gs inner := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.borrowMut_iff (ℓ : LLBC.Loan) (inner : SymVal) : GenValWF gs (.borrowMut ℓ inner) ↔ GenValWF gs inner := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.loanShr_iff (ℓ : LLBC.Loan) (snap : SymVal) : GenValWF gs (.loanShr ℓ snap) ↔ GenValWF gs snap := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.tuple_iff (fs : List SymVal) : GenValWF gs (.tuple fs) ↔ ∀ f ∈ fs, GenValWF gs f := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.variant_iff (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) : GenValWF gs (.variant tyId vid disc fs) ↔ ∀ f ∈ fs, GenValWF gs f := by simp [GenValWF, symValGenWF]
@[simp] theorem GenValWF.array_iff (elemTy : SymTy) (es : List SymVal) : GenValWF gs (.array elemTy es) ↔ GenTyWF gs elemTy ∧ ∀ e ∈ es, GenValWF gs e := by simp [GenValWF, GenTyWF, symValGenWF]
@[simp] theorem GenValWF.slice_iff (elemTy : SymTy) (es : List SymVal) : GenValWF gs (.slice elemTy es) ↔ GenTyWF gs elemTy ∧ ∀ e ∈ es, GenValWF gs e := by simp [GenValWF, GenTyWF, symValGenWF]

theorem GenValWF.mkSym (σ : SymId) {ty : SymTy} (hty : GenTyWF gs ty) :
    GenValWF gs (SymVal.mkSym σ ty) := by
  dsimp only [SymVal.mkSym]; split
  · exact (GenValWF.symB_iff σ ty).mpr ⟨‹_›, hty⟩
  · exact (GenValWF.sym_iff σ ty).mpr hty

theorem GenValWF.substLoan (ℓ_new ℓ_old : LLBC.Loan) {v : SymVal} (hv : GenValWF gs v) :
    GenValWF gs (v.substLoan ℓ_new ℓ_old) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ => simp [SymVal.substLoan]
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ => simpa [SymVal.substLoan] using hv
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    first | rw [GenValWF.box_iff] at hv | rw [GenValWF.borrowMut_iff] at hv | rw [GenValWF.loanShr_iff] at hv
    simpa [SymVal.substLoan] using ih hv
  | tuple _ ih | variant _ _ _ _ ih =>
    first
    | (rw [GenValWF.tuple_iff] at hv; simp only [SymVal.substLoan, GenValWF.tuple_iff, List.mem_map, List.mem_attach, true_and, Subtype.exists])
    | (rw [GenValWF.variant_iff] at hv; simp only [SymVal.substLoan, GenValWF.variant_iff, List.mem_map, List.mem_attach, true_and, Subtype.exists])
    rintro _ ⟨f, hf, rfl⟩; exact ih f hf (hv f hf)
  | array _ _ ih | slice _ _ ih =>
    first
    | (rw [GenValWF.array_iff] at hv; simp only [SymVal.substLoan, GenValWF.array_iff])
    | (rw [GenValWF.slice_iff] at hv; simp only [SymVal.substLoan, GenValWF.slice_iff])
    refine ⟨hv.1, fun e' he' => ?_⟩
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    obtain ⟨e, he, rfl⟩ := he'; exact ih e he (hv.2 e he)

theorem GenValWF.substSymB (σ_new σ_old : SymId) {v : SymVal} (hv : GenValWF gs v) :
    GenValWF gs (v.substSymB σ_new σ_old) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ => simp [SymVal.substSymB]
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ => simpa [SymVal.substSymB] using hv
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    first | rw [GenValWF.box_iff] at hv | rw [GenValWF.borrowMut_iff] at hv | rw [GenValWF.loanShr_iff] at hv
    simpa [SymVal.substSymB] using ih hv
  | tuple _ ih | variant _ _ _ _ ih =>
    first
    | (rw [GenValWF.tuple_iff] at hv; simp only [SymVal.substSymB, GenValWF.tuple_iff, List.mem_map, List.mem_attach, true_and, Subtype.exists])
    | (rw [GenValWF.variant_iff] at hv; simp only [SymVal.substSymB, GenValWF.variant_iff, List.mem_map, List.mem_attach, true_and, Subtype.exists])
    rintro _ ⟨f, hf, rfl⟩; exact ih f hf (hv f hf)
  | array _ _ ih | slice _ _ ih =>
    first
    | (rw [GenValWF.array_iff] at hv; simp only [SymVal.substSymB, GenValWF.array_iff])
    | (rw [GenValWF.slice_iff] at hv; simp only [SymVal.substSymB, GenValWF.slice_iff])
    refine ⟨hv.1, fun e' he' => ?_⟩
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    obtain ⟨e, he, rfl⟩ := he'; exact ih e he (hv.2 e he)

theorem GenValWF.substSym (σ : SymId) {w v : SymVal} (hw : GenValWF gs w) (hv : GenValWF gs v) :
    GenValWF gs (SymVal.substSym σ w v) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ => simp [SymVal.substSym]
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | ignored _ => simpa [SymVal.substSym] using hv
  | sym _ _ | symB _ _ => rw [SymVal.substSym.eq_def]; dsimp only; split <;> assumption
  | box _ ih => rw [GenValWF.box_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.box_iff]; exact ih hv
  | borrowMut _ _ ih => rw [GenValWF.borrowMut_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.borrowMut_iff]; exact ih hv
  | loanShr _ _ ih => rw [GenValWF.loanShr_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.loanShr_iff]; exact ih hv
  | tuple _ ih =>
    rw [GenValWF.tuple_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.tuple_iff]
    intro f hf; simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf; exact ih f₀ hf₀ (hv f₀ hf₀)
  | variant _ _ _ _ ih =>
    rw [GenValWF.variant_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.variant_iff]
    intro f hf; simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf; exact ih f₀ hf₀ (hv f₀ hf₀)
  | array _ _ ih =>
    rw [GenValWF.array_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.array_iff]
    refine ⟨hv.1, fun e he => ?_⟩
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e₀, he₀, rfl⟩ := he; exact ih e₀ he₀ (hv.2 e₀ he₀)
  | slice _ _ ih =>
    rw [GenValWF.slice_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [GenValWF.slice_iff]
    refine ⟨hv.1, fun e he => ?_⟩
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e₀, he₀, rfl⟩ := he; exact ih e₀ he₀ (hv.2 e₀ he₀)

end GenValWFLemmas

/-- Computable pre-substitution well-formedness on `SymValCtx`. -/
def symValCtxGenWF (nr nt bb : Nat) (ntc : Nat := 0) : SymValCtx → Bool
  | .hole => true
  | .tuple pre C post | .variant _ _ _ pre C post =>
    pre.all (symValGenWF nr nt bb ntc) && symValCtxGenWF nr nt bb ntc C && post.all (symValGenWF nr nt bb ntc)
  | .array elemTy pre C post | .slice elemTy pre C post =>
    symTyGenWF nr nt bb ntc elemTy &&
    pre.all (symValGenWF nr nt bb ntc) && symValCtxGenWF nr nt bb ntc C && post.all (symValGenWF nr nt bb ntc)
  | .box C | .borrowMut _ C | .loanShr _ C => symValCtxGenWF nr nt bb ntc C

/-- Pre-substitution 1-hole value-context well-formedness relative to `gs`. -/
def GenValCtxWF (gs : GenSubst) (C : SymValCtx) : Prop :=
  symValCtxGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses C = true

/-- Pre-substitution state-hole well-formedness relative to `gs`. -/
def GenHoleWF (gs : GenSubst) (h : SymHole) : Prop :=
  GenValCtxWF gs h.ctx

theorem GenValWF_plug_iff {gs : GenSubst} (C : SymValCtx) (v : SymVal) :
    GenValWF gs (C.plug v) ↔ GenValCtxWF gs C ∧ GenValWF gs v := by
  induction C with
  | hole => simp [SymValCtx.plug, GenValCtxWF, symValCtxGenWF]
  | tuple pre C post ih =>
    simp only [SymValCtx.plug, GenValWF.tuple_iff, GenValCtxWF, symValCtxGenWF, Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_cons]
    exact ⟨fun h => let ⟨hC, hv⟩ := ih.mp (h (C.plug v) (Or.inr (Or.inl rfl))); ⟨⟨⟨fun f hf => h f (Or.inl hf), hC⟩, fun f hf => h f (Or.inr (Or.inr hf))⟩, hv⟩,
      fun ⟨⟨⟨hpre, hC⟩, hpost⟩, hv⟩ f hm => hm.elim (hpre f) (fun hm' => hm'.elim (fun h => h ▸ ih.mpr ⟨hC, hv⟩) (hpost f))⟩
  | variant _ _ _ pre C post ih =>
    simp only [SymValCtx.plug, GenValWF.variant_iff, GenValCtxWF, symValCtxGenWF, Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_cons]
    exact ⟨fun h => let ⟨hC, hv⟩ := ih.mp (h (C.plug v) (Or.inr (Or.inl rfl))); ⟨⟨⟨fun f hf => h f (Or.inl hf), hC⟩, fun f hf => h f (Or.inr (Or.inr hf))⟩, hv⟩,
      fun ⟨⟨⟨hpre, hC⟩, hpost⟩, hv⟩ f hm => hm.elim (hpre f) (fun hm' => hm'.elim (fun h => h ▸ ih.mpr ⟨hC, hv⟩) (hpost f))⟩
  | array elemTy pre C post ih =>
    simp only [SymValCtx.plug, GenValWF.array_iff, GenValCtxWF, symValCtxGenWF, Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_cons]
    exact ⟨fun ⟨hty, h⟩ => let ⟨hC, hv⟩ := ih.mp (h (C.plug v) (Or.inr (Or.inl rfl))); ⟨⟨⟨⟨hty, fun f hf => h f (Or.inl hf)⟩, hC⟩, fun f hf => h f (Or.inr (Or.inr hf))⟩, hv⟩,
      fun ⟨⟨⟨⟨hty, hpre⟩, hC⟩, hpost⟩, hv⟩ => ⟨hty, fun f hm => hm.elim (hpre f) (fun hm' => hm'.elim (fun h => h ▸ ih.mpr ⟨hC, hv⟩) (hpost f))⟩⟩
  | slice elemTy pre C post ih =>
    simp only [SymValCtx.plug, GenValWF.slice_iff, GenValCtxWF, symValCtxGenWF, Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_cons]
    exact ⟨fun ⟨hty, h⟩ => let ⟨hC, hv⟩ := ih.mp (h (C.plug v) (Or.inr (Or.inl rfl))); ⟨⟨⟨⟨hty, fun f hf => h f (Or.inl hf)⟩, hC⟩, fun f hf => h f (Or.inr (Or.inr hf))⟩, hv⟩,
      fun ⟨⟨⟨⟨hty, hpre⟩, hC⟩, hpost⟩, hv⟩ => ⟨hty, fun f hm => hm.elim (hpre f) (fun hm' => hm'.elim (fun h => h ▸ ih.mpr ⟨hC, hv⟩) (hpost f))⟩⟩
  | box C ih | borrowMut _ C ih | loanShr _ C ih => simpa [SymValCtx.plug, GenValCtxWF, symValCtxGenWF] using ih

theorem GenValWF.of_extract? {gs : GenSubst} {C : SymValCtx} {root v : SymVal}
    (hroot : GenValWF gs root) (hex : C.extract? root = some v) :
    GenValCtxWF gs C ∧ GenValWF gs v := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
  exact (GenValWF_plug_iff C v).mp hroot

private def isLoanShrSymVal : SymVal → Bool
  | .loanShr _ _ => true
  | _ => false

/-- Computable pre-substitution well-formedness on `AbsProjEntry` (permits `.typeVar` in
    projector types alongside `ty.hasBorrows`, matching polymorphic generic abstractions). -/
def absProjEntryGenWF (nr nt bb : Nat) (ntc : Nat := 0) : AbsProjEntry → Bool
  | .projLoans _ ty rs | .projBorrows _ ty rs | .symProj _ ty rs _ =>
    (ty.hasBorrows || ty.hasTypeVar) &&
    symTyGenWF nr nt bb ntc ty &&
    rs.all (fun r => GenRegionWF nr bb r && r != .erased)
  | .loanMut _ ty | .borrowShr _ ty => symTyGenWF nr nt bb ntc ty
  | .borrowMut _ v => symValGenWF nr nt bb ntc v
  | .loanShr _ snap => !isLoanShrSymVal snap && symValGenWF nr nt bb ntc snap

/-- Pre-substitution abstraction entry well-formedness relative to `gs`. -/
def GenAbsEntryWF (gs : GenSubst) (e : AbsProjEntry) : Prop :=
  absProjEntryGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses e = true

/-- Computable pre-substitution well-formedness on `RegionAbs`. -/
def regionAbsGenWF (nr nt bb : Nat) (ntc : Nat := 0) (A : RegionAbs) : Bool :=
  A.regions.all (fun r => GenRegionWF nr bb r && r != .erased) &&
  decide A.parents.Nodup &&
  A.entries.all (absProjEntryGenWF nr nt bb ntc)

/-- Pre-substitution region-abstraction well-formedness relative to `gs`. -/
def GenAbsWF (gs : GenSubst) (A : RegionAbs) : Prop :=
  regionAbsGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses A = true

/-- Computable pre-substitution well-formedness on `LocalSlot`. -/
def localSlotGenWF (nr nt bb : Nat) (ntc : Nat := 0) : LocalSlot → Bool
  | .dead ty => symTyGenWF nr nt bb ntc ty
  | .live v => symValGenWF nr nt bb ntc v

/-- Pre-substitution `LocalSlot` well-formedness relative to `gs`. -/
def GenSlotWF (gs : GenSubst) (s : LocalSlot) : Prop :=
  localSlotGenWF gs.numRegions gs.numTypes gs.bodyRegBound gs.numTraitClauses s = true

/-- Pre-substitution symbolic state well-formedness relative to `gs`. -/
structure GenStateWF (gs : GenSubst) (Ω : SymState) : Prop where
  localsWF : ∀ x s, Ω.getLocal? x = some s → GenSlotWF gs s
  anonsWF  : ∀ u v, Ω.getAnon? u = some v → GenValWF gs v
  staticWF : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → GenTyWF gs ty
  absWF    : ∀ A ∈ Ω.abs, GenAbsWF gs A

/-- Computable checker for `GenStateWF`. -/
def checkGenStateWF (gs : GenSubst) (Ω : SymState) : Bool :=
  let nr := gs.numRegions
  let nt := gs.numTypes
  let bb := gs.bodyRegBound
  let ntc := gs.numTraitClauses
  Ω.locals.toList.all (fun (_, s) => localSlotGenWF nr nt bb ntc s) &&
  Ω.anons.toList.all (fun (_, v) => symValGenWF nr nt bb ntc v) &&
  Ω.staticLoans.toList.all (fun (_, ty) => symTyGenWF nr nt bb ntc ty) &&
  Ω.abs.all (regionAbsGenWF nr nt bb ntc)

theorem checkGenStateWF_sound {gs : GenSubst} {Ω : SymState}
    (h : checkGenStateWF gs Ω = true) : GenStateWF gs Ω := by
  simp only [checkGenStateWF, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hloc, hanon⟩, hstat⟩, habs⟩
  refine ⟨?_, ?_, ?_, habs⟩
  · intro x s hx; rw [Ω.getLocal?_eq_some_iff_mem_toList] at hx; exact hloc (x, s) hx
  · intro u v hu; rw [Ω.getAnon?_eq_some_iff_mem_toList] at hu; exact hanon (u, v) hu
  · intro ℓ ty hℓ; rw [Ω.getStaticLoan?_eq_some_iff_mem_toList] at hℓ; exact hstat (ℓ, ty) hℓ

section GenStateWFPreservation

variable {gs : GenSubst}

theorem GenStateWF.read?_hole {Ω : SymState} (hwf : GenStateWF gs Ω)
    {h : SymHole} {v : SymVal} (hread : h.read? Ω = some v) :
    GenHoleWF gs h ∧ GenValWF gs v := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hg : Ω.getLocal? x with
    | none => simp [hg] at hread
    | some slot =>
      cases slot with
      | dead _ => simp [hg] at hread
      | live root =>
        simp only [hg] at hread
        exact GenValWF.of_extract? (hwf.localsWF x (.live root) hg) hread
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hg : Ω.getAnon? u with
    | none => simp [hg] at hread
    | some root =>
      simp only [hg] at hread
      exact GenValWF.of_extract? (hwf.anonsWF u root hg) hread

theorem GenStateWF.write?_hole {Ω Ω' : SymState} (hwf : GenStateWF gs Ω)
    {h : SymHole} {w : SymVal} (hhole : GenHoleWF gs h) (hw : GenValWF gs w)
    (hwrite : h.write? Ω w = some Ω') : GenStateWF gs Ω' := by
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hwrite
    cases hg : Ω.getLocal? x with
    | none => simp [hg] at hwrite
    | some slot =>
      cases slot with
      | dead _ => simp [hg] at hwrite
      | live root =>
        simp only [hg] at hwrite
        split at hwrite
        · injection hwrite with h'; subst h'
          refine ⟨fun y s hy => ?_, hwf.anonsWF, hwf.staticWF, hwf.absWF⟩
          by_cases hyx : y = x
          · subst hyx; rw [SymState.getLocal?_setLocal_self] at hy; cases hy
            exact (GenValWF_plug_iff C w).mpr ⟨hhole, hw⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact hwf.localsWF y s hy
        · cases hwrite
  | anonHole u C =>
    simp only [SymHole.write?] at hwrite
    cases hg : Ω.getAnon? u with
    | none => simp [hg] at hwrite
    | some root =>
      simp only [hg] at hwrite
      split at hwrite
      · injection hwrite with h'; subst h'
        refine ⟨hwf.localsWF, fun u' v' hu' => ?_, hwf.staticWF, hwf.absWF⟩
        by_cases huu : u' = u
        · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
          exact (GenValWF_plug_iff C w).mpr ⟨hhole, hw⟩
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
          exact hwf.anonsWF u' v' hu'
      · cases hwrite

theorem GenStateWF.pushAbs {Ω : SymState} (hwf : GenStateWF gs Ω)
    {A : RegionAbs} (hA : GenAbsWF gs A) : GenStateWF gs (Ω.pushAbs A) :=
  ⟨hwf.localsWF, hwf.anonsWF, hwf.staticWF, fun B hB => by
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
    exact hB.elim (hwf.absWF B) (fun heq => heq ▸ hA)⟩

theorem GenStateWF.storageLive {Ω : SymState} (hwf : GenStateWF gs Ω)
    (x : LocalId) {ty : SymTy} (hty : GenTyWF gs ty) : GenStateWF gs (Ω.storageLive x ty) :=
  ⟨fun y s hy => by
    by_cases hyx : y = x
    · subst hyx; simp only [SymState.storageLive_getLocal?_self, Option.some.injEq] at hy
      subst hy; exact (GenValWF.bot_iff ty).mpr hty
    · rw [SymState.storageLive_getLocal?_ne Ω ty (Ne.symm hyx)] at hy
      exact hwf.localsWF y s hy,
    hwf.anonsWF, hwf.staticWF, hwf.absWF⟩

end GenStateWFPreservation

end GenWF

/-! ## Section 5b: Mode-2 Generic Matrix Kernel-Checked Canaries (`§5.4`) -/

section Mode2Canaries

private def emptyTestCrate : Crate :=
  { crateName := "test"
    targets := []
    typeDecls := #[]
    funDecls := #[]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private abbrev cU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev cU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev cr0 : RegionVar := .free 0
private abbrev cr2 : RegionVar := .free 2
private abbrev cr3 : RegionVar := .free 3

private abbrev idGenerics : GenericParams :=
  { numRegions := 0, numTypes := 1, numConsts := 0, numTraitClauses := 0 }

private abbrev mutSigGenerics : GenericParams :=
  { numRegions := 1
    numTypes := 1
    numConsts := 0
    numTraitClauses := 0
    typesOutlive := [(.TypeVar { depth := 0, id := 0, isFree := true }, .Var { depth := 0, id := 0, isFree := true })] }

-- Canary 1: `T = &'2 mut u32`
private example :
    let τ : SymTy := .ref cr2 cU32 .Mut
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = true ∧
    mutRegionsOf τ = [cr2] ∧
    shrRegionsOf τ = [] ∧
    activeRegionsOf τ = [cr2] ∧
    isZeroHiTyLinkShape τ = false ∧
    gs.fanoutRegionsOfFree 0 [0] = [cr0, cr2] ∧
    checkValidTySubstMulti emptyTestCrate [] mutSigGenerics [(cr2, cr0)] gs [(0, 0)] = true := by
  cbv

-- Canary 2: `T = (&'2 mut u32, &'3 mut u32)`
private example :
    let τ : SymTy := .tuple [.ref cr2 cU32 .Mut, .ref cr3 cU32 .Mut]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = true ∧
    mutRegionsOf τ = [cr2, cr3] ∧
    activeRegionsOf τ = [cr2, cr3] ∧
    isZeroHiTyLinkShape τ = false ∧
    gs.fanoutRegionsOfFree 0 [0] = [cr0, cr2, cr3] ∧
    checkValidTySubstMulti emptyTestCrate [] mutSigGenerics [(cr2, cr0), (cr3, cr0)] gs [(0, 0)] = true := by
  cbv

-- Canary 3: `T = (&'2 mut u32, &'2 mut u64)` (repeated lifetime!)
private example :
    let τ : SymTy := .tuple [.ref cr2 cU32 .Mut, .ref cr2 cU64 .Mut]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = true ∧
    mutRegionsOf τ = [cr2] ∧
    activeRegionsOf τ = [cr2] ∧
    isZeroHiTyLinkShape τ = false ∧
    gs.fanoutRegionsOfFree 0 [0] = [cr0, cr2] ∧
    checkValidTySubstMulti emptyTestCrate [] mutSigGenerics [(cr2, cr0)] gs [(0, 0)] = true := by
  cbv

-- Canary 4: `T = (&'2 mut u32, &'2 u64)` (mixed mut + shared repeated lifetime!)
private example :
    let τ : SymTy := .tuple [.ref cr2 cU32 .Mut, .ref cr2 cU64 .Shared]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = true ∧
    mutRegionsOf τ = [cr2] ∧
    shrRegionsOf τ = [cr2] ∧
    activeRegionsOf τ = [cr2] ∧
    hasMutBorrowLeaf τ = true ∧
    hasShrBorrowLeaf τ = true ∧
    isZeroHiTyLinkShape τ = false ∧
    checkValidTySubstMulti emptyTestCrate [] mutSigGenerics [(cr2, cr0)] gs [(0, 0)] = true := by
  cbv

-- Canary 5: `T = (&'2 u32, &'2 u64)` (shared repeated-lifetime pair, 0-`HiTy` `.symProj` link!)
private example :
    let τ : SymTy := .tuple [.ref cr2 cU32 .Shared, .ref cr2 cU64 .Shared]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = true ∧
    mutRegionsOf τ = [] ∧
    shrRegionsOf τ = [cr2] ∧
    activeRegionsOf τ = [cr2] ∧
    isZeroHiTyLinkShape τ = true ∧
    checkValidTySubstMulti emptyTestCrate [] mutSigGenerics [(cr2, cr0)] gs [(0, 0)] = true := by
  cbv

-- Canary 6: `T = ((&'2 mut u32, &'3 mut u32), &'2 mut u64)` (3-leaf nested tuple with repeated lifetime!)
private example :
    let τ : SymTy := .tuple [.tuple [.ref cr2 cU32 .Mut, .ref cr3 cU32 .Mut], .ref cr2 cU64 .Mut]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = true ∧
    mutRegionsOf τ = [cr2, cr3] ∧
    activeRegionsOf τ = [cr2, cr3] ∧
    gs.fanoutRegionsOfFree 0 [0] = [cr0, cr2, cr3] ∧
    checkValidTySubstMulti emptyTestCrate [] mutSigGenerics [(cr2, cr0), (cr3, cr0)] gs [(0, 0)] = true := by
  cbv

-- Canary 7: `T = &'2 mut (&'3 mut u32)` (2-tier nested mutable reference via `checkValidTySubstNested2`!)
private example :
    let τ : SymTy := .ref cr2 (.ref cr3 cU32 .Mut) .Mut
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => τ }
    checkValidTyArgFlat emptyTestCrate [] 32 τ = false ∧
    checkValidTyArgNested2 emptyTestCrate [] 32 τ = true ∧
    Mode2TyArgShape.infer? emptyTestCrate [] 32 τ = some (.nested2 { ρ_out := cr2, ρ_in := cr3, innerTy := cU32 }) ∧
    checkValidTySubstNested2 emptyTestCrate [] idGenerics [(cr3, cr2)] gs = true := by
  cbv

-- Negative Canary 7b: inverted outlives `[(cr2, cr3)]` and missing outlives `[]` are rejected!
private example :
    let τ : SymTy := .ref cr2 (.ref cr3 cU32 .Mut) .Mut
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => τ }
    checkValidTySubstNested2 emptyTestCrate [] idGenerics [(cr2, cr3)] gs = false ∧
    checkValidTySubstNested2 emptyTestCrate [] idGenerics [] gs = false := by
  cbv

end Mode2Canaries

end Gen

end Aeneas.Sym
