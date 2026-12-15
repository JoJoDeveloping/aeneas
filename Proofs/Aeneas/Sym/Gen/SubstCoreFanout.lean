import Proofs.Aeneas.Sym.Gen.SyntaxAndValid

/-!
# Generic Substitution & Deduplicated Region Fan-Out Core (`Aeneas.Sym.Gen.SubstCoreFanout`)

Implements `M28` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4`, `§7.2`, `[AU-3]`) over
`Proofs.Aeneas.Sym.Gen.SyntaxAndValid`, providing the shared Mode-1/Mode-2 substitution and
deduplicated region fan-out infrastructure for `M29..M35`:

1. **`mapRegionDedup` & Region-Mask Restriction Algebra**:
   - `mapRegionDedup`, `GenSubst.mapRegionAllTyVars`, and `restrictMaskToTy` with `Nodup`,
     `.erased`-freedom, membership characterization, and Mode-1 region-free specialization.
2. **Core Value, Context, Hole, Slot, & Place Substitution**:
   - `substGSymVal` (with the Mode-2 `SymVal.mkSym` upgrade rule on `.sym`/`.symB`),
     `substGSymValCtx`, `substGSymHole`, `substGLocalSlot`, and `substGSymPlace`.
   - Structural predicate, occurrence-list, zipper-plug/extract, and `substLoan`/`substSym`/`substSymB`
     commutation laws.
3. **Projector & `RegionAbs` Fan-Out Substitution**:
   - `substGAbsProjDedup?`, `substGAbsProjDedup`, `substGRegionAbsDedup`, `restrictEntryToRegion`,
     `splitEntriesByRegion`, `splitAbsPerRegion`, and `splitRegionAbsByLeaves`.
   - Projector mask invariants (without `(τ'.allRegions).Nodup`), loan/borrow conservation, and
     duplicate-free per-region slice partitioning for repeated lifetimes (`T = (&'2 mut U, &'2 mut V)`).
4. **Whole-State Substitution (`substGSymState`) & Frame / Hole / Freshness Preservation**:
   - Lookup/update commutation, `read?_substGSymHole`/`write?_substGSymHole`, storage operations,
     and `LoanFresh`, `AnonFresh`, `AbsIdFresh`, `UniqueAbsAt`, `SymFresh`, `ValidSubstLoan` preservation.
5. **Kernel-Checked `private example` Canaries (`by cbv`)**:
   - Borrow-free `T = u64`, repeated-lifetime `T = (&'2 mut u32, &'2 mut u64)`, and
     shared-pair 0-`HiTy` `.symProj` link `T = (&'2 u32, &'2 u64)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

namespace Gen

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Internal List & `SymVal` Helpers -/

section Helpers

private theorem map_attach_eq {α β : Type} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.val) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact congrArg (g x :: ·) ih

private theorem flatMap_attach_eq {α β : Type} (xs : List α) (g : α → List β) :
    xs.attach.flatMap (fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g x ++ ·) ih

private theorem all_attach_eq {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.all (fun x => p x.val) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]
    exact congrArg (p x && ·) ih

private theorem any_attach_eq {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.any (fun x => p x.val) = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.any_cons, List.any_cons, List.any_map]
    exact congrArg (p x || ·) ih

private theorem flatMap_eq_of_mem {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem countP_map_eq {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ x ∈ xs, p (f x) = q x) :
    (xs.map f).countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.countP_cons, hpq x (.head _),
      ih (fun y hy => hpq y (.tail _ hy))]

private theorem flatMap_flatMap_assoc {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

end Helpers

/-! ## Section 1: `mapRegionDedup` & Region-Mask Restriction Algebra -/

section RegionDedupAndMask

/-- Map a region list `rs` through `gs.fanoutRegion (tyVarsOfReg r)` with order-preserving
    deduplication (and `.erased` suppression). -/
def mapRegionDedup (gs : GenSubst) (tyVarsOfReg : RegionVar → List TypeVarId)
    (rs : List RegionVar) : List RegionVar :=
  mapRegionDedupCore (fun r => gs.fanoutRegion (tyVarsOfReg r) r) rs

/-- Convenience specialization mapping `rs` across all `List.range gs.numTypes` type parameters. -/
def GenSubst.mapRegionAllTyVars (gs : GenSubst) (rs : List RegionVar) : List RegionVar :=
  mapRegionDedup gs (fun _ => List.range gs.numTypes) rs

/-- Restrict a region mask `R` to the active non-`.erased` regions occurring in `τ`. -/
def restrictMaskToTy (R : List RegionVar) (τ : SymTy) : List RegionVar :=
  R.filter (fun ρ => (activeRegionsOf τ).contains ρ)

@[simp] theorem mapRegionDedup_nil (gs : GenSubst) (tyVarsOfReg : RegionVar → List TypeVarId) :
    mapRegionDedup gs tyVarsOfReg [] = [] := rfl

theorem mapRegionDedup_nodup (gs : GenSubst) (tyVarsOfReg : RegionVar → List TypeVarId)
    (rs : List RegionVar) : (mapRegionDedup gs tyVarsOfReg rs).Nodup :=
  mapRegionDedupCore_nodup _ _

@[simp] theorem mem_mapRegionDedup_iff (gs : GenSubst)
    (tyVarsOfReg : RegionVar → List TypeVarId) (rs : List RegionVar) (ρ : RegionVar) :
    ρ ∈ mapRegionDedup gs tyVarsOfReg rs ↔
      ∃ r ∈ rs, ρ ∈ gs.fanoutRegion (tyVarsOfReg r) r :=
  mem_mapRegionDedupCore_iff _ rs ρ

theorem mapRegionDedup_eq_nil_iff (gs : GenSubst) (tyVarsOfReg : RegionVar → List TypeVarId)
    (rs : List RegionVar) :
    mapRegionDedup gs tyVarsOfReg rs = [] ↔
      ∀ r ∈ rs, gs.fanoutRegion (tyVarsOfReg r) r = [] :=
  mapRegionDedupCore_eq_nil_iff _ rs

theorem mapRegionDedup_subset_of_subset (gs : GenSubst)
    (tyVarsOfReg₁ tyVarsOfReg₂ : RegionVar → List TypeVarId)
    (hsub : ∀ r, ∀ vid ∈ tyVarsOfReg₁ r, vid ∈ tyVarsOfReg₂ r)
    (rs₁ rs₂ : List RegionVar) (hrs : ∀ r ∈ rs₁, r ∈ rs₂) :
    ∀ ρ ∈ mapRegionDedup gs tyVarsOfReg₁ rs₁, ρ ∈ mapRegionDedup gs tyVarsOfReg₂ rs₂ := by
  intro ρ hρ
  rw [mem_mapRegionDedup_iff] at hρ ⊢
  obtain ⟨r, hr, hfan⟩ := hρ
  refine ⟨r, hrs r hr, ?_⟩
  cases r with
  | free rid =>
    simp only [GenSubst.fanoutRegion] at hfan ⊢
    by_cases hlt : rid < gs.numRegions
    · simp only [hlt, ↓reduceIte, GenSubst.fanoutRegionsOfFree, GenSubst.fanoutRegionsOfBase,
        mem_dedupRegions_iff, List.mem_cons, List.mem_flatMap] at hfan ⊢
      exact hfan.imp id (fun ⟨vid, hv, ha⟩ => ⟨vid, hsub (.free rid) vid hv, ha⟩)
    · simp only [hlt, ↓reduceIte] at hfan ⊢; exact hfan
  | bound d rid =>
    cases d with
    | zero =>
      simp only [GenSubst.fanoutRegion] at hfan ⊢
      by_cases hlt : rid < gs.numRegions
      · simp only [hlt, ↓reduceIte, GenSubst.fanoutRegionsOfFree, GenSubst.fanoutRegionsOfBase,
          mem_dedupRegions_iff, List.mem_cons, List.mem_flatMap] at hfan ⊢
        exact hfan.imp id (fun ⟨vid, hv, ha⟩ => ⟨vid, hsub (.bound 0 rid) vid hv, ha⟩)
      · simp only [hlt, ↓reduceIte] at hfan ⊢; exact hfan
    | succ d' => exact hfan
  | body bid =>
    simp only [GenSubst.fanoutRegion, GenSubst.fanoutRegionsOfBase, mem_dedupRegions_iff,
      List.mem_cons, List.mem_flatMap] at hfan ⊢
    exact hfan.imp id (fun ⟨vid, hv, ha⟩ => ⟨vid, hsub (.body bid) vid hv, ha⟩)
  | erased => exact hfan

theorem erased_not_mem_fanoutRegion {gs : GenSubst}
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    (tvs : List TypeVarId) (r : RegionVar) :
    .erased ∉ gs.fanoutRegion tvs r := by
  cases r with
  | free rid =>
    simp only [GenSubst.fanoutRegion]
    by_cases hlt : rid < gs.numRegions
    · simp only [hlt, ↓reduceIte]; exact gs.erased_not_mem_fanoutRegionsOfFree (hreg rid hlt) tvs
    · simp [hlt]
  | bound d rid =>
    cases d with
    | zero =>
      simp only [GenSubst.fanoutRegion]
      by_cases hlt : rid < gs.numRegions
      · simp only [hlt, ↓reduceIte]; exact gs.erased_not_mem_fanoutRegionsOfFree (hreg rid hlt) tvs
      · simp [hlt]
    | succ d' => simp [GenSubst.fanoutRegion]
  | body bid =>
    simp only [GenSubst.fanoutRegion]
    exact gs.erased_not_mem_fanoutRegionsOfBase (by intro h; cases h) tvs
  | erased => simp [GenSubst.fanoutRegion]

theorem erased_not_mem_mapRegionDedup {gs : GenSubst}
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    (tyVarsOfReg : RegionVar → List TypeVarId) (rs : List RegionVar) :
    .erased ∉ mapRegionDedup gs tyVarsOfReg rs := by
  intro hm
  obtain ⟨r, _, hfan⟩ := (mem_mapRegionDedup_iff gs tyVarsOfReg rs .erased).mp hm
  exact erased_not_mem_fanoutRegion hreg (tyVarsOfReg r) r hfan

theorem erased_not_mem_mapRegionDedup_of_valid {tyArgOk : SymTy → Prop} {krate : Crate}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstCore tyArgOk krate generics callerOutlives gs carrierPairs)
    (hnum : generics.numRegions = gs.numRegions)
    (tyVarsOfReg : RegionVar → List TypeVarId) (rs : List RegionVar) :
    .erased ∉ mapRegionDedup gs tyVarsOfReg rs :=
  erased_not_mem_mapRegionDedup (fun rid hrid => (hv.2.2.2.1 rid (hnum ▸ hrid)).1) tyVarsOfReg rs

theorem GenSubst.mapRegionAllTyVars_nodup (gs : GenSubst) (rs : List RegionVar) :
    (gs.mapRegionAllTyVars rs).Nodup :=
  mapRegionDedup_nodup gs _ rs

@[simp] theorem GenSubst.mem_mapRegionAllTyVars_iff (gs : GenSubst) (rs : List RegionVar)
    (ρ : RegionVar) :
    ρ ∈ gs.mapRegionAllTyVars rs ↔
      ∃ r ∈ rs, ρ ∈ gs.fanoutRegion (List.range gs.numTypes) r :=
  mem_mapRegionDedup_iff gs _ rs ρ

theorem GenSubst.erased_not_mem_mapRegionAllTyVars {gs : GenSubst}
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased) (rs : List RegionVar) :
    .erased ∉ gs.mapRegionAllTyVars rs :=
  erased_not_mem_mapRegionDedup hreg _ rs

@[simp] theorem restrictMaskToTy_nil (τ : SymTy) : restrictMaskToTy [] τ = [] := rfl

theorem restrictMaskToTy_nodup {R : List RegionVar} (hR : R.Nodup) (τ : SymTy) :
    (restrictMaskToTy R τ).Nodup :=
  hR.filter _

@[simp] theorem mem_restrictMaskToTy_iff (R : List RegionVar) (τ : SymTy) (ρ : RegionVar) :
    ρ ∈ restrictMaskToTy R τ ↔ ρ ∈ R ∧ ρ ∈ activeRegionsOf τ := by
  simp [restrictMaskToTy, List.mem_filter]

theorem erased_not_mem_restrictMaskToTy (R : List RegionVar) (τ : SymTy) :
    .erased ∉ restrictMaskToTy R τ := by
  intro hmem
  exact erased_not_mem_activeRegionsOf τ ((mem_restrictMaskToTy_iff R τ .erased).mp hmem).2

theorem restrictMaskToTy_subset_left {R : List RegionVar} {τ : SymTy} {ρ : RegionVar}
    (h : ρ ∈ restrictMaskToTy R τ) : ρ ∈ R :=
  ((mem_restrictMaskToTy_iff R τ ρ).mp h).1

theorem restrictMaskToTy_subset_right {R : List RegionVar} {τ : SymTy} {ρ : RegionVar}
    (h : ρ ∈ restrictMaskToTy R τ) : ρ ∈ activeRegionsOf τ :=
  ((mem_restrictMaskToTy_iff R τ ρ).mp h).2

theorem restrictMaskToTy_isEmpty_iff (R : List RegionVar) (τ : SymTy) :
    (restrictMaskToTy R τ).isEmpty = true ↔ ∀ ρ ∈ R, ρ ∉ activeRegionsOf τ := by
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_restrictMaskToTy_iff, not_and]

theorem restrictMaskToTy_eq_nil_of_hasNoRegions (R : List RegionVar) {τ : SymTy}
    (h : τ.hasNoRegions = true) : restrictMaskToTy R τ = [] := by
  rw [← List.isEmpty_iff, restrictMaskToTy_isEmpty_iff]
  intro ρ _ hm
  rw [hasNoRegions_imp_activeRegionsOf_nil h] at hm
  cases hm

theorem restrictMaskToTy_dedup_mapRegionDedup_nodup (gs : GenSubst)
    (tyVarsOfReg : RegionVar → List TypeVarId) (rs : List RegionVar) (τ : SymTy) :
    (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg rs) τ).Nodup :=
  restrictMaskToTy_nodup (mapRegionDedup_nodup gs tyVarsOfReg rs) τ

/-! ### Mode-1 Region-Free Specialization & `substSymTy` Preservation -/

theorem GenSubst.fanoutRegionsOfBase_eq_singleton_of_regFree (gs : GenSubst) (base : RegionVar)
    {tvs : List TypeVarId} (hfree : ∀ vid ∈ tvs, activeRegionsOf (gs.tySubst vid) = []) :
    gs.fanoutRegionsOfBase base tvs = [base] := by
  simp [GenSubst.fanoutRegionsOfBase, List.flatMap_eq_nil_iff.mpr hfree, dedupRegions, dedupRegionsAux]

theorem GenSubst.fanoutRegionsOfFree_eq_singleton_of_regFree (gs : GenSubst) (rid : Nat)
    {tvs : List TypeVarId} (hfree : ∀ vid ∈ tvs, activeRegionsOf (gs.tySubst vid) = []) :
    gs.fanoutRegionsOfFree rid tvs = [gs.regSubst rid] :=
  gs.fanoutRegionsOfBase_eq_singleton_of_regFree (gs.regSubst rid) hfree

theorem GenSubst.fanoutRegionsOfFree_mode1 (gs : GenSubst) (rid : Nat) (tvs : List TypeVarId)
    (hfree : ∀ vid < gs.numTypes, activeRegionsOf (gs.tySubst vid) = [])
    (hbnd : ∀ vid ∈ tvs, vid < gs.numTypes) :
    gs.fanoutRegionsOfFree rid tvs = [gs.regSubst rid] :=
  gs.fanoutRegionsOfFree_eq_singleton_of_regFree rid (fun vid hv => hfree vid (hbnd vid hv))

theorem GenSubst.fanoutRegion_mode1 (gs : GenSubst) (tvs : List TypeVarId)
    (hfree : ∀ vid < gs.numTypes, activeRegionsOf (gs.tySubst vid) = [])
    (hbnd : ∀ vid ∈ tvs, vid < gs.numTypes) (r : RegionVar) :
    gs.fanoutRegion tvs r = if r == .erased then [] else [gs.mapRegionSingle r] := by
  cases r with
  | free rid =>
    dsimp only [GenSubst.fanoutRegion, GenSubst.mapRegionSingle]
    have hne : (RegionVar.free rid == .erased) = false := rfl
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    split; exact gs.fanoutRegionsOfFree_mode1 rid tvs hfree hbnd; rfl
  | bound d rid =>
    cases d with
    | zero =>
      dsimp only [GenSubst.fanoutRegion, GenSubst.mapRegionSingle]
      have hne : (RegionVar.bound 0 rid == .erased) = false := rfl
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      split; exact gs.fanoutRegionsOfFree_mode1 rid tvs hfree hbnd; rfl
    | succ d' => rfl
  | body bid =>
    have hne : (RegionVar.body bid == .erased) = false := rfl
    simp only [GenSubst.fanoutRegion, GenSubst.mapRegionSingle, hne, Bool.false_eq_true, ↓reduceIte]
    exact gs.fanoutRegionsOfBase_eq_singleton_of_regFree _ (fun vid hv => hfree vid (hbnd vid hv))
  | erased => rfl

theorem mapRegionDedup_mode1 (gs : GenSubst) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hfree : ∀ vid < gs.numTypes, activeRegionsOf (gs.tySubst vid) = [])
    (hbnd : ∀ r, ∀ vid ∈ tyVarsOfReg r, vid < gs.numTypes) (rs : List RegionVar) :
    mapRegionDedup gs tyVarsOfReg rs =
      dedupRegions ((rs.filter (· != .erased)).map gs.mapRegionSingle) := by
  simp only [mapRegionDedup, mapRegionDedupCore]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filter_cons, gs.fanoutRegion_mode1 (tyVarsOfReg r) hfree (hbnd r)]
    cases r with
    | erased => simp [ih]
    | free _ | bound _ _ | body _ => simp [ih]

/-! ### `SymTy` / `SymTraitRef` `hasBorrows` & `hasMutBorrow` Preservation Under `substSymTy` -/

mutual
  theorem SymTraitRef.hasBorrows_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).hasBorrows = tr.hasBorrows := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.hasBorrows]
    | parentClause b _ | itemClause b _ _ =>
      subst htr
      simpa [SymTraitRef.substRegion, SymTraitRef.hasBorrows] using
        SymTraitRef.hasBorrows_substRegion f b
    | traitImpl id rs ts cs trs =>
      subst htr
      apply Bool.eq_iff_iff.mpr
      simp only [SymTraitRef.substRegion, SymTraitRef.hasBorrows, Bool.or_eq_true,
        List.isEmpty_map, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
        List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ((h | ⟨_, ⟨t, ht, rfl⟩, hb⟩) | ⟨_, ⟨r, hr, rfl⟩, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          exact Or.inl (Or.inr ⟨t, ht, (SymTy.hasBorrows_substRegion f t) ▸ hb⟩)
        · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          exact Or.inr ⟨r, hr, (SymTraitRef.hasBorrows_substRegion f r) ▸ hb⟩
      · rintro ((h | ⟨t, ht, hb⟩) | ⟨r, hr, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          exact Or.inl (Or.inr ⟨_, ⟨t, ht, rfl⟩, (SymTy.hasBorrows_substRegion f t).trans hb⟩)
        · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          exact Or.inr ⟨_, ⟨r, hr, rfl⟩, (SymTraitRef.hasBorrows_substRegion f r).trans hb⟩
    | builtinOrAuto tid assocTys =>
      subst htr
      apply Bool.eq_iff_iff.mpr
      simp only [SymTraitRef.substRegion, SymTraitRef.hasBorrows, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists, List.mem_map, Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, _, ⟨a₀, t₀, hm, heq⟩, hb⟩; cases heq
        have : sizeOf t₀ < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        exact ⟨a, t₀, hm, (SymTy.hasBorrows_substRegion f t₀) ▸ hb⟩
      · rintro ⟨a, t₀, hm, hb⟩
        have : sizeOf t₀ < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        exact ⟨a, t₀.substRegion f, ⟨a, t₀, hm, rfl⟩, (SymTy.hasBorrows_substRegion f t₀).trans hb⟩
  termination_by sizeOf tr

  theorem SymTy.hasBorrows_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).hasBorrows = t.hasBorrows := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
      simp [SymTy.substRegion, SymTy.hasBorrows]
    | array e _ | slice e | box e | pattern e _ =>
      subst ht
      simpa [SymTy.substRegion, SymTy.hasBorrows] using SymTy.hasBorrows_substRegion f e
    | ref _ _ _ => simp [SymTy.substRegion, SymTy.hasBorrows]
    | tuple elems =>
      subst ht
      apply Bool.eq_iff_iff.mpr
      simp only [SymTy.substRegion, SymTy.hasBorrows, List.any_eq_true, List.mem_attach,
        true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, hb⟩
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        exact ⟨e, he, (SymTy.hasBorrows_substRegion f e) ▸ hb⟩
      · rintro ⟨e, he, hb⟩
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        exact ⟨_, ⟨e, he, rfl⟩, (SymTy.hasBorrows_substRegion f e).trans hb⟩
    | adt id rs ts cs trs =>
      subst ht
      apply Bool.eq_iff_iff.mpr
      simp only [SymTy.substRegion, SymTy.hasBorrows, Bool.or_eq_true, List.isEmpty_map,
        List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ((h | ⟨_, ⟨e, he, rfl⟩, hb⟩) | ⟨_, ⟨r, hr, rfl⟩, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          exact Or.inl (Or.inr ⟨e, he, (SymTy.hasBorrows_substRegion f e) ▸ hb⟩)
        · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          exact Or.inr ⟨r, hr, (SymTraitRef.hasBorrows_substRegion f r) ▸ hb⟩
      · rintro ((h | ⟨e, he, hb⟩) | ⟨r, hr, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          exact Or.inl (Or.inr ⟨_, ⟨e, he, rfl⟩, (SymTy.hasBorrows_substRegion f e).trans hb⟩)
        · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          exact Or.inr ⟨_, ⟨r, hr, rfl⟩, (SymTraitRef.hasBorrows_substRegion f r).trans hb⟩
    | traitType tr _ =>
      subst ht
      simpa [SymTy.substRegion, SymTy.hasBorrows] using SymTraitRef.hasBorrows_substRegion f tr
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.hasBorrows_substGenerics (regArgs : List RegionVar) (tyArgs : List SymTy)
      (trArgs : List SymTraitRef) (tr : SymTraitRef) (hb : tr.hasBorrows = true) :
      (tr.substGenerics regArgs tyArgs trArgs).hasBorrows = true := by
    cases htr : tr with
    | clause _ | selfId => subst htr; simp [SymTraitRef.hasBorrows] at hb
    | parentClause b _ | itemClause b _ _ =>
      subst htr
      simpa [SymTraitRef.substGenerics, SymTraitRef.hasBorrows] using
        SymTraitRef.hasBorrows_substGenerics regArgs tyArgs trArgs b
          (by simpa [SymTraitRef.hasBorrows] using hb)
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.hasBorrows, Bool.or_eq_true, List.any_eq_true, List.mem_attach,
        true_and, Subtype.exists] at hb
      simp only [SymTraitRef.substGenerics, SymTraitRef.hasBorrows, Bool.or_eq_true,
        List.isEmpty_map, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      rcases hb with (h | ⟨t, ht, hbt⟩) | ⟨r, hr, hbr⟩
      · exact Or.inl (Or.inl h)
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact Or.inl (Or.inr ⟨_, ⟨t, ht, rfl⟩, SymTy.hasBorrows_substGenerics regArgs tyArgs trArgs t hbt⟩)
      · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact Or.inr ⟨_, ⟨r, hr, rfl⟩, SymTraitRef.hasBorrows_substGenerics regArgs tyArgs trArgs r hbr⟩
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.hasBorrows, List.any_eq_true, List.mem_attach, true_and,
        Subtype.exists] at hb
      simp only [SymTraitRef.substGenerics, SymTraitRef.hasBorrows, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists, List.mem_map]
      obtain ⟨⟨a, t⟩, ht, hbt⟩ := hb
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact ⟨(a, t.substGenerics regArgs tyArgs trArgs), ⟨⟨a, t⟩, ht, rfl⟩,
        SymTy.hasBorrows_substGenerics regArgs tyArgs trArgs t hbt⟩
  termination_by sizeOf tr

  theorem SymTy.hasBorrows_substGenerics (regArgs : List RegionVar) (tyArgs : List SymTy)
      (trArgs : List SymTraitRef) (t : SymTy) (hb : t.hasBorrows = true) :
      (t.substGenerics regArgs tyArgs trArgs).hasBorrows = true := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
      subst ht; simp [SymTy.hasBorrows] at hb
    | array e _ | slice e | box e | pattern e _ =>
      subst ht
      simpa [SymTy.substGenerics, SymTy.hasBorrows] using
        SymTy.hasBorrows_substGenerics regArgs tyArgs trArgs e (by simpa [SymTy.hasBorrows] using hb)
    | ref _ _ _ => simp [SymTy.substGenerics, SymTy.hasBorrows]
    | tuple elems =>
      subst ht
      simp only [SymTy.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hb
      simp only [SymTy.substGenerics, SymTy.hasBorrows, List.any_eq_true, List.mem_attach,
        true_and, Subtype.exists, List.mem_map]
      obtain ⟨e, he, hbe⟩ := hb
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact ⟨_, ⟨e, he, rfl⟩, SymTy.hasBorrows_substGenerics regArgs tyArgs trArgs e hbe⟩
    | adt id rs ts cs trs =>
      subst ht
      simp only [SymTy.hasBorrows, Bool.or_eq_true, List.any_eq_true, List.mem_attach,
        true_and, Subtype.exists] at hb
      simp only [SymTy.substGenerics, SymTy.hasBorrows, Bool.or_eq_true, List.isEmpty_map,
        List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      rcases hb with (h | ⟨e, he, hbe⟩) | ⟨r, hr, hbr⟩
      · exact Or.inl (Or.inl h)
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact Or.inl (Or.inr ⟨_, ⟨e, he, rfl⟩, SymTy.hasBorrows_substGenerics regArgs tyArgs trArgs e hbe⟩)
      · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact Or.inr ⟨_, ⟨r, hr, rfl⟩, SymTraitRef.hasBorrows_substGenerics regArgs tyArgs trArgs r hbr⟩
    | traitType tr _ =>
      subst ht
      simpa [SymTy.substGenerics, SymTy.hasBorrows] using
        SymTraitRef.hasBorrows_substGenerics regArgs tyArgs trArgs tr
          (by simpa [SymTy.hasBorrows] using hb)
  termination_by sizeOf t
end

theorem GenSubst.hasBorrows_substSymTy (gs : GenSubst) (ntc : Nat) {τ : SymTy}
    (hb : τ.hasBorrows = true) : (gs.substSymTy ntc τ).hasBorrows = true := by
  unfold GenSubst.substSymTy
  exact SymTy.hasBorrows_substGenerics _ _ _ _ ((SymTy.hasBorrows_substRegion _ τ).trans hb)

private def coreSubstRegArg (regArgs : List RegionVar) : RegionVar → RegionVar
  | .free id => (regArgs[id]?).getD (.free id)
  | .bound 0 id => (regArgs[id]?).getD (.bound 0 id)
  | r => r

private def CoreRegIn (f : RegionVar → RegionVar) (regArgs : List RegionVar) (tyArgs : List SymTy)
    (trArgs : List SymTraitRef) (regs : List RegionVar) (tvs : List TypeVarId) (tcs : List TraitClauseId) (ρ : RegionVar) : Prop :=
  (∃ r ∈ regs, ρ = coreSubstRegArg regArgs (f r)) ∨ (∃ vid ∈ tvs, ∃ u, tyArgs[vid]? = some u ∧ ρ ∈ u.allRegions) ∨
  (∃ cid ∈ tcs, ∃ tr', trArgs[cid]? = some tr' ∧ ρ ∈ tr'.allRegions)

private theorem CoreRegIn.mono {f : RegionVar → RegionVar} {regArgs : List RegionVar} {tyArgs : List SymTy}
    {trArgs : List SymTraitRef} {r₁ r₂ : List RegionVar} {t₁ t₂ : List TypeVarId} {c₁ c₂ : List TraitClauseId} {ρ : RegionVar}
    (hr : ∀ r ∈ r₁, r ∈ r₂) (ht : ∀ v ∈ t₁, v ∈ t₂) (hc : ∀ c ∈ c₁, c ∈ c₂) (h : CoreRegIn f regArgs tyArgs trArgs r₁ t₁ c₁ ρ) :
    CoreRegIn f regArgs tyArgs trArgs r₂ t₂ c₂ ρ :=
  h.elim (fun ⟨r, h, e⟩ => Or.inl ⟨r, hr r h, e⟩) (fun h' => Or.inr (h'.elim (fun ⟨v, h, u⟩ => Or.inl ⟨v, ht v h, u⟩) (fun ⟨c, h, tr'⟩ => Or.inr ⟨c, hc c h, tr'⟩)))

private theorem flatMap_attach_snd_core {α β γ : Type} (xs : List (α × β)) (g : β → List γ) :
    xs.attach.flatMap (fun p => g p.val.2) = xs.flatMap (fun p => g p.2) := by
  induction xs with | nil => rfl | cons p xs ih => rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g p.2 ++ ·) ih

mutual
  private theorem core_allRegions_tr (f : RegionVar → RegionVar) (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef) (tr : SymTraitRef) :
      ∀ ρ ∈ ((tr.substRegion f).substGenerics regArgs tyArgs trArgs).allRegions,
        CoreRegIn f regArgs tyArgs trArgs tr.allRegions tr.allTypeVars tr.allTraitClauses ρ := by
    cases tr with
    | clause cid => intro ρ hρ; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics] at hρ; cases hget : trArgs[cid]? with | none => simp [hget, SymTraitRef.allRegions] at hρ | some tr' => rw [hget] at hρ; exact Or.inr (Or.inr ⟨cid, by simp [SymTraitRef.allTraitClauses], _, hget, hρ⟩)
    | selfId => simp [SymTraitRef.substRegion, SymTraitRef.substGenerics, SymTraitRef.allRegions]
    | parentClause b _ | itemClause b _ _ => intro ρ hρ; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics, SymTraitRef.allRegions] at hρ; exact (core_allRegions_tr f regArgs tyArgs trArgs b ρ hρ).mono (by simp [SymTraitRef.allRegions]) (by simp [SymTraitRef.allTypeVars]) (by simp [SymTraitRef.allTraitClauses])
    | traitImpl id rs ts cs trs =>
      intro ρ hρ; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics, SymTraitRef.allRegions, flatMap_attach_eq, map_attach_eq, List.mem_append, List.mem_map, List.mem_flatMap] at hρ
      rcases hρ with (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hρt⟩) | ⟨_, ⟨_, ⟨r', hr', rfl⟩, rfl⟩, hρr⟩
      · exact Or.inl ⟨r, by simp [SymTraitRef.allRegions, hr], by cases f r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
      · exact have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          (core_allRegions_ty f regArgs tyArgs trArgs t ρ hρt).mono (fun _ h => by simp [SymTraitRef.allRegions]; exact Or.inr (Or.inl ⟨t, ht, h⟩)) (fun _ h => by simp [SymTraitRef.allTypeVars]; exact Or.inl ⟨t, ht, h⟩) (fun _ h => by simp [SymTraitRef.allTraitClauses]; exact Or.inl ⟨t, ht, h⟩)
      · exact have : sizeOf r' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr'
          (core_allRegions_tr f regArgs tyArgs trArgs r' ρ hρr).mono (fun _ h => by simp [SymTraitRef.allRegions]; exact Or.inr (Or.inr ⟨r', hr', h⟩)) (fun _ h => by simp [SymTraitRef.allTypeVars]; exact Or.inr ⟨r', hr', h⟩) (fun _ h => by simp [SymTraitRef.allTraitClauses]; exact Or.inr ⟨r', hr', h⟩)
    | builtinOrAuto tid assocTys =>
      intro ρ hρ; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics, SymTraitRef.allRegions, flatMap_attach_snd_core, List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hρ
      obtain ⟨_, ⟨_, ⟨⟨aid, t⟩, ht, rfl⟩, rfl⟩, hρt⟩ := hρ
      exact have : sizeOf t < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        (core_allRegions_ty f regArgs tyArgs trArgs t ρ hρt).mono (fun _ h => by simp only [SymTraitRef.allRegions, flatMap_attach_snd_core, List.mem_flatMap]; exact ⟨(aid, t), ht, h⟩) (fun _ h => by simp only [SymTraitRef.allTypeVars, flatMap_attach_snd_core, List.mem_flatMap]; exact ⟨(aid, t), ht, h⟩) (fun _ h => by simp only [SymTraitRef.allTraitClauses, flatMap_attach_snd_core, List.mem_flatMap]; exact ⟨(aid, t), ht, h⟩)
  termination_by sizeOf tr

  private theorem core_allRegions_ty (f : RegionVar → RegionVar) (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef) (t : SymTy) :
      ∀ ρ ∈ ((t.substRegion f).substGenerics regArgs tyArgs trArgs).allRegions,
        CoreRegIn f regArgs tyArgs trArgs t.allRegions t.allTypeVars t.allTraitClauses ρ := by
    cases t with
    | scalar _ | never => simp [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions]
    | typeVar vid => intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics] at hρ; cases hget : tyArgs[vid]? with | none => simp [hget, SymTy.allRegions] at hρ | some u => rw [hget] at hρ; exact Or.inr (Or.inl ⟨vid, by simp [SymTy.allTypeVars], _, hget, hρ⟩)
    | tuple elems =>
      intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions, flatMap_attach_eq, map_attach_eq, List.mem_flatMap, List.mem_map] at hρ
      obtain ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hρe⟩ := hρ; exact have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        (core_allRegions_ty f regArgs tyArgs trArgs e ρ hρe).mono (fun _ h => by simp [SymTy.allRegions]; exact ⟨e, he, h⟩) (fun _ h => by simp [SymTy.allTypeVars]; exact ⟨e, he, h⟩) (fun _ h => by simp [SymTy.allTraitClauses]; exact ⟨e, he, h⟩)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ => intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions] at hρ; exact (core_allRegions_ty f regArgs tyArgs trArgs e ρ hρ).mono (by simp [SymTy.allRegions]) (by simp [SymTy.allTypeVars]) (by simp [SymTy.allTraitClauses])
    | ref ρ₀ inner _ =>
      intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions, List.mem_cons] at hρ
      rcases hρ with rfl | hρi
      · exact Or.inl ⟨ρ₀, by simp [SymTy.allRegions], by cases f ρ₀ with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
      · exact (core_allRegions_ty f regArgs tyArgs trArgs inner ρ hρi).mono (fun _ h => by simp [SymTy.allRegions, h]) (by simp [SymTy.allTypeVars]) (by simp [SymTy.allTraitClauses])
    | fnDef fp rs =>
      intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions, List.mem_map] at hρ
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hρ
      exact Or.inl ⟨r, by simpa [SymTy.allRegions] using hr, by cases f r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
    | fnPtr inputs output =>
      intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions, flatMap_attach_eq, map_attach_eq, List.mem_append, List.mem_flatMap, List.mem_map] at hρ
      rcases hρ with ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hρe⟩ | hρo
      · exact have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
          (core_allRegions_ty f regArgs tyArgs trArgs e ρ hρe).mono (fun _ h => by simp [SymTy.allRegions]; exact Or.inl ⟨e, he, h⟩) (fun _ h => by simp [SymTy.allTypeVars]; exact Or.inl ⟨e, he, h⟩) (fun _ h => by simp [SymTy.allTraitClauses]; exact Or.inl ⟨e, he, h⟩)
      · exact (core_allRegions_ty f regArgs tyArgs trArgs output ρ hρo).mono (fun _ h => by simp [SymTy.allRegions]; exact Or.inr h) (fun _ h => by simp [SymTy.allTypeVars]; exact Or.inr h) (fun _ h => by simp [SymTy.allTraitClauses]; exact Or.inr h)
    | adt id rs ts cs trs =>
      intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions, flatMap_attach_eq, map_attach_eq, List.mem_append, List.mem_map, List.mem_flatMap] at hρ
      rcases hρ with (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hρe⟩) | ⟨_, ⟨_, ⟨tr, htr, rfl⟩, rfl⟩, hρtr⟩
      · exact Or.inl ⟨r, by simp [SymTy.allRegions, hr], by cases f r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl⟩
      · exact have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          (core_allRegions_ty f regArgs tyArgs trArgs e ρ hρe).mono (fun _ h => by simp [SymTy.allRegions]; exact Or.inr (Or.inl ⟨e, he, h⟩)) (fun _ h => by simp [SymTy.allTypeVars]; exact Or.inl ⟨e, he, h⟩) (fun _ h => by simp [SymTy.allTraitClauses]; exact Or.inl ⟨e, he, h⟩)
      · exact have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
          (core_allRegions_tr f regArgs tyArgs trArgs tr ρ hρtr).mono (fun _ h => by simp [SymTy.allRegions]; exact Or.inr (Or.inr ⟨tr, htr, h⟩)) (fun _ h => by simp [SymTy.allTypeVars]; exact Or.inr ⟨tr, htr, h⟩) (fun _ h => by simp [SymTy.allTraitClauses]; exact Or.inr ⟨tr, htr, h⟩)
    | traitType tr _ =>
      intro ρ hρ; simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.allRegions] at hρ
      exact (core_allRegions_tr f regArgs tyArgs trArgs tr ρ hρ).mono (by simp [SymTy.allRegions]) (by simp [SymTy.allTypeVars]) (by simp [SymTy.allTraitClauses])
  termination_by sizeOf t
end

theorem activeRegionsOf_substSymTy_subset (gs : GenSubst) (ntc : Nat) (τ : SymTy) :
    ∀ ρ ∈ activeRegionsOf (gs.substSymTy ntc τ),
      (∃ r ∈ activeRegionsOf τ, ρ = gs.mapRegionSingle r) ∨
      (∃ vid ∈ τ.allTypeVars, vid < gs.numTypes ∧ ρ ∈ activeRegionsOf (gs.tySubst vid)) ∨
      (∃ cid ∈ τ.allTraitClauses, cid < ntc ∧ ρ ∈ (gs.traitSubst cid).allRegions ∧ ρ ≠ .erased) := by
  intro ρ hρ; simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hρ
  rcases hρ with ⟨hmem, hne⟩
  rcases core_allRegions_ty gs.substBodyRegion gs.regArgs gs.tyArgs (gs.trArgs ntc) τ ρ hmem with ⟨r, hr, rfl⟩ | ⟨vid, hvid, u, hget, hu⟩ | ⟨cid, hcid, tr', hget, htr'⟩
  · have hrne : r ≠ .erased := fun heq => hne (by subst heq; rfl)
    refine Or.inl ⟨r, by simp [activeRegionsOf, hr, hrne], ?_⟩
    cases r with | free id => by_cases hlt : id < gs.numRegions <;> simp [GenSubst.substBodyRegion, coreSubstRegArg, GenSubst.mapRegionSingle, GenSubst.regArgs, hlt] | bound d id => (cases d with | zero => by_cases hlt : id < gs.numRegions <;> simp [GenSubst.substBodyRegion, coreSubstRegArg, GenSubst.mapRegionSingle, GenSubst.regArgs, hlt] | succ _ => rfl) | body _ | erased => rfl
  · by_cases hlt : vid < gs.numTypes <;> first | (simp only [GenSubst.tyArgs, List.getElem?_map, List.getElem?_range, hlt, Option.map_some, Option.some.injEq] at hget; subst hget; exact Or.inr (Or.inl ⟨vid, hvid, hlt, by simp [activeRegionsOf, hu, hne]⟩)) | simp [GenSubst.tyArgs, hlt] at hget
  · by_cases hlt : cid < ntc <;> first | (simp only [GenSubst.trArgs, List.getElem?_map, List.getElem?_range, hlt, Option.map_some, Option.some.injEq] at hget; subst hget; exact Or.inr (Or.inr ⟨cid, hcid, hlt, htr', hne⟩)) | simp [GenSubst.trArgs, hlt] at hget

end RegionDedupAndMask

/-! ## Section 2: Core Value, Context, Hole, Slot, & Place Substitution -/

section CoreSubst

/-- Generic substitution on `SymVal`.
    Critical Mode-2 rule: on `.sym σ τ` and `.symB σ τ`, substitutes `τ' := gs.substSymTy ntc τ`
    and emits `SymVal.mkSym σ τ'` (upgrading `.sym σ (.typeVar vid)` to `.symB σ τ'` whenever
    `τ'.hasBorrows = true`, and keeping `.sym σ τ'` when `τ'.hasBorrows = false`). -/
def substGSymVal (gs : GenSubst) (numTraitClauses : Nat := 0) : SymVal → SymVal
  | .bool b => .bool b
  | .int it n => .int it n
  | .char c => .char c
  | .fnDef fp => .fnDef fp
  | .tuple fs =>
    .tuple (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      substGSymVal gs numTraitClauses f)
  | .variant tyId vid disc fs =>
    .variant tyId vid disc (fs.attach.map fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      substGSymVal gs numTraitClauses f)
  | .array elemTy es =>
    .array (gs.substSymTy numTraitClauses elemTy) (es.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      substGSymVal gs numTraitClauses e)
  | .slice elemTy es =>
    .slice (gs.substSymTy numTraitClauses elemTy) (es.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      substGSymVal gs numTraitClauses e)
  | .box inner => .box (substGSymVal gs numTraitClauses inner)
  | .boxDerefPtr p ty => .boxDerefPtr p (gs.substSymTy numTraitClauses ty)
  | .bot ty => .bot (gs.substSymTy numTraitClauses ty)
  | .loanMut ℓ ty => .loanMut ℓ (gs.substSymTy numTraitClauses ty)
  | .borrowMut ℓ inner => .borrowMut ℓ (substGSymVal gs numTraitClauses inner)
  | .loanShr ℓ snap => .loanShr ℓ (substGSymVal gs numTraitClauses snap)
  | .borrowShr ℓ ty => .borrowShr ℓ (gs.substSymTy numTraitClauses ty)
  | .borrowRes ℓ ty => .borrowRes ℓ (gs.substSymTy numTraitClauses ty)
  | .borrowFake ty => .borrowFake (gs.substSymTy numTraitClauses ty)
  | .sym σ ty => SymVal.mkSym σ (gs.substSymTy numTraitClauses ty)
  | .symB σ ty => SymVal.mkSym σ (gs.substSymTy numTraitClauses ty)
  | .ignored ty => .ignored (gs.substSymTy numTraitClauses ty)
termination_by v => sizeOf v

/-- Generic substitution on 1-hole value contexts `SymValCtx`. -/
def substGSymValCtx (gs : GenSubst) (numTraitClauses : Nat := 0) : SymValCtx → SymValCtx
  | .hole => .hole
  | .tuple pre C post =>
    .tuple (pre.map (substGSymVal gs numTraitClauses))
      (substGSymValCtx gs numTraitClauses C)
      (post.map (substGSymVal gs numTraitClauses))
  | .variant tyId vid disc pre C post =>
    .variant tyId vid disc
      (pre.map (substGSymVal gs numTraitClauses))
      (substGSymValCtx gs numTraitClauses C)
      (post.map (substGSymVal gs numTraitClauses))
  | .array elemTy pre C post =>
    .array (gs.substSymTy numTraitClauses elemTy)
      (pre.map (substGSymVal gs numTraitClauses))
      (substGSymValCtx gs numTraitClauses C)
      (post.map (substGSymVal gs numTraitClauses))
  | .slice elemTy pre C post =>
    .slice (gs.substSymTy numTraitClauses elemTy)
      (pre.map (substGSymVal gs numTraitClauses))
      (substGSymValCtx gs numTraitClauses C)
      (post.map (substGSymVal gs numTraitClauses))
  | .box C => .box (substGSymValCtx gs numTraitClauses C)
  | .borrowMut ℓ C => .borrowMut ℓ (substGSymValCtx gs numTraitClauses C)
  | .loanShr ℓ C => .loanShr ℓ (substGSymValCtx gs numTraitClauses C)

/-- Generic substitution on state-level `SymHole`. -/
def substGSymHole (gs : GenSubst) (numTraitClauses : Nat := 0) : SymHole → SymHole
  | .localHole x C => .localHole x (substGSymValCtx gs numTraitClauses C)
  | .anonHole u C => .anonHole u (substGSymValCtx gs numTraitClauses C)

/-- Generic substitution on `LocalSlot`. -/
def substGLocalSlot (gs : GenSubst) (numTraitClauses : Nat := 0) : LocalSlot → LocalSlot
  | .dead ty => .dead (gs.substSymTy numTraitClauses ty)
  | .live val => .live (substGSymVal gs numTraitClauses val)

/-- `SymPlace` carries no `SymTy`, so generic substitution acts as the identity. -/
def substGSymPlace (_gs : GenSubst) (_numTraitClauses : Nat := 0) (p : SymPlace) : SymPlace := p

@[simp] theorem substGSymVal_bool (gs : GenSubst) (ntc : Nat) (b : Bool) : substGSymVal gs ntc (.bool b) = .bool b := by rw [substGSymVal]
@[simp] theorem substGSymVal_int (gs : GenSubst) (ntc : Nat) (it : IntegerTy) (n : Int) : substGSymVal gs ntc (.int it n) = .int it n := by rw [substGSymVal]
@[simp] theorem substGSymVal_char (gs : GenSubst) (ntc : Nat) (c : Char) : substGSymVal gs ntc (.char c) = .char c := by rw [substGSymVal]
@[simp] theorem substGSymVal_fnDef (gs : GenSubst) (ntc : Nat) (fp : TcbFnPtr) : substGSymVal gs ntc (.fnDef fp) = .fnDef fp := by rw [substGSymVal]
@[simp] theorem substGSymVal_tuple (gs : GenSubst) (ntc : Nat) (fs : List SymVal) :
    substGSymVal gs ntc (.tuple fs) = .tuple (fs.map (substGSymVal gs ntc)) := by
  rw [substGSymVal]; congr 1; exact map_attach_eq fs _
@[simp] theorem substGSymVal_variant (gs : GenSubst) (ntc : Nat) (tyId : TypeDeclId)
    (vid : VariantId) (disc : Int) (fs : List SymVal) :
    substGSymVal gs ntc (.variant tyId vid disc fs) =
      .variant tyId vid disc (fs.map (substGSymVal gs ntc)) := by
  rw [substGSymVal]; congr 1; exact map_attach_eq fs _
@[simp] theorem substGSymVal_array (gs : GenSubst) (ntc : Nat) (elemTy : SymTy) (es : List SymVal) :
    substGSymVal gs ntc (.array elemTy es) =
      .array (gs.substSymTy ntc elemTy) (es.map (substGSymVal gs ntc)) := by
  rw [substGSymVal]; congr 1; exact map_attach_eq es _
@[simp] theorem substGSymVal_slice (gs : GenSubst) (ntc : Nat) (elemTy : SymTy) (es : List SymVal) :
    substGSymVal gs ntc (.slice elemTy es) =
      .slice (gs.substSymTy ntc elemTy) (es.map (substGSymVal gs ntc)) := by
  rw [substGSymVal]; congr 1; exact map_attach_eq es _
@[simp] theorem substGSymVal_box (gs : GenSubst) (ntc : Nat) (inner : SymVal) :
    substGSymVal gs ntc (.box inner) = .box (substGSymVal gs ntc inner) := by rw [substGSymVal]
@[simp] theorem substGSymVal_boxDerefPtr (gs : GenSubst) (ntc : Nat) (p : SymPlace) (ty : SymTy) :
    substGSymVal gs ntc (.boxDerefPtr p ty) = .boxDerefPtr p (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_bot (gs : GenSubst) (ntc : Nat) (ty : SymTy) :
    substGSymVal gs ntc (.bot ty) = .bot (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_loanMut (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (ty : SymTy) :
    substGSymVal gs ntc (.loanMut ℓ ty) = .loanMut ℓ (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_borrowMut (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (inner : SymVal) :
    substGSymVal gs ntc (.borrowMut ℓ inner) = .borrowMut ℓ (substGSymVal gs ntc inner) := by rw [substGSymVal]
@[simp] theorem substGSymVal_loanShr (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (snap : SymVal) :
    substGSymVal gs ntc (.loanShr ℓ snap) = .loanShr ℓ (substGSymVal gs ntc snap) := by rw [substGSymVal]
@[simp] theorem substGSymVal_borrowShr (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (ty : SymTy) :
    substGSymVal gs ntc (.borrowShr ℓ ty) = .borrowShr ℓ (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_borrowRes (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (ty : SymTy) :
    substGSymVal gs ntc (.borrowRes ℓ ty) = .borrowRes ℓ (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_borrowFake (gs : GenSubst) (ntc : Nat) (ty : SymTy) :
    substGSymVal gs ntc (.borrowFake ty) = .borrowFake (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_sym (gs : GenSubst) (ntc : Nat) (σ : SymId) (ty : SymTy) :
    substGSymVal gs ntc (.sym σ ty) = SymVal.mkSym σ (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_symB (gs : GenSubst) (ntc : Nat) (σ : SymId) (ty : SymTy) :
    substGSymVal gs ntc (.symB σ ty) = SymVal.mkSym σ (gs.substSymTy ntc ty) := by rw [substGSymVal]
@[simp] theorem substGSymVal_ignored (gs : GenSubst) (ntc : Nat) (ty : SymTy) :
    substGSymVal gs ntc (.ignored ty) = .ignored (gs.substSymTy ntc ty) := by rw [substGSymVal]

@[simp] theorem substGSymVal_mkSym (gs : GenSubst) (ntc : Nat) (σ : SymId) (τ : SymTy) :
    substGSymVal gs ntc (SymVal.mkSym σ τ) = SymVal.mkSym σ (gs.substSymTy ntc τ) := by
  dsimp only [SymVal.mkSym]; split <;> simp [SymVal.mkSym]

/-! ### Non-Colliding Structural Predicates & Commutation Laws -/

/-- Mirror of `SymVal.isLoanShr` inside `Aeneas.Sym.Gen` (collision-free with `StateRelAndJoin`). -/
def genIsLoanShr : SymVal → Bool
  | .loanShr _ _ => true
  | _ => false

/-- Mirror of `SymVal.isBot` inside `Aeneas.Sym.Gen`. -/
def genIsBot : SymVal → Bool
  | .bot _ => true
  | _ => false

/-- Mirror of `SymVal.hasResBorrow` inside `Aeneas.Sym.Gen` (collision-free with `Reorg`). -/
def genHasResBorrow : SymVal → Bool
  | .borrowRes _ _ => true
  | .box inner | .borrowMut _ inner | .loanShr _ inner => genHasResBorrow inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; genHasResBorrow f
  | _ => false
termination_by v => sizeOf v

/-- Mirror of `SymVal.hasIgnored` inside `Aeneas.Sym.Gen` (collision-free with `Reorg`). -/
def genHasIgnored : SymVal → Bool
  | .ignored _ => true
  | .box inner | .borrowMut _ inner | .loanShr _ inner => genHasIgnored inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; genHasIgnored f
  | _ => false
termination_by v => sizeOf v

/-- Mirror of `SymVal.hasNoBot` inside `Aeneas.Sym.Gen` (collision-free with `DagAndSig`). -/
def genHasNoBot : SymVal → Bool
  | .bot _ => false
  | .box inner | .borrowMut _ inner | .loanShr _ inner => genHasNoBot inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; genHasNoBot f
  | _ => true
termination_by v => sizeOf v

/-- Mirror of `SymVal.canEndMutBor` inside `Aeneas.Sym.Gen`. -/
def genCanEndMutBor : SymVal → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => false
  | .box inner | .borrowMut _ inner => genCanEndMutBor inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; genCanEndMutBor f
  | _ => true
termination_by v => sizeOf v

/-- Mirror of `SymVal.canSplitPendingMut` inside `Aeneas.Sym.Gen`. -/
def genCanSplitPendingMut : SymVal → Bool
  | .bot _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => false
  | .box inner | .borrowMut _ inner => genCanSplitPendingMut inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; genCanSplitPendingMut f
  | _ => true
termination_by v => sizeOf v

/-- Structural invariant that every `.symB σ τ` occurring inside `v` has `τ.hasBorrows = true`. -/
def symBTypesHaveBorrows : SymVal → Bool
  | .symB _ τ => τ.hasBorrows
  | .box inner | .borrowMut _ inner | .loanShr _ inner => symBTypesHaveBorrows inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; symBTypesHaveBorrows f
  | _ => true
termination_by v => sizeOf v

theorem GenValWF.symBTypesHaveBorrows {gs : GenSubst} {v : SymVal} (hv : GenValWF gs v) :
    _root_.Aeneas.Sym.Gen.symBTypesHaveBorrows v = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows]
  | symB _ _ => simpa [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows] using ((GenValWF.symB_iff _ _).mp hv).1
  | box _ ih => simpa [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows] using ih ((GenValWF.box_iff _).mp hv)
  | borrowMut _ _ ih =>
    simpa [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows] using ih ((GenValWF.borrowMut_iff _ _).mp hv)
  | loanShr _ _ ih =>
    simpa [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows] using ih ((GenValWF.loanShr_iff _ _).mp hv)
  | tuple fs ih =>
    rw [GenValWF.tuple_iff] at hv
    simp only [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows, all_attach_eq, List.all_eq_true]
    exact fun f hf => ih f hf (hv f hf)
  | variant _ _ _ fs ih =>
    rw [GenValWF.variant_iff] at hv
    simp only [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows, all_attach_eq, List.all_eq_true]
    exact fun f hf => ih f hf (hv f hf)
  | array _ es ih =>
    rw [GenValWF.array_iff] at hv
    simp only [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows, all_attach_eq, List.all_eq_true]
    exact fun e he => ih e he (hv.2 e he)
  | slice _ es ih =>
    rw [GenValWF.slice_iff] at hv
    simp only [_root_.Aeneas.Sym.Gen.symBTypesHaveBorrows, all_attach_eq, List.all_eq_true]
    exact fun e he => ih e he (hv.2 e he)

/-- Structural invariant that `σ₀` does not occur in a plain `.sym σ₀ _` leaf inside `v`. -/
def noPlainSymEq (σ₀ : SymId) : SymVal → Bool
  | .sym σ _ => σ != σ₀
  | .box inner | .borrowMut _ inner | .loanShr _ inner => noPlainSymEq σ₀ inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; noPlainSymEq σ₀ f
  | _ => true
termination_by v => sizeOf v

@[simp] theorem substGSymVal_isLoanShr (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genIsLoanShr (substGSymVal gs ntc v) = genIsLoanShr v := by
  cases v with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> rfl
  | _ => simp [genIsLoanShr]

@[simp] theorem substGSymVal_isBot (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genIsBot (substGSymVal gs ntc v) = genIsBot v := by
  cases v with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> rfl
  | _ => simp [genIsBot]

@[simp] theorem substGSymVal_hasResBorrow (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genHasResBorrow (substGSymVal gs ntc v) = genHasResBorrow v := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [genHasResBorrow]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [genHasResBorrow] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      genHasResBorrow, any_attach_eq, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf) ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).trans h⟩⟩
  | _ => simp [genHasResBorrow]

@[simp] theorem substGSymVal_hasIgnored (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genHasIgnored (substGSymVal gs ntc v) = genHasIgnored v := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [genHasIgnored]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [genHasIgnored] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      genHasIgnored, any_attach_eq, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf) ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).trans h⟩⟩
  | _ => simp [genHasIgnored]

@[simp] theorem substGSymVal_hasNoBot (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genHasNoBot (substGSymVal gs ntc v) = genHasNoBot v := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [genHasNoBot]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [genHasNoBot] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      genHasNoBot, all_attach_eq, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [genHasNoBot]

@[simp] theorem substGSymVal_canEndMutBor (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genCanEndMutBor (substGSymVal gs ntc v) = genCanEndMutBor v := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [genCanEndMutBor]
  | box _ ih | borrowMut _ _ ih => simpa [genCanEndMutBor] using ih
  | loanShr _ _ => simp [genCanEndMutBor]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      genCanEndMutBor, all_attach_eq, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [genCanEndMutBor]

@[simp] theorem substGSymVal_canSplitPendingMut (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    genCanSplitPendingMut (substGSymVal gs ntc v) = genCanSplitPendingMut v := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [genCanSplitPendingMut]
  | box _ ih | borrowMut _ _ ih => simpa [genCanSplitPendingMut] using ih
  | loanShr _ _ => simp [genCanSplitPendingMut]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      genCanSplitPendingMut, all_attach_eq, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [genCanSplitPendingMut]

@[simp] theorem substGSymVal_hasLoans (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).hasLoans = v.hasLoans := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [SymVal.hasLoans]
  | box _ ih | borrowMut _ _ ih => simpa [SymVal.hasLoans] using ih
  | loanShr _ _ => simp [SymVal.hasLoans]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.hasLoans, any_attach_eq, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf) ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).trans h⟩⟩
  | _ => simp [SymVal.hasLoans]

@[simp] theorem substGSymVal_hasOuterLoan (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).hasOuterLoan = v.hasOuterLoan := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [SymVal.hasOuterLoan]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.hasOuterLoan, any_attach_eq, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf) ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).trans h⟩⟩
  | _ => simp [SymVal.hasOuterLoan]

@[simp] theorem substGSymVal_isEnvVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).isEnvVal = v.isEnvVal := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [SymVal.isEnvVal]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.isEnvVal] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.isEnvVal, all_attach_eq, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [SymVal.isEnvVal]

@[simp] theorem substGSymVal_isConcrete (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).isConcrete = v.isConcrete := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [SymVal.isConcrete]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.isConcrete] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.isConcrete, all_attach_eq, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [SymVal.isConcrete]

theorem substGSymVal_hasBorrows_of_hasBorrows (gs : GenSubst) (ntc : Nat) {v : SymVal}
    (hsb : symBTypesHaveBorrows v = true) (hb : v.hasBorrows = true) :
    (substGSymVal gs ntc v).hasBorrows = true := by
  induction v using SymVal.ind with
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ => simp [SymVal.hasBorrows]
  | symB σ τ =>
    have hτ : τ.hasBorrows = true := by simpa [symBTypesHaveBorrows] using hsb
    have hτ' : (gs.substSymTy ntc τ).hasBorrows = true := gs.hasBorrows_substSymTy ntc hτ
    simp [SymVal.mkSym, hτ', SymVal.hasBorrows]
  | box _ ih | loanShr _ _ ih =>
    simpa [SymVal.hasBorrows] using
      ih (by simpa [symBTypesHaveBorrows] using hsb) (by simpa [SymVal.hasBorrows] using hb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [symBTypesHaveBorrows, all_attach_eq, List.all_eq_true] at hsb
    simp only [SymVal.hasBorrows, any_attach_eq, List.any_eq_true] at hb
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.hasBorrows, any_attach_eq, List.any_map, List.any_eq_true, Function.comp_def]
    obtain ⟨f, hf, hbf⟩ := hb
    exact ⟨f, hf, ih f hf (hsb f hf) hbf⟩
  | _ => simp [SymVal.hasBorrows] at hb

theorem substGSymVal_isPlainOrBot_false (gs : GenSubst) (ntc : Nat) {v : SymVal}
    (hsb : symBTypesHaveBorrows v = true) (hnp : v.isPlainOrBot = false) :
    (substGSymVal gs ntc v).isPlainOrBot = false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ =>
    simp [SymVal.isPlainOrBot] at hnp
  | symB σ τ =>
    have hτ : τ.hasBorrows = true := by simpa [symBTypesHaveBorrows] using hsb
    have hτ' : (gs.substSymTy ntc τ).hasBorrows = true := gs.hasBorrows_substSymTy ntc hτ
    simp [SymVal.mkSym, hτ', SymVal.isPlainOrBot]
  | box inner ih =>
    rw [substGSymVal_box, SymVal.isPlainOrBot]
    exact ih (by simpa [symBTypesHaveBorrows] using hsb) (by simpa [SymVal.isPlainOrBot] using hnp)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [symBTypesHaveBorrows, all_attach_eq, List.all_eq_true] at hsb
    simp only [SymVal.isPlainOrBot, all_attach_eq, List.all_eq_false, Bool.not_eq_true] at hnp
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.isPlainOrBot, all_attach_eq, List.all_map, List.all_eq_false, Function.comp_def,
      Bool.not_eq_true]
    obtain ⟨f, hf, hfn⟩ := hnp
    exact ⟨f, hf, ih f hf (hsb f hf) hfn⟩
  | _ => simp [SymVal.isPlainOrBot]

/-! ### Occurrence-List & Containment Preservation Under `substGSymVal` -/

theorem collectInVal_substGSymVal (gs : GenSubst) (ntc : Nat)
    (onLeaf : SymVal → List Nat) (onBorrowMut onLoanShr : LLBC.Loan → List Nat)
    (hptr : ∀ p τ, onLeaf (.boxDerefPtr p (gs.substSymTy ntc τ)) = onLeaf (.boxDerefPtr p τ))
    (hbot : ∀ τ, onLeaf (.bot (gs.substSymTy ntc τ)) = onLeaf (.bot τ))
    (hloan : ∀ ℓ τ, onLeaf (.loanMut ℓ (gs.substSymTy ntc τ)) = onLeaf (.loanMut ℓ τ))
    (hshr : ∀ ℓ τ, onLeaf (.borrowShr ℓ (gs.substSymTy ntc τ)) = onLeaf (.borrowShr ℓ τ))
    (hres : ∀ ℓ τ, onLeaf (.borrowRes ℓ (gs.substSymTy ntc τ)) = onLeaf (.borrowRes ℓ τ))
    (hfake : ∀ τ, onLeaf (.borrowFake (gs.substSymTy ntc τ)) = onLeaf (.borrowFake τ))
    (hsym : ∀ σ τ, onLeaf (SymVal.mkSym σ (gs.substSymTy ntc τ)) = onLeaf (.sym σ τ))
    (hsymb : ∀ σ τ, onLeaf (SymVal.mkSym σ (gs.substSymTy ntc τ)) = onLeaf (.symB σ τ))
    (hign : ∀ τ, onLeaf (.ignored (gs.substSymTy ntc τ)) = onLeaf (.ignored τ))
    (v : SymVal) :
    collectInVal onLeaf onBorrowMut onLoanShr (substGSymVal gs ntc v) =
      collectInVal onLeaf onBorrowMut onLoanShr v := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ => simp
  | boxDerefPtr p τ => simpa [collectInVal] using hptr p τ
  | bot τ => simpa [collectInVal] using hbot τ
  | loanMut ℓ τ => simpa [collectInVal] using hloan ℓ τ
  | borrowShr ℓ τ => simpa [collectInVal] using hshr ℓ τ
  | borrowRes ℓ τ => simpa [collectInVal] using hres ℓ τ
  | borrowFake τ => simpa [collectInVal] using hfake τ
  | sym σ τ =>
    rw [substGSymVal_sym]; simp only [collectInVal]
    dsimp only [SymVal.mkSym]; split
    · simpa [collectInVal, SymVal.mkSym, *] using hsym σ τ
    · simpa [collectInVal, SymVal.mkSym, *] using hsym σ τ
  | symB σ τ =>
    rw [substGSymVal_symB]; simp only [collectInVal]
    dsimp only [SymVal.mkSym]; split
    · simpa [collectInVal, SymVal.mkSym, *] using hsymb σ τ
    · simpa [collectInVal, SymVal.mkSym, *] using hsymb σ τ
  | ignored τ => simpa [collectInVal] using hign τ
  | box _ ih => simp [ih]
  | borrowMut ℓ _ ih => simp [ih]
  | loanShr ℓ _ ih => simp [ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      List.flatMap_map]
    exact flatMap_eq_of_mem ih

@[simp] theorem loansInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    loansInVal (substGSymVal gs ntc v) = loansInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl)
    (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl) (fun _ => rfl) v

@[simp] theorem mutLoansInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    mutLoansInVal (substGSymVal gs ntc v) = mutLoansInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl)
    (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl) (fun _ => rfl) v

@[simp] theorem shrLoansInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    shrLoansInVal (substGSymVal gs ntc v) = shrLoansInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) v

@[simp] theorem mutBorrowsInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    mutBorrowsInVal (substGSymVal gs ntc v) = mutBorrowsInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) v

@[simp] theorem shrBorrowsInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    shrBorrowsInVal (substGSymVal gs ntc v) = shrBorrowsInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl)
    (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl) (fun _ => rfl) v

@[simp] theorem resBorrowsInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    resBorrowsInVal (substGSymVal gs ntc v) = resBorrowsInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl)
    (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl) (fun _ => rfl) v

@[simp] theorem borrowsInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    borrowsInVal (substGSymVal gs ntc v) = borrowsInVal v := by
  simp [borrowsInVal]

@[simp] theorem symsInVal_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    symsInVal (substGSymVal gs ntc v) = symsInVal v :=
  collectInVal_substGSymVal gs ntc _ _ _
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl)
    (fun _ _ => by dsimp [SymVal.mkSym]; split <;> rfl) (fun _ => rfl) v

@[simp] theorem containsLoan_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).containsLoan ℓ = v.containsLoan ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_loansInVal_iff]

@[simp] theorem containsLoanMut_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_mutLoansInVal_iff]

@[simp] theorem containsLoanShr_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).containsLoanShr ℓ = v.containsLoanShr ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_shrLoansInVal_iff]

@[simp] theorem containsBorrowMut_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_mutBorrowsInVal_iff]

@[simp] theorem containsBorrowShrRes_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_shrOrResBorrowsInVal_iff]

@[simp] theorem containsBorrowRes_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).containsBorrowRes ℓ = v.containsBorrowRes ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_resBorrowsInVal_iff]

@[simp] theorem containsSym_substGSymVal (gs : GenSubst) (ntc : Nat) (σ : SymId) (v : SymVal) :
    (substGSymVal gs ntc v).containsSym σ = v.containsSym σ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_symsInVal_iff]

@[simp] theorem countBorrowMut_substGSymVal (gs : GenSubst) (ntc : Nat) (ℓ : LLBC.Loan) (v : SymVal) :
    (substGSymVal gs ntc v).countBorrowMut ℓ = v.countBorrowMut ℓ := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ =>
    simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [SymVal.countBorrowMut]
  | borrowMut ℓ' inner ih => simp [SymVal.countBorrowMut, ih]
  | loanShr _ inner ih | box inner ih => simp [SymVal.countBorrowMut, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice,
      SymVal.countBorrowMut, map_attach_eq, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left ih
  | _ => simp [SymVal.countBorrowMut]

/-! ### Zipper / Hole Commutation Under `substGSymValCtx` & `substGSymHole` -/

theorem substGSymVal_plug (gs : GenSubst) (ntc : Nat) (C : SymValCtx) (v : SymVal) :
    substGSymVal gs ntc (C.plug v) = (substGSymValCtx gs ntc C).plug (substGSymVal gs ntc v) := by
  induction C with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [SymValCtx.plug, substGSymValCtx, List.map_append, List.map_cons, ih]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymValCtx.plug, substGSymValCtx, ih]

theorem substGSymValCtx_comp (gs : GenSubst) (ntc : Nat) (C₁ C₂ : SymValCtx) :
    substGSymValCtx gs ntc (C₁.comp C₂) =
      (substGSymValCtx gs ntc C₁).comp (substGSymValCtx gs ntc C₂) := by
  induction C₁ with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [SymValCtx.comp, substGSymValCtx, ih]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymValCtx.comp, substGSymValCtx, ih]

theorem substGSymVal_extract? (gs : GenSubst) (ntc : Nat) {C : SymValCtx} {root v : SymVal}
    (h : C.extract? root = some v) :
    (substGSymValCtx gs ntc C).extract? (substGSymVal gs ntc root) =
      some (substGSymVal gs ntc v) := by
  rw [SymValCtx.extract?_eq_some_iff] at h
  subst h
  rw [substGSymVal_plug, SymValCtx.extract?_plug]

@[simp] theorem insideBorrowMut_substGSymValCtx (gs : GenSubst) (ntc : Nat) (C : SymValCtx) :
    (substGSymValCtx gs ntc C).insideBorrowMut = C.insideBorrowMut := by
  induction C <;> simp [substGSymValCtx, SymValCtx.insideBorrowMut, *]

@[simp] theorem insideLoanShr_substGSymValCtx (gs : GenSubst) (ntc : Nat) (C : SymValCtx) :
    (substGSymValCtx gs ntc C).insideLoanShr = C.insideLoanShr := by
  induction C <;> simp [substGSymValCtx, SymValCtx.insideLoanShr, *]

@[simp] theorem insideBox_substGSymValCtx (gs : GenSubst) (ntc : Nat) (C : SymValCtx) :
    (substGSymValCtx gs ntc C).insideBox = C.insideBox := by
  induction C <;> simp [substGSymValCtx, SymValCtx.insideBox, *]

@[simp] theorem isPureProj_substGSymValCtx (gs : GenSubst) (ntc : Nat) (C : SymValCtx) :
    (substGSymValCtx gs ntc C).isPureProj = C.isPureProj := by
  induction C <;> simp [substGSymValCtx, SymValCtx.isPureProj, *]

@[simp] theorem substGSymHole_ctx (gs : GenSubst) (ntc : Nat) (h : SymHole) :
    (substGSymHole gs ntc h).ctx = substGSymValCtx gs ntc h.ctx := by
  cases h <;> rfl

theorem substGSymHole_comp (gs : GenSubst) (ntc : Nat) (h : SymHole) (C : SymValCtx) :
    substGSymHole gs ntc (h.comp C) =
      (substGSymHole gs ntc h).comp (substGSymValCtx gs ntc C) := by
  cases h <;> simp [SymHole.comp, substGSymHole, substGSymValCtx_comp]

@[simp] theorem isLocal_substGSymHole (gs : GenSubst) (ntc : Nat) (h : SymHole) :
    (substGSymHole gs ntc h).isLocal = h.isLocal := by
  cases h <;> rfl

@[simp] theorem isAnon_substGSymHole (gs : GenSubst) (ntc : Nat) (h : SymHole) :
    (substGSymHole gs ntc h).isAnon = h.isAnon := by
  cases h <;> rfl

@[simp] theorem localId?_substGSymHole (gs : GenSubst) (ntc : Nat) (h : SymHole) :
    (substGSymHole gs ntc h).localId? = h.localId? := by
  cases h <;> rfl

@[simp] theorem anonId?_substGSymHole (gs : GenSubst) (ntc : Nat) (h : SymHole) :
    (substGSymHole gs ntc h).anonId? = h.anonId? := by
  cases h <;> rfl

/-! ### Commutation With `substLoan`, `substSym`, and `substSymB` -/

theorem substGSymVal_substLoan (gs : GenSubst) (ntc : Nat) (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) :
    substGSymVal gs ntc (v.substLoan ℓ_new ℓ_old) =
      (substGSymVal gs ntc v).substLoan ℓ_new ℓ_old := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | borrowFake _ | ignored _ =>
    simp [SymVal.substLoan]
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [SymVal.substLoan]
  | sym σ τ | symB σ τ =>
    simp only [SymVal.substLoan, substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
    split <;> simp [SymVal.substLoan]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymVal.substLoan, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substLoan, substGSymVal_tuple, substGSymVal_variant, substGSymVal_array,
      substGSymVal_slice, map_attach_eq, List.map_map, Function.comp_def]
    congr 1; exact List.map_congr_left ih

private theorem substSym_box (σ : SymId) (w inner : SymVal) :
    SymVal.substSym σ w (.box inner) = .box (SymVal.substSym σ w inner) := by
  rw [SymVal.substSym.eq_def]

private theorem substSym_borrowMut (σ : SymId) (w : SymVal) (ℓ : LLBC.Loan) (inner : SymVal) :
    SymVal.substSym σ w (.borrowMut ℓ inner) = .borrowMut ℓ (SymVal.substSym σ w inner) := by
  rw [SymVal.substSym.eq_def]

private theorem substSym_loanShr (σ : SymId) (w : SymVal) (ℓ : LLBC.Loan) (snap : SymVal) :
    SymVal.substSym σ w (.loanShr ℓ snap) = .loanShr ℓ (SymVal.substSym σ w snap) := by
  rw [SymVal.substSym.eq_def]

theorem substGSymVal_substSym (gs : GenSubst) (ntc : Nat) (σ : SymId) (w v : SymVal) :
    substGSymVal gs ntc (SymVal.substSym σ w v) =
      SymVal.substSym σ (substGSymVal gs ntc w) (substGSymVal gs ntc v) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp [SymVal.substSym]
  | sym σ' τ =>
    rw [SymVal.substSym.eq_def]; dsimp only
    by_cases heq : (σ' == σ) = true
    · simp only [heq, ↓reduceIte, substGSymVal_sym, SymVal.mkSym]
      split <;> simp [SymVal.substSym, heq]
    · have hbf : (σ' == σ) = false := Bool.eq_false_iff.mpr heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, substGSymVal_sym, SymVal.mkSym]
      split <;> simp [SymVal.substSym, hbf]
  | symB σ' τ =>
    rw [SymVal.substSym.eq_def]; dsimp only
    by_cases heq : (σ' == σ) = true
    · simp only [heq, ↓reduceIte, substGSymVal_symB, SymVal.mkSym]
      split <;> simp [SymVal.substSym, heq]
    · have hbf : (σ' == σ) = false := Bool.eq_false_iff.mpr heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, substGSymVal_symB, SymVal.mkSym]
      split <;> simp [SymVal.substSym, hbf]
  | box _ ih => simp only [substSym_box, substGSymVal_box, ih]
  | borrowMut _ _ ih => simp only [substSym_borrowMut, substGSymVal_borrowMut, ih]
  | loanShr _ _ ih => simp only [substSym_loanShr, substGSymVal_loanShr, ih]
  | tuple fs ih =>
    rw [SymVal.substSym.eq_def]; dsimp only
    rw [substGSymVal_tuple, substGSymVal_tuple, SymVal.substSym.eq_def]; dsimp only
    congr 1; rw [map_attach_eq, map_attach_eq, List.map_map, List.map_map]
    exact List.map_congr_left ih
  | variant _ _ _ fs ih =>
    rw [SymVal.substSym.eq_def]; dsimp only
    rw [substGSymVal_variant, substGSymVal_variant, SymVal.substSym.eq_def]; dsimp only
    congr 1; rw [map_attach_eq, map_attach_eq, List.map_map, List.map_map]
    exact List.map_congr_left ih
  | array _ es ih =>
    rw [SymVal.substSym.eq_def]; dsimp only
    rw [substGSymVal_array, substGSymVal_array, SymVal.substSym.eq_def]; dsimp only
    congr 1; rw [map_attach_eq, map_attach_eq, List.map_map, List.map_map]
    exact List.map_congr_left ih
  | slice _ es ih =>
    rw [SymVal.substSym.eq_def]; dsimp only
    rw [substGSymVal_slice, substGSymVal_slice, SymVal.substSym.eq_def]; dsimp only
    congr 1; rw [map_attach_eq, map_attach_eq, List.map_map, List.map_map]
    exact List.map_congr_left ih

theorem substGSymVal_substSymB (gs : GenSubst) (ntc : Nat) (σ_new σ_old : SymId) {v : SymVal}
    (hsb : symBTypesHaveBorrows v = true) (hnps : noPlainSymEq σ_old v = true) :
    substGSymVal gs ntc (v.substSymB σ_new σ_old) =
      (substGSymVal gs ntc v).substSymB σ_new σ_old := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp [SymVal.substSymB]
  | sym σ τ =>
    have hne : (σ == σ_old) = false := by
      simpa [noPlainSymEq, bne_iff_ne, beq_iff_eq] using hnps
    simp only [SymVal.substSymB, substGSymVal_sym, SymVal.mkSym]
    split <;> simp [SymVal.substSymB, hne]
  | symB σ τ =>
    have hτ : τ.hasBorrows = true := by simpa [symBTypesHaveBorrows] using hsb
    have hτ' : (gs.substSymTy ntc τ).hasBorrows = true := gs.hasBorrows_substSymTy ntc hτ
    simp [SymVal.substSymB, SymVal.mkSym, hτ']
  | box _ ih =>
    simp only [SymVal.substSymB, substGSymVal_box,
      ih (by simpa [symBTypesHaveBorrows] using hsb) (by simpa [noPlainSymEq] using hnps)]
  | borrowMut _ _ ih =>
    simp only [SymVal.substSymB, substGSymVal_borrowMut,
      ih (by simpa [symBTypesHaveBorrows] using hsb) (by simpa [noPlainSymEq] using hnps)]
  | loanShr _ _ ih =>
    simp only [SymVal.substSymB, substGSymVal_loanShr,
      ih (by simpa [symBTypesHaveBorrows] using hsb) (by simpa [noPlainSymEq] using hnps)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [symBTypesHaveBorrows, all_attach_eq, List.all_eq_true] at hsb
    simp only [noPlainSymEq, all_attach_eq, List.all_eq_true] at hnps
    simp only [SymVal.substSymB, substGSymVal_tuple, substGSymVal_variant, substGSymVal_array,
      substGSymVal_slice, map_attach_eq, List.map_map, Function.comp_def]
    congr 1; exact List.map_congr_left fun f hf => ih f hf (hsb f hf) (hnps f hf)

theorem substGSymVal_substSymB_of_genWF {gs : GenSubst} (ntc : Nat) (σ_new σ_old : SymId)
    {v : SymVal} (hv : GenValWF gs v) (hnps : noPlainSymEq σ_old v = true) :
    substGSymVal gs ntc (v.substSymB σ_new σ_old) =
      (substGSymVal gs ntc v).substSymB σ_new σ_old :=
  substGSymVal_substSymB gs ntc σ_new σ_old hv.symBTypesHaveBorrows hnps

theorem substGSymVal_substSymB_of_valid {tyArgOk : SymTy → Prop} {krate : Crate}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (_hv : ValidTySubstCore tyArgOk krate generics callerOutlives gs carrierPairs)
    (ntc : Nat) (σ_new σ_old : SymId) {v : SymVal}
    (hsb : symBTypesHaveBorrows v = true) (hnps : noPlainSymEq σ_old v = true) :
    substGSymVal gs ntc (v.substSymB σ_new σ_old) =
      (substGSymVal gs ntc v).substSymB σ_new σ_old :=
  substGSymVal_substSymB gs ntc σ_new σ_old hsb hnps

theorem substGSymValCtx_substLoan (gs : GenSubst) (ntc : Nat) (ℓ_new ℓ_old : LLBC.Loan)
    (C : SymValCtx) :
    substGSymValCtx gs ntc (C.substLoan ℓ_new ℓ_old) =
      (substGSymValCtx gs ntc C).substLoan ℓ_new ℓ_old := by
  induction C with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [SymValCtx.substLoan, substGSymValCtx, List.map_map, Function.comp_def, ih,
      List.map_congr_left (fun x _ => substGSymVal_substLoan gs ntc ℓ_new ℓ_old x)]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymValCtx.substLoan, substGSymValCtx, ih]

theorem substGSymValCtx_substSym (gs : GenSubst) (ntc : Nat) (σ : SymId) (w : SymVal)
    (C : SymValCtx) :
    substGSymValCtx gs ntc (C.substSym σ w) =
      (substGSymValCtx gs ntc C).substSym σ (substGSymVal gs ntc w) := by
  induction C with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    simp [SymValCtx.substSym, substGSymValCtx, List.map_map, Function.comp_def, ih,
      List.map_congr_left (fun x _ => substGSymVal_substSym gs ntc σ w x)]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymValCtx.substSym, substGSymValCtx, ih]

end CoreSubst

/-! ## Section 3: Projector & `RegionAbs` Fan-Out Substitution -/

section AbsFanoutSubst

/-- Option-returning Mode-2 projector/entry substitution with region fan-out deduplication and
    type-mask restriction (`restrictMaskToTy`). Drops vacuous borrow-free projectors (e.g. `T = u64`)
    while preserving 0-`HiTy` `.symProj` links (e.g. shared `(&'2 U, &'2 V)`). -/
def substGAbsProjDedup? (gs : GenSubst) (numTraitClauses : Nat := 0)
    (tyVarsOfReg : RegionVar → List TypeVarId) : AbsProjEntry → Option AbsProjEntry
  | .projLoans σ τ R =>
    let τ' := gs.substSymTy numTraitClauses τ
    let R' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R) τ'
    if τ'.hasBorrows && !R'.isEmpty then some (.projLoans σ τ' R') else none
  | .projBorrows σ τ R =>
    let τ' := gs.substSymTy numTraitClauses τ
    let R' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R) τ'
    if τ'.hasBorrows && !R'.isEmpty then some (.projBorrows σ τ' R') else none
  | .symProj σ τ R isLoan =>
    let τ' := gs.substSymTy numTraitClauses τ
    let R' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R) τ'
    if τ'.hasBorrows && !R'.isEmpty then some (.symProj σ τ' R' isLoan) else none
  | .loanMut ℓ τ => some (.loanMut ℓ (gs.substSymTy numTraitClauses τ))
  | .borrowMut ℓ v => some (.borrowMut ℓ (substGSymVal gs numTraitClauses v))
  | .loanShr ℓ snap => some (.loanShr ℓ (substGSymVal gs numTraitClauses snap))
  | .borrowShr ℓ τ => some (.borrowShr ℓ (gs.substSymTy numTraitClauses τ))

/-- List-returning Mode-2 projector/entry substitution (`substGAbsProjDedup? ... |>.toList`). -/
def substGAbsProjDedup (gs : GenSubst) (numTraitClauses : Nat := 0)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) : List AbsProjEntry :=
  (substGAbsProjDedup? gs numTraitClauses tyVarsOfReg e).toList

/-- Body-local `RegionAbs` fan-out substitution preserving `id`, `parents`, and `canEnd`. -/
def substGRegionAbsDedup (gs : GenSubst) (numTraitClauses : Nat := 0)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) : RegionAbs :=
  { id := A.id
    regions := mapRegionDedup gs tyVarsOfReg A.regions
    parents := A.parents
    entries := A.entries.flatMap (substGAbsProjDedup gs numTraitClauses tyVarsOfReg)
    canEnd := A.canEnd }

/-- Restrict a projector entry to the singleton mask `[ρ]` when `ρ ∈ e.regions`. -/
def restrictEntryToRegion (ρ : RegionVar) : AbsProjEntry → Option AbsProjEntry
  | .projLoans σ τ R => if R.contains ρ then some (.projLoans σ τ [ρ]) else none
  | .projBorrows σ τ R => if R.contains ρ then some (.projBorrows σ τ [ρ]) else none
  | .symProj σ τ R isLoan => if R.contains ρ then some (.symProj σ τ [ρ] isLoan) else none
  | _ => none

/-- All entries in `entries` projected onto region `ρ`. -/
def splitEntriesByRegion (ρ : RegionVar) (entries : List AbsProjEntry) : List AbsProjEntry :=
  entries.filterMap (restrictEntryToRegion ρ)

/-- Partition projector entries across `ρ ∈ ρs` into per-region `[ρ]` `RegionAbs` slices. -/
def splitAbsPerRegion (aidFor : RegionVar → AbsId)
    (parentsFor : RegionVar → List AbsId := fun _ => []) (canEnd : Bool := true)
    (ρs : List RegionVar) (entries : List AbsProjEntry) : List RegionAbs :=
  ρs.map fun ρ =>
    { id := aidFor ρ
      regions := [ρ]
      parents := parentsFor ρ
      entries := splitEntriesByRegion ρ entries
      canEnd := canEnd }

/-- Leaf-partition a `RegionAbs` across caller regions `ρs` into per-region `[ρ]` slices. -/
def splitRegionAbsByLeaves (aidFor : RegionVar → AbsId)
    (parentsFor : RegionVar → List AbsId := fun _ => [])
    (ρs : List RegionVar) (A : RegionAbs) : List RegionAbs :=
  splitAbsPerRegion aidFor parentsFor A.canEnd ρs A.entries

/-! ### Projector Mask Invariants (Without `(τ'.allRegions).Nodup`!) -/

theorem substGAbsProjDedup_projLoans_spec (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (σ : SymId) (τ : SymTy) (R : List RegionVar)
    {e' : AbsProjEntry} (hmem : e' ∈ substGAbsProjDedup gs ntc tyVarsOfReg (.projLoans σ τ R)) :
    let τ' := gs.substSymTy ntc τ
    let R' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R) τ'
    e' = .projLoans σ τ' R' ∧ τ'.hasBorrows = true ∧ R'.Nodup ∧ R' ≠ [] ∧
      .erased ∉ R' ∧ (∀ ρ ∈ R', ρ ∈ activeRegionsOf τ') := by
  simp only [substGAbsProjDedup, substGAbsProjDedup?] at hmem
  split at hmem
  · rename_i hc
    simp only [Option.toList_some, List.mem_singleton] at hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hmem, hc.1, restrictMaskToTy_dedup_mapRegionDedup_nodup gs tyVarsOfReg R _,
      List.isEmpty_eq_false_iff.mp hc.2, erased_not_mem_restrictMaskToTy _ _,
      fun _ => restrictMaskToTy_subset_right⟩
  · simp at hmem

theorem substGAbsProjDedup_projBorrows_spec (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (σ : SymId) (τ : SymTy) (R : List RegionVar)
    {e' : AbsProjEntry} (hmem : e' ∈ substGAbsProjDedup gs ntc tyVarsOfReg (.projBorrows σ τ R)) :
    let τ' := gs.substSymTy ntc τ
    let R' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R) τ'
    e' = .projBorrows σ τ' R' ∧ τ'.hasBorrows = true ∧ R'.Nodup ∧ R' ≠ [] ∧
      .erased ∉ R' ∧ (∀ ρ ∈ R', ρ ∈ activeRegionsOf τ') := by
  simp only [substGAbsProjDedup, substGAbsProjDedup?] at hmem
  split at hmem
  · rename_i hc
    simp only [Option.toList_some, List.mem_singleton] at hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hmem, hc.1, restrictMaskToTy_dedup_mapRegionDedup_nodup gs tyVarsOfReg R _,
      List.isEmpty_eq_false_iff.mp hc.2, erased_not_mem_restrictMaskToTy _ _,
      fun _ => restrictMaskToTy_subset_right⟩
  · simp at hmem

theorem substGAbsProjDedup_symProj_spec (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (σ : SymId) (τ : SymTy) (R : List RegionVar)
    (isLoan : Bool) {e' : AbsProjEntry}
    (hmem : e' ∈ substGAbsProjDedup gs ntc tyVarsOfReg (.symProj σ τ R isLoan)) :
    let τ' := gs.substSymTy ntc τ
    let R' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R) τ'
    e' = .symProj σ τ' R' isLoan ∧ τ'.hasBorrows = true ∧ R'.Nodup ∧ R' ≠ [] ∧
      .erased ∉ R' ∧ (∀ ρ ∈ R', ρ ∈ activeRegionsOf τ') := by
  simp only [substGAbsProjDedup, substGAbsProjDedup?] at hmem
  split at hmem
  · rename_i hc
    simp only [Option.toList_some, List.mem_singleton] at hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hmem, hc.1, restrictMaskToTy_dedup_mapRegionDedup_nodup gs tyVarsOfReg R _,
      List.isEmpty_eq_false_iff.mp hc.2, erased_not_mem_restrictMaskToTy _ _,
      fun _ => restrictMaskToTy_subset_right⟩
  · simp at hmem

theorem substGAbsProjDedup_mask_inv (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {e e' : AbsProjEntry}
    (hmem : e' ∈ substGAbsProjDedup gs ntc tyVarsOfReg e)
    (hproj : e'.symId?.isSome = true) :
    ∃ τ', e'.ty? = some τ' ∧ τ'.hasBorrows = true ∧
      e'.regions.Nodup ∧ e'.regions ≠ [] ∧ .erased ∉ e'.regions ∧
      ∀ ρ ∈ e'.regions, ρ ∈ activeRegionsOf τ' := by
  cases e with
  | projLoans σ τ R =>
    obtain ⟨rfl, hb, hnd, hne, her, hsub⟩ := substGAbsProjDedup_projLoans_spec gs ntc tyVarsOfReg σ τ R hmem
    exact ⟨_, rfl, hb, hnd, hne, her, hsub⟩
  | projBorrows σ τ R =>
    obtain ⟨rfl, hb, hnd, hne, her, hsub⟩ := substGAbsProjDedup_projBorrows_spec gs ntc tyVarsOfReg σ τ R hmem
    exact ⟨_, rfl, hb, hnd, hne, her, hsub⟩
  | symProj σ τ R il =>
    obtain ⟨rfl, hb, hnd, hne, her, hsub⟩ := substGAbsProjDedup_symProj_spec gs ntc tyVarsOfReg σ τ R il hmem
    exact ⟨_, rfl, hb, hnd, hne, her, hsub⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
    simp [substGAbsProjDedup, substGAbsProjDedup?] at hmem
    subst hmem; simp [AbsProjEntry.symId?] at hproj

/-! ### Loan, Borrow, & `SymId` Conservation Across `substGAbsProjDedup` & `substGRegionAbsDedup` -/

theorem mutLoansInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap mutLoansInAbsEntry = mutLoansInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [mutLoansInAbsEntry]
  | loanMut _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, mutLoansInAbsEntry]
  | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, mutLoansInAbsEntry]
  | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, mutLoansInAbsEntry]

theorem shrLoansInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap shrLoansInAbsEntry = shrLoansInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [shrLoansInAbsEntry]
  | loanMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, shrLoansInAbsEntry]
  | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, shrLoansInAbsEntry]

theorem mutBorrowsInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap mutBorrowsInAbsEntry = mutBorrowsInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [mutBorrowsInAbsEntry]
  | loanMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, mutBorrowsInAbsEntry]
  | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, mutBorrowsInAbsEntry]

theorem shrBorrowsInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap shrBorrowsInAbsEntry = shrBorrowsInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [shrBorrowsInAbsEntry]
  | loanMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, shrBorrowsInAbsEntry]
  | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, shrBorrowsInAbsEntry]

theorem resBorrowsInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap resBorrowsInAbsEntry = resBorrowsInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [resBorrowsInAbsEntry]
  | loanMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, resBorrowsInAbsEntry]
  | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, resBorrowsInAbsEntry]

theorem loansInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap loansInAbsEntry = loansInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [loansInAbsEntry]
  | loanMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, loansInAbsEntry]
  | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, loansInAbsEntry]

theorem borrowsInAbsEntry_substGAbsProjDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) :
    (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap borrowsInAbsEntry = borrowsInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [borrowsInAbsEntry, mutBorrowsInAbsEntry, shrBorrowsInAbsEntry, resBorrowsInAbsEntry]
  | loanMut _ _ | borrowShr _ _ =>
    simp [substGAbsProjDedup, substGAbsProjDedup?, borrowsInAbsEntry, mutBorrowsInAbsEntry,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry]
  | borrowMut _ _ | loanShr _ _ =>
    simp [substGAbsProjDedup, substGAbsProjDedup?, borrowsInAbsEntry, mutBorrowsInAbsEntry,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry]

theorem symsInAbsEntry_substGAbsProjDedup_subset (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (e : AbsProjEntry) {σ : SymId}
    (h : σ ∈ (substGAbsProjDedup gs ntc tyVarsOfReg e).flatMap symsInAbsEntry) :
    σ ∈ symsInAbsEntry e := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?] at h
    split at h <;> simp [symsInAbsEntry] at h ⊢; exact h
  | loanMut _ _ | borrowShr _ _ =>
    simp [substGAbsProjDedup, substGAbsProjDedup?, symsInAbsEntry] at h
  | borrowMut _ _ | loanShr _ _ =>
    simpa [substGAbsProjDedup, substGAbsProjDedup?, symsInAbsEntry] using h

@[simp] theorem substGRegionAbsDedup_id (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).id = A.id := rfl

@[simp] theorem substGRegionAbsDedup_parents (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).parents = A.parents := rfl

@[simp] theorem substGRegionAbsDedup_canEnd (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).canEnd = A.canEnd := rfl

theorem substGRegionAbsDedup_regions_nodup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).regions.Nodup :=
  mapRegionDedup_nodup gs tyVarsOfReg A.regions

theorem erased_not_mem_substGRegionAbsDedup_regions {gs : GenSubst} (ntc : Nat)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    .erased ∉ (substGRegionAbsDedup gs ntc tyVarsOfReg A).regions :=
  erased_not_mem_mapRegionDedup hreg tyVarsOfReg A.regions

@[simp] theorem mutLoansInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    mutLoansInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = mutLoansInAbs A := by
  simp only [mutLoansInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => mutLoansInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

@[simp] theorem shrLoansInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    shrLoansInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = shrLoansInAbs A := by
  simp only [shrLoansInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => shrLoansInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

@[simp] theorem mutBorrowsInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    mutBorrowsInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = mutBorrowsInAbs A := by
  simp only [mutBorrowsInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => mutBorrowsInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

@[simp] theorem shrBorrowsInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    shrBorrowsInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = shrBorrowsInAbs A := by
  simp only [shrBorrowsInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => shrBorrowsInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

@[simp] theorem resBorrowsInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    resBorrowsInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = resBorrowsInAbs A := by
  simp only [resBorrowsInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => resBorrowsInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

@[simp] theorem loansInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    loansInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = loansInAbs A := by
  simp only [loansInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => loansInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

@[simp] theorem borrowsInAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) :
    borrowsInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A) = borrowsInAbs A := by
  simp only [borrowsInAbs, substGRegionAbsDedup, flatMap_flatMap_assoc]
  exact flatMap_eq_of_mem fun e _ => borrowsInAbsEntry_substGAbsProjDedup gs ntc tyVarsOfReg e

theorem symsInAbs_substGRegionAbsDedup_subset (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) {σ : SymId}
    (h : σ ∈ symsInAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A)) :
    σ ∈ symsInAbs A := by
  simp only [symsInAbs, substGRegionAbsDedup, List.mem_flatMap] at h ⊢
  obtain ⟨e', ⟨e, he, he'⟩, hσ⟩ := h
  exact ⟨e, he, symsInAbsEntry_substGAbsProjDedup_subset gs ntc tyVarsOfReg e
    (List.mem_flatMap.mpr ⟨e', he', hσ⟩)⟩

@[simp] theorem containsLoan_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ : LLBC.Loan) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).containsLoan ℓ = A.containsLoan ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_loansInAbs_iff]

@[simp] theorem containsLoanMut_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ : LLBC.Loan) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).containsLoanMut ℓ = A.containsLoanMut ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_mutLoansInAbs_iff]

@[simp] theorem containsLoanShr_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ : LLBC.Loan) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).containsLoanShr ℓ = A.containsLoanShr ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_shrLoansInAbs_iff]

@[simp] theorem containsBorrowMut_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ : LLBC.Loan) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).containsBorrowMut ℓ = A.containsBorrowMut ℓ := by
  apply Bool.eq_iff_iff.mpr; simp [← mem_mutBorrowsInAbs_iff]

theorem containsBorrowShrRes_substGRegionAbsDedup_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ : LLBC.Loan) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).containsBorrowShrRes ℓ = true ↔
      A.containsBorrowShrRes ℓ = true := by
  simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, ← mem_shrOrResBorrowsInAbsEntry_iff]
  have hsh := congrArg (ℓ ∈ ·) (shrBorrowsInAbs_substGRegionAbsDedup gs ntc tyVarsOfReg A)
  have hrs := congrArg (ℓ ∈ ·) (resBorrowsInAbs_substGRegionAbsDedup gs ntc tyVarsOfReg A)
  simp only [shrBorrowsInAbs, resBorrowsInAbs, List.mem_flatMap] at hsh hrs
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact let ⟨e₀, he₀, h0⟩ := hsh.mp ⟨e, he, h⟩; ⟨e₀, he₀, Or.inl h0⟩
    · exact let ⟨e₀, he₀, h0⟩ := hrs.mp ⟨e, he, h⟩; ⟨e₀, he₀, Or.inr h0⟩
  · rintro ⟨e₀, he₀, h | h⟩
    · exact let ⟨e, he, h1⟩ := hsh.mpr ⟨e₀, he₀, h⟩; ⟨e, he, Or.inl h1⟩
    · exact let ⟨e, he, h1⟩ := hrs.mpr ⟨e₀, he₀, h⟩; ⟨e, he, Or.inr h1⟩

theorem containsSym_substGRegionAbsDedup_imp (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {σ : SymId} {A : RegionAbs}
    (h : (substGRegionAbsDedup gs ntc tyVarsOfReg A).containsSym σ = true) :
    A.containsSym σ = true := by
  rw [← mem_symsInAbs_iff] at h ⊢
  exact symsInAbs_substGRegionAbsDedup_subset gs ntc tyVarsOfReg A h

@[simp] theorem countBorrowMut_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ : LLBC.Loan) (A : RegionAbs) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).countBorrowMut ℓ = A.countBorrowMut ℓ := by
  simp only [RegionAbs.countBorrowMut, substGRegionAbsDedup]
  induction A.entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    cases e with
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      simp only [substGAbsProjDedup, substGAbsProjDedup?]
      split <;> simp [AbsProjEntry.countBorrowMut]
    | loanMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, AbsProjEntry.countBorrowMut]
    | borrowMut _ _ | loanShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?, AbsProjEntry.countBorrowMut]

theorem substGAbsProjDedup_substLoan (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ_new ℓ_old : LLBC.Loan) (e : AbsProjEntry) :
    substGAbsProjDedup gs ntc tyVarsOfReg (e.substLoan ℓ_new ℓ_old) =
      (substGAbsProjDedup gs ntc tyVarsOfReg e).map (AbsProjEntry.substLoan ℓ_new ℓ_old) := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [AbsProjEntry.substLoan, substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [AbsProjEntry.substLoan]
  | loanMut _ _ | borrowShr _ _ =>
    simp [AbsProjEntry.substLoan, substGAbsProjDedup, substGAbsProjDedup?]
  | borrowMut _ _ | loanShr _ _ =>
    simp [AbsProjEntry.substLoan, substGAbsProjDedup, substGAbsProjDedup?, substGSymVal_substLoan]

theorem substGRegionAbsDedup_substLoan (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (ℓ_new ℓ_old : LLBC.Loan) (A : RegionAbs) :
    substGRegionAbsDedup gs ntc tyVarsOfReg (A.substLoan ℓ_new ℓ_old) =
      (substGRegionAbsDedup gs ntc tyVarsOfReg A).substLoan ℓ_new ℓ_old := by
  simp only [RegionAbs.substLoan, substGRegionAbsDedup, List.flatMap_map, List.map_flatMap]
  congr 1; exact flatMap_eq_of_mem fun e _ => substGAbsProjDedup_substLoan gs ntc tyVarsOfReg ℓ_new ℓ_old e

theorem substGAbsProjDedup_substSym (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (σ : SymId) (w : SymVal) (e : AbsProjEntry) :
    substGAbsProjDedup gs ntc tyVarsOfReg (e.substSym σ w) =
      (substGAbsProjDedup gs ntc tyVarsOfReg e).map (AbsProjEntry.substSym σ (substGSymVal gs ntc w)) := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [AbsProjEntry.substSym, substGAbsProjDedup, substGAbsProjDedup?]
    split <;> simp [AbsProjEntry.substSym]
  | loanMut _ _ | borrowShr _ _ =>
    simp [AbsProjEntry.substSym, substGAbsProjDedup, substGAbsProjDedup?]
  | borrowMut _ _ | loanShr _ _ =>
    simp [AbsProjEntry.substSym, substGAbsProjDedup, substGAbsProjDedup?, substGSymVal_substSym]

theorem substGRegionAbsDedup_substSym (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (σ : SymId) (w : SymVal) (A : RegionAbs) :
    substGRegionAbsDedup gs ntc tyVarsOfReg (A.substSym σ w) =
      (substGRegionAbsDedup gs ntc tyVarsOfReg A).substSym σ (substGSymVal gs ntc w) := by
  simp only [RegionAbs.substSym, substGRegionAbsDedup, List.flatMap_map, List.map_flatMap]
  congr 1; exact flatMap_eq_of_mem fun e _ => substGAbsProjDedup_substSym gs ntc tyVarsOfReg σ w e

/-! ### Per-Region Leaf Partitioning (`restrictEntryToRegion`, `splitRegionAbsByLeaves`) -/

theorem restrictEntryToRegion_spec {ρ : RegionVar} {e e' : AbsProjEntry}
    (h : restrictEntryToRegion ρ e = some e') :
    ρ ∈ e.regions ∧ e'.regions = [ρ] ∧ e'.symId? = e.symId? ∧
      e'.ty? = e.ty? ∧ e'.isActiveLoan = e.isActiveLoan ∧ e'.kind = e.kind := by
  cases e with
  | projLoans σ τ R =>
    simp only [restrictEntryToRegion] at h
    split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      exact ⟨List.contains_iff_mem.mp hc, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | projBorrows σ τ R =>
    simp only [restrictEntryToRegion] at h
    split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      exact ⟨List.contains_iff_mem.mp hc, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | symProj σ τ R il =>
    simp only [restrictEntryToRegion] at h
    split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      exact ⟨List.contains_iff_mem.mp hc, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
    simp [restrictEntryToRegion] at h

theorem restrictEntryToRegion_regions_eq {ρ : RegionVar} {e e' : AbsProjEntry}
    (h : restrictEntryToRegion ρ e = some e') : e'.regions = [ρ] :=
  (restrictEntryToRegion_spec h).2.1

theorem restrictEntryToRegion_isSome_iff (ρ : RegionVar) (e : AbsProjEntry)
    (hproj : e.symId?.isSome = true) :
    (restrictEntryToRegion ρ e).isSome = true ↔ ρ ∈ e.regions := by
  cases e with
  | projLoans _ _ R | projBorrows _ _ R | symProj _ _ R _ =>
    simp only [restrictEntryToRegion, AbsProjEntry.regions]
    by_cases hρ : ρ ∈ R <;> simp [hρ]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
    simp [AbsProjEntry.symId?] at hproj

theorem splitEntryAcrossRegions_regions_eq (ρs : List RegionVar) (e : AbsProjEntry) :
    (ρs.filterMap (restrictEntryToRegion · e)).flatMap AbsProjEntry.regions =
      ρs.filter (fun ρ => e.regions.contains ρ) := by
  induction ρs with
  | nil => rfl
  | cons ρ rest ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases e with
    | projLoans σ τ R | projBorrows σ τ R | symProj σ τ R _ =>
      simp only [restrictEntryToRegion, AbsProjEntry.regions, List.contains_iff_mem] at ih ⊢
      by_cases hρ : ρ ∈ R <;> simp [hρ, ih, AbsProjEntry.regions]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
      simp [restrictEntryToRegion, AbsProjEntry.regions] at ih ⊢; exact ih

theorem splitEntryAcrossRegions_nodup {ρs : List RegionVar} (hnd : ρs.Nodup) (e : AbsProjEntry) :
    ((ρs.filterMap (restrictEntryToRegion · e)).flatMap AbsProjEntry.regions).Nodup := by
  rw [splitEntryAcrossRegions_regions_eq]
  exact hnd.filter _

theorem splitEntryAcrossRegions_mem_iff {ρs : List RegionVar} (e : AbsProjEntry)
    (_hproj : e.symId?.isSome = true) (hsub : ∀ ρ ∈ e.regions, ρ ∈ ρs) (ρ : RegionVar) :
    ρ ∈ (ρs.filterMap (restrictEntryToRegion · e)).flatMap AbsProjEntry.regions ↔
      ρ ∈ e.regions := by
  rw [splitEntryAcrossRegions_regions_eq, List.mem_filter, List.contains_iff_mem]
  exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨hsub ρ hr, hr⟩⟩

theorem splitRegionAbsByLeaves_regions (aidFor : RegionVar → AbsId)
    (parentsFor : RegionVar → List AbsId) (ρs : List RegionVar) (A : RegionAbs) :
    (splitRegionAbsByLeaves aidFor parentsFor ρs A).flatMap RegionAbs.regions = ρs := by
  simp [splitRegionAbsByLeaves, splitAbsPerRegion, List.flatMap_map]

theorem splitRegionAbsByLeaves_nodup (aidFor : RegionVar → AbsId)
    (parentsFor : RegionVar → List AbsId) {ρs : List RegionVar} (hnd : ρs.Nodup) (A : RegionAbs) :
    ((splitRegionAbsByLeaves aidFor parentsFor ρs A).flatMap RegionAbs.regions).Nodup := by
  rw [splitRegionAbsByLeaves_regions]
  exact hnd

theorem splitRegionAbsByLeaves_mem_iff (aidFor : RegionVar → AbsId)
    (parentsFor : RegionVar → List AbsId) (ρs : List RegionVar) (A : RegionAbs)
    {e : AbsProjEntry} (he : e ∈ A.entries) (hproj : e.symId?.isSome = true)
    (hsub : ∀ ρ ∈ e.regions, ρ ∈ ρs) (ρ : RegionVar) :
    ρ ∈ e.regions ↔
      ∃ A' ∈ splitRegionAbsByLeaves aidFor parentsFor ρs A,
        A'.regions = [ρ] ∧ ∃ e' ∈ A'.entries, restrictEntryToRegion ρ e = some e' := by
  constructor
  · intro hρ
    refine ⟨RegionAbs.mk (aidFor ρ) [ρ] (parentsFor ρ) (splitEntriesByRegion ρ A.entries) A.canEnd,
      ?_, rfl, ?_⟩
    · simp only [splitRegionAbsByLeaves, splitAbsPerRegion, List.mem_map]
      exact ⟨ρ, hsub ρ hρ, rfl⟩
    · have his := (restrictEntryToRegion_isSome_iff ρ e hproj).mpr hρ
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp his
      exact ⟨e', List.mem_filterMap.mpr ⟨e, he, he'⟩, he'⟩
  · rintro ⟨A', _, _, e', _, hr⟩
    exact (restrictEntryToRegion_spec hr).1

/-- Combined Mode-2 repeated-lifetime fan-out & per-region leaf partition theorem:
    every projector produced by `substGAbsProjDedup` partitions cleanly across `ρ ∈ ρs` (`ρs.Nodup`)
    with NO duplicate region coverage and exact conservation of `R'`, without requiring
    `(τ'.allRegions).Nodup` (covering e.g. `T = (&'2 mut U, &'2 mut V)`). -/
theorem substGAbsProjDedup_split_conserves (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {e e' : AbsProjEntry}
    (hmem : e' ∈ substGAbsProjDedup gs ntc tyVarsOfReg e) (hproj : e'.symId?.isSome = true)
    {ρs : List RegionVar} (hnd : ρs.Nodup) (hsub : ∀ ρ ∈ e'.regions, ρ ∈ ρs) :
    e'.regions.Nodup ∧ e'.regions ≠ [] ∧ .erased ∉ e'.regions ∧
      ((ρs.filterMap (restrictEntryToRegion · e')).flatMap AbsProjEntry.regions).Nodup ∧
      (∀ ρ, ρ ∈ (ρs.filterMap (restrictEntryToRegion · e')).flatMap AbsProjEntry.regions ↔
        ρ ∈ e'.regions) := by
  obtain ⟨_, _, _, hndR, hneR, herR, _⟩ := substGAbsProjDedup_mask_inv gs ntc tyVarsOfReg hmem hproj
  exact ⟨hndR, hneR, herR, splitEntryAcrossRegions_nodup hnd e',
    splitEntryAcrossRegions_mem_iff e' hproj hsub⟩

end AbsFanoutSubst

/-! ## Section 4: Whole-State Substitution (`substGSymState`) & Frame / Hole / Freshness Preservation -/

section StateSubst

/-- Whole-state Mode-2 generic substitution mapping `locals`, `anons`, `staticLoans`, and `abs`. -/
def substGSymState (gs : GenSubst) (numTraitClauses : Nat := 0)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) : SymState :=
  { locals := Ω.locals.map (fun _ slot => substGLocalSlot gs numTraitClauses slot)
    anons := Ω.anons.map (fun _ val => substGSymVal gs numTraitClauses val)
    staticLoans := Ω.staticLoans.map (fun _ ty => gs.substSymTy numTraitClauses ty)
    abs := Ω.abs.map (substGRegionAbsDedup gs numTraitClauses tyVarsOfReg) }

@[simp] theorem substGSymState_empty (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) :
    substGSymState gs ntc tyVarsOfReg SymState.empty = SymState.empty := by
  refine SymState.ext ?_ ?_ ?_ rfl
  all_goals apply Std.ExtTreeMap.ext_getElem?; intro k
  · simp [substGSymState, SymState.empty]
  · simp [substGSymState, SymState.empty]
  · simp [substGSymState, SymState.empty]

/-! ### Lookup & Update Commutation -/

@[simp] theorem getLocal?_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (x : LocalId) :
    (substGSymState gs ntc tyVarsOfReg Ω).getLocal? x =
      (Ω.getLocal? x).map (substGLocalSlot gs ntc) := by
  simp [SymState.getLocal?, substGSymState, Std.ExtTreeMap.getElem?_map]

theorem setLocal_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (x : LocalId) (s : LocalSlot) :
    substGSymState gs ntc tyVarsOfReg (Ω.setLocal x s) =
      (substGSymState gs ntc tyVarsOfReg Ω).setLocal x (substGLocalSlot gs ntc s) := by
  refine SymState.ext ?_ rfl rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  change (substGSymState gs ntc tyVarsOfReg (Ω.setLocal x s)).getLocal? k =
    ((substGSymState gs ntc tyVarsOfReg Ω).setLocal x (substGLocalSlot gs ntc s)).getLocal? k
  by_cases hkx : x = k
  · subst hkx; simp [SymState.getLocal?_setLocal_self]
  · simp [SymState.getLocal?_setLocal_ne _ _ hkx]

theorem eraseLocal_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (x : LocalId) :
    substGSymState gs ntc tyVarsOfReg (Ω.eraseLocal x) =
      (substGSymState gs ntc tyVarsOfReg Ω).eraseLocal x := by
  refine SymState.ext ?_ rfl rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  change (substGSymState gs ntc tyVarsOfReg (Ω.eraseLocal x)).getLocal? k =
    ((substGSymState gs ntc tyVarsOfReg Ω).eraseLocal x).getLocal? k
  by_cases hkx : x = k
  · subst hkx; simp
  · simp [hkx]

@[simp] theorem getAnon?_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (u : LLBC.Unnamed) :
    (substGSymState gs ntc tyVarsOfReg Ω).getAnon? u =
      (Ω.getAnon? u).map (substGSymVal gs ntc) := by
  simp [SymState.getAnon?, substGSymState, Std.ExtTreeMap.getElem?_map]

theorem setAnon_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) :
    substGSymState gs ntc tyVarsOfReg (Ω.setAnon u v) =
      (substGSymState gs ntc tyVarsOfReg Ω).setAnon u (substGSymVal gs ntc v) := by
  refine SymState.ext rfl ?_ rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  change (substGSymState gs ntc tyVarsOfReg (Ω.setAnon u v)).getAnon? k =
    ((substGSymState gs ntc tyVarsOfReg Ω).setAnon u (substGSymVal gs ntc v)).getAnon? k
  by_cases hku : u = k
  · subst hku; simp [SymState.getAnon?_setAnon_self]
  · simp [SymState.getAnon?_setAnon_ne _ _ hku]

theorem eraseAnon_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (u : LLBC.Unnamed) :
    substGSymState gs ntc tyVarsOfReg (Ω.eraseAnon u) =
      (substGSymState gs ntc tyVarsOfReg Ω).eraseAnon u := by
  refine SymState.ext rfl ?_ rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  change (substGSymState gs ntc tyVarsOfReg (Ω.eraseAnon u)).getAnon? k =
    ((substGSymState gs ntc tyVarsOfReg Ω).eraseAnon u).getAnon? k
  by_cases hku : u = k
  · subst hku; simp
  · simp [hku]

@[simp] theorem getStaticLoan?_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).getStaticLoan? ℓ =
      (Ω.getStaticLoan? ℓ).map (gs.substSymTy ntc) := by
  simp [SymState.getStaticLoan?, substGSymState, Std.ExtTreeMap.getElem?_map]

theorem setStaticLoan_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) :
    substGSymState gs ntc tyVarsOfReg (Ω.setStaticLoan ℓ ty) =
      (substGSymState gs ntc tyVarsOfReg Ω).setStaticLoan ℓ (gs.substSymTy ntc ty) := by
  refine SymState.ext rfl rfl ?_ rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  change (substGSymState gs ntc tyVarsOfReg (Ω.setStaticLoan ℓ ty)).getStaticLoan? k =
    ((substGSymState gs ntc tyVarsOfReg Ω).setStaticLoan ℓ (gs.substSymTy ntc ty)).getStaticLoan? k
  by_cases hkℓ : ℓ = k
  · subst hkℓ; simp
  · simp [hkℓ]

@[simp] theorem findAbs?_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) :
    (substGSymState gs ntc tyVarsOfReg Ω).findAbs? aid =
      (Ω.findAbs? aid).map (substGRegionAbsDedup gs ntc tyVarsOfReg) := by
  simp [SymState.findAbs?, substGSymState, List.find?_map, Function.comp_def]

theorem pushAbs_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (A : RegionAbs) :
    substGSymState gs ntc tyVarsOfReg (Ω.pushAbs A) =
      (substGSymState gs ntc tyVarsOfReg Ω).pushAbs
        (substGRegionAbsDedup gs ntc tyVarsOfReg A) := by
  simp [substGSymState, SymState.pushAbs, List.map_append]

theorem pushAbsList_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (As : List RegionAbs) :
    substGSymState gs ntc tyVarsOfReg (Ω.pushAbsList As) =
      (substGSymState gs ntc tyVarsOfReg Ω).pushAbsList
        (As.map (substGRegionAbsDedup gs ntc tyVarsOfReg)) := by
  simp [substGSymState, SymState.pushAbsList, List.map_append]

theorem removeAbs_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) :
    substGSymState gs ntc tyVarsOfReg (Ω.removeAbs aid) =
      (substGSymState gs ntc tyVarsOfReg Ω).removeAbs aid := by
  refine SymState.ext rfl rfl rfl ?_
  simp only [substGSymState, SymState.removeAbs]
  induction Ω.abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.filter_cons, List.map_cons]
    by_cases hc : (A.id != aid) = true
    · simp [hc, substGRegionAbsDedup_id, ih]
    · have hf : (A.id != aid) = false := Bool.eq_false_iff.mpr hc
      simp [hf, substGRegionAbsDedup_id, ih]

theorem removeParentAll_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) :
    substGSymState gs ntc tyVarsOfReg (Ω.removeParentAll aid) =
      (substGSymState gs ntc tyVarsOfReg Ω).removeParentAll aid := by
  refine SymState.ext rfl rfl rfl ?_
  simp only [substGSymState, SymState.removeParentAll, List.map_map, Function.comp_def]
  exact List.map_congr_left fun A _ => by simp [substGRegionAbsDedup, RegionAbs.removeParent]

theorem rewriteParentAll_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (a_new a_old : AbsId) :
    substGSymState gs ntc tyVarsOfReg (Ω.rewriteParentAll a_new a_old) =
      (substGSymState gs ntc tyVarsOfReg Ω).rewriteParentAll a_new a_old := by
  refine SymState.ext rfl rfl rfl ?_
  simp only [substGSymState, SymState.rewriteParentAll, List.map_map, Function.comp_def]
  exact List.map_congr_left fun A _ => by simp [substGRegionAbsDedup, RegionAbs.rewriteParent]

/-! ### Hole Read/Write & Storage Operations Under `substGSymState` -/

theorem read?_substGSymHole (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) :
    (substGSymHole gs ntc h).read? (substGSymState gs ntc tyVarsOfReg Ω) =
      some (substGSymVal gs ntc v) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hg : Ω.getLocal? x <;> simp only [hg] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    simp only [substGSymHole, SymHole.read?, getLocal?_substGSymState, hg, Option.map_some,
      substGLocalSlot]
    exact substGSymVal_extract? gs ntc hread
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hg : Ω.getAnon? u <;> simp only [hg] at hread <;> try contradiction
    simp only [substGSymHole, SymHole.read?, getAnon?_substGSymState, hg, Option.map_some]
    exact substGSymVal_extract? gs ntc hread

theorem write?_substGSymHole (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    (hwrite : h.write? Ω w = some Ω') :
    (substGSymHole gs ntc h).write? (substGSymState gs ntc tyVarsOfReg Ω)
        (substGSymVal gs ntc w) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hwrite
    cases hg : Ω.getLocal? x <;> simp only [hg] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    rename_i v
    split at hwrite <;> try contradiction
    rename_i hex
    injection hwrite with hEq; subst hEq
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hex
    have hex' : ((substGSymValCtx gs ntc C).extract? (substGSymVal gs ntc v)).isSome = true := by
      simp [substGSymVal_extract? gs ntc hu]
    simp only [substGSymHole, SymHole.write?, getLocal?_substGSymState, hg, Option.map_some,
      substGLocalSlot, hex', ↓reduceIte, Option.some.injEq]
    rw [← substGSymVal_plug, setLocal_substGSymState]
    rfl
  | anonHole u C =>
    simp only [SymHole.write?] at hwrite
    cases hg : Ω.getAnon? u <;> simp only [hg] at hwrite <;> try contradiction
    rename_i v
    split at hwrite <;> try contradiction
    rename_i hex
    injection hwrite with hEq; subst hEq
    obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.mp hex
    have hex' : ((substGSymValCtx gs ntc C).extract? (substGSymVal gs ntc v)).isSome = true := by
      simp [substGSymVal_extract? gs ntc hw₀]
    simp only [substGSymHole, SymHole.write?, getAnon?_substGSymState, hg, Option.map_some,
      hex', ↓reduceIte, Option.some.injEq]
    rw [← substGSymVal_plug, setAnon_substGSymState]

theorem storageLive_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (x : LocalId) (ty : SymTy) :
    substGSymState gs ntc tyVarsOfReg (Ω.storageLive x ty) =
      (substGSymState gs ntc tyVarsOfReg Ω).storageLive x (gs.substSymTy ntc ty) := by
  simp [SymState.storageLive, setLocal_substGSymState, substGLocalSlot]

theorem killLocal_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (hk : Ω.killLocal x ty = some Ω')
    (hplain' : ∀ v, Ω.getLocal? x = some (.live v) →
      (substGSymVal gs ntc v).isPlainOrBot = true) :
    (substGSymState gs ntc tyVarsOfReg Ω).killLocal x (gs.substSymTy ntc ty) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  obtain ⟨v, hx, _, rfl⟩ := SymState.killLocal_spec hk
  have hp' := hplain' v hx
  simp only [SymState.killLocal, getLocal?_substGSymState, hx, Option.map_some, substGLocalSlot,
    hp', ↓reduceIte, Option.some.injEq]
  rw [setLocal_substGSymState]; rfl

theorem allocAnonAt_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {x : LocalId}
    {u : LLBC.Unnamed} {ty : SymTy}
    (ha : Ω.allocAnonAt x u ty = some Ω')
    (hsb : ∀ v, Ω.getLocal? x = some (.live v) → symBTypesHaveBorrows v = true) :
    (substGSymState gs ntc tyVarsOfReg Ω).allocAnonAt x u (gs.substSymTy ntc ty) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  obtain ⟨v, hx, hnp, hno, hfr, rfl⟩ := SymState.allocAnonAt_spec ha
  have hnp' : (substGSymVal gs ntc v).isPlainOrBot = false :=
    substGSymVal_isPlainOrBot_false gs ntc (hsb v hx) hnp
  have hno' : (substGSymVal gs ntc v).hasLoans = false := by
    simpa using hno
  have hnone : ((substGSymState gs ntc tyVarsOfReg Ω).getAnon? u).isNone = true := by
    have hgu : Ω.getAnon? u = none := hfr
    simp [getAnon?_substGSymState, hgu]
  simp only [SymState.allocAnonAt, getLocal?_substGSymState, hx, Option.map_some, substGLocalSlot,
    hnp', hno', hnone, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq]
  simp [setLocal_substGSymState, setAnon_substGSymState, substGLocalSlot]

/-! ### Occurrence, Freshness, & Uniqueness Preservation Under `substGSymState` -/

private theorem substGSymState_getLocal?_live_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (x : LocalId) (v' : SymVal) :
    (substGSymState gs ntc tyVarsOfReg Ω).getLocal? x = some (.live v') ↔
      ∃ v, Ω.getLocal? x = some (.live v) ∧ substGSymVal gs ntc v = v' := by
  rw [getLocal?_substGSymState]
  cases Ω.getLocal? x with
  | none => simp
  | some slot => cases slot <;> simp [substGLocalSlot, eq_comm]

private theorem substGSymState_getAnon?_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (u : LLBC.Unnamed) (v' : SymVal) :
    (substGSymState gs ntc tyVarsOfReg Ω).getAnon? u = some v' ↔
      ∃ v, Ω.getAnon? u = some v ∧ substGSymVal gs ntc v = v' := by
  rw [getAnon?_substGSymState]
  cases Ω.getAnon? u <;> simp [eq_comm]

theorem containsLoan_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [SymState.containsLoan, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff, getStaticLoan?_substGSymState, Option.isSome_map]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | hstat | ⟨A', hA', hc⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
    · exact Or.inr (Or.inr (Or.inl hstat))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact Or.inr (Or.inr (Or.inr ⟨A, hA, by simpa using hc⟩))
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hstat | ⟨A, hA, hc⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩)
    · exact Or.inr (Or.inr (Or.inl hstat))
    · exact Or.inr (Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, by simpa using hc⟩))

theorem containsLoanMut_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  simp only [SymState.containsLoanMut, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | ⟨A', hA', hc⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact Or.inr (Or.inr ⟨A, hA, by simpa using hc⟩)
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩)
    · exact Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, by simpa using hc⟩)

theorem containsLoanShr_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  simp only [SymState.containsLoanShr, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff, getStaticLoan?_substGSymState, Option.isSome_map]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | hstat | ⟨A', hA', hc⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
    · exact Or.inr (Or.inr (Or.inl hstat))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact Or.inr (Or.inr (Or.inr ⟨A, hA, by simpa using hc⟩))
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hstat | ⟨A, hA, hc⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩)
    · exact Or.inr (Or.inr (Or.inl hstat))
    · exact Or.inr (Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, by simpa using hc⟩))

theorem containsBorrowMut_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := by
  simp only [SymState.containsBorrowMut, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | ⟨A', hA', hc⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact Or.inr (Or.inr ⟨A, hA, by simpa using hc⟩)
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩)
    · exact Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, by simpa using hc⟩)

theorem containsBorrowShrRes_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [SymState.containsBorrowShrRes, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | ⟨A', hA', hc⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact Or.inr (Or.inr ⟨A, hA, (containsBorrowShrRes_substGRegionAbsDedup_iff gs ntc tyVarsOfReg ℓ A).mp hc⟩)
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩)
    · exact Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩,
        (containsBorrowShrRes_substGRegionAbsDedup_iff gs ntc tyVarsOfReg ℓ A).mpr hc⟩)

theorem containsBorrowRes_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsBorrowRes ℓ ↔ Ω.containsBorrowRes ℓ := by
  simp only [SymState.containsBorrowRes, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr ⟨u, v, hu, by simpa using hv⟩
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩

theorem containsSym_substGSymState_imp (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {σ : SymId}
    (h : (substGSymState gs ntc tyVarsOfReg Ω).containsSym σ) :
    Ω.containsSym σ := by
  simp only [SymState.containsSym, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff] at h
  rcases h with ⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | ⟨A', hA', hc⟩
  · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    exact Or.inr (Or.inr ⟨A, hA, containsSym_substGRegionAbsDedup_imp gs ntc tyVarsOfReg hc⟩)

@[simp] theorem loanFresh_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).LoanFresh ℓ ↔ Ω.LoanFresh ℓ := by
  simp [SymState.LoanFresh, containsLoan_substGSymState_iff]

@[simp] theorem anonFresh_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (u : LLBC.Unnamed) :
    (substGSymState gs ntc tyVarsOfReg Ω).AnonFresh u ↔ Ω.AnonFresh u := by
  simp [SymState.AnonFresh, getAnon?_substGSymState]

@[simp] theorem allAbsIds_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) :
    (substGSymState gs ntc tyVarsOfReg Ω).allAbsIds = Ω.allAbsIds := by
  simp [SymState.allAbsIds, substGSymState, List.map_map, Function.comp_def]

@[simp] theorem containsAbsId_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsAbsId aid ↔ Ω.containsAbsId aid := by
  simp [← mem_allAbsIds_iff_containsAbsId]

@[simp] theorem absIdFresh_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) :
    (substGSymState gs ntc tyVarsOfReg Ω).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := by
  simp [SymState.AbsIdFresh, containsAbsId_substGSymState_iff]

@[simp] theorem uniqueAbsAt_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) :
    (substGSymState gs ntc tyVarsOfReg Ω).UniqueAbsAt aid ↔ Ω.UniqueAbsAt aid := by
  simp only [SymState.UniqueAbsAt, substGSymState]
  rw [countP_map_eq Ω.abs (substGRegionAbsDedup gs ntc tyVarsOfReg)
    (fun A => A.id == aid) (fun A => A.id == aid) (fun _ _ => rfl)]

theorem symFresh_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {σ : SymId}
    (hf : Ω.SymFresh σ) : (substGSymState gs ntc tyVarsOfReg Ω).SymFresh σ :=
  fun hc => hf (containsSym_substGSymState_imp gs ntc tyVarsOfReg hc)

@[simp] theorem absCountBorrowMut_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).absCountBorrowMut ℓ = Ω.absCountBorrowMut ℓ := by
  simp only [SymState.absCountBorrowMut, substGSymState, List.map_map, Function.comp_def]
  congr 1; exact List.map_congr_left fun A _ => countBorrowMut_substGRegionAbsDedup gs ntc tyVarsOfReg ℓ A

theorem atMostOneBorrowMut_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).AtMostOneBorrowMut ℓ ↔ Ω.AtMostOneBorrowMut ℓ := by
  simp only [SymState.AtMostOneBorrowMut, substGSymState_getLocal?_live_iff,
    substGSymState_getAnon?_iff, absCountBorrowMut_substGSymState]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, h6, ?_, ?_⟩
    · intro x v hx; simpa using h1 x _ ⟨v, hx, rfl⟩
    · intro u v hu; simpa using h2 u _ ⟨v, hu, rfl⟩
    · intro x₁ x₂ v₁ v₂ hne hx₁ hx₂ hv₁
      simpa using h3 x₁ x₂ _ _ hne ⟨v₁, hx₁, rfl⟩ ⟨v₂, hx₂, rfl⟩ (by simpa using hv₁)
    · intro u₁ u₂ v₁ v₂ hne hu₁ hu₂ hv₁
      simpa using h4 u₁ u₂ _ _ hne ⟨v₁, hu₁, rfl⟩ ⟨v₂, hu₂, rfl⟩ (by simpa using hv₁)
    · intro x u v₁ v₂ hx hu hv₁
      simpa using h5 x u _ _ ⟨v₁, hx, rfl⟩ ⟨v₂, hu, rfl⟩ (by simpa using hv₁)
    · rintro ⟨⟨x, v, hx, hv⟩, hc⟩; exact h7 ⟨⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩, hc⟩
    · rintro ⟨⟨u, v, hu, hv⟩, hc⟩; exact h8 ⟨⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩, hc⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, h6, ?_, ?_⟩
    · rintro x _ ⟨v, hx, rfl⟩; simpa using h1 x v hx
    · rintro u _ ⟨v, hu, rfl⟩; simpa using h2 u v hu
    · rintro x₁ x₂ _ _ hne ⟨v₁, hx₁, rfl⟩ ⟨v₂, hx₂, rfl⟩ hv₁
      simpa using h3 x₁ x₂ v₁ v₂ hne hx₁ hx₂ (by simpa using hv₁)
    · rintro u₁ u₂ _ _ hne ⟨v₁, hu₁, rfl⟩ ⟨v₂, hu₂, rfl⟩ hv₁
      simpa using h4 u₁ u₂ v₁ v₂ hne hu₁ hu₂ (by simpa using hv₁)
    · rintro x u _ _ ⟨v₁, hx, rfl⟩ ⟨v₂, hu, rfl⟩ hv₁
      simpa using h5 x u v₁ v₂ hx hu (by simpa using hv₁)
    · rintro ⟨⟨x, _, ⟨v, hx, rfl⟩, hv⟩, hc⟩; exact h7 ⟨⟨x, v, hx, by simpa using hv⟩, hc⟩
    · rintro ⟨⟨u, _, ⟨v, hu, rfl⟩, hv⟩, hc⟩; exact h8 ⟨⟨u, v, hu, by simpa using hv⟩, hc⟩

theorem validSubstLoan_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).ValidSubstLoan ℓ ↔ Ω.ValidSubstLoan ℓ := by
  simp only [SymState.ValidSubstLoan, containsLoanMut_substGSymState_iff,
    atMostOneBorrowMut_substGSymState_iff, containsLoanShr_substGSymState_iff,
    containsBorrowShrRes_substGSymState_iff, containsBorrowMut_substGSymState_iff]

theorem substGSymState_substLoan (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) :
    substGSymState gs ntc tyVarsOfReg (Ω.substLoan ℓ_new ℓ_old) =
      (substGSymState gs ntc tyVarsOfReg Ω).substLoan ℓ_new ℓ_old := by
  refine SymState.ext ?_ ?_ rfl ?_
  · apply Std.ExtTreeMap.ext_getElem?; intro x
    change (substGSymState gs ntc tyVarsOfReg (Ω.substLoan ℓ_new ℓ_old)).getLocal? x =
      ((substGSymState gs ntc tyVarsOfReg Ω).substLoan ℓ_new ℓ_old).getLocal? x
    simp only [getLocal?_substGSymState, SymState.substLoan_getLocal?, Option.map_map]
    cases Ω.getLocal? x with
    | none => rfl
    | some slot =>
      cases slot <;> simp [substGLocalSlot, LocalSlot.substLoan, substGSymVal_substLoan]
  · apply Std.ExtTreeMap.ext_getElem?; intro u
    change (substGSymState gs ntc tyVarsOfReg (Ω.substLoan ℓ_new ℓ_old)).getAnon? u =
      ((substGSymState gs ntc tyVarsOfReg Ω).substLoan ℓ_new ℓ_old).getAnon? u
    simp only [getAnon?_substGSymState, SymState.substLoan_getAnon?, Option.map_map]
    cases Ω.getAnon? u with
    | none => rfl
    | some v => simp [substGSymVal_substLoan]
  · simp only [substGSymState, SymState.substLoan, List.map_map, Function.comp_def]
    exact List.map_congr_left fun A _ => substGRegionAbsDedup_substLoan gs ntc tyVarsOfReg ℓ_new ℓ_old A

theorem substGSymState_substSym (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (σ : SymId) (w : SymVal) :
    substGSymState gs ntc tyVarsOfReg (Ω.substSym σ w) =
      (substGSymState gs ntc tyVarsOfReg Ω).substSym σ (substGSymVal gs ntc w) := by
  refine SymState.ext ?_ ?_ rfl ?_
  · apply Std.ExtTreeMap.ext_getElem?; intro x
    change (substGSymState gs ntc tyVarsOfReg (Ω.substSym σ w)).getLocal? x =
      ((substGSymState gs ntc tyVarsOfReg Ω).substSym σ (substGSymVal gs ntc w)).getLocal? x
    simp only [getLocal?_substGSymState, SymState.substSym_getLocal?, Option.map_map]
    cases Ω.getLocal? x with
    | none => rfl
    | some slot =>
      cases slot <;> simp [substGLocalSlot, LocalSlot.substSym, substGSymVal_substSym]
  · apply Std.ExtTreeMap.ext_getElem?; intro u
    change (substGSymState gs ntc tyVarsOfReg (Ω.substSym σ w)).getAnon? u =
      ((substGSymState gs ntc tyVarsOfReg Ω).substSym σ (substGSymVal gs ntc w)).getAnon? u
    cases hg : Ω.getAnon? u with
    | none =>
      simp [SymState.getAnon?, substGSymState, SymState.substSym, Std.ExtTreeMap.getElem?_map] at hg ⊢
      simp [hg]
    | some v =>
      simp only [SymState.getAnon?, substGSymState, SymState.substSym, Std.ExtTreeMap.getElem?_map,
        Option.map_map] at hg ⊢
      simp [hg, substGSymVal_substSym]
  · simp only [substGSymState, SymState.substSym, List.map_map, Function.comp_def]
    exact List.map_congr_left fun A _ => substGRegionAbsDedup_substSym gs ntc tyVarsOfReg σ w A

end StateSubst

/-! ## Section 5: Kernel-Checked `private example` Canaries (`by cbv`) -/

section FanoutCanaries

private abbrev fU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev fU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev fr0 : RegionVar := .free 0
private abbrev fr2 : RegionVar := .free 2

-- Canary 1: `T = u64` (borrow-free): `.sym 1 (.typeVar 0)` stays `.sym 1 u64` and
-- `.projLoans 1 (.typeVar 0) [r0]` drops cleanly to `[]`.
private example :
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => fr0, tySubst := fun _ => fU64 }
    let tv : RegionVar → List TypeVarId := fun _ => [0]
    substGSymVal gs 0 (.sym 1 (.typeVar 0)) = .sym 1 fU64 ∧
    substGAbsProjDedup? gs 0 tv (.projLoans 1 (.typeVar 0) [fr0]) = none ∧
    substGAbsProjDedup gs 0 tv (.projLoans 1 (.typeVar 0) [fr0]) = [] := by
  cbv

-- Canary 2: `T = (&'2 mut u32, &'2 mut u64)` (repeated lifetime `'2`!):
-- `.sym 1 (.typeVar 0)` upgrades to `.symB 1 T`, `.projLoans 1 (.typeVar 0) [r0]` deduplicates
-- cleanly to `[.projLoans 1 T [r2]]` (`R'.Nodup`!), and `splitRegionAbsByLeaves` yields a single
-- `[r2]` slice with zero duplicate coverage.
private example :
    let τ : SymTy := .tuple [.ref fr2 fU32 .Mut, .ref fr2 fU64 .Mut]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => fr0, tySubst := fun _ => τ }
    let tv : RegionVar → List TypeVarId := fun _ => [0]
    let eOut := substGAbsProjDedup gs 0 tv (.projLoans 1 (.typeVar 0) [fr0])
    let AIn : RegionAbs := { id := 7, regions := [fr0], entries := [.projLoans 1 (.typeVar 0) [fr0]] }
    let ADedup := substGRegionAbsDedup gs 0 tv AIn
    let slices := splitRegionAbsByLeaves (fun r => match r with | .free k => k | _ => 99) (fun _ => []) [fr0, fr2] ADedup
    substGSymVal gs 0 (.sym 1 (.typeVar 0)) = .symB 1 τ ∧
    eOut = [.projLoans 1 τ [fr2]] ∧
    ADedup.regions = [fr0, fr2] ∧
    slices =
      [ { id := 0, regions := [fr0], parents := [], entries := [], canEnd := true },
        { id := 2, regions := [fr2], parents := [], entries := [.projLoans 1 τ [fr2]], canEnd := true } ] := by
  cbv

-- Canary 3: `T = (&'2 u32, &'2 u64)` (shared repeated-lifetime pair, 0-`HiTy` `.symProj` link!):
-- `.symProj` link survives with `isZeroHiTyLinkShape τ = true` and deduplicated mask `[r2]`.
private example :
    let τ : SymTy := .tuple [.ref fr2 fU32 .Shared, .ref fr2 fU64 .Shared]
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => fr0, tySubst := fun _ => τ }
    let tv : RegionVar → List TypeVarId := fun _ => [0]
    isZeroHiTyLinkShape τ = true ∧
    substGSymVal gs 0 (.sym 1 (.typeVar 0)) = .symB 1 τ ∧
    substGAbsProjDedup? gs 0 tv (.symProj 1 (.typeVar 0) [fr0] true) =
      some (.symProj 1 τ [fr2] true) ∧
    substGAbsProjDedup gs 0 tv (.symProj 1 (.typeVar 0) [fr0] true) =
      [.symProj 1 τ [fr2] true] := by
  cbv

end FanoutCanaries

end Gen

end Aeneas.Sym
