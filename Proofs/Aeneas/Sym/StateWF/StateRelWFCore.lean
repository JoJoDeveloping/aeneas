import Proofs.Aeneas.Sym.StateWF.CountingWF

/-!
# State Refinement, `ToAbs`, `MergeAbs`, `ExpandSymEnum`, & `JoinBranches` Well-Formedness (`Aeneas.Sym.StateWF.StateRelWF`)

Proves preservation of `PartialStateWF`, `CountingWF`, and `StateWF` across symbolic state
coarsening / refinement (`Proofs.Aeneas.Sym.StateRelAndJoin`, `M25`):
1. **Section 1 — `ToAbs` & `MergeAbs` Structural + Counting Conservation**:
   - `ToAbs` produces `AbsWF` / `AbsEntryMaskWF` / `parents = []` / `canEnd = true` abstractions
     with exact loan/borrow/projector count transfer from `v` into `As`.
   - `MergeAbs` (`union`, `mutCancel`, `shrCancel`, `projCancel` via bidirectional `projMaskMatch`)
     preserves `AbsWF`, `AbsEntryMaskWF`, `ParentsWF`, and `CountingWF`.
2. **Section 2 — `PartialStateWF` & `CountingWF` Preservation Across `StateRelStepRel`**:
   - Covers every constructor of `StateRelStepRel` (`valToSym`, `valToSymB`, `weakenToBot`,
     `substSymB`, `moveToAnon`, `eraseAnon`, `eraseAllAnons`, `anonToAbs`, `borToAbs`,
     `freshMutLoanAbs`, `reborrowMutBorAbs`, `reborrowMutLoanAbs`, `freshSharedLoan`,
     `freshSharedBorrow`, `splitProjTuple`, `splitProjAdt`, `splitProjRegions`, `mergeAbs`,
     `mergeParentChild`, `absEndSharedLoanDrop`, `absEndDupSharedBorrow`, `absPerm`, `clearAbs`,
     `pushEmptyAbs`, `substLoan`).
3. **Section 3 — `StateRel`, `ExpandSymEnum`, & `JoinBranches` `StateWF` Preservation**:
   - `PartialStateWF.stateRel`, `CountingWF.stateRel`, `StateWF.stateRel`,
     `StateWF.of_runStateRelTrace?`, `PartialStateWF.expandSymEnum`, `StateWF.expandSymEnum`,
     `StateWF.joinBranches`, and silent `private example` surface canaries.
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

/-! ## Section 1: `ToAbs` & `MergeAbs` Structural + Counting Conservation -/

section Helpers

theorem srelWF_hasResBorrow_false_of_hasBorrows_false :
    ∀ {v : SymVal}, v.hasBorrows = false → v.hasResBorrow = false := by
  intro v hb
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | sym _ _ | ignored _ => simp [SymVal.hasResBorrow]
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
    simp [SymVal.hasBorrows] at hb
  | box _ ih => simpa [SymVal.hasResBorrow] using ih (by simpa [SymVal.hasBorrows] using hb)
  | loanShr _ _ ih => simpa [SymVal.hasResBorrow] using ih (by simpa [SymVal.hasBorrows] using hb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (hb ⟨f, hf⟩)

theorem srelWF_valWF_noRes_false {krate : Crate} {allowIgnored allowRes : Bool} :
    ∀ {v : SymVal}, ValWF krate allowIgnored v allowRes → v.hasResBorrow = false →
      ValWF krate allowIgnored v false := by
  intro v hv hnr
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ => simp
  | boxDerefPtr _ _ | symB _ _ | ignored _ => simpa using hv
  | borrowRes _ _ => simp [SymVal.hasResBorrow] at hnr
  | box _ ih =>
    rw [ValWF.box_iff] at hv ⊢
    exact ih hv (by simpa [SymVal.hasResBorrow] using hnr)
  | borrowMut _ _ ih =>
    rw [ValWF.borrowMut_iff] at hv ⊢
    exact ih hv (by simpa [SymVal.hasResBorrow] using hnr)
  | loanShr _ _ ih =>
    rw [ValWF.loanShr_iff] at hv ⊢
    exact ⟨hv.1, ih hv.2 (by simpa [SymVal.hasResBorrow] using hnr)⟩
  | tuple fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnr
    simp only [ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff] at hv ⊢
    exact fun f hf => ih f hf (hv f hf) (hnr ⟨f, hf⟩)
  | variant _ _ _ fs ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnr
    simp only [ValWF.variant_iff] at hv ⊢
    exact ⟨hv.1, fun f hf => ih f hf (hv.2 f hf) (hnr ⟨f, hf⟩)⟩

theorem srelWF_sum_if_nodup {xs : List RegionVar} (hnd : xs.Nodup) (ρ : RegionVar) :
    (xs.map (fun r => if [r].contains ρ then 1 else 0)).sum = if ρ ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    have ihr := ih hnd.2
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    have h1 : ([r].contains ρ) = decide (r = ρ) := by simp [eq_comm]
    have hmap : (rs.map fun r_1 => if [r_1].contains ρ then 1 else 0) =
        rs.map fun r_1 => if decide (r_1 = ρ) then 1 else 0 := by
      apply List.map_congr_left; intro r_1 _; simp [eq_comm]
    rw [hmap] at ihr
    by_cases hrr : r = ρ
    · subst hrr
      have h0 : (if r ∈ rs then 1 else 0) = 0 := by simp [hnd.1]
      rw [h0] at ihr
      simp only [h1, decide_true, ↓reduceIte, true_or]
      have hmap2 : (rs.map fun r_1 => if [r_1].contains r then 1 else 0) =
          rs.map fun r_1 => if decide (r_1 = r) then 1 else 0 := by
        apply List.map_congr_left; intro r_1 _; simp [eq_comm]
      rw [hmap2, ihr]
    · have hne : ρ ≠ r := Ne.symm hrr
      simp only [h1, decide_eq_false hrr, Bool.false_eq_true, ↓reduceIte, hne, false_or, Nat.zero_add]
      have hmap2 : (rs.map fun r_1 => if [r_1].contains ρ then 1 else 0) =
          rs.map fun r_1 => if decide (r_1 = ρ) then 1 else 0 := by
        apply List.map_congr_left; intro r_1 _; simp [eq_comm]
      rw [hmap2, ihr]

theorem srelWF_mem_projRegions_iff {ty : SymTy} {ρ : RegionVar} (hne : ρ ≠ .erased) :
    ρ ∈ ty.projRegions ↔ ty.containsRegion ρ = true := by
  simp only [SymTy.projRegions, List.mem_eraseDups, List.mem_filter, bne_iff_ne, ne_eq,
    hne, not_false_eq_true, and_true, SymTy.containsRegion_iff_mem_allRegions]

theorem srelWF_not_containsValSym_of_symFresh {Ω : SymState} {σ : SymId}
    (hf : Ω.SymFresh σ) : ¬ Ω.containsValSym σ :=
  fun hc => hf (SymState.containsValSym_imp_containsSym hc)

theorem srelWF_allValSyms_count_zero_of_not_containsValSym {Ω : SymState} {σ : SymId}
    (h : ¬ Ω.containsValSym σ) : Ω.allValSyms.count σ = 0 :=
  List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ).mp h)

theorem srelWF_allMutBorrows_count_zero_of_not {Ω : SymState} {ℓ : LLBC.Loan}
    (h : ¬ Ω.containsBorrowMut ℓ) : Ω.allMutBorrows.count ℓ = 0 :=
  List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp h)

theorem srelWF_hole_read?_contains_env {Ω : SymState} {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) (P : SymVal → Bool) (f : SymVal → List Nat) (a : Nat)
    (hf : ∀ w, a ∈ f w ↔ P w = true)
    (hmono : ∀ C : SymValCtx, a ∈ f v → a ∈ f (C.plug v))
    (hp : P v = true) :
    (∃ x v₀, Ω.getLocal? x = some (.live v₀) ∧ P v₀ = true) ∨
    (∃ u v₀, Ω.getAnon? u = some v₀ ∧ P v₀ = true) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    exact Or.inl ⟨x, _, hx, (hf _).mp (hmono C ((hf _).mpr hp))⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    exact Or.inr ⟨u, _, hu, (hf _).mp (hmono C ((hf _).mpr hp))⟩

theorem srelWF_hole_read?_extShr_zero {ext : ExtSigEnv} {Ω : SymState}
    (hsb : ShrBorrowsBacked ext.shrLoans Ω) {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) :
    ∀ ℓ ∈ ext.shrLoans, (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0 := by
  intro ℓ hl
  apply List.count_eq_zero.mpr; intro hm
  have hc : v.containsBorrowShrRes ℓ = true :=
    (mem_shrOrResBorrowsInVal_iff ℓ v).mp (List.mem_append.mp hm)
  have hres := srelWF_hole_read?_contains_env hread (SymVal.containsBorrowShrRes ℓ)
    (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
    (fun w => by simp [List.mem_append, mem_shrOrResBorrowsInVal_iff])
    (fun C hm' => by
      rcases List.mem_append.mp hm' with h1 | h2
      · exact List.mem_append_left _ ((mem_shrBorrowsInVal_plug C v ℓ).mpr (Or.inr h1))
      · exact List.mem_append_right _ ((mem_resBorrowsInVal_plug C v ℓ).mpr (Or.inr h2)))
    hc
  rcases hres with h1 | h2
  · exact (hsb.extShrNotOutside ℓ hl).1 h1
  · exact (hsb.extShrNotOutside ℓ hl).2.1 h2

theorem srelWF_noMixedLoans_of_sub {Ω Ω' : SymState}
    (hnm : Ω.NoMixedLoans)
    (hsubS : ∀ ℓ, Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ)
    (hsubM : ∀ ℓ, Ω'.containsLoanMut ℓ → Ω.containsLoanMut ℓ)
    (hsubB : ∀ ℓ, Ω'.containsBorrowMut ℓ → Ω.containsBorrowMut ℓ) :
    Ω'.NoMixedLoans :=
  fun ℓ hs => ⟨fun hm => (hnm ℓ (hsubS ℓ hs)).1 (hsubM ℓ hm),
               fun hb => (hnm ℓ (hsubS ℓ hs)).2 (hsubB ℓ hb)⟩

theorem srelWF_staticLoansWF_of_sub {Ω Ω' : SymState} {Pr : LLBC.Loan → Prop}
    (hst : Ω.StaticLoansWF) (hnm' : Ω'.NoMixedLoans)
    (heq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hsubR : ∀ ℓ, Ω'.containsBorrowRes ℓ → Ω.containsBorrowRes ℓ ∨ Pr ℓ)
    (hnoR : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → ¬ Pr ℓ) :
    Ω'.StaticLoansWF := by
  intro ℓ ty hget; rw [heq] at hget
  have hls : Ω'.containsLoanShr ℓ :=
    Or.inr (Or.inr (Or.inl (by change (Ω'.getStaticLoan? ℓ).isSome = true; rw [heq, hget]; rfl)))
  exact ⟨(hnm' ℓ hls).1, (hnm' ℓ hls).2, fun hr => (hsubR ℓ hr).elim (hst ℓ ty hget).2.2 (hnoR ℓ ty hget)⟩

theorem srelWF_uniqueSym_of_le {Ω Ω' : SymState} (h : Ω.UniqueSym)
    (hle : ∀ σ, Ω'.allValSyms.count σ ≤ Ω.allValSyms.count σ) : Ω'.UniqueSym := by
  rw [SymState.UniqueSym, nodup_iff_count_le_one] at h ⊢
  exact fun σ => Nat.le_trans (hle σ) (h σ)

theorem srelWF_uniqueLoanDefs_of_le {Ω Ω' : SymState} (h : Ω.UniqueLoanDefs)
    (hle : ∀ ℓ, Ω'.allLoanDefs.count ℓ ≤ Ω.allLoanDefs.count ℓ) : Ω'.UniqueLoanDefs := by
  rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one] at h ⊢
  exact fun ℓ => Nat.le_trans (hle ℓ) (h ℓ)

theorem srelWF_uniqueBorrowMut_of_le {Ω Ω' : SymState} (h : Ω.UniqueBorrowMut)
    (hle : ∀ ℓ, Ω'.allMutBorrows.count ℓ ≤ Ω.allMutBorrows.count ℓ) : Ω'.UniqueBorrowMut := by
  rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one] at h ⊢
  exact fun ℓ => Nat.le_trans (hle ℓ) (h ℓ)

theorem srelWF_forall2_flatMap_eq {β : Type} (g : RegionAbs → List β)
    (hg : ∀ A A', A'.entries = A.entries → g A' = g A) :
    ∀ {l₁ l₂ : List RegionAbs},
      List.Forall₂ (fun A A' => A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd) l₁ l₂ →
      l₂.flatMap g = l₁.flatMap g
  | _, _, .nil => rfl
  | _, _, .cons h htl => by simp only [List.flatMap_cons, hg _ _ h.2.1, srelWF_forall2_flatMap_eq g hg htl]

theorem srelWF_forall2_sum_eq (g : RegionAbs → Nat)
    (hg : ∀ A A', A'.entries = A.entries → g A' = g A) :
    ∀ {l₁ l₂ : List RegionAbs},
      List.Forall₂ (fun A A' => A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd) l₁ l₂ →
      (l₂.map g).sum = (l₁.map g).sum
  | _, _, .nil => rfl
  | _, _, .cons h htl => by simp only [List.map_cons, List.sum_cons, hg _ _ h.2.1, srelWF_forall2_sum_eq g hg htl]

theorem srelWF_forall2_mem_fwd :
    ∀ {l₁ l₂ : List RegionAbs},
      List.Forall₂ (fun A A' => A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd) l₁ l₂ →
      ∀ {A}, A ∈ l₁ → ∃ A' ∈ l₂, A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd
  | _, _, .nil, _, hA => by cases hA
  | _, _, .cons h htl, _, hA => by
    rcases List.mem_cons.mp hA with rfl | htlA
    · exact ⟨_, .head _, h⟩
    · obtain ⟨A', hA', hp⟩ := srelWF_forall2_mem_fwd htl htlA; exact ⟨A', .tail _ hA', hp⟩

theorem srelWF_forall2_mem_bwd :
    ∀ {l₁ l₂ : List RegionAbs},
      List.Forall₂ (fun A A' => A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd) l₁ l₂ →
      ∀ {A'}, A' ∈ l₂ → ∃ A ∈ l₁, A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd
  | _, _, .nil, _, hA' => by cases hA'
  | _, _, .cons h htl, _, hA' => by
    rcases List.mem_cons.mp hA' with rfl | htlA'
    · exact ⟨_, .head _, h⟩
    · obtain ⟨A, hA, hp⟩ := srelWF_forall2_mem_bwd htl htlA'; exact ⟨A, .tail _ hA, hp⟩

theorem srelWF_countingWF_of_abs_map_parents {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hc : CountingWF ext Ω)
    (hloc : Ω'.locals = Ω.locals) (han : Ω'.anons = Ω.anons) (hstat : Ω'.staticLoans = Ω.staticLoans)
    (habs : List.Forall₂ (fun A A' =>
      A'.id = A.id ∧ A'.entries = A.entries ∧ A'.canEnd = A.canEnd) Ω.abs Ω'.abs) :
    CountingWF ext Ω' := by
  have hSL : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, hloc, han, hstat,
      srelWF_forall2_flatMap_eq shrLoansInAbs (fun _ _ he => by simp [shrLoansInAbs, he]) habs]
  refine cntCountingWF_of_counts hc
    (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq, hloc, han,
      srelWF_forall2_flatMap_eq mutLoansInAbs (fun _ _ he => by simp [mutLoansInAbs, he]) habs])
    (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, hloc, han,
      srelWF_forall2_flatMap_eq mutBorrowsInAbs (fun _ _ he => by simp [mutBorrowsInAbs, he]) habs])
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : Ω'.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, hloc, han,
          srelWF_forall2_flatMap_eq (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)
            (fun _ _ he => by simp [shrBorrowsInAbs, resBorrowsInAbs, he]) habs]
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      obtain ⟨A', hA', _, hent, hce⟩ := srelWF_forall2_mem_fwd habs hA
      exact ⟨A', hA', hce.trans hcan, by simpa [RegionAbs.containsBorrowShrRes, hent] using hcA⟩)
    (fun ℓ hl => ⟨by simpa [SymState.getLocal?, hloc] using (hc.shrBacked.extShrNotOutside ℓ hl).1,
      by simpa [SymState.getAnon?, han] using (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨A', hA', hcan, hcA'⟩ => by
        obtain ⟨A, hA, _, hent, hce⟩ := srelWF_forall2_mem_bwd habs hA'
        exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2
          ⟨A, hA, hce ▸ hcan, by simpa [RegionAbs.containsBorrowShrRes, hent] using hcA'⟩⟩)
    (fun A' hA' e he => by
      obtain ⟨A, hA, _, hent, _⟩ := srelWF_forall2_mem_bwd habs hA'
      exact hc.projCov.maskWF A hA e (hent ▸ he))
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      exact srelWF_forall2_sum_eq (RegionAbs.countProjLoanRegion σ ρ)
        (fun _ _ he => by simp [RegionAbs.countProjLoanRegion, he]) habs)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]; rw [hloc, han]
      congr 1; exact srelWF_forall2_sum_eq (RegionAbs.countProjBorrowRegion σ ρ)
        (fun _ _ he => by simp [RegionAbs.countProjBorrowRegion, he]) habs)
    (fun p hp => by
      obtain ⟨A, hA, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      obtain ⟨A', hA', _, hent, hce⟩ := srelWF_forall2_mem_fwd habs hA
      exact ⟨A', hA', hce.trans hcan, τ, R, hent ▸ he, hpR⟩)

theorem srelWF_countingWF_dedupParentsAll {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) : CountingWF ext Ω.dedupParentsAll :=
  srelWF_countingWF_of_abs_map_parents hc rfl rfl rfl (by
    dsimp only [SymState.dedupParentsAll]
    induction Ω.abs with
    | nil => exact .nil
    | cons A As ih => exact .cons ⟨rfl, rfl, rfl⟩ ih)

end Helpers

/-! ### 1.1 `ToAbs` Structural & Counting Transfer Theorems -/

section ToAbsTheorems

theorem srelWF_container_vals {v : SymVal} {fs : List SymVal}
    (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
      (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs)) :
    (mutLoansInVal v = fs.flatMap mutLoansInVal) ∧
    (mutBorrowsInVal v = fs.flatMap mutBorrowsInVal) ∧
    (shrLoansInVal v = fs.flatMap shrLoansInVal) ∧
    (shrBorrowsInVal v = fs.flatMap shrBorrowsInVal) ∧
    (resBorrowsInVal v = fs.flatMap resBorrowsInVal) ∧
    (symsInVal v = fs.flatMap symsInVal) ∧
    (∀ σ ρ, v.countSymBRegion σ ρ = (fs.map (SymVal.countSymBRegion σ ρ)).sum) := by
  rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨ty, rfl⟩ | ⟨ty, rfl⟩
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
  all_goals try first
    | simp [mutLoansInVal, collectInVal_tuple]
    | simp [mutLoansInVal, collectInVal_variant]
    | simp [mutLoansInVal, collectInVal_array]
    | simp [mutLoansInVal, collectInVal_slice]
    | simp [mutBorrowsInVal, collectInVal_tuple]
    | simp [mutBorrowsInVal, collectInVal_variant]
    | simp [mutBorrowsInVal, collectInVal_array]
    | simp [mutBorrowsInVal, collectInVal_slice]
    | simp [shrLoansInVal, collectInVal_tuple]
    | simp [shrLoansInVal, collectInVal_variant]
    | simp [shrLoansInVal, collectInVal_array]
    | simp [shrLoansInVal, collectInVal_slice]
    | simp [shrBorrowsInVal, collectInVal_tuple]
    | simp [shrBorrowsInVal, collectInVal_variant]
    | simp [shrBorrowsInVal, collectInVal_array]
    | simp [shrBorrowsInVal, collectInVal_slice]
    | simp [resBorrowsInVal, collectInVal_tuple]
    | simp [resBorrowsInVal, collectInVal_variant]
    | simp [resBorrowsInVal, collectInVal_array]
    | simp [resBorrowsInVal, collectInVal_slice]
    | simp [symsInVal, collectInVal_tuple]
    | simp [symsInVal, collectInVal_variant]
    | simp [symsInVal, collectInVal_array]
    | simp [symsInVal, collectInVal_slice]
  all_goals
    rw [SymVal.countSymBRegion.eq_def]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

mutual
  theorem ToAbs.hasResBorrow_false {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → v.hasResBorrow = false
    | _, _, .empty hplain =>
      srelWF_hasResBorrow_false_of_hasBorrows_false ((SymVal.hasNoLoansOrBorrows_iff _).mp hplain).2
    | _, _, .borrowFake _ => by simp [SymVal.hasResBorrow]
    | _, _, .container hfs hinner => by
      have hfs_res := ToAbsList.hasResBorrow_false hinner
      rcases hfs with h1 | ⟨tid, vid, disc, h2⟩ | ⟨ty, h3⟩ | ⟨ty, h4⟩
      · rw [h1]; simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => hfs_res f hf
      · rw [h2]; simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => hfs_res f hf
      · rw [h3]; simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => hfs_res f hf
      · rw [h4]; simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => hfs_res f hf
    | _, _, .box hinner => by simpa [SymVal.hasResBorrow] using ToAbs.hasResBorrow_false hinner
    | _, _, .sharedBorrow _ _ _ _ _ | _, _, .mutLoan _ _ _ _ _
    | _, _, .symB _ _ _ _ _ _ _ => by simp [SymVal.hasResBorrow]
    | _, _, .sharedLoan _ _ _ _ _ hnoRes => by simpa [SymVal.hasResBorrow] using hnoRes
    | _, _, .mutBorrow _ _ _ hinner _ _ _ => by
      simpa [SymVal.hasResBorrow] using ToAbs.hasResBorrow_false hinner

  theorem ToAbsList.hasResBorrow_false {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → ∀ f ∈ fs, f.hasResBorrow = false
    | _, _, .nil => fun _ hf => by cases hf
    | _, _, .cons hd tl _ => fun f hf => by
      rcases List.mem_cons.mp hf with h1 | h2
      · rw [h1]; exact ToAbs.hasResBorrow_false hd
      · exact ToAbsList.hasResBorrow_false tl f h2
end

mutual
  theorem ToAbs.absWF {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → ValWF krate false v → ∀ A ∈ As, AbsWF krate A
    | _, _, .empty _, _ => fun _ hA => by cases hA
    | _, _, .borrowFake _, _ => fun _ hA => by cases hA
    | _, _, .container hfs hinner, hv => by
      apply ToAbsList.absWF hinner
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (ValWF.tuple_iff _).mp hv
      · exact ((ValWF.variant_iff _ _ _ _).mp hv).2
      · exact (ValWF.array_iff _ _).mp hv
      · exact (ValWF.slice_iff _ _).mp hv
    | _, _, .box hinner, hv => ToAbs.absWF hinner ((ValWF.box_iff _).mp hv)
    | _, _, .sharedBorrow _ _ _ _ hnoEr, _ => fun A hA => by
      simp only [List.mem_singleton] at hA; subst hA
      exact ⟨hnoEr, .nil, fun e he => by simp at he; subst he; trivial⟩
    | _, _, .sharedLoan _ _ _ snap hnoEr hnoRes, hv => fun A hA => by
      simp only [List.mem_singleton] at hA; subst hA
      obtain ⟨hnot, hsnap⟩ := (ValWF.loanShr_iff _ _).mp hv
      have hsnapF := srelWF_valWF_noRes_false hsnap hnoRes
      exact ⟨hnoEr, .nil, fun e he => by
        simp only [List.mem_singleton] at he; subst he
        exact (AbsEntryWF.loanShr_iff _ _ _).mpr ⟨hnot, hsnapF⟩⟩
    | _, _, .mutLoan _ _ _ _ hnoEr, _ => fun A hA => by
      simp only [List.mem_singleton] at hA; subst hA
      exact ⟨hnoEr, .nil, fun e he => by simp at he; subst he; trivial⟩
    | _, _, .mutBorrow _ _ _ hinner _ _ hnoEr, hv => fun A hA => by
      simp only [List.mem_singleton] at hA; subst hA
      have hAsWF := ToAbs.absWF hinner ((ValWF.borrowMut_iff _ _).mp hv)
      refine ⟨hnoEr, .nil, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · simp [AbsEntryWF]
      · obtain ⟨B, hB, heB⟩ := List.mem_flatMap.mp he'
        exact (hAsWF B hB).entriesWF e heB
    | _, _, .symB _ _ _ _ hbor _ hnoEr, _ => fun A hA => by
      simp only [List.mem_singleton] at hA; subst hA
      refine ⟨hnoEr, .nil, fun e he => ?_⟩
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
      exact hbor

  theorem ToAbsList.absWF {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → (∀ f ∈ fs, ValWF krate false f) → ∀ A ∈ As, AbsWF krate A
    | _, _, .nil, _ => fun _ hA => by cases hA
    | _, _, .cons hd tl _, hfs => fun A hA => by
      rcases List.mem_append.mp hA with h1 | h2
      · exact ToAbs.absWF hd (hfs _ (.head _)) A h1
      · exact ToAbsList.absWF tl (fun f hf => hfs f (.tail _ hf)) A h2
end

mutual
  theorem ToAbs.parents_nil_canEnd_true {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → ∀ A ∈ As, A.parents = [] ∧ A.canEnd = true
    | _, _, .empty _ | _, _, .borrowFake _ => fun _ hA => by cases hA
    | _, _, .container _ hinner => ToAbsList.parents_nil_canEnd_true hinner
    | _, _, .box hinner => ToAbs.parents_nil_canEnd_true hinner
    | _, _, .sharedBorrow _ _ _ _ _ | _, _, .sharedLoan _ _ _ _ _ _
    | _, _, .mutLoan _ _ _ _ _ | _, _, .mutBorrow _ _ _ _ _ _ _
    | _, _, .symB _ _ _ _ _ _ _ => fun A hA => by simp at hA; subst hA; exact ⟨rfl, rfl⟩

  theorem ToAbsList.parents_nil_canEnd_true {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → ∀ A ∈ As, A.parents = [] ∧ A.canEnd = true
    | _, _, .nil => fun _ hA => by cases hA
    | _, _, .cons hd tl _ => fun A hA =>
      (List.mem_append.mp hA).elim (ToAbs.parents_nil_canEnd_true hd A) (ToAbsList.parents_nil_canEnd_true tl A)
end

mutual
  theorem ToAbs.maskWF {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → ∀ A ∈ As, ∀ e ∈ A.entries, AbsEntryMaskWF e
    | _, _, .empty _ | _, _, .borrowFake _ => fun _ hA => by cases hA
    | _, _, .container _ hinner => ToAbsList.maskWF hinner
    | _, _, .box hinner => ToAbs.maskWF hinner
    | _, _, .sharedBorrow _ _ _ _ _ | _, _, .sharedLoan _ _ _ _ _ _
    | _, _, .mutLoan _ _ _ _ _ => fun A hA e he => by
      simp at hA; subst hA; simp at he; subst he; simp [AbsEntryMaskWF]
    | _, _, .mutBorrow _ _ _ hinner _ _ _ => fun A hA e he => by
      simp at hA; subst hA
      rcases List.mem_cons.mp he with rfl | he'
      · simp [AbsEntryMaskWF]
      · obtain ⟨B, hB, heB⟩ := List.mem_flatMap.mp he'
        exact ToAbs.maskWF hinner B hB e heB
    | _, _, .symB _ _ _ ty _ _ _ => fun A hA e he => by
      simp at hA; subst hA
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      have hne : r ≠ .erased := fun h => SymTy.not_erased_mem_projRegions ty (h ▸ hr)
      refine ⟨by simp, by simp, by simp [hne.symm], fun ρ hρ => ?_⟩
      simp only [List.mem_singleton] at hρ; subst hρ
      exact (srelWF_mem_projRegions_iff hne).mp hr

  theorem ToAbsList.maskWF {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → ∀ A ∈ As, ∀ e ∈ A.entries, AbsEntryMaskWF e
    | _, _, .nil => fun _ hA => by cases hA
    | _, _, .cons hd tl _ => fun A hA =>
      (List.mem_append.mp hA).elim (ToAbs.maskWF hd A) (ToAbsList.maskWF tl A)
end

theorem srelWF_flatMap_entries_count {α : Type} [DecidableEq α]
    (g : AbsProjEntry → List α) (As : List RegionAbs) (a : α) :
    ((As.flatMap RegionAbs.entries).flatMap g).count a =
    (As.flatMap (fun A => A.entries.flatMap g)).count a := by
  induction As with
  | nil => simp
  | cons A As ih => simp only [List.flatMap_cons, List.flatMap_append, List.count_append, ih]

theorem srelWF_sum_map_entries {As : List RegionAbs} (g : AbsProjEntry → Nat) :
    ((As.flatMap RegionAbs.entries).map g).sum = (As.map (fun A => (A.entries.map g).sum)).sum := by
  induction As with
  | nil => simp
  | cons A As ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons, ih]

theorem srelWF_flatMap_const_nil {α β : Type} :
    ∀ (xs : List α), xs.flatMap (fun _ => ([] : List β)) = []
  | [] => rfl
  | _ :: xs => srelWF_flatMap_const_nil xs

theorem srelWF_sum_const_zero {α : Type} :
    ∀ (xs : List α), (xs.map (fun _ => 0)).sum = 0
  | [] => rfl
  | _ :: xs => by simp [srelWF_sum_const_zero xs]

theorem srelWF_mutLoansInVal_ignored (ty : SymTy) :
    mutLoansInVal (.ignored ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem srelWF_mutBorrowsInVal_ignored (ty : SymTy) :
    mutBorrowsInVal (.ignored ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
theorem srelWF_shrLoansInVal_ignored (ty : SymTy) :
    shrLoansInVal (.ignored ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
theorem srelWF_shrBorrowsInVal_ignored (ty : SymTy) :
    shrBorrowsInVal (.ignored ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]
theorem srelWF_resBorrowsInVal_ignored (ty : SymTy) :
    resBorrowsInVal (.ignored ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]
theorem srelWF_symsInVal_ignored (ty : SymTy) :
    symsInVal (.ignored ty) = [] := by rw [symsInVal, collectInVal.eq_def]

mutual
  theorem ToAbs.counts {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As →
        (∀ ℓ, (As.flatMap mutLoansInAbs).count ℓ = (mutLoansInVal v).count ℓ) ∧
        (∀ ℓ, (As.flatMap mutBorrowsInAbs).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
        (∀ ℓ, (As.flatMap shrLoansInAbs).count ℓ = (shrLoansInVal v).count ℓ) ∧
        (∀ ℓ, (As.flatMap shrBorrowsInAbs).count ℓ = (shrBorrowsInVal v).count ℓ) ∧
        (∀ ℓ, (As.flatMap resBorrowsInAbs).count ℓ = (resBorrowsInVal v).count ℓ) ∧
        (∀ σ ρ, (As.map (RegionAbs.countProjLoanRegion σ ρ)).sum = 0) ∧
        (∀ σ ρ, ρ ≠ .erased → (As.map (RegionAbs.countProjBorrowRegion σ ρ)).sum = v.countSymBRegion σ ρ) ∧
        (∀ σ, (As.flatMap valSymsInAbs).count σ ≤ (symsInVal v).count σ)
    | _, _, .empty hplain => by
      obtain ⟨h1, h2, h3, h4, h5, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp _ hplain
      have hnb := (SymVal.hasNoLoansOrBorrows_iff _).mp hplain |>.2
      exact ⟨fun _ => by simp [h1], fun _ => by simp [h3], fun _ => by simp [h2],
        fun _ => by simp [h4], fun _ => by simp [h5], fun _ _ => rfl,
        fun σ ρ _ => by simp [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnb],
        fun _ => by simp⟩
    | _, _, .borrowFake ty =>
      ⟨fun _ => by simp [mutLoansInVal, collectInVal],
       fun _ => by simp [mutBorrowsInVal, collectInVal],
       fun _ => by simp [shrLoansInVal, collectInVal],
       fun _ => by simp [shrBorrowsInVal, collectInVal],
       fun _ => by simp [resBorrowsInVal, collectInVal],
       fun _ _ => rfl,
       fun _ _ _ => by simp [SymVal.countSymBRegion],
       fun _ => by simp⟩
    | _, _, .container hfs hinner => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ToAbsList.counts hinner
      obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := srelWF_container_vals hfs
      exact ⟨fun ℓ => by rw [v1, c1 ℓ], fun ℓ => by rw [v2, c2 ℓ],
        fun ℓ => by rw [v3, c3 ℓ], fun ℓ => by rw [v4, c4 ℓ],
        fun ℓ => by rw [v5, c5 ℓ], c6,
        fun σ ρ hne => by rw [v7 σ ρ, c7 σ ρ hne],
        fun σ => by rw [v6]; exact c8 σ⟩
    | _, _, .box hinner => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ToAbs.counts hinner
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, c6, fun σ ρ hne => ?_, fun σ => ?_⟩
      · simp [mutLoansInVal, collectInVal_box, c1 ℓ]
      · simp [mutBorrowsInVal, collectInVal_box, c2 ℓ]
      · simp [shrLoansInVal, collectInVal_box, c3 ℓ]
      · simp [shrBorrowsInVal, collectInVal_box, c4 ℓ]
      · simp [resBorrowsInVal, collectInVal_box, c5 ℓ]
      · rw [c7 σ ρ hne]; conv => rhs; rw [SymVal.countSymBRegion.eq_def]
      · simp [symsInVal, collectInVal_box, c8 σ]
    | _, _, .sharedBorrow aid regs ℓ₀ ty _ =>
      ⟨fun ℓ => by simp [mutLoansInAbs, mutLoansInAbsEntry, mutLoansInVal, collectInVal],
       fun ℓ => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
       fun ℓ => by simp [shrLoansInAbs, shrLoansInAbsEntry, shrLoansInVal, collectInVal],
       fun ℓ => by simp [shrBorrowsInAbs, shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
       fun ℓ => by simp [resBorrowsInAbs, resBorrowsInAbsEntry, resBorrowsInVal, collectInVal],
       fun _ _ => by simp [RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion],
       fun _ _ _ => by simp [RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion],
       fun _ => by simp [valSymsInAbs, valSymsInAbsEntry, symsInVal, collectInVal]⟩
    | _, _, .sharedLoan aid regs ℓ₀ snap _ _ =>
      ⟨fun ℓ => by simp [mutLoansInAbs, mutLoansInAbsEntry, mutLoansInVal, collectInVal_loanShr],
       fun ℓ => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_loanShr],
       fun ℓ => by simp [shrLoansInAbs, shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr],
       fun ℓ => by simp [shrBorrowsInAbs, shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_loanShr],
       fun ℓ => by simp [resBorrowsInAbs, resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_loanShr],
       fun _ _ => by simp [RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion],
       fun σ ρ _ => by
         simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
           RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion]
         conv => rhs; rw [SymVal.countSymBRegion.eq_def],
       fun σ => by simp [valSymsInAbs, valSymsInAbsEntry, symsInVal, collectInVal_loanShr]⟩
    | _, _, .mutLoan aid regs ℓ₀ ty _ =>
      ⟨fun ℓ => by simp [mutLoansInAbs, mutLoansInAbsEntry, mutLoansInVal, collectInVal],
       fun ℓ => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
       fun ℓ => by simp [shrLoansInAbs, shrLoansInAbsEntry, shrLoansInVal, collectInVal],
       fun ℓ => by simp [shrBorrowsInAbs, shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
       fun ℓ => by simp [resBorrowsInAbs, resBorrowsInAbsEntry, resBorrowsInVal, collectInVal],
       fun _ _ => by simp [RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion],
       fun _ _ _ => by simp [RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion],
       fun _ => by simp [valSymsInAbs, valSymsInAbsEntry, symsInVal, collectInVal]⟩
    | _, _, @ToAbs.mutBorrow _ _ ℓ₀ v_in As₀ aid regs ty hinner _ _ _ => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ToAbs.counts hinner
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ ρ => ?_, fun σ ρ hne => ?_, fun σ => ?_⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mutLoansInAbs,
          mutLoansInAbsEntry, mutLoansInVal, collectInVal_borrowMut]
        change (mutLoansInVal (.ignored ty) ++ _).count ℓ = (mutLoansInVal v_in).count ℓ
        rw [srelWF_mutLoansInVal_ignored, List.nil_append, srelWF_flatMap_entries_count mutLoansInAbsEntry]
        change (As₀.flatMap mutLoansInAbs).count ℓ = _; exact c1 ℓ
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mutBorrowsInAbs,
          mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_borrowMut]
        change (ℓ₀ :: mutBorrowsInVal (.ignored ty) ++ _).count ℓ = _
        rw [srelWF_mutBorrowsInVal_ignored]
        simp only [List.cons_append, List.nil_append, List.count_cons,
          srelWF_flatMap_entries_count mutBorrowsInAbsEntry]
        have hc2 := c2 ℓ
        change (As₀.flatMap mutBorrowsInAbs).count ℓ = (mutBorrowsInVal v_in).count ℓ at hc2
        change (As₀.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry)).count ℓ = _ at hc2
        rw [hc2]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, shrLoansInAbs,
          shrLoansInAbsEntry, shrLoansInVal, collectInVal_borrowMut]
        change (shrLoansInVal (.ignored ty) ++ _).count ℓ = (shrLoansInVal v_in).count ℓ
        rw [srelWF_shrLoansInVal_ignored, List.nil_append, srelWF_flatMap_entries_count shrLoansInAbsEntry]
        change (As₀.flatMap shrLoansInAbs).count ℓ = _; exact c3 ℓ
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, shrBorrowsInAbs,
          shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_borrowMut]
        change (shrBorrowsInVal (.ignored ty) ++ _).count ℓ = (shrBorrowsInVal v_in).count ℓ
        rw [srelWF_shrBorrowsInVal_ignored, List.nil_append, srelWF_flatMap_entries_count shrBorrowsInAbsEntry]
        change (As₀.flatMap shrBorrowsInAbs).count ℓ = _; exact c4 ℓ
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, resBorrowsInAbs,
          resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_borrowMut]
        change (resBorrowsInVal (.ignored ty) ++ _).count ℓ = (resBorrowsInVal v_in).count ℓ
        rw [srelWF_resBorrowsInVal_ignored, List.nil_append, srelWF_flatMap_entries_count resBorrowsInAbsEntry]
        change (As₀.flatMap resBorrowsInAbs).count ℓ = _; exact c5 ℓ
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
        rw [srelWF_sum_map_entries (AbsProjEntry.countProjLoanRegion σ ρ)]
        exact Nat.zero_add _ |>.trans (c6 σ ρ)
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion]
        rw [show (SymVal.ignored ty).countSymBRegion σ ρ = 0 from by simp [SymVal.countSymBRegion]]
        rw [srelWF_sum_map_entries (AbsProjEntry.countProjBorrowRegion σ ρ)]
        have hc7 := c7 σ ρ hne
        change (As₀.map (fun A => (A.entries.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum)).sum = _ at hc7
        rw [hc7]
        simp [SymVal.countSymBRegion]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, valSymsInAbs,
          valSymsInAbsEntry, symsInVal, collectInVal_borrowMut]
        change (symsInVal (.ignored ty) ++ _).count σ ≤ (symsInVal v_in).count σ
        rw [srelWF_symsInVal_ignored, List.nil_append, srelWF_flatMap_entries_count valSymsInAbsEntry]
        change (As₀.flatMap valSymsInAbs).count σ ≤ _; exact c8 σ
    | _, _, .symB aid regs σ₀ ty _ _ _ =>
      ⟨fun _ => by simp [mutLoansInAbs, mutLoansInAbsEntry, List.flatMap_map, srelWF_flatMap_const_nil, mutLoansInVal, collectInVal],
       fun _ => by simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, List.flatMap_map, srelWF_flatMap_const_nil, mutBorrowsInVal, collectInVal],
       fun _ => by simp [shrLoansInAbs, shrLoansInAbsEntry, List.flatMap_map, srelWF_flatMap_const_nil, shrLoansInVal, collectInVal],
       fun _ => by simp [shrBorrowsInAbs, shrBorrowsInAbsEntry, List.flatMap_map, srelWF_flatMap_const_nil, shrBorrowsInVal, collectInVal],
       fun _ => by simp [resBorrowsInAbs, resBorrowsInAbsEntry, List.flatMap_map, srelWF_flatMap_const_nil, resBorrowsInVal, collectInVal],
       fun _ _ => by simp [RegionAbs.countProjLoanRegion, List.map_map, Function.comp_def, AbsProjEntry.countProjLoanRegion, srelWF_sum_const_zero],
       fun σ ρ hne => by
         simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
           RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion, List.map_map,
           Function.comp_def, SymVal.countSymBRegion, bne_iff_ne.mpr hne, Bool.and_true]
         by_cases hs : σ₀ = σ
         · subst hs
           simp only [beq_self_eq_true, Bool.true_and]
           rw [srelWF_sum_if_nodup (SymTy.projRegions_nodup ty) ρ]
           by_cases hcon : ty.containsRegion ρ = true
           · have hm := (srelWF_mem_projRegions_iff hne).mpr hcon
             simp [hm, hcon]
           · have hnm : ρ ∉ ty.projRegions := fun hm => hcon ((srelWF_mem_projRegions_iff hne).mp hm)
             simp [hnm, Bool.eq_false_iff.mpr hcon]
         · simp [beq_false_of_ne hs, srelWF_sum_const_zero],
       fun _ => by simp [valSymsInAbs, valSymsInAbsEntry, List.flatMap_map, srelWF_flatMap_const_nil]⟩

  theorem ToAbsList.counts {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As →
        (∀ ℓ, (As.flatMap mutLoansInAbs).count ℓ = (fs.flatMap mutLoansInVal).count ℓ) ∧
        (∀ ℓ, (As.flatMap mutBorrowsInAbs).count ℓ = (fs.flatMap mutBorrowsInVal).count ℓ) ∧
        (∀ ℓ, (As.flatMap shrLoansInAbs).count ℓ = (fs.flatMap shrLoansInVal).count ℓ) ∧
        (∀ ℓ, (As.flatMap shrBorrowsInAbs).count ℓ = (fs.flatMap shrBorrowsInVal).count ℓ) ∧
        (∀ ℓ, (As.flatMap resBorrowsInAbs).count ℓ = (fs.flatMap resBorrowsInVal).count ℓ) ∧
        (∀ σ ρ, (As.map (RegionAbs.countProjLoanRegion σ ρ)).sum = 0) ∧
        (∀ σ ρ, ρ ≠ .erased → (As.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
          (fs.map (SymVal.countSymBRegion σ ρ)).sum) ∧
        (∀ σ, (As.flatMap valSymsInAbs).count σ ≤ (fs.flatMap symsInVal).count σ)
    | _, _, .nil =>
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
       fun _ _ => rfl, fun _ _ _ => rfl, fun _ => Nat.le_refl _⟩
    | _, _, .cons hd tl _ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ToAbs.counts hd
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := ToAbsList.counts tl
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ ρ => ?_, fun σ ρ hne => ?_, fun σ => ?_⟩
      · simp [List.flatMap_append, List.count_append, h1 ℓ, t1 ℓ]
      · simp [List.flatMap_append, List.count_append, h2 ℓ, t2 ℓ]
      · simp [List.flatMap_append, List.count_append, h3 ℓ, t3 ℓ]
      · simp [List.flatMap_append, List.count_append, h4 ℓ, t4 ℓ]
      · simp [List.flatMap_append, List.count_append, h5 ℓ, t5 ℓ]
      · simp [List.map_append, List.sum_append, h6 σ ρ, t6 σ ρ]
      · simp [List.map_append, List.sum_append, h7 σ ρ hne, t7 σ ρ hne]
      · simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
        exact Nat.add_le_add (h8 σ) (t8 σ)
end

end ToAbsTheorems

/-! ### 1.2 `MergeAbs` Structural, DAG Acyclicity, & Counting Conservation -/

section MergeAbsTheorems

theorem MergeAbs.props :
    ∀ {B₁ B₂ A : RegionAbs}, MergeAbs B₁ B₂ A →
      A.regions = (B₁.regions ++ B₂.regions).eraseDups ∧
      A.parents = ((B₁.parents ++ B₂.parents).filter
        (fun id => id != B₁.id && id != B₂.id && id != A.id)).eraseDups ∧
      A.canEnd = (B₁.canEnd && B₂.canEnd) ∧
      B₁.id ≠ B₂.id ∧
      B₁.id ∉ B₂.parents ∧ B₂.id ∉ B₁.parents ∧
      B₁.regions.all (· != .erased) = true ∧ B₂.regions.all (· != .erased) = true ∧
      A.regions.all (· != .erased) = true ∧
      A.parents.Nodup ∧ A.id ∉ A.parents ∧
      (∀ e ∈ A.entries, e ∈ B₁.entries ∨ e ∈ B₂.entries) := by
  intro B₁ B₂ A hm
  induction hm with
  | union B₁ B₂ newId hne hwaits hnoEr =>
    refine ⟨rfl, rfl, rfl, hne, hwaits.1, hwaits.2, hnoEr.1, hnoEr.2, ?_, nodup_eraseDups_local _, ?_, ?_⟩
    · rw [List.all_eq_true]; intro r hr
      rcases List.mem_append.mp (List.mem_eraseDups.mp hr) with h1 | h2
      · exact List.all_eq_true.mp hnoEr.1 r h1
      · exact List.all_eq_true.mp hnoEr.2 r h2
    · intro hm
      have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
      simp at hf
    · exact fun e he => List.mem_append.mp he
  | mutCancel hes₁ hes₂ _ _ ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun e he => ?_⟩
    rcases h12 e he with hm₁ | hm₂
    · exact Or.inl (hes₁ ▸ by simp only [List.mem_append] at hm₁ ⊢; exact hm₁.elim (fun a => Or.inl (Or.inl a)) (fun a => Or.inr a))
    · exact Or.inr (hes₂ ▸ by simp only [List.mem_append] at hm₂ ⊢; exact hm₂.elim (fun a => Or.inl (Or.inl a)) (fun a => Or.inr a))
  | shrCancel _ hes₂ _ ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun e he => ?_⟩
    rcases h12 e he with hm₁ | hm₂
    · exact Or.inl hm₁
    · exact Or.inr (hes₂ ▸ by simp only [List.mem_append] at hm₂ ⊢; exact hm₂.elim (fun a => Or.inl (Or.inl a)) (fun a => Or.inr a))
  | projCancel hes₁ hes₂ _ _ ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun e he => ?_⟩
    rcases h12 e he with hm₁ | hm₂
    · exact Or.inl (hes₁ ▸ by simp only [List.mem_append] at hm₁ ⊢; exact hm₁.elim (fun a => Or.inl (Or.inl a)) (fun a => Or.inr a))
    · exact Or.inr (hes₂ ▸ by simp only [List.mem_append] at hm₂ ⊢; exact hm₂.elim (fun a => Or.inl (Or.inl a)) (fun a => Or.inr a))

theorem MergeAbs.absWF {krate : Crate} {B₁ B₂ A : RegionAbs}
    (hm : MergeAbs B₁ B₂ A)
    (h1 : ∀ e ∈ B₁.entries, AbsEntryWF krate e)
    (h2 : ∀ e ∈ B₂.entries, AbsEntryWF krate e) :
    AbsWF krate A :=
  have hp := hm.props
  ⟨hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, fun e he =>
    (hp.2.2.2.2.2.2.2.2.2.2.2 e he).elim (h1 e) (h2 e)⟩

theorem MergeAbs.maskWF {B₁ B₂ A : RegionAbs}
    (hm : MergeAbs B₁ B₂ A)
    (h1 : ∀ e ∈ B₁.entries, AbsEntryMaskWF e)
    (h2 : ∀ e ∈ B₂.entries, AbsEntryMaskWF e) :
    ∀ e ∈ A.entries, AbsEntryMaskWF e := fun e he =>
  (hm.props.2.2.2.2.2.2.2.2.2.2.2 e he).elim (h1 e) (h2 e)

theorem srelWF_flatMap_drop_one_le {α β : Type} [DecidableEq β]
    (g : α → List β) (pre : List α) (x : α) (suf : List α) (b : β) :
    ((pre ++ suf).flatMap g).count b ≤ ((pre ++ [x] ++ suf).flatMap g).count b := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  omega

theorem MergeAbs.counts_le :
    ∀ {B₁ B₂ A : RegionAbs}, MergeAbs B₁ B₂ A →
      (∀ ℓ, (mutLoansInAbs A).count ℓ ≤ (mutLoansInAbs B₁).count ℓ + (mutLoansInAbs B₂).count ℓ) ∧
      (∀ ℓ, (mutBorrowsInAbs A).count ℓ ≤ (mutBorrowsInAbs B₁).count ℓ + (mutBorrowsInAbs B₂).count ℓ) ∧
      (∀ ℓ, (shrLoansInAbs A).count ℓ ≤ (shrLoansInAbs B₁).count ℓ + (shrLoansInAbs B₂).count ℓ) ∧
      (∀ ℓ, (shrBorrowsInAbs A).count ℓ ≤ (shrBorrowsInAbs B₁).count ℓ + (shrBorrowsInAbs B₂).count ℓ) ∧
      (∀ ℓ, (resBorrowsInAbs A).count ℓ ≤ (resBorrowsInAbs B₁).count ℓ + (resBorrowsInAbs B₂).count ℓ) ∧
      (∀ σ, (valSymsInAbs A).count σ ≤ (valSymsInAbs B₁).count σ + (valSymsInAbs B₂).count σ) := by
  intro B₁ B₂ A hm
  induction hm with
  | union _ _ _ _ _ _ =>
    exact ⟨fun ℓ => by simp [mutLoansInAbs, List.flatMap_append, List.count_append],
           fun ℓ => by simp [mutBorrowsInAbs, List.flatMap_append, List.count_append],
           fun ℓ => by simp [shrLoansInAbs, List.flatMap_append, List.count_append],
           fun ℓ => by simp [shrBorrowsInAbs, List.flatMap_append, List.count_append],
           fun ℓ => by simp [resBorrowsInAbs, List.flatMap_append, List.count_append],
           fun σ => by simp [valSymsInAbs, List.flatMap_append, List.count_append]⟩
  | @mutCancel A₁₀ A₂₀ _ _ _ _ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ _ _ ih
  | @projCancel A₁₀ A₂₀ _ _ _ _ _ _ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ _ _ ih =>
    have h1 : ∀ (g : AbsProjEntry → List Nat) (x : Nat),
        ((pre₁ ++ suf₁).flatMap g).count x ≤ (A₁₀.entries.flatMap g).count x := fun g x => by
      rw [hes₁]; exact srelWF_flatMap_drop_one_le _ _ _ _ _
    have h2 : ∀ (g : AbsProjEntry → List Nat) (x : Nat),
        ((pre₂ ++ suf₂).flatMap g).count x ≤ (A₂₀.entries.flatMap g).count x := fun g x => by
      rw [hes₂]; exact srelWF_flatMap_drop_one_le _ _ _ _ _
    exact ⟨fun ℓ => Nat.le_trans (ih.1 ℓ) (Nat.add_le_add (h1 _ ℓ) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.1 ℓ) (Nat.add_le_add (h1 _ ℓ) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.2.1 ℓ) (Nat.add_le_add (h1 _ ℓ) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.2.2.1 ℓ) (Nat.add_le_add (h1 _ ℓ) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.2.2.2.1 ℓ) (Nat.add_le_add (h1 _ ℓ) (h2 _ ℓ)),
           fun σ => Nat.le_trans (ih.2.2.2.2.2 σ) (Nat.add_le_add (h1 _ σ) (h2 _ σ))⟩
  | @shrCancel _ A₂₀ _ _ _ _ pre₂ suf₂ _ hes₂ _ ih =>
    have h2 : ∀ (g : AbsProjEntry → List Nat) (x : Nat),
        ((pre₂ ++ suf₂).flatMap g).count x ≤ (A₂₀.entries.flatMap g).count x := fun g x => by
      rw [hes₂]; exact srelWF_flatMap_drop_one_le _ _ _ _ _
    exact ⟨fun ℓ => Nat.le_trans (ih.1 ℓ) (Nat.add_le_add (Nat.le_refl _) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.1 ℓ) (Nat.add_le_add (Nat.le_refl _) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.2.1 ℓ) (Nat.add_le_add (Nat.le_refl _) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.2.2.1 ℓ) (Nat.add_le_add (Nat.le_refl _) (h2 _ ℓ)),
           fun ℓ => Nat.le_trans (ih.2.2.2.2.1 ℓ) (Nat.add_le_add (Nat.le_refl _) (h2 _ ℓ)),
           fun σ => Nat.le_trans (ih.2.2.2.2.2 σ) (Nat.add_le_add (Nat.le_refl _) (h2 _ σ))⟩

theorem srelWF_mergeAbs_cancel_countingWF {ext : ExtSigEnv} {Ω_rw : SymState}
    {B₁ B₂ A_merged : RegionAbs}
    (hfNew : Ω_rw.AbsIdFresh A_merged.id)
    (hm : MergeAbs B₁ B₂ A_merged) :
    CountingWF ext (Ω_rw.pushAbs
      { id := A_merged.id, regions := A_merged.regions, parents := A_merged.parents,
        entries := B₁.entries ++ B₂.entries, canEnd := A_merged.canEnd }) →
    CountingWF ext (Ω_rw.pushAbs A_merged) := by
  induction hm with
  | union B₁ B₂ newId hne hwaits hnoEr =>
    intro hc; exact hc
  | @mutCancel B₁ B₂ A ℓ ty v pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hplain hmerge ih =>
    intro hc
    let A_cur : RegionAbs :=
      { id := A.id, regions := A.regions, parents := A.parents,
        entries := B₁.entries ++ B₂.entries, canEnd := A.canEnd }
    let rest := (pre₁ ++ suf₁) ++ (pre₂ ++ suf₂)
    have hA : (Ω_rw.pushAbs A_cur).findAbs? A.id = some A_cur := SymState.findAbs?_pushAbs_self hfNew
    have huniq : (Ω_rw.pushAbs A_cur).UniqueAbsAt A.id := by
      simp only [SymState.UniqueAbsAt, SymState.pushAbs, List.countP_append, List.countP_cons,
        List.countP_nil]
      have hself : (A_cur.id == A.id) = true := beq_self_eq_true A.id
      have hz : Ω_rw.abs.countP (fun B => B.id == A.id) = 0 := List.countP_eq_zero.mpr fun B hB hEq =>
        hfNew ⟨B, hB, beq_iff_eq.mp hEq⟩
      rw [hself]; simp only [↓reduceIte]; omega
    have hperm : A_cur.entries.Perm (.loanMut ℓ ty :: .borrowMut ℓ v :: rest) := by
      dsimp only [A_cur]; rw [hes₁, hes₂]
      have hp1 : (pre₁ ++ [AbsProjEntry.loanMut ℓ ty] ++ suf₁).Perm (AbsProjEntry.loanMut ℓ ty :: (pre₁ ++ suf₁)) := by
        simp [List.append_assoc]
      have hp2 : (pre₂ ++ [AbsProjEntry.borrowMut ℓ v] ++ suf₂).Perm (AbsProjEntry.borrowMut ℓ v :: (pre₂ ++ suf₂)) := by
        simp [List.append_assoc]
      exact (hp1.append hp2).trans (List.Perm.cons _ List.perm_middle)
    have hc_next := hc.mutCancel_inAbs (A := A_cur) hA huniq hperm hplain
    have heq : (Ω_rw.pushAbs A_cur).updateAbsEntries A.id rest =
        Ω_rw.pushAbs { A_cur with entries := rest } :=
      SymState.updateAbs_pushAbs_self (A := A_cur) hfNew (RegionAbs.withEntries rest)
    rw [heq] at hc_next
    exact ih hfNew hc_next
  | @shrCancel B₁ B₂ A ℓ snap ty pre₂ suf₂ hloan hes₂ hmerge ih =>
    intro hc
    let A_cur : RegionAbs :=
      { id := A.id, regions := A.regions, parents := A.parents,
        entries := B₁.entries ++ B₂.entries, canEnd := A.canEnd }
    let rest := B₁.entries ++ (pre₂ ++ suf₂)
    have hA : (Ω_rw.pushAbs A_cur).findAbs? A.id = some A_cur := SymState.findAbs?_pushAbs_self hfNew
    have huniq : (Ω_rw.pushAbs A_cur).UniqueAbsAt A.id := by
      simp only [SymState.UniqueAbsAt, SymState.pushAbs, List.countP_append, List.countP_cons,
        List.countP_nil]
      have hself : (A_cur.id == A.id) = true := beq_self_eq_true A.id
      have hz : Ω_rw.abs.countP (fun B => B.id == A.id) = 0 := List.countP_eq_zero.mpr fun B hB hEq =>
        hfNew ⟨B, hB, beq_iff_eq.mp hEq⟩
      rw [hself]; simp only [↓reduceIte]; omega
    have hperm : A_cur.entries.Perm (.borrowShr ℓ ty :: rest) := by
      dsimp only [A_cur]; rw [hes₂]
      have hp2 : (pre₂ ++ [AbsProjEntry.borrowShr ℓ ty] ++ suf₂).Perm (AbsProjEntry.borrowShr ℓ ty :: (pre₂ ++ suf₂)) := by
        simp [List.append_assoc]
      exact (List.Perm.append_left B₁.entries hp2).trans List.perm_middle
    have heq : (Ω_rw.pushAbs A_cur).updateAbsEntries A.id rest =
        Ω_rw.pushAbs { A_cur with entries := rest } :=
      SymState.updateAbs_pushAbs_self (A := A_cur) hfNew (RegionAbs.withEntries rest)
    have hbacked : ((Ω_rw.pushAbs A_cur).updateAbsEntries A.id rest).containsLoanShr ℓ := by
      rw [heq]
      refine Or.inr (Or.inr (Or.inr ⟨{ A_cur with entries := rest }, by simp [SymState.pushAbs], ?_⟩))
      exact List.any_eq_true.mpr ⟨.loanShr ℓ snap, List.mem_append_left _ hloan, by simp [AbsProjEntry.containsLoanShr]⟩
    have hc_next := hc.shrCancel_inAbs (A := A_cur) hA huniq hperm hbacked
    rw [heq] at hc_next
    exact ih hfNew hc_next
  | @projCancel B₁ B₂ A σ τ₁ τ₂ R₁ R₂ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hmatch hmerge ih =>
    intro hc
    let A_cur : RegionAbs :=
      { id := A.id, regions := A.regions, parents := A.parents,
        entries := B₁.entries ++ B₂.entries, canEnd := A.canEnd }
    let rest := (pre₁ ++ suf₁) ++ (pre₂ ++ suf₂)
    have hA : (Ω_rw.pushAbs A_cur).findAbs? A.id = some A_cur := SymState.findAbs?_pushAbs_self hfNew
    have huniq : (Ω_rw.pushAbs A_cur).UniqueAbsAt A.id := by
      simp only [SymState.UniqueAbsAt, SymState.pushAbs, List.countP_append, List.countP_cons,
        List.countP_nil]
      have hself : (A_cur.id == A.id) = true := beq_self_eq_true A.id
      have hz : Ω_rw.abs.countP (fun B => B.id == A.id) = 0 := List.countP_eq_zero.mpr fun B hB hEq =>
        hfNew ⟨B, hB, beq_iff_eq.mp hEq⟩
      rw [hself]; simp only [↓reduceIte]; omega
    have hperm : A_cur.entries.Perm (.projLoans σ τ₁ R₁ :: .projBorrows σ τ₂ R₂ :: rest) := by
      dsimp only [A_cur]; rw [hes₁, hes₂]
      have hp1 : (pre₁ ++ [AbsProjEntry.projLoans σ τ₁ R₁] ++ suf₁).Perm (AbsProjEntry.projLoans σ τ₁ R₁ :: (pre₁ ++ suf₁)) := by
        simp [List.append_assoc]
      have hp2 : (pre₂ ++ [AbsProjEntry.projBorrows σ τ₂ R₂] ++ suf₂).Perm (AbsProjEntry.projBorrows σ τ₂ R₂ :: (pre₂ ++ suf₂)) := by
        simp [List.append_assoc]
      exact (hp1.append hp2).trans (List.Perm.cons _ List.perm_middle)
    have hreg : ∀ ρ, ρ ∈ R₁ ↔ ρ ∈ R₂ := by
      simp only [projMaskMatch, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem] at hmatch
      exact fun ρ => ⟨fun h1 => of_decide_eq_true (hmatch.1.1.2 ρ h1), fun h2 => of_decide_eq_true (hmatch.1.2 ρ h2)⟩
    have hc_next := hc.projCancel_inAbs (A := A_cur) hA huniq hperm hreg
    have heq : (Ω_rw.pushAbs A_cur).updateAbsEntries A.id rest =
        Ω_rw.pushAbs { A_cur with entries := rest } :=
      SymState.updateAbs_pushAbs_self (A := A_cur) hfNew (RegionAbs.withEntries rest)
    rw [heq] at hc_next
    exact ih hfNew hc_next

theorem MergeAbs.countingWF {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (_hB₁_id : B₁.id = A₁.id) (hB₁_ent : B₁.entries = A₁.entries) (hB₁_can : B₁.canEnd = A₁.canEnd)
    (hmerge : MergeAbs B₁ A₂ A_merged) :
    CountingWF ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) := by
  let Ω_rw := (((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
    A_merged.id A₂.id
  have hf_rw : Ω_rw.AbsIdFresh A_merged.id :=
    SymState.absIdFresh_rewriteParentAll (SymState.absIdFresh_rewriteParentAll hfresh)
  have hm_props := hmerge.props
  let A_union : RegionAbs :=
    { id := A_merged.id, regions := A_merged.regions, parents := A_merged.parents,
      entries := B₁.entries ++ A₂.entries, canEnd := A_merged.canEnd }
  have hc_union := hc.mergeAbsUnion (A₁ := A₁) (A₂ := A₂) (A_merged := A_union)
    hA₁ hA₂ hne huniq₁ huniq₂ (by simp [A_union, hB₁_ent]) (by simp [A_union, hm_props.2.2.1, hB₁_can])
  have hc_merged := srelWF_mergeAbs_cancel_countingWF hf_rw hmerge hc_union
  exact srelWF_countingWF_of_abs_map_parents hc_merged rfl rfl rfl (by
    dsimp only [SymState.pushAbs, SymState.dedupParentsAll]
    refine List.Forall₂.append ?_ (.cons ⟨rfl, rfl, rfl⟩ .nil)
    induction Ω_rw.abs with
    | nil => exact .nil
    | cons C Cs ih => exact .cons ⟨rfl, rfl, rfl⟩ ih)

theorem srelWF_parentsReachableAux_mono_fuel (abs : List RegionAbs) :
    ∀ {f₁ f₂ : Nat} (_hle : f₁ ≤ f₂) (src dst : AbsId),
      SymState.parentsReachableAux abs f₁ src dst = true →
      SymState.parentsReachableAux abs f₂ src dst = true
  | 0, _, _, _, _, h => by simp [SymState.parentsReachableAux] at h
  | f₁ + 1, f₂ + 1, hle, src, dst, h => by
    simp only [SymState.parentsReachableAux] at h ⊢
    cases hf : abs.find? (fun A => A.id == src) with
    | none => simp [hf] at h
    | some A =>
      simp only [hf, Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with hd | ⟨p, hp, hr⟩
      · exact Or.inl hd
      · exact Or.inr ⟨p, hp, srelWF_parentsReachableAux_mono_fuel abs (Nat.le_of_succ_le_succ hle) p dst hr⟩

theorem srelWF_parentsReachableAux_rank_lt {abs : List RegionAbs}
    {rank : AbsId → Nat} (hrank : ∀ A ∈ abs, ∀ p ∈ A.parents, rank p < rank A.id) :
    ∀ (fuel : Nat) (src dst : AbsId),
      SymState.parentsReachableAux abs fuel src dst = true → rank dst < rank src
  | 0, _, _, h => by simp [SymState.parentsReachableAux] at h
  | fuel + 1, src, dst, h => by
    simp only [SymState.parentsReachableAux] at h
    cases hf : abs.find? (fun A => A.id == src) with
    | none => simp [hf] at h
    | some A =>
      rw [hf] at h
      have hA : A ∈ abs := List.mem_of_find?_eq_some hf
      have hf' : abs.find? (fun B : RegionAbs => B.id == src) = some A := hf
      have hid : A.id = src := beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.id == src) hf')
      simp only [Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true] at h
      rcases h with hd | ⟨p, hp, hr⟩
      · exact hid ▸ hrank A hA dst (of_decide_eq_true hd)
      · exact Nat.lt_trans (srelWF_parentsReachableAux_rank_lt hrank fuel p dst hr) (hid ▸ hrank A hA p hp)

theorem srelWF_filter_sub_le {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) → (xs.filter p).length ≤ (xs.filter q).length
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    simp only [List.filter_cons]
    have ih := srelWF_filter_sub_le p q xs (fun y hy => h y (.tail _ hy))
    by_cases hp : p x = true
    · simp only [hp, h x (.head _) hp, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [List.length_cons] <;> omega

theorem srelWF_filter_sub_plus_one {α : Type} (p q : α → Bool) {a : α} :
    ∀ (xs : List α), a ∈ xs → (∀ x ∈ xs, p x = true → q x = true) →
      p a = false → q a = true → (xs.filter p).length + 1 ≤ (xs.filter q).length
  | [], ha, _, _, _ => by cases ha
  | x :: xs, ha, hsub, hpa, hqa => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · simp only [hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := srelWF_filter_sub_le p q xs (fun y hy => hsub y (.tail _ hy))
      omega
    · have ih := srelWF_filter_sub_plus_one p q xs htl (fun y hy => hsub y (.tail _ hy)) hpa hqa
      by_cases hp : p x = true
      · simp only [hp, hsub x (.head _) hp, ↓reduceIte, List.length_cons]; omega
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
        split <;> simp [List.length_cons] <;> omega

theorem srelWF_parentsReachable_step_bound {Ω : SymState}
    (hu : Ω.AllUniqueAbs) (hpwf : Ω.ParentsWF) {rank : AbsId → Nat}
    (hrank : ∀ A ∈ Ω.abs, ∀ p ∈ A.parents, rank p < rank A.id) :
    ∀ (k : Nat) (src dst : AbsId),
      (∃ A ∈ Ω.abs, A.id = src) →
      SymState.parentsReachableAux Ω.abs k src dst = true →
      SymState.parentsReachableAux Ω.abs
        (Ω.abs.filter (fun C => decide (rank C.id ≤ rank src))).length src dst = true
  | 0, _, _, _, h => by simp [SymState.parentsReachableAux] at h
  | k + 1, src, dst, ⟨A, hA, hAid⟩, h => by
    subst hAid
    have hfind : Ω.abs.find? (fun B => B.id == A.id) = some A := (hu.findAbs?_eq_some_iff_mem A).mpr hA
    have hlen : 1 ≤ (Ω.abs.filter (fun C => decide (rank C.id ≤ rank A.id))).length := by
      have hm : A ∈ Ω.abs.filter (fun C => decide (rank C.id ≤ rank A.id)) :=
        List.mem_filter.mpr ⟨hA, decide_eq_true (Nat.le_refl _)⟩
      exact List.length_pos_of_mem hm
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
    rw [hn]
    simp only [SymState.parentsReachableAux] at h ⊢
    rw [hfind] at h ⊢
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with hd | ⟨p, hp, hr⟩
    · exact Or.inl hd
    · obtain ⟨B, hB, rfl⟩ := hpwf.targets_exist A hA p hp
      have hlt : rank B.id < rank A.id := hrank A hA B.id hp
      have ihB := srelWF_parentsReachable_step_bound hu hpwf hrank k B.id dst ⟨B, hB, rfl⟩ hr
      have hcnt := srelWF_filter_sub_plus_one
        (fun C => decide (rank C.id ≤ rank B.id))
        (fun C => decide (rank C.id ≤ rank A.id))
        Ω.abs hA (fun C _ hc => decide_eq_true (Nat.le_trans (of_decide_eq_true hc) (Nat.le_of_lt hlt)))
        (decide_eq_false (Nat.not_le_of_gt hlt)) (decide_eq_true (Nat.le_refl _))
      exact Or.inr ⟨B.id, hp, srelWF_parentsReachableAux_mono_fuel Ω.abs (by omega) B.id dst ihB⟩

theorem srelWF_parentsReachable_of_parent {Ω : SymState}
    (hu : Ω.AllUniqueAbs) (hpwf : Ω.ParentsWF) {rank : AbsId → Nat}
    (hrank : ∀ A ∈ Ω.abs, ∀ p ∈ A.parents, rank p < rank A.id)
    {A : RegionAbs} (hA : A ∈ Ω.abs) {p dst : AbsId} (hp : p ∈ A.parents)
    (hr : Ω.parentsReachable p dst = true) :
    Ω.parentsReachable A.id dst = true := by
  have hfind : Ω.abs.find? (fun B => B.id == A.id) = some A := (hu.findAbs?_eq_some_iff_mem A).mpr hA
  have haux : SymState.parentsReachableAux Ω.abs (Ω.abs.length + 1) A.id dst = true := by
    simp only [SymState.parentsReachableAux, hfind, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨p, hp, hr⟩
  have hbound := srelWF_parentsReachable_step_bound hu hpwf hrank (Ω.abs.length + 1) A.id dst ⟨A, hA, rfl⟩ haux
  exact srelWF_parentsReachableAux_mono_fuel Ω.abs (List.length_filter_le _ _) A.id dst hbound

theorem srelWF_parentsReachable_direct {Ω : SymState}
    (hu : Ω.AllUniqueAbs) {A : RegionAbs} (hA : A ∈ Ω.abs) {p : AbsId} (hp : p ∈ A.parents) :
    Ω.parentsReachable A.id p = true := by
  have hfind : Ω.abs.find? (fun B => B.id == A.id) = some A := (hu.findAbs?_eq_some_iff_mem A).mpr hA
  have hpos : 1 ≤ Ω.abs.length := List.length_pos_of_mem hA
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  dsimp only [SymState.parentsReachable]; rw [hn]
  simp only [SymState.parentsReachableAux, hfind]; simp [hp]

theorem srelWF_parentsWF_merge {Ω : SymState}
    (hu : Ω.AllUniqueAbs) (hpwf : Ω.ParentsWF)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : A₁ ∈ Ω.abs) (hA₂ : A₂ ∈ Ω.abs)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hpar_eq : A_merged.parents = ((A₁.parents.filter (· != A₂.id) ++ A₂.parents).filter
      (fun id => id != A₁.id && id != A₂.id && id != A_merged.id)).eraseDups ∨
      A_merged.parents = ((A₁.parents ++ A₂.parents).filter
        (fun id => id != A₁.id && id != A₂.id && id != A_merged.id)).eraseDups)
    (hno12 : ∀ p ∈ A₁.parents, p ≠ A₂.id → Ω.parentsReachable p A₂.id = false)
    (hno21 : Ω.parentsReachable A₂.id A₁.id = false) :
    (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged).ParentsWF := by
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  let Ω_rw := ((Ω_rem.rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll
  let Ω' := Ω_rw.pushAbs A_merged
  have hpar_mem : ∀ {p : AbsId}, p ∈ A_merged.parents →
      ((p ∈ A₁.parents ∧ p ≠ A₂.id) ∨ p ∈ A₂.parents) ∧ p ≠ A₁.id ∧ p ≠ A₂.id ∧ p ≠ A_merged.id := by
    intro p hp
    rcases hpar_eq with hpc | hm
    · rw [hpc] at hp
      have hf := List.mem_filter.mp (List.mem_eraseDups.mp hp)
      simp only [Bool.and_eq_true, bne_iff_ne] at hf
      rcases List.mem_append.mp hf.1 with h1 | h2
      · have hf1 := List.mem_filter.mp h1
        exact ⟨Or.inl ⟨hf1.1, by simpa using hf1.2⟩, hf.2.1.1, hf.2.1.2, hf.2.2⟩
      · exact ⟨Or.inr h2, hf.2.1.1, hf.2.1.2, hf.2.2⟩
    · rw [hm] at hp
      have hf := List.mem_filter.mp (List.mem_eraseDups.mp hp)
      simp only [Bool.and_eq_true, bne_iff_ne] at hf
      rcases List.mem_append.mp hf.1 with h1 | h2
      · exact ⟨Or.inl ⟨h1, hf.2.1.2⟩, hf.2.1.1, hf.2.1.2, hf.2.2⟩
      · exact ⟨Or.inr h2, hf.2.1.1, hf.2.1.2, hf.2.2⟩
  have hC_src : ∀ {C' : RegionAbs}, C' ∈ Ω_rw.abs →
      ∃ C ∈ Ω.abs, C.id = C'.id ∧ C.id ≠ A₁.id ∧ C.id ≠ A₂.id ∧ C.id ≠ A_merged.id ∧
      C'.parents = (C.parents.map fun id =>
        if (if id == A₁.id then A_merged.id else id) == A₂.id then A_merged.id
        else if id == A₁.id then A_merged.id else id).eraseDups := by
    intro C' hC'
    simp only [Ω_rw, SymState.dedupParentsAll, SymState.rewriteParentAll, Ω_rem, SymState.removeAbs,
      List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hC'
    rcases hC' with ⟨C₂, ⟨C₁, ⟨C, ⟨⟨hC, hne1⟩, hne2⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨C, hC, rfl, hne1, hne2, fun he => hfresh ⟨C, List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hne1⟩, bne_iff_ne.mpr hne2⟩, he⟩, ?_⟩
    simp [RegionAbs.rewriteParent, List.map_map, Function.comp_def]
  have hC_img : ∀ {C : RegionAbs}, C ∈ Ω.abs → C.id ≠ A₁.id → C.id ≠ A₂.id →
      ∃ C' ∈ Ω_rw.abs, C'.id = C.id := by
    intro C hC hne1 hne2
    have hrem : C ∈ Ω_rem.abs :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hne1⟩, bne_iff_ne.mpr hne2⟩
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨C, hrem, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨rank, hrank⟩ := hpwf.acyclic
  let maxR := listMaxNat (Ω.abs.map fun B => rank B.id)
  let M := maxR + 1
  let tier : AbsId → Nat := fun x =>
    if x == A_merged.id then 1
    else if Ω.parentsReachable x A₁.id || Ω.parentsReachable x A₂.id then 2
    else 0
  let rank' : AbsId → Nat := fun x => tier x * M + (if x == A_merged.id then 0 else rank x)
  have htier_p : ∀ {p : AbsId}, p ∈ A_merged.parents → tier p = 0 := by
    intro p hp
    obtain ⟨hor, _, _, hneM⟩ := hpar_mem hp
    have hreachF : Ω.parentsReachable p A₁.id = false ∧ Ω.parentsReachable p A₂.id = false := by
      rcases hor with ⟨hp1, hne2⟩ | hp2
      · refine ⟨?_, hno12 p hp1 hne2⟩
        cases hr : Ω.parentsReachable p A₁.id with
        | false => rfl
        | true => exact absurd (Nat.lt_trans (srelWF_parentsReachableAux_rank_lt hrank _ _ _ hr)
            (hrank A₁ hA₁ p hp1)) (Nat.lt_irrefl _)
      · refine ⟨?_, ?_⟩
        · cases hr : Ω.parentsReachable p A₁.id with
          | false => rfl
          | true =>
            have h21 := srelWF_parentsReachable_of_parent hu hpwf hrank hA₂ hp2 hr
            rw [hno21] at h21; cases h21
        · cases hr : Ω.parentsReachable p A₂.id with
          | false => rfl
          | true => exact absurd (Nat.lt_trans (srelWF_parentsReachableAux_rank_lt hrank _ _ _ hr)
              (hrank A₂ hA₂ p hp2)) (Nat.lt_irrefl _)
    simp [tier, hneM, hreachF.1, hreachF.2]
  refine
    { targets_exist := fun C' hC' p hp => by
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC'
        rcases hC' with hC_rw | hC'_eq
        · obtain ⟨C, hC, _, _, _, _, hpar⟩ := hC_src hC_rw
          rw [hpar] at hp
          obtain ⟨p₀, hp₀, hp_eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
          obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist C hC p₀ hp₀
          by_cases hp1 : p₀ = A₁.id
          · subst hp1
            have hpe : p = A_merged.id := by
              rw [← hp_eq]; simp only [beq_self_eq_true, ↓reduceIte]; split <;> rfl
            exact ⟨A_merged, by simp [SymState.pushAbs], hpe.symm⟩
          · by_cases hp2 : p₀ = A₂.id
            · subst hp2
              have hpe : p = A_merged.id := by simp [← hp_eq, beq_false_of_ne hp1]
              exact ⟨A_merged, by simp [SymState.pushAbs], hpe.symm⟩
            · have hpe : p = p₀ := by simp [← hp_eq, beq_false_of_ne hp1, beq_false_of_ne hp2]
              obtain ⟨B', hB', hB'id⟩ := hC_img hB (hBid ▸ hp1) (hBid ▸ hp2)
              exact ⟨B', List.mem_append_left _ hB', hB'id.trans (hBid.trans hpe.symm)⟩
        · rw [hC'_eq] at hp
          obtain ⟨hor, hne1, hne2, _⟩ := hpar_mem hp
          rcases hor with ⟨hp1, _⟩ | hp2
          · obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist A₁ hA₁ p hp1
            obtain ⟨B', hB', hB'id⟩ := hC_img hB (hBid ▸ hne1) (hBid ▸ hne2)
            exact ⟨B', List.mem_append_left _ hB', hB'id.trans hBid⟩
          · obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist A₂ hA₂ p hp2
            obtain ⟨B', hB', hB'id⟩ := hC_img hB (hBid ▸ hne1) (hBid ▸ hne2)
            exact ⟨B', List.mem_append_left _ hB', hB'id.trans hBid⟩
      irrefl := fun C' hC' hc => by
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC'
        rcases hC' with hC_rw | hC'_eq
        · obtain ⟨C, hC, hCid, _, _, hneM, hpar⟩ := hC_src hC_rw
          rw [hpar, ← hCid] at hc
          obtain ⟨p₀, hp₀, hp_eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
          by_cases hp1 : p₀ = A₁.id
          · have : C.id = A_merged.id := by
              rw [← hp_eq]; simp only [hp1, beq_self_eq_true, ↓reduceIte]; split <;> rfl
            exact hneM this
          · by_cases hp2 : p₀ = A₂.id
            · have : C.id = A_merged.id := by
                rw [← hp_eq, hp2]; simp [beq_false_of_ne (hp2 ▸ hp1)]
              exact hneM this
            · have heq : p₀ = C.id := by
                simpa [beq_false_of_ne hp1, beq_false_of_ne hp2] using hp_eq
              exact hpwf.irrefl C hC (heq ▸ hp₀)
        · rw [hC'_eq] at hc; exact (hpar_mem hc).2.2.2 rfl
      nodup := fun C' hC' => by
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC'
        rcases hC' with hC_rw | hC'_eq
        · obtain ⟨_, _, _, _, _, _, hpar⟩ := hC_src hC_rw; rw [hpar]; exact nodup_eraseDups_local _
        · rw [hC'_eq]; rcases hpar_eq with h | h <;> rw [h] <;> exact nodup_eraseDups_local _
      acyclic := ⟨rank', fun C' hC' p hp => by
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC'
        rcases hC' with hC_rw | hC'_eq
        · obtain ⟨C, hC, hCid, _, _, hneM, hpar⟩ := hC_src hC_rw
          rw [hpar] at hp
          obtain ⟨p₀, hp₀, hp_eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
          by_cases hmerged : p = A_merged.id
          · subst hmerged
            have hreachC : (Ω.parentsReachable C.id A₁.id || Ω.parentsReachable C.id A₂.id) = true := by
              by_cases h1 : p₀ = A₁.id
              · subst h1; simp [srelWF_parentsReachable_direct hu hC hp₀]
              · by_cases h2 : p₀ = A₂.id
                · subst h2; simp [srelWF_parentsReachable_direct hu hC hp₀]
                · have hp0_eq : p₀ = A_merged.id := by
                    simpa [beq_false_of_ne h1, beq_false_of_ne h2] using hp_eq
                  obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist C hC p₀ hp₀
                  exfalso; apply hfresh
                  refine ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr
                    ⟨hB, bne_iff_ne.mpr (fun he => h1 (hBid.symm.trans he))⟩,
                    bne_iff_ne.mpr (fun he => h2 (hBid.symm.trans he))⟩, hBid.trans hp0_eq⟩
            have htC : tier C.id = 2 := by
              simp only [tier, beq_false_of_ne hneM, Bool.false_eq_true, ↓reduceIte, hreachC]
            have htM : tier A_merged.id = 1 := by simp [tier]
            dsimp only [rank']; rw [← hCid, htC, htM]; simp [beq_false_of_ne hneM]; omega
          · have hp1 : p₀ ≠ A₁.id := fun he => by
              apply hmerged; rw [← hp_eq]; simp only [he, beq_self_eq_true, ↓reduceIte]; split <;> rfl
            have hp2 : p₀ ≠ A₂.id := fun he => by
              apply hmerged; rw [← hp_eq, he]; simp [beq_false_of_ne (he ▸ hp1)]
            have hp0_eq : p = p₀ := by
              simpa [beq_false_of_ne hp1, beq_false_of_ne hp2] using hp_eq.symm
            subst hp0_eq
            have hlt_r : rank p < rank C.id := hrank C hC p hp₀
            have hlt_M : rank p < M :=
              let ⟨B, hB, hBid⟩ := hpwf.targets_exist C hC p hp₀
              Nat.lt_succ_of_le (hBid ▸ le_listMaxNat (List.mem_map.mpr ⟨B, hB, rfl⟩))
            have htier_le : tier p ≤ tier C.id := by
              simp only [tier, beq_false_of_ne hmerged, beq_false_of_ne hneM, Bool.false_eq_true, ↓reduceIte]
              cases hr1 : Ω.parentsReachable p A₁.id <;> cases hr2 : Ω.parentsReachable p A₂.id
              · simp
              · have hc2 := srelWF_parentsReachable_of_parent hu hpwf hrank hC hp₀ hr2
                simp [hc2]
              · have hc1 := srelWF_parentsReachable_of_parent hu hpwf hrank hC hp₀ hr1
                simp [hc1]
              · have hc1 := srelWF_parentsReachable_of_parent hu hpwf hrank hC hp₀ hr1
                simp [hc1]
            dsimp only [rank']; rw [← hCid]
            simp only [beq_false_of_ne hmerged, beq_false_of_ne hneM, Bool.false_eq_true, ↓reduceIte]
            have hmul : tier p * M ≤ tier C.id * M := Nat.mul_le_mul_right M htier_le
            exact Nat.add_lt_add_of_le_of_lt hmul hlt_r
        · rw [hC'_eq] at hp ⊢
          have htM : tier A_merged.id = 1 := by simp [tier]
          have htp : tier p = 0 := htier_p hp
          have hneM : p ≠ A_merged.id := (hpar_mem hp).2.2.2
          have hlt_M : rank p < M := by
            obtain ⟨⟨hp1, _⟩ | hp2, _⟩ := hpar_mem hp
            · obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist A₁ hA₁ p hp1
              exact Nat.lt_succ_of_le (hBid ▸ le_listMaxNat (List.mem_map.mpr ⟨B, hB, rfl⟩))
            · obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist A₂ hA₂ p hp2
              exact Nat.lt_succ_of_le (hBid ▸ le_listMaxNat (List.mem_map.mpr ⟨B, hB, rfl⟩))
          dsimp only [rank']; rw [htM, htp]; simp [beq_false_of_ne hneM]; exact hlt_M⟩ }

end MergeAbsTheorems

/-! ## Section 2: `PartialStateWF` & `CountingWF` Preservation Across `StateRelStepRel` -/

section StepPreservation

/-! ### 2.1 Shared `PartialStateWF` Helpers -/

theorem srelWF_symsInVal_bot (ty : SymTy) : symsInVal (.bot ty) = [] := by rw [symsInVal, collectInVal.eq_def]
theorem srelWF_mutLoansInVal_bot (ty : SymTy) : mutLoansInVal (.bot ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem srelWF_shrLoansInVal_bot (ty : SymTy) : shrLoansInVal (.bot ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
theorem srelWF_mutBorrowsInVal_bot (ty : SymTy) : mutBorrowsInVal (.bot ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
theorem srelWF_resBorrowsInVal_bot (ty : SymTy) : resBorrowsInVal (.bot ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]
theorem srelWF_symsInVal_sym (σ : SymId) (ty : SymTy) : symsInVal (.sym σ ty) = [σ] := by rw [symsInVal, collectInVal.eq_def]
theorem srelWF_symsInVal_symB (σ : SymId) (ty : SymTy) : symsInVal (.symB σ ty) = [σ] := by rw [symsInVal, collectInVal.eq_def]
theorem srelWF_symsInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) : symsInVal (.loanMut ℓ ty) = [] := by rw [symsInVal, collectInVal.eq_def]
theorem srelWF_mutLoansInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) : mutLoansInVal (.loanMut ℓ ty) = [ℓ] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem srelWF_shrLoansInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) : shrLoansInVal (.loanMut ℓ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
theorem srelWF_mutBorrowsInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) : mutBorrowsInVal (.loanMut ℓ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]

theorem srelWF_flatMap_eq_of_mem {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, h x (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem srelWF_parentsWF_pushAbsList_nil {Ω : SymState} (hpwf : Ω.ParentsWF)
    {As : List RegionAbs} (hpars : ∀ A ∈ As, A.parents = []) : (Ω.pushAbsList As).ParentsWF where
  targets_exist C hC p hp := by
    simp only [SymState.pushAbsList, List.mem_append] at hC
    rcases hC with h1 | h2
    · obtain ⟨B, hB, hBid⟩ := hpwf.targets_exist C h1 p hp
      exact ⟨B, List.mem_append_left _ hB, hBid⟩
    · rw [hpars C h2] at hp; cases hp
  irrefl C hC hc := by
    simp only [SymState.pushAbsList, List.mem_append] at hC
    rcases hC with h1 | h2
    · exact absurd hc (hpwf.irrefl C h1)
    · rw [hpars C h2] at hc; cases hc
  nodup C hC := by
    simp only [SymState.pushAbsList, List.mem_append] at hC
    rcases hC with h1 | h2
    · exact hpwf.nodup C h1
    · rw [hpars C h2]; exact .nil
  acyclic := by
    obtain ⟨rank, hrank⟩ := hpwf.acyclic
    refine ⟨rank, fun C hC p hp => ?_⟩
    simp only [SymState.pushAbsList, List.mem_append] at hC
    rcases hC with h1 | h2
    · exact hrank C h1 p hp
    · rw [hpars C h2] at hp; cases hp

theorem srelWF_partialStateWF_write?_and_pushAbsList {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {v_old w : SymVal} {As : List RegionAbs}
    (hwf : PartialStateWF krate Ω)
    (hread : h.read? Ω = some v_old)
    (hwrite : h.write? Ω w = some Ω₁)
    (hw : ValWF krate false w)
    (hnoStack : h.ctx.endsInLoanShr = false ∨ w.isLoanShr = false)
    (hAsWF : ∀ A ∈ As, AbsWF krate A)
    (hnd : (As.map RegionAbs.id).Nodup)
    (hfreshAbs : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hpars : ∀ A ∈ As, A.parents = [])
    (hsyms : ∀ σ, ((symsInVal w).count σ + (As.flatMap valSymsInAbs).count σ ≤ (symsInVal v_old).count σ) ∨
      (¬ Ω.containsValSym σ ∧ (symsInVal w).count σ + (As.flatMap valSymsInAbs).count σ ≤ 1))
    (hloans : ∀ ℓ,
      ((mutLoansInVal w).count ℓ + (As.flatMap mutLoansInAbs).count ℓ +
        ((shrLoansInVal w).count ℓ + (As.flatMap shrLoansInAbs).count ℓ) ≤
       (mutLoansInVal v_old).count ℓ + (shrLoansInVal v_old).count ℓ) ∨
      (Ω.LoanFresh ℓ ∧
       (mutLoansInVal w).count ℓ + (As.flatMap mutLoansInAbs).count ℓ +
        ((shrLoansInVal w).count ℓ + (As.flatMap shrLoansInAbs).count ℓ) ≤ 1))
    (hbor : ∀ ℓ, ((mutBorrowsInVal w).count ℓ + (As.flatMap mutBorrowsInAbs).count ℓ ≤ (mutBorrowsInVal v_old).count ℓ) ∨
      (¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
       (mutBorrowsInVal w).count ℓ + (As.flatMap mutBorrowsInAbs).count ℓ ≤ 1))
    (hnoMixShr : ∀ ℓ, (w.containsLoanShr ℓ = true ∨ ∃ A ∈ As, A.containsLoanShr ℓ = true) →
      w.containsLoanMut ℓ = false ∧ (∀ A ∈ As, A.containsLoanMut ℓ = false) ∧
      w.containsBorrowMut ℓ = false ∧ (∀ A ∈ As, A.containsBorrowMut ℓ = false) ∧
      (v_old.containsLoanShr ℓ = true ∨ (¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)))
    (hnoMixMut : ∀ ℓ, (w.containsLoanMut ℓ = true ∨ (∃ A ∈ As, A.containsLoanMut ℓ = true) ∨
        w.containsBorrowMut ℓ = true ∨ (∃ A ∈ As, A.containsBorrowMut ℓ = true)) →
      v_old.containsLoanMut ℓ = true ∨ v_old.containsBorrowMut ℓ = true ∨ ¬ Ω.containsLoanShr ℓ)
    (hresStat : ∀ ℓ, w.containsBorrowRes ℓ = true → (Ω.getStaticLoan? ℓ).isNone = true) :
    PartialStateWF krate (Ω₁.pushAbsList As) := by
  have hrc := cntWrite?_root_replace hread hwrite
  have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat₁ : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hold_env : ∀ (P : SymVal → Bool) (f : SymVal → List Nat) (a : Nat),
      (∀ v, a ∈ f v ↔ P v = true) → (∀ (C : SymValCtx), a ∈ f v_old → a ∈ f (C.plug v_old)) →
      P v_old = true →
      (∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨
      (∃ u' v, Ω.getAnon? u' = some v ∧ P v = true) := by
    intro P f a hf hmono ho
    rcases hrc with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (hf _).mp (hmono h.ctx ((hf _).mpr ho))⟩
    · exact Or.inr ⟨u, _, hu, (hf _).mp (hmono h.ctx ((hf _).mpr ho))⟩
  have henv_sub : ∀ (P : SymVal → Bool) (f : SymVal → List Nat) (a : Nat),
      (∀ v, a ∈ f v ↔ P v = true) →
      (∀ (C : SymValCtx) v, a ∈ f (C.plug v) → a ∈ f (C.plug v_old) ∨ a ∈ f v) →
      (∀ (C : SymValCtx), a ∈ f v_old → a ∈ f (C.plug v_old)) →
      ((∃ y v, Ω₁.getLocal? y = some (.live v) ∧ P v = true) ∨
       (∃ u' v, Ω₁.getAnon? u' = some v ∧ P v = true)) →
      ((∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨
       (∃ u' v, Ω.getAnon? u' = some v ∧ P v = true) ∨
       (P w = true ∧ P v_old = false)) := by
    intro P f a hf hpin hpmono hpre
    have hstep : ((∃ y v, Ω₁.getLocal? y = some (.live v) ∧ P v = true) ∨
        (∃ u' v, Ω₁.getAnon? u' = some v ∧ P v = true)) →
        ((∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨
         (∃ u' v, Ω.getAnon? u' = some v ∧ P v = true) ∨ P w = true) := by
      rintro (⟨y, v, hy, hc⟩ | ⟨u', v, hu, hc⟩)
      · rcases hrc with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, _, rfl, rfl⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
            exact (hpin h.ctx w ((hf _).mpr hc)).elim (fun ho => Or.inl ⟨y, _, hx, (hf _).mp ho⟩) (fun hw' => Or.inr (Or.inr ((hf _).mp hw')))
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, v, hy, hc⟩
        · exact Or.inl ⟨y, v, hy, hc⟩
      · rcases hrc with ⟨x, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu', rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨u', v, hu, hc⟩)
        · by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            exact (hpin h.ctx w ((hf _).mpr hc)).elim (fun ho => Or.inr (Or.inl ⟨u', _, hu', (hf _).mp ho⟩)) (fun hw' => Or.inr (Or.inr ((hf _).mp hw')))
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu; exact Or.inr (Or.inl ⟨u', v, hu, hc⟩)
    rcases hstep hpre with h1 | h2 | hw'
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · by_cases ho : P v_old = true
      · exact (hold_env P f a hf hpmono ho).elim Or.inl (fun h2 => Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr ⟨hw', Bool.eq_false_iff.mpr ho⟩)
  have hnoMix' : (Ω₁.pushAbsList As).NoMixedLoans := by
    intro ℓ hs
    have hS : Ω.containsLoanShr ℓ ∨ ((w.containsLoanShr ℓ = true ∨ ∃ A ∈ As, A.containsLoanShr ℓ = true) ∧ v_old.containsLoanShr ℓ = false) := by
      rcases hs with h1 | h2 | h3 | ⟨B, hB, hBc⟩
      · rcases henv_sub _ shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ)
          (fun C v hx => by rw [mem_shrLoansInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
          (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inl h1) with h' | h' | ⟨hw', hno⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr ⟨Or.inl hw', hno⟩
      · rcases henv_sub _ shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ)
          (fun C v hx => by rw [mem_shrLoansInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
          (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inr h2) with h' | h' | ⟨hw', hno⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr ⟨Or.inl hw', hno⟩
      · simp only [SymState.getStaticLoan?, SymState.pushAbsList, hstat₁] at h3
        exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      · simp only [SymState.pushAbsList, List.mem_append, habs₁] at hB
        rcases hB with hB₀ | hB₁
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨B, hB₀, hBc⟩)))
        · by_cases ho : v_old.containsLoanShr ℓ = true
          · exact Or.inl ((hold_env _ shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ)
              (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx)) ho).elim Or.inl (fun h' => Or.inr (Or.inl h')))
          · exact Or.inr ⟨Or.inr ⟨B, hB₁, hBc⟩, Bool.eq_false_iff.mpr ho⟩
    have hM_sub : (Ω₁.pushAbsList As).containsLoanMut ℓ → Ω.containsLoanMut ℓ ∨ (w.containsLoanMut ℓ = true ∨ ∃ A ∈ As, A.containsLoanMut ℓ = true) := by
      rintro (h1 | h2 | ⟨B, hB, hBc⟩)
      · rcases henv_sub _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
          (fun C v hx => by rw [mem_mutLoansInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
          (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inl h1) with h' | h' | ⟨hw', _⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inl hw')
      · rcases henv_sub _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
          (fun C v hx => by rw [mem_mutLoansInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
          (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inr h2) with h' | h' | ⟨hw', _⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inl hw')
      · simp only [SymState.pushAbsList, List.mem_append, habs₁] at hB
        rcases hB with hB₀ | hB₁
        · exact Or.inl (Or.inr (Or.inr ⟨B, hB₀, hBc⟩))
        · exact Or.inr (Or.inr ⟨B, hB₁, hBc⟩)
    have hB_sub : (Ω₁.pushAbsList As).containsBorrowMut ℓ → Ω.containsBorrowMut ℓ ∨ (w.containsBorrowMut ℓ = true ∨ ∃ A ∈ As, A.containsBorrowMut ℓ = true) := by
      rintro (h1 | h2 | ⟨B, hB, hBc⟩)
      · rcases henv_sub _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
          (fun C v hx => by rw [mem_mutBorrowsInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
          (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inl h1) with h' | h' | ⟨hw', _⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inl hw')
      · rcases henv_sub _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
          (fun C v hx => by rw [mem_mutBorrowsInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
          (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inr h2) with h' | h' | ⟨hw', _⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inl hw')
      · simp only [SymState.pushAbsList, List.mem_append, habs₁] at hB
        rcases hB with hB₀ | hB₁
        · exact Or.inl (Or.inr (Or.inr ⟨B, hB₀, hBc⟩))
        · exact Or.inr (Or.inr ⟨B, hB₁, hBc⟩)
    rcases hS with hΩs | ⟨hws, hns⟩
    · refine ⟨fun hm => ?_, fun hb => ?_⟩
      · rcases hM_sub hm with hΩm | hnew
        · exact (hwf.noMixedLoans ℓ hΩs).1 hΩm
        · rcases hnoMixMut ℓ (hnew.elim Or.inl (fun h => Or.inr (Or.inl h))) with ho | ho | hn
          · exact (hwf.noMixedLoans ℓ hΩs).1 ((hold_env _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
              (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) ho).elim Or.inl (fun h => Or.inr (Or.inl h)))
          · exact (hwf.noMixedLoans ℓ hΩs).2 ((hold_env _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
              (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) ho).elim Or.inl (fun h => Or.inr (Or.inl h)))
          · exact hn hΩs
      · rcases hB_sub hb with hΩb | hnew
        · exact (hwf.noMixedLoans ℓ hΩs).2 hΩb
        · rcases hnoMixMut ℓ (hnew.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))) with ho | ho | hn
          · exact (hwf.noMixedLoans ℓ hΩs).1 ((hold_env _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
              (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) ho).elim Or.inl (fun h => Or.inr (Or.inl h)))
          · exact (hwf.noMixedLoans ℓ hΩs).2 ((hold_env _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
              (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) ho).elim Or.inl (fun h => Or.inr (Or.inl h)))
          · exact hn hΩs
    · obtain ⟨hwm, hAm, hwb, hAb, hor⟩ := hnoMixShr ℓ hws
      rcases hor with ho | ⟨hnm, hnb⟩
      · rw [ho] at hns; cases hns
      · refine ⟨fun hm => ?_, fun hb => ?_⟩
        · rcases hM_sub hm with hΩm | (hwm' | ⟨A, hA, hAm'⟩)
          · exact hnm hΩm
          · rw [hwm] at hwm'; cases hwm'
          · rw [hAm A hA] at hAm'; cases hAm'
        · rcases hB_sub hb with hΩb | (hwb' | ⟨A, hA, hAb'⟩)
          · exact hnb hΩb
          · rw [hwb] at hwb'; cases hwb'
          · rw [hAb A hA] at hAb'; cases hAb'
  refine
    { localsWF := fun y s hy => ?_
      anonsWF := fun u' v hu => ?_
      absWF := fun A hA => by
        simp only [SymState.pushAbsList, List.mem_append, habs₁] at hA
        exact hA.elim (hwf.absWF A) (hAsWF A)
      allUniqueAbs := by
        have hu₁ : Ω₁.AllUniqueAbs := hwf.allUniqueAbs.of_abs_map_id_eq (by rw [habs₁])
        exact hu₁.pushAbsList hnd (fun A hA ⟨B, hB, hBid⟩ => hfreshAbs A hA ⟨B, habs₁ ▸ hB, hBid⟩)
      parentsWF := srelWF_parentsWF_pushAbsList_nil (hwf.parentsWF.of_abs_eq habs₁) hpars
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun ℓ => w.containsBorrowRes ℓ = true)
        (Ω := Ω) (Ω' := Ω₁.pushAbsList As) hwf.staticLoansWF hnoMix'
        (fun ℓ => by simp only [SymState.getStaticLoan?, SymState.pushAbsList, hstat₁])
        (fun ℓ hr => ?_)
        (fun ℓ ty hst hw' => by have := hresStat ℓ hw'; rw [hst] at this; cases this)
      uniqueSym := by
        rw [SymState.UniqueSym, nodup_iff_count_le_one]
        intro σ
        have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.syms symsInVal σ (fun _ => rfl)
          (fun C v => by have h1 := count_symsInVal_plug C v σ; have h2 := count_symsInVal_plug C v_old σ; omega)
        have hc : (Ω₁.pushAbsList As).allValSyms.count σ + (symsInVal v_old).count σ =
            Ω.allValSyms.count σ + (symsInVal w).count σ + (As.flatMap valSymsInAbs).count σ := by
          rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
          have hab : (Ω₁.pushAbsList As).absCountValSym σ = Ω.absCountValSym σ + (As.flatMap valSymsInAbs).count σ := by
            simp [SymState.absCountValSym, SymState.pushAbsList, habs₁, count_flatMap_eq_sum]
          have hloc : (Ω₁.pushAbsList As).locals = Ω₁.locals := rfl
          have han : (Ω₁.pushAbsList As).anons = Ω₁.anons := rfl
          rw [hab, hloc, han]; omega
        have hle := (nodup_iff_count_le_one Ω.allValSyms).mp hwf.uniqueSym σ
        rcases hsyms σ with h1 | ⟨hnf, h1⟩
        · omega
        · have hz : Ω.allValSyms.count σ = 0 := srelWF_allValSyms_count_zero_of_not_containsValSym hnf
          have hle_v : (symsInVal v_old).count σ = 0 := List.count_eq_zero.mpr fun hm => hnf
            ((hold_env _ symsInVal σ (mem_symsInVal_iff σ)
              (fun C hx => (mem_symsInVal_plug _ _ _).mpr (Or.inr hx)) ((mem_symsInVal_iff σ _).mp hm)).elim
              Or.inl (fun h => Or.inr (Or.inl h)))
          omega
      uniqueLoanDefs := by
        rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]
        intro ℓ
        have hbalM := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
        have hbalS := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
        have hc : (Ω₁.pushAbsList As).allLoanDefs.count ℓ + (mutLoansInVal v_old).count ℓ + (shrLoansInVal v_old).count ℓ =
            Ω.allLoanDefs.count ℓ + (mutLoansInVal w).count ℓ + (As.flatMap mutLoansInAbs).count ℓ +
            ((shrLoansInVal w).count ℓ + (As.flatMap shrLoansInAbs).count ℓ) := by
          rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
          have hloc : (Ω₁.pushAbsList As).locals = Ω₁.locals := rfl
          have han : (Ω₁.pushAbsList As).anons = Ω₁.anons := rfl
          have hst : (Ω₁.pushAbsList As).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by
            simp only [SymState.getStaticLoan?, SymState.pushAbsList, hstat₁]
          have habM : ((Ω₁.pushAbsList As).abs.flatMap mutLoansInAbs).count ℓ =
              (Ω.abs.flatMap mutLoansInAbs).count ℓ + (As.flatMap mutLoansInAbs).count ℓ := by
            simp [SymState.pushAbsList, habs₁, List.flatMap_append, List.count_append]
          have habS : ((Ω₁.pushAbsList As).abs.flatMap shrLoansInAbs).count ℓ =
              (Ω.abs.flatMap shrLoansInAbs).count ℓ + (As.flatMap shrLoansInAbs).count ℓ := by
            simp [SymState.pushAbsList, habs₁, List.flatMap_append, List.count_append]
          rw [hloc, han, hst, habM, habS]; omega
        have hle := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
        rcases hloans ℓ with h1 | ⟨hfr, h1⟩
        · omega
        · have hz : Ω.allLoanDefs.count ℓ = 0 := List.count_eq_zero.mpr fun hm => (List.mem_append.mp hm).elim
            (fun hm' => hfr (SymState.containsLoan_of_containsLoanMut ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hm')))
            (fun hs' => hfr (SymState.containsLoan_of_containsLoanShr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp hs')))
          have hzM : (mutLoansInVal v_old).count ℓ = 0 := List.count_eq_zero.mpr fun hm => hfr
            (SymState.containsLoan_of_containsLoanMut ((hold_env _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
              (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) ((mem_mutLoansInVal_iff ℓ _).mp hm)).elim
              Or.inl (fun h => Or.inr (Or.inl h))))
          have hzS : (shrLoansInVal v_old).count ℓ = 0 := List.count_eq_zero.mpr fun hs => hfr
            (SymState.containsLoan_of_containsLoanShr ((hold_env _ shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ)
              (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx)) ((mem_shrLoansInVal_iff ℓ _).mp hs)).elim
              Or.inl (fun h => Or.inr (Or.inl h))))
          omega
      uniqueBorrowMut := by
        rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one]
        intro ℓ
        have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
        have hc : (Ω₁.pushAbsList As).allMutBorrows.count ℓ + (mutBorrowsInVal v_old).count ℓ =
            Ω.allMutBorrows.count ℓ + (mutBorrowsInVal w).count ℓ + (As.flatMap mutBorrowsInAbs).count ℓ := by
          rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
          have hloc : (Ω₁.pushAbsList As).locals = Ω₁.locals := rfl
          have han : (Ω₁.pushAbsList As).anons = Ω₁.anons := rfl
          have hab : ((Ω₁.pushAbsList As).abs.flatMap mutBorrowsInAbs).count ℓ =
              (Ω.abs.flatMap mutBorrowsInAbs).count ℓ + (As.flatMap mutBorrowsInAbs).count ℓ := by
            simp [SymState.pushAbsList, habs₁, List.flatMap_append, List.count_append]
          rw [hloc, han, hab]; omega
        have hle := (nodup_iff_count_le_one Ω.allMutBorrows).mp
          ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut) ℓ
        rcases hbor ℓ with h1 | ⟨hnb, _, h1⟩
        · omega
        · have hz := srelWF_allMutBorrows_count_zero_of_not hnb
          have hzv : (mutBorrowsInVal v_old).count ℓ = 0 := List.count_eq_zero.mpr fun hm => hnb
            ((hold_env _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
              (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) ((mem_mutBorrowsInVal_iff ℓ _).mp hm)).elim
              Or.inl (fun h => Or.inr (Or.inl h)))
          omega }
  · rcases hrc with ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, _, rfl, hΩ₁⟩
    · simp only [SymState.getLocal?_pushAbsList, hΩ₁] at hy
      by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
        exact ValWF_plug (hwf.localsWF y _ hx) hw hnoStack
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hwf.localsWF y s hy
    · simp only [SymState.getLocal?_pushAbsList, hΩ₁] at hy
      exact hwf.localsWF y s hy
  · rcases hrc with ⟨x, _, _, _, rfl, hΩ₁⟩ | ⟨u, _, _, hu', rfl, hΩ₁⟩
    · simp only [SymState.getAnon?_pushAbsList, hΩ₁] at hu
      exact hwf.anonsWF u' v hu
    · simp only [SymState.getAnon?_pushAbsList, hΩ₁] at hu
      by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
        exact ValWF_plug (hwf.anonsWF u' _ hu') hw hnoStack
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu; exact hwf.anonsWF u' v hu
  · rcases hr with h1 | h2
    · rcases henv_sub _ resBorrowsInVal ℓ (mem_resBorrowsInVal_iff ℓ)
        (fun C v hx => by rw [mem_resBorrowsInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
        (fun C hx => (mem_resBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inl h1) with h' | h' | ⟨hw', _⟩
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr hw'
    · rcases henv_sub _ resBorrowsInVal ℓ (mem_resBorrowsInVal_iff ℓ)
        (fun C v hx => by rw [mem_resBorrowsInVal_plug] at hx ⊢; exact hx.imp Or.inl id)
        (fun C hx => (mem_resBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) (Or.inr h2) with h' | h' | ⟨hw', _⟩
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr hw'

theorem srelWF_substSymB_val_counts (σ_new σ_old : SymId) (v : SymVal) :
    mutLoansInVal (v.substSymB σ_new σ_old) = mutLoansInVal v ∧
    mutBorrowsInVal (v.substSymB σ_new σ_old) = mutBorrowsInVal v ∧
    shrLoansInVal (v.substSymB σ_new σ_old) = shrLoansInVal v ∧
    shrBorrowsInVal (v.substSymB σ_new σ_old) = shrBorrowsInVal v ∧
    resBorrowsInVal (v.substSymB σ_new σ_old) = resBorrowsInVal v ∧
    (∀ σ, (symsInVal (v.substSymB σ_new σ_old)).count σ ≤
      if σ = σ_new then (symsInVal v).count σ_new + (symsInVal v).count σ_old
      else (symsInVal v).count σ) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    simp [SymVal.substSymB, symsInVal, collectInVal]
  | sym σ₀ ty =>
    refine ⟨by simp [SymVal.substSymB], by simp [SymVal.substSymB], by simp [SymVal.substSymB],
            by simp [SymVal.substSymB], by simp [SymVal.substSymB], fun σ => ?_⟩
    simp only [SymVal.substSymB, srelWF_symsInVal_sym, List.count_cons, List.count_nil]
    by_cases h1 : σ = σ_new <;> simp [h1]
  | symB σ₀ ty =>
    refine ⟨by simp only [SymVal.substSymB]; split <;> simp [mutLoansInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [mutBorrowsInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [shrLoansInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [shrBorrowsInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [resBorrowsInVal, collectInVal], fun σ => ?_⟩
    by_cases h0 : σ₀ = σ_old
    · subst h0
      simp only [SymVal.substSymB, beq_self_eq_true, ↓reduceIte, srelWF_symsInVal_symB, List.count_cons, List.count_nil]
      by_cases h1 : σ = σ_new
      · subst h1; by_cases h2 : σ = σ₀ <;> simp [h2]
      · by_cases h2 : σ = σ₀
        · subst h2; simp [Ne.symm h1]
        · simp [h1, h2, Ne.symm]
    · simp only [SymVal.substSymB, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
        srelWF_symsInVal_symB, List.count_cons, List.count_nil]
      by_cases h1 : σ = σ_new
      · subst h1; by_cases h2 : σ = σ₀ <;> simp [h2]
      · by_cases h2 : σ = σ₀
        · subst h2; simp [h1]
        · simp [h1]
  | box inner ih | borrowMut _ inner ih | loanShr _ inner ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ => ?_⟩
    · simp [SymVal.substSymB, mutLoansInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h1]
    · simp [SymVal.substSymB, mutBorrowsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h2]
    · simp [SymVal.substSymB, shrLoansInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h3]
    · simp [SymVal.substSymB, shrBorrowsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h4]
    · simp [SymVal.substSymB, resBorrowsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h5]
    · simp only [SymVal.substSymB, symsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr]
      exact h6 σ
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hfl : ∀ (g : SymVal → List Nat), (∀ f ∈ fs, g (f.substSymB σ_new σ_old) = g f) →
        (fs.map (·.substSymB σ_new σ_old)).flatMap g = fs.flatMap g := by
      intro g hg; rw [List.flatMap_map]; clear ih; induction fs with
      | nil => rfl
      | cons f rest ihr => simp [hg f (.head _), ihr (fun y hy => hg y (.tail _ hy))]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ => ?_⟩
    · simp only [SymVal.substSymB, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [mutLoansInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [mutLoansInVal, collectInVal_variant, collectInVal_variant]
            | rw [mutLoansInVal, collectInVal_array, collectInVal_array]
            | rw [mutLoansInVal, collectInVal_slice, collectInVal_slice]
      exact hfl mutLoansInVal (fun f hf => (ih f hf).1)
    · simp only [SymVal.substSymB, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [mutBorrowsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [mutBorrowsInVal, collectInVal_variant, collectInVal_variant]
            | rw [mutBorrowsInVal, collectInVal_array, collectInVal_array]
            | rw [mutBorrowsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl mutBorrowsInVal (fun f hf => (ih f hf).2.1)
    · simp only [SymVal.substSymB, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [shrLoansInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [shrLoansInVal, collectInVal_variant, collectInVal_variant]
            | rw [shrLoansInVal, collectInVal_array, collectInVal_array]
            | rw [shrLoansInVal, collectInVal_slice, collectInVal_slice]
      exact hfl shrLoansInVal (fun f hf => (ih f hf).2.2.1)
    · simp only [SymVal.substSymB, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [shrBorrowsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [shrBorrowsInVal, collectInVal_variant, collectInVal_variant]
            | rw [shrBorrowsInVal, collectInVal_array, collectInVal_array]
            | rw [shrBorrowsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl shrBorrowsInVal (fun f hf => (ih f hf).2.2.2.1)
    · simp only [SymVal.substSymB, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [resBorrowsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [resBorrowsInVal, collectInVal_variant, collectInVal_variant]
            | rw [resBorrowsInVal, collectInVal_array, collectInVal_array]
            | rw [resBorrowsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl resBorrowsInVal (fun f hf => (ih f hf).2.2.2.2.1)
    · simp only [SymVal.substSymB, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [symsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [symsInVal, collectInVal_variant, collectInVal_variant]
            | rw [symsInVal, collectInVal_array, collectInVal_array]
            | rw [symsInVal, collectInVal_slice, collectInVal_slice]
      simp only [List.flatMap_map, count_flatMap_eq_sum]
      have hih : ∀ f ∈ fs, (symsInVal (f.substSymB σ_new σ_old)).count σ ≤
          if σ = σ_new then (symsInVal f).count σ_new + (symsInVal f).count σ_old
          else (symsInVal f).count σ := fun f hf => (ih f hf).2.2.2.2.2 σ
      clear ih hfl
      induction fs with
      | nil => simp
      | cons f rest ihr =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hih f (.head _); have h2 := ihr (fun y hy => hih y (.tail _ hy))
        dsimp only [symsInVal] at h1 h2
        by_cases hσ : σ = σ_new <;> simp only [hσ, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem srelWF_substLoan_val_counts (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) :
    mutLoansInVal (v.substLoan ℓ_new ℓ_old) = (mutLoansInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    mutBorrowsInVal (v.substLoan ℓ_new ℓ_old) = (mutBorrowsInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    shrLoansInVal (v.substLoan ℓ_new ℓ_old) = (shrLoansInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    shrBorrowsInVal (v.substLoan ℓ_new ℓ_old) = (shrBorrowsInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    resBorrowsInVal (v.substLoan ℓ_new ℓ_old) = (resBorrowsInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    symsInVal (v.substLoan ℓ_new ℓ_old) = symsInVal v := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal,
      resBorrowsInVal, symsInVal, collectInVal]
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp only [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal,
      resBorrowsInVal, symsInVal]
    simp only [collectInVal.eq_def]; simp
  | box inner ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    simp [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal,
      resBorrowsInVal, symsInVal, collectInVal_box, h1, h2, h3, h4, h5, h6]
  | borrowMut _ inner ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    simp [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal,
      resBorrowsInVal, symsInVal, collectInVal_borrowMut, h1, h2, h3, h4, h5, h6]
  | loanShr _ snap ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    simp [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal,
      resBorrowsInVal, symsInVal, collectInVal_loanShr, h1, h2, h3, h4, h5, h6]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hfl : ∀ (g : SymVal → List Nat),
        (∀ f ∈ fs, g (f.substLoan ℓ_new ℓ_old) = (g f).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ)) →
        (fs.map (·.substLoan ℓ_new ℓ_old)).flatMap g =
          (fs.flatMap g).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) := by
      intro g hg; rw [List.flatMap_map]; clear ih; induction fs with
      | nil => rfl
      | cons f rest ihr => simp [hg f (.head _), List.map_append, ihr (fun y hy => hg y (.tail _ hy))]
    have hfl_id : (fs.map (·.substLoan ℓ_new ℓ_old)).flatMap symsInVal = fs.flatMap symsInVal := by
      rw [List.flatMap_map]
      have hsub : ∀ f ∈ fs, symsInVal (f.substLoan ℓ_new ℓ_old) = symsInVal f := fun f hf => (ih f hf).2.2.2.2.2
      clear ih hfl; induction fs with
      | nil => rfl
      | cons f rest ihr => simp [hsub f (.head _), ihr (fun y hy => hsub y (.tail _ hy))]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [mutLoansInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [mutLoansInVal, collectInVal_variant, collectInVal_variant]
            | rw [mutLoansInVal, collectInVal_array, collectInVal_array]
            | rw [mutLoansInVal, collectInVal_slice, collectInVal_slice]
      exact hfl mutLoansInVal (fun f hf => (ih f hf).1)
    · simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [mutBorrowsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [mutBorrowsInVal, collectInVal_variant, collectInVal_variant]
            | rw [mutBorrowsInVal, collectInVal_array, collectInVal_array]
            | rw [mutBorrowsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl mutBorrowsInVal (fun f hf => (ih f hf).2.1)
    · simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [shrLoansInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [shrLoansInVal, collectInVal_variant, collectInVal_variant]
            | rw [shrLoansInVal, collectInVal_array, collectInVal_array]
            | rw [shrLoansInVal, collectInVal_slice, collectInVal_slice]
      exact hfl shrLoansInVal (fun f hf => (ih f hf).2.2.1)
    · simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [shrBorrowsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [shrBorrowsInVal, collectInVal_variant, collectInVal_variant]
            | rw [shrBorrowsInVal, collectInVal_array, collectInVal_array]
            | rw [shrBorrowsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl shrBorrowsInVal (fun f hf => (ih f hf).2.2.2.1)
    · simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [resBorrowsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [resBorrowsInVal, collectInVal_variant, collectInVal_variant]
            | rw [resBorrowsInVal, collectInVal_array, collectInVal_array]
            | rw [resBorrowsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl resBorrowsInVal (fun f hf => (ih f hf).2.2.2.2.1)
    · simp only [SymVal.substLoan, List.map_attach_eq_pmap, List.pmap_eq_map]
      first | rw [symsInVal, collectInVal_tuple, collectInVal_tuple]
            | rw [symsInVal, collectInVal_variant, collectInVal_variant]
            | rw [symsInVal, collectInVal_array, collectInVal_array]
            | rw [symsInVal, collectInVal_slice, collectInVal_slice]
      exact hfl_id

theorem srelWF_count_map_subst (a_new a_old a : Nat) (xs : List Nat) (hz : xs.count a_new = 0) :
    (xs.map (fun x => if x == a_old then a_new else x)).count a =
      if a = a_new then xs.count a_old else if a = a_old then 0 else xs.count a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons] at hz ⊢
    have hzx : xs.count a_new = 0 := by omega
    rw [ih hzx]
    by_cases hx : x = a_old <;> by_cases h1 : a = a_new <;> by_cases h2 : a = a_old <;>
      by_cases hxn : x = a_new <;> by_cases hno : a_new = a_old <;>
      simp [hx, h1, h2, hxn, hno, Ne.symm] at hz ⊢

theorem srelWF_partialStateWF_eraseAnon {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) (u : LLBC.Unnamed) : PartialStateWF krate (Ω.eraseAnon u) :=
  let hsub : ∀ (P : SymVal → Bool),
      (∃ u' w, (Ω.eraseAnon u).getAnon? u' = some w ∧ P w = true) →
      (∃ u' w, Ω.getAnon? u' = some w ∧ P w = true) := by
    intro P ⟨u', w, hu', hc⟩
    by_cases huu : u' = u
    · subst huu; simp at hu'
    · rw [SymState.getAnon?_eraseAnon_ne _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩
  have hnoMix' : (Ω.eraseAnon u).NoMixedLoans :=
    srelWF_noMixedLoans_of_sub hwf.noMixedLoans
      (fun _ hr => hr.elim Or.inl (fun h => h.elim (fun h2 => Or.inr (Or.inl (hsub _ h2))) (Or.inr ∘ Or.inr)))
      (fun _ hr => hr.elim Or.inl (fun h => h.elim (fun h2 => Or.inr (Or.inl (hsub _ h2))) (Or.inr ∘ Or.inr)))
      (fun _ hr => hr.elim Or.inl (fun h => h.elim (fun h2 => Or.inr (Or.inl (hsub _ h2))) (Or.inr ∘ Or.inr)))
  { localsWF := hwf.localsWF
    anonsWF := fun u' w hu' => by
      by_cases huu : u' = u
      · subst huu; simp at hu'
      · rw [SymState.getAnon?_eraseAnon_ne _ (Ne.symm huu)] at hu'; exact hwf.anonsWF u' w hu'
    absWF := hwf.absWF
    allUniqueAbs := hwf.allUniqueAbs
    parentsWF := hwf.parentsWF.of_abs_eq rfl
    noMixedLoans := hnoMix'
    staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix' (fun _ => rfl)
      (fun _ hr => Or.inl (hr.elim Or.inl (fun h2 => Or.inr (hsub _ h2)))) (fun _ _ _ hf => hf)
    uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
      rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
      have her := count_flatMap_extTreeMap_erase Ω.anons symsInVal u σ
      have hloc : (Ω.eraseAnon u).locals = Ω.locals := rfl
      have hab : (Ω.eraseAnon u).absCountValSym σ = Ω.absCountValSym σ := rfl
      change _ + ((Ω.anons.erase u).toList.flatMap fun p => symsInVal p.2).count σ + _ ≤ _
      rw [hloc, hab]; omega
    uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
      rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
      have herM := count_flatMap_extTreeMap_erase Ω.anons mutLoansInVal u ℓ
      have herS := count_flatMap_extTreeMap_erase Ω.anons shrLoansInVal u ℓ
      have hloc : (Ω.eraseAnon u).locals = Ω.locals := rfl
      have hab : (Ω.eraseAnon u).abs = Ω.abs := rfl
      have hst : (Ω.eraseAnon u).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
      change _ + ((Ω.anons.erase u).toList.flatMap fun p => mutLoansInVal p.2).count ℓ + _ +
        (_ + ((Ω.anons.erase u).toList.flatMap fun p => shrLoansInVal p.2).count ℓ + _ + _) ≤ _
      rw [hloc, hab, hst]; omega
    uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      have her := count_flatMap_extTreeMap_erase Ω.anons mutBorrowsInVal u ℓ
      have hloc : (Ω.eraseAnon u).locals = Ω.locals := rfl
      have hab : (Ω.eraseAnon u).abs = Ω.abs := rfl
      change _ + ((Ω.anons.erase u).toList.flatMap fun p => mutBorrowsInVal p.2).count ℓ + _ ≤ _
      rw [hloc, hab]; omega }

theorem srelWF_partialStateWF_of_abs_shrink {krate : Crate} {Ω Ω' : SymState}
    (hwf : PartialStateWF krate Ω)
    (hloc : Ω'.locals = Ω.locals) (han : Ω'.anons = Ω.anons) (hstat : Ω'.staticLoans = Ω.staticLoans)
    (habsWF : ∀ A ∈ Ω'.abs, AbsWF krate A)
    (huniqAbs : Ω'.AllUniqueAbs) (hparsWF : Ω'.ParentsWF)
    (hsubS : ∀ ℓ, (∃ A ∈ Ω'.abs, A.containsLoanShr ℓ = true) → ∃ A ∈ Ω.abs, A.containsLoanShr ℓ = true)
    (hsubM : ∀ ℓ, (∃ A ∈ Ω'.abs, A.containsLoanMut ℓ = true) → ∃ A ∈ Ω.abs, A.containsLoanMut ℓ = true)
    (hsubB : ∀ ℓ, (∃ A ∈ Ω'.abs, A.containsBorrowMut ℓ = true) → ∃ A ∈ Ω.abs, A.containsBorrowMut ℓ = true)
    (hleSyms : ∀ σ, (Ω'.abs.flatMap valSymsInAbs).count σ ≤ (Ω.abs.flatMap valSymsInAbs).count σ)
    (hleML : ∀ ℓ, (Ω'.abs.flatMap mutLoansInAbs).count ℓ ≤ (Ω.abs.flatMap mutLoansInAbs).count ℓ)
    (hleSL : ∀ ℓ, (Ω'.abs.flatMap shrLoansInAbs).count ℓ ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ)
    (hleMB : ∀ ℓ, (Ω'.abs.flatMap mutBorrowsInAbs).count ℓ ≤ (Ω.abs.flatMap mutBorrowsInAbs).count ℓ) :
    PartialStateWF krate Ω' := by
  have hnoMix' : Ω'.NoMixedLoans :=
    srelWF_noMixedLoans_of_sub hwf.noMixedLoans
      (fun ℓ h => h.elim (fun h1 => Or.inl (by simpa [SymState.getLocal?, hloc] using h1))
        (fun h2 => h2.elim (fun h2' => Or.inr (Or.inl (by simpa [SymState.getAnon?, han] using h2')))
          (fun h3 => h3.elim (fun h3' => Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using h3'))))
            (fun h4 => Or.inr (Or.inr (Or.inr (hsubS ℓ h4)))))))
      (fun ℓ h => h.elim (fun h1 => Or.inl (by simpa [SymState.getLocal?, hloc] using h1))
        (fun h2 => h2.elim (fun h2' => Or.inr (Or.inl (by simpa [SymState.getAnon?, han] using h2')))
          (fun h3 => Or.inr (Or.inr (hsubM ℓ h3)))))
      (fun ℓ h => h.elim (fun h1 => Or.inl (by simpa [SymState.getLocal?, hloc] using h1))
        (fun h2 => h2.elim (fun h2' => Or.inr (Or.inl (by simpa [SymState.getAnon?, han] using h2')))
          (fun h3 => Or.inr (Or.inr (hsubB ℓ h3)))))
  exact
    { localsWF := fun x s hx => hwf.localsWF x s (by simpa [SymState.getLocal?, hloc] using hx)
      anonsWF := fun u v hu => hwf.anonsWF u v (by simpa [SymState.getAnon?, han] using hu)
      absWF := habsWF
      allUniqueAbs := huniqAbs
      parentsWF := hparsWF
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix'
        (fun ℓ => by simp [SymState.getStaticLoan?, hstat])
        (fun ℓ hr => Or.inl (hr.elim (fun h1 => Or.inl (by simpa [SymState.getLocal?, hloc] using h1))
          (fun h2 => Or.inr (by simpa [SymState.getAnon?, han] using h2))))
        (fun _ _ _ hf => hf)
      uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq, hloc, han]
        have := hleSyms σ
        dsimp only [SymState.absCountValSym]
        rw [← count_flatMap_eq_sum, ← count_flatMap_eq_sum]; omega
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
        rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq, hloc, han]
        have hst : Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by simp [SymState.getStaticLoan?, hstat]
        have h1 := hleML ℓ; have h2 := hleSL ℓ; rw [hst]; omega
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, hloc, han]
        have := hleMB ℓ; omega }

theorem srelWF_partialStateWF_updateAbsEntries_proj {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {A : RegionAbs} {pre repl suf : List AbsProjEntry} {e : AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf)
    (hreplWF : ∀ x ∈ repl, AbsEntryWF krate x)
    (he_empty : valSymsInAbsEntry e = [] ∧ mutLoansInAbsEntry e = [] ∧ shrLoansInAbsEntry e = [] ∧ mutBorrowsInAbsEntry e = [])
    (hrepl_empty : ∀ x ∈ repl, valSymsInAbsEntry x = [] ∧ mutLoansInAbsEntry x = [] ∧ shrLoansInAbsEntry x = [] ∧ mutBorrowsInAbsEntry x = []) :
    PartialStateWF krate (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ repl ++ suf) hA huniq
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAWF := hwf.absWF A hA_mem
  have hflat_eq : ∀ (g : AbsProjEntry → List Nat),
      g e = [] → (∀ x ∈ repl, g x = []) →
      (pre ++ repl ++ suf).flatMap g = A.entries.flatMap g := fun g hg hr => by
    rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hg, List.flatMap_eq_nil_iff.mpr hr]
  have hsub_entry : ∀ (P : AbsProjEntry → Bool) (g : AbsProjEntry → List Nat) (ℓ : Nat),
      (∀ x, ℓ ∈ g x ↔ P x = true) → g e = [] → (∀ x ∈ repl, g x = []) →
      (∃ B ∈ (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)).abs, B.entries.any P = true) →
      ∃ B ∈ Ω.abs, B.entries.any P = true := by
    intro P g ℓ hiff hg hr ⟨B, hB, hBc⟩
    rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
    · simp only [List.any_eq_true] at hBc
      obtain ⟨x, hx, hPx⟩ := hBc
      have hm : ℓ ∈ (pre ++ repl ++ suf).flatMap g := List.mem_flatMap.mpr ⟨x, hx, (hiff x).mpr hPx⟩
      rw [hflat_eq g hg hr, List.mem_flatMap] at hm
      obtain ⟨y, hy, hgy⟩ := hm
      exact ⟨A, hA_mem, List.any_eq_true.mpr ⟨y, hy, (hiff y).mp hgy⟩⟩
    · exact ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBc⟩
  refine srelWF_partialStateWF_of_abs_shrink hwf rfl rfl rfl
    (fun B hB => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · refine hAWF.withEntries fun x hx => ?_
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hAWF.entriesWF x (hes ▸ List.mem_append_left _ (List.mem_append_left _ hx))
        · exact hreplWF x hx
        · exact hAWF.entriesWF x (hes ▸ List.mem_append_right _ hx)
      · exact hwf.absWF B (hpΩ.symm.subset (.tail _ hBrem)))
    (hwf.allUniqueAbs.updateAbsEntries A.id _)
    (hwf.parentsWF.updateAbsEntries A.id _)
    (fun ℓ => hsub_entry _ shrLoansInAbsEntry ℓ (mem_shrLoansInAbsEntry_iff ℓ) he_empty.2.2.1 (fun x hx => (hrepl_empty x hx).2.2.1))
    (fun ℓ => hsub_entry _ mutLoansInAbsEntry ℓ (mem_mutLoansInAbsEntry_iff ℓ) he_empty.2.1 (fun x hx => (hrepl_empty x hx).2.1))
    (fun ℓ => hsub_entry _ mutBorrowsInAbsEntry ℓ (mem_mutBorrowsInAbsEntry_iff ℓ) he_empty.2.2.2 (fun x hx => (hrepl_empty x hx).2.2.2))
    (fun σ => by
      rw [(cntPerm_flatMap hpΩ' valSymsInAbs).count_eq σ, (cntPerm_flatMap hpΩ valSymsInAbs).count_eq σ]
      simp only [List.flatMap_cons, List.count_append]
      have h := hflat_eq valSymsInAbsEntry he_empty.1 (fun x hx => (hrepl_empty x hx).1)
      change (valSymsInAbs { A with entries := pre ++ repl ++ suf }).count σ + _ ≤ (valSymsInAbs A).count σ + _
      dsimp only [valSymsInAbs]; rw [h])
    (fun ℓ => by
      rw [(cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ]
      simp only [List.flatMap_cons, List.count_append]
      have h := hflat_eq mutLoansInAbsEntry he_empty.2.1 (fun x hx => (hrepl_empty x hx).2.1)
      change (mutLoansInAbs { A with entries := pre ++ repl ++ suf }).count ℓ + _ ≤ (mutLoansInAbs A).count ℓ + _
      dsimp only [mutLoansInAbs]; rw [h])
    (fun ℓ => by
      rw [(cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ]
      simp only [List.flatMap_cons, List.count_append]
      have h := hflat_eq shrLoansInAbsEntry he_empty.2.2.1 (fun x hx => (hrepl_empty x hx).2.2.1)
      change (shrLoansInAbs { A with entries := pre ++ repl ++ suf }).count ℓ + _ ≤ (shrLoansInAbs A).count ℓ + _
      dsimp only [shrLoansInAbs]; rw [h])
    (fun ℓ => by
      rw [(cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ]
      simp only [List.flatMap_cons, List.count_append]
      have h := hflat_eq mutBorrowsInAbsEntry he_empty.2.2.2 (fun x hx => (hrepl_empty x hx).2.2.2)
      change (mutBorrowsInAbs { A with entries := pre ++ repl ++ suf }).count ℓ + _ ≤ (mutBorrowsInAbs A).count ℓ + _
      dsimp only [mutBorrowsInAbs]; rw [h])

theorem srelWF_partialStateWF_eraseAllAnons_aux {krate : Crate} :
    ∀ (xs : List (LLBC.Unnamed × SymVal)) (Ω : SymState),
      PartialStateWF krate Ω →
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, Ω.getAnon? p.1 = some p.2) →
      PartialStateWF krate
        { Ω with anons := xs.foldl (fun acc (u, (v : SymVal)) => if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω.anons }
  | [], _, hwf, _, _ => hwf
  | (u, v) :: rest, Ω, hwf, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hnlb : v.hasNoLoansOrBorrows = true
    · simp only [hnlb, ↓reduceIte]
      change PartialStateWF krate
        { (Ω.eraseAnon u) with anons := rest.foldl (fun acc (p : LLBC.Unnamed × SymVal) => if p.2.hasNoLoansOrBorrows then acc.erase p.1 else acc) (Ω.eraseAnon u).anons }
      refine srelWF_partialStateWF_eraseAllAnons_aux rest (Ω.eraseAnon u)
        (srelWF_partialStateWF_eraseAnon hwf u) hnd.2 fun p hp => ?_
      have hne : p.1 ≠ u := fun h => hnd.1 (List.mem_map.mpr ⟨p, hp, h⟩)
      rw [SymState.getAnon?_eraseAnon_ne Ω hne.symm]
      exact hmem p (.tail _ hp)
    · have hf : v.hasNoLoansOrBorrows = false := Bool.eq_false_iff.mpr hnlb
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact srelWF_partialStateWF_eraseAllAnons_aux rest Ω hwf hnd.2 (fun p hp => hmem p (.tail _ hp))

theorem srelWF_partialStateWF_merge_aux {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id) (hB₁_ent : B₁.entries = A₁.entries)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hno12 : ∀ p ∈ A₁.parents, p ≠ A₂.id → Ω.parentsReachable p A₂.id = false)
    (hno21 : Ω.parentsReachable A₂.id A₁.id = false) :
    PartialStateWF krate
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) := by
  let Ω₁ := Ω.removeAbs A₁.id
  have hA₂' : Ω₁.findAbs? A₂.id = some A₂ := by rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have huniq₂' : Ω₁.UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt, Ω₁] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  let Ω_rem := Ω₁.removeAbs A₂.id
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: Ω_rem.abs) := hp1.trans (List.Perm.cons A₁ hp2)
  let Ω_rw := ((Ω_rem.rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll
  let Ω' := Ω_rw.pushAbs A_merged
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  have hm_props := hmerge.props
  have hm_cnts := hmerge.counts_le
  have hA_mergedWF : AbsWF krate A_merged :=
    hmerge.absWF (fun e he => (hwf.absWF A₁ hA₁_mem).entriesWF e (hB₁_ent ▸ he))
      (fun e he => (hwf.absWF A₂ hA₂_mem).entriesWF e he)
  have hpar_eq : A_merged.parents = ((A₁.parents.filter (· != A₂.id) ++ A₂.parents).filter
        (fun id => id != A₁.id && id != A₂.id && id != A_merged.id)).eraseDups ∨
      A_merged.parents = ((A₁.parents ++ A₂.parents).filter
        (fun id => id != A₁.id && id != A₂.id && id != A_merged.id)).eraseDups := by
    rcases hB₁_par with hb | hb
    · exact Or.inr (by rw [hm_props.2.1, hB₁_id, hb])
    · exact Or.inl (by rw [hm_props.2.1, hB₁_id, hb])
  have hmem_src : ∀ {B : RegionAbs}, B ∈ Ω_rw.abs →
      ∃ C ∈ Ω_rem.abs, B.id = C.id ∧ B.entries = C.entries ∧ B.regions = C.regions := by
    intro B hB
    simp only [Ω_rw, SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
    rcases hB with ⟨C₂, ⟨C₁, ⟨C, hC, rfl⟩, rfl⟩, rfl⟩
    exact ⟨C, hC, rfl, rfl, rfl⟩
  have hflat_rw : ∀ {β : Type} (g : RegionAbs → List β),
      (∀ C₁ C₂, C₁.entries = C₂.entries → g C₁ = g C₂) →
      Ω_rw.abs.flatMap g = Ω_rem.abs.flatMap g := by
    intro β g hent
    simp only [Ω_rw, SymState.dedupParentsAll, SymState.rewriteParentAll, List.flatMap_map]
    congr 1; funext C; exact hent _ _ rfl
  have hsub_any' : ∀ (g : RegionAbs → List Nat) (P : RegionAbs → Bool) (ℓ : Nat),
      (∀ A, ℓ ∈ g A ↔ P A = true) →
      (g B₁ = g A₁) →
      ((g A_merged).count ℓ ≤ (g B₁).count ℓ + (g A₂).count ℓ) →
      (∀ C₁ C₂, C₁.entries = C₂.entries → g C₁ = g C₂) →
      (∃ B ∈ Ω'.abs, P B = true) → ∃ B ∈ Ω.abs, P B = true := by
    intro g P ℓ hiff hgB hle hent ⟨B, hB, hPB⟩
    simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB_rw | hB_eq
    · have hm1 : ℓ ∈ g B := (hiff B).mpr hPB
      obtain ⟨C₀, hC₀, _, hCent, _⟩ := hmem_src hB_rw
      have hm2 : ℓ ∈ g C₀ := by rwa [hent B C₀ hCent] at hm1
      exact ⟨C₀, hp_all.symm.subset (.tail _ (.tail _ hC₀)), (hiff C₀).mp hm2⟩
    · rw [hB_eq] at hPB
      have hpos : 1 ≤ (g A_merged).count ℓ := List.count_pos_iff.mpr ((hiff A_merged).mpr hPB)
      rw [hgB] at hle
      by_cases h1 : 1 ≤ (g A₁).count ℓ
      · exact ⟨A₁, hA₁_mem, (hiff A₁).mp (List.count_pos_iff.mp h1)⟩
      · have h2 : 1 ≤ (g A₂).count ℓ := by omega
        exact ⟨A₂, hA₂_mem, (hiff A₂).mp (List.count_pos_iff.mp h2)⟩
  refine srelWF_partialStateWF_of_abs_shrink hwf rfl rfl rfl
    (fun B hB => by
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_rw | rfl
      · obtain ⟨C, hC, _, hent, hreg⟩ := hmem_src hB_rw
        have hCWF := hwf.absWF C (hp_all.symm.subset (.tail _ (.tail _ hC)))
        have hnd : B.parents.Nodup := by
          simp only [SymState.dedupParentsAll, List.mem_map] at hB_rw
          rcases hB_rw with ⟨C₀, _, rfl⟩; exact nodup_eraseDups_local _
        exact ⟨by simpa [hreg] using hCWF.noErasedRegions, hnd, fun e he => hCWF.entriesWF e (hent ▸ he)⟩
      · exact hA_mergedWF)
    (by
      have hu_rem : Ω_rem.AllUniqueAbs := (hwf.allUniqueAbs.removeAbs A₁.id).removeAbs A₂.id
      have hu_rw : Ω_rw.AllUniqueAbs := hu_rem.of_abs_map_id_eq (by
        simp [Ω_rw, SymState.dedupParentsAll, SymState.rewriteParentAll, List.map_map, Function.comp_def])
      have hf_rw : Ω_rw.AbsIdFresh A_merged.id := SymState.AbsIdFresh.of_abs_map_eq (by
        simp [Ω_rw, Ω_rem, Ω₁, SymState.dedupParentsAll, SymState.rewriteParentAll, List.map_map, Function.comp_def]) hfresh
      exact hu_rw.pushAbs hf_rw)
    (srelWF_parentsWF_merge hwf.allUniqueAbs hwf.parentsWF hA₁_mem hA₂_mem hfresh hpar_eq hno12 hno21)
    (fun ℓ => hsub_any' shrLoansInAbs (fun A => A.containsLoanShr ℓ) ℓ
      (fun A => mem_shrLoansInAbs_iff ℓ A) (by simp [shrLoansInAbs, hB₁_ent]) (hm_cnts.2.2.1 ℓ)
      (fun _ _ he => by simp [shrLoansInAbs, he]))
    (fun ℓ => hsub_any' mutLoansInAbs (fun A => A.containsLoanMut ℓ) ℓ
      (fun A => mem_mutLoansInAbs_iff ℓ A) (by simp [mutLoansInAbs, hB₁_ent]) (hm_cnts.1 ℓ)
      (fun _ _ he => by simp [mutLoansInAbs, he]))
    (fun ℓ => hsub_any' mutBorrowsInAbs (fun A => A.containsBorrowMut ℓ) ℓ
      (fun A => mem_mutBorrowsInAbs_iff ℓ A) (by simp [mutBorrowsInAbs, hB₁_ent]) (hm_cnts.2.1 ℓ)
      (fun _ _ he => by simp [mutBorrowsInAbs, he]))
    (fun σ => by
      have h1 := (cntPerm_flatMap hp_all valSymsInAbs).count_eq σ
      simp only [List.flatMap_cons, List.count_append] at h1
      simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_append]
      rw [hflat_rw valSymsInAbs (fun _ _ he => by simp [valSymsInAbs, he])]
      have hle := hm_cnts.2.2.2.2.2 σ
      have heq : valSymsInAbs B₁ = valSymsInAbs A₁ := by simp [valSymsInAbs, hB₁_ent]
      rw [heq] at hle; omega)
    (fun ℓ => by
      have h1 := (cntPerm_flatMap hp_all mutLoansInAbs).count_eq ℓ
      simp only [List.flatMap_cons, List.count_append] at h1
      simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_append]
      rw [hflat_rw mutLoansInAbs (fun _ _ he => by simp [mutLoansInAbs, he])]
      have hle := hm_cnts.1 ℓ
      have heq : mutLoansInAbs B₁ = mutLoansInAbs A₁ := by simp [mutLoansInAbs, hB₁_ent]
      rw [heq] at hle; omega)
    (fun ℓ => by
      have h1 := (cntPerm_flatMap hp_all shrLoansInAbs).count_eq ℓ
      simp only [List.flatMap_cons, List.count_append] at h1
      simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_append]
      rw [hflat_rw shrLoansInAbs (fun _ _ he => by simp [shrLoansInAbs, he])]
      have hle := hm_cnts.2.2.1 ℓ
      have heq : shrLoansInAbs B₁ = shrLoansInAbs A₁ := by simp [shrLoansInAbs, hB₁_ent]
      rw [heq] at hle; omega)
    (fun ℓ => by
      have h1 := (cntPerm_flatMap hp_all mutBorrowsInAbs).count_eq ℓ
      simp only [List.flatMap_cons, List.count_append] at h1
      simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_append]
      rw [hflat_rw mutBorrowsInAbs (fun _ _ he => by simp [mutBorrowsInAbs, he])]
      have hle := hm_cnts.2.1 ℓ
      have heq : mutBorrowsInAbs B₁ = mutBorrowsInAbs A₁ := by simp [mutBorrowsInAbs, hB₁_ent]
      rw [heq] at hle; omega)


end StepPreservation

end Aeneas.Sym
