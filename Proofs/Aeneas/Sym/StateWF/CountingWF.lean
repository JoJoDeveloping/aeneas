import Proofs.Aeneas.Sym.StateWF.CountingWFOps

/-!
# CountingWF Abstraction, Cancellation, Splitting, Substitution & Canary (`Aeneas.Sym.StateWF.CountingWF`)

Preservation theorems for `CountingWF` (`Proofs.Aeneas.Sym.StateWF.CountingWFOps`):
- **Subsection 4.4**: Region abstraction, cancellation (`projCancel_inAbs`, `mutCancel_inAbs`,
  `shrCancel_inAbs`), splitting (`splitProjRegions`), and substitution (`substLoan`, `substSymB`)
  preservation.
- **Section 5**: Kernel-checked `private example` sanity canary.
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

/-! ### 4.4 Region Abstraction, Cancellation (`projCancel`, `mutCancel`, `shrCancel`), Splitting, & Substitution Preservation -/

theorem CountingWF.removeParentAll {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) (aid : AbsId) :
    CountingWF ext (Ω.removeParentAll aid) := by
  have heq_f : ∀ {β : Type} (f : RegionAbs → List β),
      (Ω.removeParentAll aid).abs.flatMap f = Ω.abs.flatMap (fun A => f (A.removeParent aid)) := by
    intro β f; simp [SymState.removeParentAll, List.flatMap_map]
  have hSL : ∀ ℓ, (Ω.removeParentAll aid).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, heq_f]; rfl
  refine cntCountingWF_of_counts hc
    (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq, heq_f]; rfl)
    (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, heq_f]; rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.removeParentAll aid).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, heq_f]; rfl
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      exact ⟨A.removeParent aid, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, hcA⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, hA, hcan, hcB⟩⟩)
    (fun B hB => let ⟨A, hA, he⟩ := List.mem_map.mp hB; he ▸ hc.projCov.maskWF A hA)
    (fun σ ρ _ => by dsimp only [projLoanRegionCount, SymState.removeParentAll]; rw [List.map_map]; rfl)
    (fun σ ρ _ => by dsimp only [projBorrowRegionCount, SymState.removeParentAll]; rw [List.map_map]; rfl)
    (fun p hp => by
      obtain ⟨A, hA, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      exact ⟨A.removeParent aid, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, τ, R, he, hpR⟩)

theorem CountingWF.rewriteParentAll {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) (a_new a_old : AbsId) :
    CountingWF ext (Ω.rewriteParentAll a_new a_old) := by
  have heq_f : ∀ {β : Type} (f : RegionAbs → List β),
      (Ω.rewriteParentAll a_new a_old).abs.flatMap f = Ω.abs.flatMap (fun A => f (A.rewriteParent a_new a_old)) := by
    intro β f; simp [SymState.rewriteParentAll, List.flatMap_map]
  have hSL : ∀ ℓ, (Ω.rewriteParentAll a_new a_old).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, heq_f]; rfl
  refine cntCountingWF_of_counts hc
    (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq, heq_f]; rfl)
    (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, heq_f]; rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.rewriteParentAll a_new a_old).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, heq_f]; rfl
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      exact ⟨A.rewriteParent a_new a_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, hcA⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, hA, hcan, hcB⟩⟩)
    (fun B hB => let ⟨A, hA, he⟩ := List.mem_map.mp hB; he ▸ hc.projCov.maskWF A hA)
    (fun σ ρ _ => by dsimp only [projLoanRegionCount, SymState.rewriteParentAll]; rw [List.map_map]; rfl)
    (fun σ ρ _ => by dsimp only [projBorrowRegionCount, SymState.rewriteParentAll]; rw [List.map_map]; rfl)
    (fun p hp => by
      obtain ⟨A, hA, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      exact ⟨A.rewriteParent a_new a_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, τ, R, he, hpR⟩)

theorem CountingWF.pushEmptyAbs {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) (aid : AbsId) (regions : List RegionVar) :
    CountingWF ext (Ω.pushAbs { id := aid, regions }) := by
  have hSL : ∀ ℓ, (Ω.pushAbs { id := aid, regions }).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    simp [SymState.pushAbs, SymState.allShrLoans, shrLoansInAbs]
  refine cntCountingWF_of_counts hc
    (fun ℓ => by simp [SymState.pushAbs, SymState.allMutLoans, mutLoansInAbs])
    (fun ℓ => by simp [SymState.pushAbs, SymState.allMutBorrows, mutBorrowsInAbs])
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.pushAbs { id := aid, regions }).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        simp [SymState.pushAbs, SymState.allShrResBorrows, shrBorrowsInAbs, resBorrowsInAbs]
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      exact ⟨A, by simp [SymState.pushAbs, hA], hcan, hcA⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hB, hcan, hcB⟩
        · simp [RegionAbs.containsBorrowShrRes] at hcB⟩)
    (fun B hB => by
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hc.projCov.maskWF B hB
      · intro _ he; cases he)
    (fun σ ρ _ => by simp [projLoanRegionCount, SymState.pushAbs, RegionAbs.countProjLoanRegion])
    (fun σ ρ _ => by simp [projBorrowRegionCount, SymState.pushAbs, RegionAbs.countProjBorrowRegion])
    (fun p hp => by
      obtain ⟨A, hA, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      exact ⟨A, by simp [SymState.pushAbs, hA], hcan, τ, R, he, hpR⟩)

theorem CountingWF.clearAbs {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id) (hempty : A.entries = []) :
    CountingWF ext (Ω.removeAbs A.id) := by
  have hperm := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hSL : ∀ ℓ, (Ω.removeAbs A.id).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hperm shrLoansInAbs).count_eq ℓ]
    simp [shrLoansInAbs, hempty, cntRemoveAbs_locals, cntRemoveAbs_anons, cntRemoveAbs_staticLoans]
  refine cntCountingWF_of_counts hc
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hperm mutLoansInAbs).count_eq ℓ]
      simp [mutLoansInAbs, hempty, cntRemoveAbs_locals, cntRemoveAbs_anons])
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, (cntPerm_flatMap hperm mutBorrowsInAbs).count_eq ℓ]
      simp [mutBorrowsInAbs, hempty, cntRemoveAbs_locals, cntRemoveAbs_anons])
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.removeAbs A.id).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
          (cntPerm_flatMap hperm (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ]
        simp [shrBorrowsInAbs, resBorrowsInAbs, hempty, cntRemoveAbs_locals, cntRemoveAbs_anons]
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      rcases List.mem_cons.mp (hperm.subset hB) with hBA | hB'
      · rw [hBA] at hcB; simp [RegionAbs.containsBorrowShrRes, hempty] at hcB
      · exact ⟨B, hB', hcan, hcB⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hcan, hcB⟩ => (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hperm.symm.subset (.tail _ hB), hcan, hcB⟩⟩)
    (fun B hB => hc.projCov.maskWF B (hperm.symm.subset (.tail _ hB)))
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      have hs := cntPerm_sum_map hperm (RegionAbs.countProjLoanRegion σ ρ)
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, hempty, List.map_nil, List.sum_nil, Nat.zero_add] at hs
      exact hs.symm)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hs := cntPerm_sum_map hperm (RegionAbs.countProjBorrowRegion σ ρ)
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion, hempty, List.map_nil, List.sum_nil, Nat.zero_add] at hs
      rw [cntRemoveAbs_locals, cntRemoveAbs_anons, hs])
    (fun p hp => by
      obtain ⟨B, hB, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hperm.subset hB) with hBA | hB'
      · rw [hBA] at he; simp [hempty] at he
      · exact ⟨B, hB', hcan, τ, R, he, hpR⟩)

theorem CountingWF.absPerm {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {es' : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id) (hperm : A.entries.Perm es') :
    CountingWF ext (Ω.updateAbsEntries A.id es') := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? es' hA huniq
  have hSL : ∀ ℓ, (Ω.updateAbsEntries A.id es').allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ,
      (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ]
    simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons,
      cntUpdateAbsEntries_staticLoans, List.flatMap_cons, List.count_append]
    have he := (cntPerm_flatMap hperm shrLoansInAbsEntry).count_eq ℓ
    change (shrLoansInAbs A).count ℓ = (shrLoansInAbs { A with entries := es' }).count ℓ at he; rw [he]
  refine cntCountingWF_of_counts hc
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ,
        (cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ]
      simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
      have he := (cntPerm_flatMap hperm mutLoansInAbsEntry).count_eq ℓ
      change (mutLoansInAbs A).count ℓ = (mutLoansInAbs { A with entries := es' }).count ℓ at he; rw [he])
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
        (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ]
      simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
      have he := (cntPerm_flatMap hperm mutBorrowsInAbsEntry).count_eq ℓ
      change (mutBorrowsInAbs A).count ℓ = (mutBorrowsInAbs { A with entries := es' }).count ℓ at he; rw [he])
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.updateAbsEntries A.id es').allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
          (cntPerm_flatMap hpΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ,
          (cntPerm_flatMap hpΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ]
        simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
        have h1 := (cntPerm_flatMap hperm shrBorrowsInAbsEntry).count_eq ℓ
        have h2 := (cntPerm_flatMap hperm resBorrowsInAbsEntry).count_eq ℓ
        change (shrBorrowsInAbs A).count ℓ = (shrBorrowsInAbs { A with entries := es' }).count ℓ at h1
        change (resBorrowsInAbs A).count ℓ = (resBorrowsInAbs { A with entries := es' }).count ℓ at h2; omega
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at hcB hcan
        refine ⟨{ A with entries := es' }, hpΩ'.symm.subset (.head _), hcan, ?_⟩
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB ⊢
        obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, hperm.subset he, hce⟩
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, hcB⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · have hcA : A.containsBorrowShrRes ℓ = true := by
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB ⊢
            obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, hperm.symm.subset he, hce⟩
          exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, List.mem_of_find?_eq_some hA, hcan, hcA⟩
        · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hpΩ.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩)
    (fun B hB x hx => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · exact hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) x (hperm.symm.subset hx)
      · exact hc.projCov.maskWF B (hpΩ.symm.subset (.tail _ hBrem)) x hx)
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjLoanRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjLoanRegion σ ρ)]
      simp only [List.map_cons, List.sum_cons]
      have hs := cntPerm_sum_map hperm (AbsProjEntry.countProjLoanRegion σ ρ)
      dsimp only [RegionAbs.countProjLoanRegion]; rw [hs])
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjBorrowRegion σ ρ)]
      simp only [List.map_cons, List.sum_cons, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
      have hs := cntPerm_sum_map hperm (AbsProjEntry.countProjBorrowRegion σ ρ)
      dsimp only [RegionAbs.countProjBorrowRegion]; rw [hs])
    (fun p hp => by
      obtain ⟨B, hB, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at he hcan
        exact ⟨{ A with entries := es' }, hpΩ'.symm.subset (.head _), hcan, τ, R, hperm.subset he, hpR⟩
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, τ, R, he, hpR⟩)

/-- Merge two distinct abstractions `A₁` and `A₂` into `A_merged` with `entries := A₁.entries ++ A₂.entries`
    and `canEnd = (A₁.canEnd && A₂.canEnd)`. -/
theorem CountingWF.mergeAbsUnion {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hentries : A_merged.entries = A₁.entries ++ A₂.entries)
    (hcan : A_merged.canEnd = (A₁.canEnd && A₂.canEnd)) :
    CountingWF ext
      ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id |>.pushAbs A_merged) := by
  let Ω₁ := Ω.removeAbs A₁.id
  have hA₂' : Ω₁.findAbs? A₂.id = some A₂ := by rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have huniq₂' : Ω₁.UniqueAbsAt A₂.id := by
    have hpeq := (List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1)
    simp only [List.countP_cons] at hpeq
    have hneB : (A₁.id == A₂.id) = false := beq_false_of_ne hne
    rw [hneB] at hpeq
    dsimp only [SymState.UniqueAbsAt, Ω₁] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  let Ω_rem := Ω₁.removeAbs A₂.id
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: Ω_rem.abs) := hp1.trans (List.Perm.cons A₁ hp2)
  let Ω_rw := (Ω_rem.rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id
  let Ω' := Ω_rw.pushAbs A_merged
  have hcount_entries : ∀ (g : RegionAbs → List LLBC.Loan) (ℓ : LLBC.Loan),
      (∀ B p q, g (B.rewriteParent p q) = g B) →
      (g A_merged).count ℓ = (g A₁).count ℓ + (g A₂).count ℓ →
      (Ω'.abs.flatMap g).count ℓ = (Ω.abs.flatMap g).count ℓ := by
    intro g ℓ hrw hsum
    have hflat_rw : Ω_rw.abs.flatMap g = Ω_rem.abs.flatMap g := by
      simp [Ω_rw, SymState.rewriteParentAll, List.flatMap_map, Function.comp_def, hrw]
    have hc' : (Ω'.abs.flatMap g).count ℓ = (g A_merged).count ℓ + (Ω_rem.abs.flatMap g).count ℓ := by
      simp [Ω', SymState.pushAbs, List.flatMap_append, List.count_append, hflat_rw]; omega
    have hcΩ := (cntPerm_flatMap hp_all g).count_eq ℓ
    simp only [List.flatMap_cons, List.count_append] at hcΩ; omega
  have hSL : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have he := hcount_entries shrLoansInAbs ℓ (fun _ _ _ => rfl) (by simp [shrLoansInAbs, hentries, List.flatMap_append, List.count_append])
    rw [he]; rfl
  refine cntCountingWF_of_counts hc
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq]
      have he := hcount_entries mutLoansInAbs ℓ (fun _ _ _ => rfl) (by simp [mutLoansInAbs, hentries, List.flatMap_append, List.count_append])
      rw [he]; rfl)
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      have he := hcount_entries mutBorrowsInAbs ℓ (fun _ _ _ => rfl) (by simp [mutBorrowsInAbs, hentries, List.flatMap_append, List.count_append])
      rw [he]; rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : Ω'.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
        have he := hcount_entries (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B) ℓ (fun _ _ _ => rfl)
          (by simp [shrBorrowsInAbs, resBorrowsInAbs, hentries, List.flatMap_append, List.count_append]; omega)
        rw [he]; rfl
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨B, hB, hBcan, hBc⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      rcases List.mem_cons.mp (hp_all.subset hB) with rfl | hB12
      · refine ⟨A_merged, by simp [SymState.pushAbs], by simp [hcan, hBcan], ?_⟩
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hentries, List.mem_append] at hBc ⊢
        obtain ⟨e, he, hce⟩ := hBc; exact ⟨e, Or.inl he, hce⟩
      · rcases List.mem_cons.mp hB12 with rfl | hBrem
        · refine ⟨A_merged, by simp [SymState.pushAbs], by simp [hcan, hBcan], ?_⟩
          simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hentries, List.mem_append] at hBc ⊢
          obtain ⟨e, he, hce⟩ := hBc; exact ⟨e, Or.inr he, hce⟩
        · exact ⟨(B.rewriteParent A_merged.id A₁.id).rewriteParent A_merged.id A₂.id,
            by simp [SymState.pushAbs, SymState.rewriteParentAll]; exact Or.inl ⟨B, hBrem, rfl⟩,
            hBcan, hBc⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hBcan, hBc⟩ => by
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · obtain ⟨C, hC, rfl⟩ : ∃ C ∈ Ω_rem.abs, B = (C.rewriteParent A_merged.id A₁.id).rewriteParent A_merged.id A₂.id := by
            simp only [SymState.rewriteParentAll, List.mem_map] at hB
            rcases hB with ⟨C₁, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨C, hC, rfl⟩
          exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨C, hp_all.symm.subset (.tail _ (.tail _ hC)), hBcan, hBc⟩
        · rw [hcan, Bool.and_eq_true] at hBcan
          simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hentries, List.mem_append] at hBc
          rcases hBc with ⟨e, he | he, hce⟩
          · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2
              ⟨A₁, List.mem_of_find?_eq_some hA₁, hBcan.1, List.any_eq_true.mpr ⟨e, he, hce⟩⟩
          · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2
              ⟨A₂, List.mem_of_find?_eq_some hA₂, hBcan.2, List.any_eq_true.mpr ⟨e, he, hce⟩⟩⟩)
    (fun B hB e he => by
      simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · obtain ⟨C, hC, rfl⟩ : ∃ C ∈ Ω_rem.abs, B = (C.rewriteParent A_merged.id A₁.id).rewriteParent A_merged.id A₂.id := by
          simp only [SymState.rewriteParentAll, List.mem_map] at hB
          rcases hB with ⟨C₁, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨C, hC, rfl⟩
        exact hc.projCov.maskWF C (hp_all.symm.subset (.tail _ (.tail _ hC))) e he
      · rw [hentries] at he
        rcases List.mem_append.mp he with h1 | h2
        · exact hc.projCov.maskWF A₁ (List.mem_of_find?_eq_some hA₁) e h1
        · exact hc.projCov.maskWF A₂ (List.mem_of_find?_eq_some hA₂) e h2)
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      have hflat_rw : (Ω_rw.abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum =
          (Ω_rem.abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum := by
        dsimp only [Ω_rw, SymState.rewriteParentAll]
        rw [List.map_map, List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro B _; rfl
      have hsΩ := cntPerm_sum_map hp_all (RegionAbs.countProjLoanRegion σ ρ)
      simp only [List.map_cons, List.sum_cons] at hsΩ
      have hAm : A_merged.countProjLoanRegion σ ρ = A₁.countProjLoanRegion σ ρ + A₂.countProjLoanRegion σ ρ := by
        simp [RegionAbs.countProjLoanRegion, hentries]
      simp only [SymState.pushAbs, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [hflat_rw]; omega)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hflat_rw : (Ω_rw.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
          (Ω_rem.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
        dsimp only [Ω_rw, SymState.rewriteParentAll]
        rw [List.map_map, List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro B _; rfl
      have hsΩ := cntPerm_sum_map hp_all (RegionAbs.countProjBorrowRegion σ ρ)
      simp only [List.map_cons, List.sum_cons] at hsΩ
      have hAm : A_merged.countProjBorrowRegion σ ρ = A₁.countProjBorrowRegion σ ρ + A₂.countProjBorrowRegion σ ρ := by
        simp [RegionAbs.countProjBorrowRegion, hentries]
      have hloc_eq : Ω'.locals = Ω.locals := rfl
      have han_eq : Ω'.anons = Ω.anons := rfl
      rw [hloc_eq, han_eq]
      simp only [SymState.pushAbs, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [hflat_rw]; omega)
    (fun p hp => by
      obtain ⟨B, hB, hBcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hp_all.subset hB) with rfl | hB12
      · exact ⟨A_merged, by simp [SymState.pushAbs], by simp [hcan, hBcan], τ, R,
          by simp [hentries, heB], hpR⟩
      · rcases List.mem_cons.mp hB12 with rfl | hBrem
        · exact ⟨A_merged, by simp [SymState.pushAbs], by simp [hcan, hBcan], τ, R,
            by simp [hentries, heB], hpR⟩
        · exact ⟨(B.rewriteParent A_merged.id A₁.id).rewriteParent A_merged.id A₂.id,
            by simp [SymState.pushAbs, SymState.rewriteParentAll]; exact Or.inl ⟨B, hBrem, rfl⟩,
            hBcan, τ, R, heB, hpR⟩)

/-- Cancel `.projLoans σ τ₁ R₁` and `.projBorrows σ τ₂ R₂` inside one abstraction `A`
    when `R₁` and `R₂` cover the same region set (`∀ ρ, ρ ∈ R₁ ↔ ρ ∈ R₂`). -/
theorem CountingWF.projCancel_inAbs {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {rest : List AbsProjEntry}
    {σ : SymId} {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hperm : A.entries.Perm (.projLoans σ τ₁ R₁ :: .projBorrows σ τ₂ R₂ :: rest))
    (hreg : ∀ ρ, ρ ∈ R₁ ↔ ρ ∈ R₂) :
    CountingWF ext (Ω.updateAbsEntries A.id rest) := by
  let Ω₁ := Ω.updateAbsEntries A.id (.projLoans σ τ₁ R₁ :: .projBorrows σ τ₂ R₂ :: rest)
  have hc' : CountingWF ext Ω₁ := hc.absPerm hA huniq hperm
  have hA₁ : Ω₁.findAbs? A.id = some { A with entries := .projLoans σ τ₁ R₁ :: .projBorrows σ τ₂ R₂ :: rest } :=
    SymState.findAbs?_updateAbsEntries_self hA _
  have huniq₁ : Ω₁.UniqueAbsAt A.id := cntUniqueAbsAt_updateAbsEntries huniq
  have hpΩ₁ := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hupd_eq : Ω.updateAbsEntries A.id rest = Ω₁.updateAbsEntries A.id rest := by
    simp only [Ω₁, SymState.updateAbsEntries, List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro B _; by_cases hB : B.id == A.id <;> simp [hB]
  rw [hupd_eq]
  have hpΩ₂ := cntPerm_updateAbsEntries_of_findAbs? rest hA₁ huniq₁
  have hML : ∀ ℓ, (Ω₁.updateAbsEntries A.id rest).allMutLoans.count ℓ = Ω₁.allMutLoans.count ℓ := fun ℓ => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ₁ mutLoansInAbs).count_eq ℓ,
      (cntPerm_flatMap hpΩ₂ mutLoansInAbs).count_eq ℓ]
    simp [mutLoansInAbs, mutLoansInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
  have hMB : ∀ ℓ, (Ω₁.updateAbsEntries A.id rest).allMutBorrows.count ℓ = Ω₁.allMutBorrows.count ℓ := fun ℓ => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
      (cntPerm_flatMap hpΩ₁ mutBorrowsInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ₂ mutBorrowsInAbs).count_eq ℓ]
    simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
  have hSL : ∀ ℓ, (Ω₁.updateAbsEntries A.id rest).allShrLoans.count ℓ = Ω₁.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ₁ shrLoansInAbs).count_eq ℓ,
      (cntPerm_flatMap hpΩ₂ shrLoansInAbs).count_eq ℓ]
    simp [shrLoansInAbs, shrLoansInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans]
  have hSRB : ∀ ℓ, (Ω₁.updateAbsEntries A.id rest).allShrResBorrows.count ℓ = Ω₁.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
      (cntPerm_flatMap hpΩ₁ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ,
      (cntPerm_flatMap hpΩ₂ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ]
    simp [shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
  refine
    { shrBacked :=
        { extShrNodup := hc'.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            apply hc'.shrBacked.extShrDisjMut ℓ hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω₁ ℓ).mp (List.count_pos_iff.mp (by rw [hML ℓ] at hm'; exact hm'))
          extShrDisjShr := fun ℓ hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            apply hc'.shrBacked.extShrDisjShr ℓ hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ).mp (List.count_pos_iff.mp (by rw [hSL ℓ] at hs'; exact hs'))
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hc'.shrBacked.extShrInNonEndAbs ℓ hl
            rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hBrem
            · refine ⟨{ A with entries := rest }, hpΩ₂.symm.subset (.head _), hcan, ?_⟩
              simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_cons] at hcB ⊢
              obtain ⟨e, he, hce⟩ := hcB
              rcases he with rfl | rfl | he
              · simp [AbsProjEntry.containsBorrowShrRes] at hce
              · simp [AbsProjEntry.containsBorrowShrRes] at hce
              · exact ⟨e, he, hce⟩
            · exact ⟨B, hpΩ₂.symm.subset (.tail _ hBrem), hcan, hcB⟩
          extShrNotOutside := fun ℓ hl =>
            ⟨(hc'.shrBacked.extShrNotOutside ℓ hl).1, (hc'.shrBacked.extShrNotOutside ℓ hl).2.1,
              fun ⟨B, hB, hcan, hcB⟩ => by
                rcases List.mem_cons.mp (hpΩ₂.subset hB) with rfl | hBrem
                · have hcA₁ : ({ A with entries := .projLoans σ τ₁ R₁ :: .projBorrows σ τ₂ R₂ :: rest } : RegionAbs).containsBorrowShrRes ℓ = true := by
                    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB ⊢
                    obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, .tail _ (.tail _ he), hce⟩
                  exact (hc'.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨_, List.mem_of_find?_eq_some hA₁, hcan, hcA₁⟩
                · exact (hc'.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hpΩ₁.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
            rw [hSL ℓ]; rw [hSRB ℓ] at hpos
            exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω₁).mp hc'.shrBacked.backed ℓ hpos }
      mutCons :=
        { extNodup := hc'.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            apply hc'.mutCons.extDisjMut ℓ hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω₁ ℓ).mp (List.count_pos_iff.mp (by rw [hML ℓ] at hm'; exact hm'))
          extDisjShr := fun ℓ hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            apply hc'.mutCons.extDisjShr ℓ hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ).mp (List.count_pos_iff.mp (by rw [hSL ℓ] at hs'; exact hs'))
          countEq := fun ℓ => by
            dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ, hML ℓ]; exact hc'.mutCons.countEq ℓ
          loanCountLe := fun ℓ => by
            dsimp only [mutLoanCount]; rw [hML ℓ]; exact hc'.mutCons.loanCountLe ℓ }
      projCov :=
        { maskWF := fun B hB e he => by
            rcases List.mem_cons.mp (hpΩ₂.subset hB) with rfl | hBrem
            · exact hc'.projCov.maskWF _ (List.mem_of_find?_eq_some hA₁) e (.tail _ (.tail _ he))
            · exact hc'.projCov.maskWF B (hpΩ₁.symm.subset (.tail _ hBrem)) e he
          extProjNodup := hc'.projCov.extProjNodup
          extProjNoErased := hc'.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have hdisj := hc'.projCov.extProjDisjLoan p hp
            have hL := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjLoanRegion p.1 p.2)
            have hL' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjLoanRegion p.1 p.2)
            dsimp only [projLoanRegionCount] at hdisj ⊢
            simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion,
              AbsProjEntry.countProjLoanRegion] at hL hL'
            omega
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R, he, hpR⟩ := hc'.projCov.extProjInNonEndAbs p hp
            rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hBrem
            · rcases List.mem_cons.mp he with he1 | he2
              · cases he1
              · rcases List.mem_cons.mp he2 with he2' | hrest
                · injection he2' with hs ht hr; subst hs ht hr
                  exfalso
                  have hdisj := hc'.projCov.extProjDisjLoan p hp
                  have hL := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjLoanRegion p.1 p.2)
                  dsimp only [projLoanRegionCount] at hdisj
                  simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion,
                    AbsProjEntry.countProjLoanRegion] at hL
                  have hρ1 : R₁.contains p.2 = true := List.contains_iff_mem.mpr ((hreg p.2).mpr hpR)
                  simp only [beq_self_eq_true, hρ1, Bool.and_self, ↓reduceIte] at hL
                  omega
                · exact ⟨{ A with entries := rest }, hpΩ₂.symm.subset (.head _), hcan, τ, R, hrest, hpR⟩
            · exact ⟨B, hpΩ₂.symm.subset (.tail _ hBrem), hcan, τ, R, he, hpR⟩
          conservation := fun σ' ρ hne => by
            have hc1 := hc'.projCov.conservation σ' ρ hne
            have hL := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjLoanRegion σ' ρ)
            have hL' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjLoanRegion σ' ρ)
            have hB := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjBorrowRegion σ' ρ)
            have hB' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjBorrowRegion σ' ρ)
            dsimp only [ProjRegionConservation, projLoanRegionCount, projBorrowRegionCount] at hc1 ⊢
            simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, RegionAbs.countProjBorrowRegion,
              AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion] at hL hL' hB hB'
            rw [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
            have hreq : R₁.contains ρ = R₂.contains ρ := Bool.eq_iff_iff.mpr (by simp [hreg ρ])
            rw [hreq] at hL
            omega }
      extMutShrDisj := hc'.extMutShrDisj }

/-- Cancel `.loanMut ℓ ty` and `.borrowMut ℓ v` (with `v.hasNoLoansOrBorrows = true`) inside one abstraction `A`. -/
theorem CountingWF.mutCancel_inAbs {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {rest : List AbsProjEntry}
    {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hperm : A.entries.Perm (.loanMut ℓ ty :: .borrowMut ℓ v :: rest))
    (hplain : v.hasNoLoansOrBorrows = true) :
    CountingWF ext (Ω.updateAbsEntries A.id rest) := by
  let Ω₁ := Ω.updateAbsEntries A.id (.loanMut ℓ ty :: .borrowMut ℓ v :: rest)
  have hc' : CountingWF ext Ω₁ := hc.absPerm hA huniq hperm
  have hA₁ : Ω₁.findAbs? A.id = some { A with entries := .loanMut ℓ ty :: .borrowMut ℓ v :: rest } :=
    SymState.findAbs?_updateAbsEntries_self hA _
  have huniq₁ : Ω₁.UniqueAbsAt A.id := cntUniqueAbsAt_updateAbsEntries huniq
  have hpΩ₁ := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hupd_eq : Ω.updateAbsEntries A.id rest = Ω₁.updateAbsEntries A.id rest := by
    simp only [Ω₁, SymState.updateAbsEntries, List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro B _; by_cases hB : B.id == A.id <;> simp [hB]
  rw [hupd_eq]
  have hpΩ₂ := cntPerm_updateAbsEntries_of_findAbs? rest hA₁ huniq₁
  obtain ⟨hl1, hl2, hb1, hb2, hb3, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp v hplain
  have hnb := (SymVal.hasNoLoansOrBorrows_iff v).mp hplain |>.2
  have hML : ∀ ℓ', (Ω₁.updateAbsEntries A.id rest).allMutLoans.count ℓ' + (if ℓ' = ℓ then 1 else 0) =
      Ω₁.allMutLoans.count ℓ' := fun ℓ' => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ₁ mutLoansInAbs).count_eq ℓ',
      (cntPerm_flatMap hpΩ₂ mutLoansInAbs).count_eq ℓ']
    simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons,
      List.count_append, mutLoansInAbs, mutLoansInAbsEntry, hl1, List.count_cons, List.count_nil]
    by_cases he : ℓ' = ℓ
    · subst he; simp; omega
    · simp [he, Ne.symm]
  have hMB : ∀ ℓ', (Ω₁.updateAbsEntries A.id rest).allMutBorrows.count ℓ' + (if ℓ' = ℓ then 1 else 0) =
      Ω₁.allMutBorrows.count ℓ' := fun ℓ' => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
      (cntPerm_flatMap hpΩ₁ mutBorrowsInAbs).count_eq ℓ', (cntPerm_flatMap hpΩ₂ mutBorrowsInAbs).count_eq ℓ']
    simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons,
      List.count_append, mutBorrowsInAbs, mutBorrowsInAbsEntry, hb1, List.count_cons, List.count_nil]
    by_cases he : ℓ' = ℓ
    · subst he; simp; omega
    · simp [he, Ne.symm]
  have hnotExt : ℓ ∉ ext.mutLoans := by
    intro hm; apply hc'.mutCons.extDisjMut ℓ hm
    refine Or.inr (Or.inr ⟨_, List.mem_of_find?_eq_some hA₁, List.any_eq_true.mpr ⟨.loanMut ℓ ty, .head _, by simp [AbsProjEntry.containsLoanMut]⟩⟩)
  have hSL : ∀ ℓ', (Ω₁.updateAbsEntries A.id rest).allShrLoans.count ℓ' = Ω₁.allShrLoans.count ℓ' := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ₁ shrLoansInAbs).count_eq ℓ',
      (cntPerm_flatMap hpΩ₂ shrLoansInAbs).count_eq ℓ']
    simp [shrLoansInAbs, shrLoansInAbsEntry, hl2, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans]
  have hSRB : ∀ ℓ', (Ω₁.updateAbsEntries A.id rest).allShrResBorrows.count ℓ' = Ω₁.allShrResBorrows.count ℓ' := fun ℓ' => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
      (cntPerm_flatMap hpΩ₁ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ',
      (cntPerm_flatMap hpΩ₂ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ']
    simp [shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, hb2, hb3,
      cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
  refine
    { shrBacked :=
        { extShrNodup := hc'.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl' hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
            have := hML ℓ'
            apply hc'.shrBacked.extShrDisjMut ℓ' hl'
            exact (mem_allMutLoans_iff_containsLoanMut Ω₁ ℓ').mp (List.count_pos_iff.mp (by omega))
          extShrDisjShr := fun ℓ' hl' hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hs)
            apply hc'.shrBacked.extShrDisjShr ℓ' hl'
            exact (mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ').mp (List.count_pos_iff.mp (by rw [hSL ℓ'] at hs'; exact hs'))
          extShrInNonEndAbs := fun ℓ' hl' => by
            obtain ⟨B, hB, hcan, hcB⟩ := hc'.shrBacked.extShrInNonEndAbs ℓ' hl'
            rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hBrem
            · refine ⟨{ A with entries := rest }, hpΩ₂.symm.subset (.head _), hcan, ?_⟩
              simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_cons] at hcB ⊢
              obtain ⟨e, he, hce⟩ := hcB
              rcases he with rfl | rfl | he
              · simp [AbsProjEntry.containsBorrowShrRes] at hce
              · simp [AbsProjEntry.containsBorrowShrRes, ← mem_shrOrResBorrowsInVal_iff, hb2, hb3] at hce
              · exact ⟨e, he, hce⟩
            · exact ⟨B, hpΩ₂.symm.subset (.tail _ hBrem), hcan, hcB⟩
          extShrNotOutside := fun ℓ' hl' =>
            ⟨(hc'.shrBacked.extShrNotOutside ℓ' hl').1, (hc'.shrBacked.extShrNotOutside ℓ' hl').2.1,
              fun ⟨B, hB, hcan, hcB⟩ => by
                rcases List.mem_cons.mp (hpΩ₂.subset hB) with rfl | hBrem
                · have hcA₁ : ({ A with entries := .loanMut ℓ ty :: .borrowMut ℓ v :: rest } : RegionAbs).containsBorrowShrRes ℓ' = true := by
                    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB ⊢
                    obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, .tail _ (.tail _ he), hce⟩
                  exact (hc'.shrBacked.extShrNotOutside ℓ' hl').2.2 ⟨_, List.mem_of_find?_eq_some hA₁, hcan, hcA₁⟩
                · exact (hc'.shrBacked.extShrNotOutside ℓ' hl').2.2 ⟨B, hpΩ₁.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos
            exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω₁).mp hc'.shrBacked.backed ℓ' hpos }
      mutCons :=
        { extNodup := hc'.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
            have := hML ℓ'
            apply hc'.mutCons.extDisjMut ℓ' hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω₁ ℓ').mp (List.count_pos_iff.mp (by omega))
          extDisjShr := fun ℓ' hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hs)
            apply hc'.mutCons.extDisjShr ℓ' hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ').mp (List.count_pos_iff.mp (by rw [hSL ℓ'] at hs'; exact hs'))
          countEq := fun ℓ' => by
            dsimp only [mutBorrowCount, mutLoanCount]
            have hce := hc'.mutCons.countEq ℓ'; dsimp only [mutBorrowCount, mutLoanCount] at hce
            have h1 := hML ℓ'; have h2 := hMB ℓ'
            by_cases he : ℓ' = ℓ
            · subst he; have hcE0 : ext.mutLoans.count ℓ' = 0 := List.count_eq_zero.mpr hnotExt
              simp only [↓reduceIte] at h1 h2; omega
            · simp only [he, ↓reduceIte] at h1 h2; omega
          loanCountLe := fun ℓ' => by
            dsimp only [mutLoanCount]
            have hle := hc'.mutCons.loanCountLe ℓ'; dsimp only [mutLoanCount] at hle
            have h1 := hML ℓ'; omega }
      projCov :=
        { maskWF := fun B hB e he => by
            rcases List.mem_cons.mp (hpΩ₂.subset hB) with rfl | hBrem
            · exact hc'.projCov.maskWF _ (List.mem_of_find?_eq_some hA₁) e (.tail _ (.tail _ he))
            · exact hc'.projCov.maskWF B (hpΩ₁.symm.subset (.tail _ hBrem)) e he
          extProjNodup := hc'.projCov.extProjNodup
          extProjNoErased := hc'.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have hdisj := hc'.projCov.extProjDisjLoan p hp
            have hL := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjLoanRegion p.1 p.2)
            have hL' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjLoanRegion p.1 p.2)
            dsimp only [projLoanRegionCount] at hdisj ⊢
            simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion,
              AbsProjEntry.countProjLoanRegion] at hL hL'
            omega
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ', R, he, hpR⟩ := hc'.projCov.extProjInNonEndAbs p hp
            rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hBrem
            · rcases List.mem_cons.mp he with he1 | he2
              · cases he1
              · rcases List.mem_cons.mp he2 with he2' | hrest
                · cases he2'
                · exact ⟨{ A with entries := rest }, hpΩ₂.symm.subset (.head _), hcan, τ', R, hrest, hpR⟩
            · exact ⟨B, hpΩ₂.symm.subset (.tail _ hBrem), hcan, τ', R, he, hpR⟩
          conservation := fun σ ρ hne => by
            have hc1 := hc'.projCov.conservation σ ρ hne
            have hL := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjLoanRegion σ ρ)
            have hL' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjLoanRegion σ ρ)
            have hB := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjBorrowRegion σ ρ)
            have hB' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjBorrowRegion σ ρ)
            dsimp only [ProjRegionConservation, projLoanRegionCount, projBorrowRegionCount] at hc1 ⊢
            simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, RegionAbs.countProjBorrowRegion,
              AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion,
              SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnb] at hL hL' hB hB'
            rw [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
            omega }
      extMutShrDisj := hc'.extMutShrDisj }

/-- Cancel `.borrowShr ℓ ty` inside one abstraction `A` when `ℓ` remains backed by a `.loanShr` in `Ω'`. -/
theorem CountingWF.shrCancel_inAbs {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {rest : List AbsProjEntry}
    {ℓ : LLBC.Loan} {ty : SymTy}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hperm : A.entries.Perm (.borrowShr ℓ ty :: rest))
    (hbacked : (Ω.updateAbsEntries A.id rest).containsLoanShr ℓ) :
    CountingWF ext (Ω.updateAbsEntries A.id rest) := by
  let Ω₁ := Ω.updateAbsEntries A.id (.borrowShr ℓ ty :: rest)
  have hc' : CountingWF ext Ω₁ := hc.absPerm hA huniq hperm
  have hA₁ : Ω₁.findAbs? A.id = some { A with entries := .borrowShr ℓ ty :: rest } :=
    SymState.findAbs?_updateAbsEntries_self hA _
  have huniq₁ : Ω₁.UniqueAbsAt A.id := cntUniqueAbsAt_updateAbsEntries huniq
  have hpΩ₁ := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have hupd_eq : Ω.updateAbsEntries A.id rest = Ω₁.updateAbsEntries A.id rest := by
    simp only [Ω₁, SymState.updateAbsEntries, List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro B _; by_cases hB : B.id == A.id <;> simp [hB]
  rw [hupd_eq] at hbacked ⊢
  have hpΩ₂ := cntPerm_updateAbsEntries_of_findAbs? rest hA₁ huniq₁
  have hSL : ∀ ℓ', (Ω₁.updateAbsEntries A.id rest).allShrLoans.count ℓ' = Ω₁.allShrLoans.count ℓ' := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ₁ shrLoansInAbs).count_eq ℓ',
      (cntPerm_flatMap hpΩ₂ shrLoansInAbs).count_eq ℓ']
    simp [shrLoansInAbs, shrLoansInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans]
  have hnotExtShr : ℓ ∉ ext.shrLoans := fun hm =>
    hc'.shrBacked.extShrDisjShr ℓ hm ((mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ).mp (List.count_pos_iff.mp (by
      have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hbacked)
      rw [hSL ℓ] at hp; exact hp)))
  refine cntCountingWF_of_counts hc'
    (fun ℓ' => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ₁ mutLoansInAbs).count_eq ℓ',
        (cntPerm_flatMap hpΩ₂ mutLoansInAbs).count_eq ℓ']
      simp [mutLoansInAbs, mutLoansInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons])
    (fun ℓ' => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
        (cntPerm_flatMap hpΩ₁ mutBorrowsInAbs).count_eq ℓ', (cntPerm_flatMap hpΩ₂ mutBorrowsInAbs).count_eq ℓ']
      simp [mutBorrowsInAbs, mutBorrowsInAbsEntry, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons])
    (fun ℓ' => by rw [hSL ℓ'])
    (fun ℓ' hpos => by
      by_cases he : ℓ' = ℓ
      · subst he
        have hc0 := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hbacked)
        omega
      · rw [hSL ℓ']
        have hSRB : (Ω₁.updateAbsEntries A.id rest).allShrResBorrows.count ℓ' = Ω₁.allShrResBorrows.count ℓ' := by
          rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
            (cntPerm_flatMap hpΩ₁ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ',
            (cntPerm_flatMap hpΩ₂ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ']
          simp [shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, Ne.symm he,
            cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
        rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω₁).mp hc'.shrBacked.backed ℓ' hpos)
    (fun ℓ' hl' => by
      have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl')
      obtain ⟨B, hB, hcan, hcB⟩ := hc'.shrBacked.extShrInNonEndAbs ℓ' hl'
      rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hBrem
      · refine ⟨{ A with entries := rest }, hpΩ₂.symm.subset (.head _), hcan, ?_⟩
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_cons] at hcB ⊢
        obtain ⟨e, he, hce⟩ := hcB
        rcases he with rfl | he
        · simp [AbsProjEntry.containsBorrowShrRes] at hce
          exact absurd hce hne
        · exact ⟨e, he, hce⟩
      · exact ⟨B, hpΩ₂.symm.subset (.tail _ hBrem), hcan, hcB⟩)
    (fun ℓ' hl' => ⟨(hc'.shrBacked.extShrNotOutside ℓ' hl').1, (hc'.shrBacked.extShrNotOutside ℓ' hl').2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        rcases List.mem_cons.mp (hpΩ₂.subset hB) with rfl | hBrem
        · have hcA₁ : ({ A with entries := .borrowShr ℓ ty :: rest } : RegionAbs).containsBorrowShrRes ℓ' = true := by
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB ⊢
            obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, .tail _ he, hce⟩
          exact (hc'.shrBacked.extShrNotOutside ℓ' hl').2.2 ⟨_, List.mem_of_find?_eq_some hA₁, hcan, hcA₁⟩
        · exact (hc'.shrBacked.extShrNotOutside ℓ' hl').2.2 ⟨B, hpΩ₁.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩)
    (fun B hB e he => by
      rcases List.mem_cons.mp (hpΩ₂.subset hB) with rfl | hBrem
      · exact hc'.projCov.maskWF _ (List.mem_of_find?_eq_some hA₁) e (.tail _ he)
      · exact hc'.projCov.maskWF B (hpΩ₁.symm.subset (.tail _ hBrem)) e he)
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      have hL := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjLoanRegion σ ρ)
      have hL' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjLoanRegion σ ρ)
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion] at hL hL'
      omega)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hB := cntPerm_sum_map hpΩ₁ (RegionAbs.countProjBorrowRegion σ ρ)
      have hB' := cntPerm_sum_map hpΩ₂ (RegionAbs.countProjBorrowRegion σ ρ)
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion] at hB hB'
      rw [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
      omega)
    (fun p hp => by
      obtain ⟨B, hB, hcan, τ', R, he, hpR⟩ := hc'.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hBrem
      · rcases List.mem_cons.mp he with he1 | hrest
        · cases he1
        · exact ⟨{ A with entries := rest }, hpΩ₂.symm.subset (.head _), hcan, τ', R, hrest, hpR⟩
      · exact ⟨B, hpΩ₂.symm.subset (.tail _ hBrem), hcan, τ', R, he, hpR⟩)

/-- Preservation across `splitProjRegions` on `.projLoans` or `.projBorrows`. -/
theorem CountingWF.splitProjRegions {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {pre suf repl : List AbsProjEntry}
    {e : AbsProjEntry} {R₁ R₂ : List RegionVar}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl)
    (hnd1 : R₁.Nodup) (hnd2 : R₂.Nodup) :
    CountingWF ext (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ repl ++ suf) hA huniq
  have hpart : ∀ (rs : List RegionVar),
      !R₁.isEmpty = true → !R₂.isEmpty = true → R₁.all (rs.contains ·) = true →
      R₂.all (rs.contains ·) = true → R₁.all (fun r => !R₂.contains r) = true →
      rs.all (fun r => R₁.contains r || R₂.contains r) = true →
      ∀ ρ, (if R₁.contains ρ then 1 else 0) + (if R₂.contains ρ then 1 else 0) = (if rs.contains ρ then 1 else 0) := by
    intro rs _ _ h1 h2 hdisj hcov ρ
    by_cases hr1 : R₁.contains ρ = true <;> by_cases hr2 : R₂.contains ρ = true
    · exfalso
      have h := List.all_eq_true.mp hdisj ρ (List.contains_iff_mem.mp hr1)
      rw [hr2] at h; cases h
    · have hrs := List.all_eq_true.mp h1 ρ (List.contains_iff_mem.mp hr1)
      have h2f : R₂.contains ρ = false := Bool.eq_false_iff.mpr hr2
      rw [hr1, h2f, hrs]; rfl
    · have hrs := List.all_eq_true.mp h2 ρ (List.contains_iff_mem.mp hr2)
      have h1f : R₁.contains ρ = false := Bool.eq_false_iff.mpr hr1
      rw [h1f, hr2, hrs]; rfl
    · have h1f : R₁.contains ρ = false := Bool.eq_false_iff.mpr hr1
      have h2f : R₂.contains ρ = false := Bool.eq_false_iff.mpr hr2
      have hrs : rs.contains ρ = false := by
        cases hc' : rs.contains ρ with
        | false => rfl
        | true =>
          have h := List.all_eq_true.mp hcov ρ (List.contains_iff_mem.mp hc')
          rw [h1f, h2f] at h; cases h
      rw [h1f, h2f, hrs]; rfl
  have hmasks : AbsEntryMaskWF e → ∀ x ∈ repl, AbsEntryMaskWF x := by
    intro hm x hx
    cases e <;> simp only [splitProjRegionsEntry?] at hsplit <;> try contradiction
    all_goals split at hsplit <;> try contradiction
    all_goals injection hsplit with hr; subst hr
    all_goals
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hcond.1.1.1.1.1.1.1, hnd1,
          fun h => hm.2.2.1 (List.contains_iff_mem.mp (List.all_eq_true.mp hcond.1.1.1.1.1.2 _ h)),
          fun ρ hρ => hm.2.2.2 ρ (List.contains_iff_mem.mp (List.all_eq_true.mp hcond.1.1.1.1.1.2 ρ hρ))⟩
      · simp only [List.mem_singleton] at hx'; subst hx'
        exact ⟨hcond.1.1.1.1.1.1.2, hnd2,
          fun h => hm.2.2.1 (List.contains_iff_mem.mp (List.all_eq_true.mp hcond.1.1.1.1.2 _ h)),
          fun ρ hρ => hm.2.2.2 ρ (List.contains_iff_mem.mp (List.all_eq_true.mp hcond.1.1.1.1.2 ρ hρ))⟩
  have he_non : mutLoansInAbsEntry e = [] ∧ mutBorrowsInAbsEntry e = [] ∧
      shrLoansInAbsEntry e = [] ∧ shrBorrowsInAbsEntry e = [] ∧ resBorrowsInAbsEntry e = [] ∧
      (∀ x ∈ repl, mutLoansInAbsEntry x = [] ∧ mutBorrowsInAbsEntry x = [] ∧
        shrLoansInAbsEntry x = [] ∧ shrBorrowsInAbsEntry x = [] ∧ resBorrowsInAbsEntry x = []) := by
    cases e <;> simp only [splitProjRegionsEntry?] at hsplit <;> try contradiction
    all_goals split at hsplit <;> try contradiction
    all_goals injection hsplit with hr; subst hr
    all_goals
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [List.mem_singleton] at hx'; subst hx'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hflat_nil : ∀ (g : AbsProjEntry → List LLBC.Loan),
      g e = [] → (∀ x ∈ repl, g x = []) →
      ((pre ++ repl ++ suf).flatMap g) = (A.entries.flatMap g) := by
    intro g hge hgr
    rw [hes]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hge,
      List.flatMap_eq_nil_iff.mpr hgr]
  have hSL : ∀ ℓ, (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ,
      (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ]
    simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons,
      cntUpdateAbsEntries_staticLoans, List.flatMap_cons, List.count_append]
    have hfl := hflat_nil shrLoansInAbsEntry he_non.2.2.1 (fun x hx => (he_non.2.2.2.2.2 x hx).2.2.1)
    rw [show shrLoansInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap shrLoansInAbsEntry from rfl, hfl]
    rfl
  have hA_srb : ∀ ℓ,
      (shrBorrowsInAbs { A with entries := pre ++ repl ++ suf } ++
        resBorrowsInAbs { A with entries := pre ++ repl ++ suf }).count ℓ =
      (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun ℓ => by
    have h1 := hflat_nil shrBorrowsInAbsEntry he_non.2.2.2.1 (fun x hx => (he_non.2.2.2.2.2 x hx).2.2.2.1)
    have h2 := hflat_nil resBorrowsInAbsEntry he_non.2.2.2.2.1 (fun x hx => (he_non.2.2.2.2.2 x hx).2.2.2.2)
    simp only [List.count_append]
    rw [show shrBorrowsInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap shrBorrowsInAbsEntry from rfl,
        show resBorrowsInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap resBorrowsInAbsEntry from rfl,
        show shrBorrowsInAbs A = A.entries.flatMap shrBorrowsInAbsEntry from rfl,
        show resBorrowsInAbs A = A.entries.flatMap resBorrowsInAbsEntry from rfl, h1, h2]
  refine cntCountingWF_of_counts hc
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ,
        (cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ]
      simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
      have hfl := hflat_nil mutLoansInAbsEntry he_non.1 (fun x hx => (he_non.2.2.2.2.2 x hx).1)
      rw [show mutLoansInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap mutLoansInAbsEntry from rfl, hfl]
      rfl)
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
        (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ]
      simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
      have hfl := hflat_nil mutBorrowsInAbsEntry he_non.2.1 (fun x hx => (he_non.2.2.2.2.2 x hx).2.1)
      rw [show mutBorrowsInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap mutBorrowsInAbsEntry from rfl, hfl]
      rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
          (cntPerm_flatMap hpΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ,
          (cntPerm_flatMap hpΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ]
        simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
        have hs := hA_srb ℓ
        simp only [List.count_append] at hs
        omega
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at hcB hcan
        refine ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, ?_⟩
        rw [cntRegionAbs_containsBorrowShrRes_iff] at hcB ⊢; rw [hA_srb ℓ]; exact hcB
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, hcB⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · rw [cntRegionAbs_containsBorrowShrRes_iff, hA_srb ℓ, ← cntRegionAbs_containsBorrowShrRes_iff] at hcB
          exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, List.mem_of_find?_eq_some hA, hcan, hcB⟩
        · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hpΩ.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩)
    (fun B hB x hx => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) x (hes ▸ List.mem_append_left _ (List.mem_append_left _ hx))
        · exact hmasks (hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) e (hes ▸ by simp)) x hx
        · exact hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) x (hes ▸ List.mem_append_right _ hx)
      · exact hc.projCov.maskWF B (hpΩ.symm.subset (.tail _ hBrem)) x hx)
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjLoanRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjLoanRegion σ ρ)]
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, hes, List.map_append, List.map_nil,
        List.sum_append, List.sum_nil, Nat.add_zero]
      have hsum : (repl.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = e.countProjLoanRegion σ ρ := by
        cases e <;> simp only [splitProjRegionsEntry?] at hsplit <;> try contradiction
        · split at hsplit <;> try contradiction
          injection hsplit with hr; subst hr
          rename_i σ' _ rs hcond
          simp only [Bool.and_eq_true] at hcond
          have hp := hpart rs hcond.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.1.2 ρ
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, AbsProjEntry.countProjLoanRegion]
          by_cases hs : σ' = σ
          · subst hs; simp only [beq_self_eq_true, Bool.true_and]; exact hp
          · simp [hs]
        · split at hsplit <;> try contradiction
          injection hsplit with hr; subst hr
          simp [AbsProjEntry.countProjLoanRegion]
      omega)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjBorrowRegion σ ρ)]
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion, hes, List.map_append, List.map_nil,
        List.sum_append, List.sum_nil, Nat.add_zero, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
      have hsum : (repl.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum = e.countProjBorrowRegion σ ρ := by
        cases e <;> simp only [splitProjRegionsEntry?] at hsplit <;> try contradiction
        · split at hsplit <;> try contradiction
          injection hsplit with hr; subst hr
          simp [AbsProjEntry.countProjBorrowRegion]
        · split at hsplit <;> try contradiction
          injection hsplit with hr; subst hr
          rename_i σ' _ rs hcond
          simp only [Bool.and_eq_true] at hcond
          have hp := hpart rs hcond.1.1.1.1.1.1.1 hcond.1.1.1.1.1.1.2 hcond.1.1.1.1.1.2 hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.1.2 ρ
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, AbsProjEntry.countProjBorrowRegion]
          by_cases hs : σ' = σ
          · subst hs; simp only [beq_self_eq_true, Bool.true_and]; exact hp
          · simp [hs]
      omega)
    (fun p hp => by
      obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at heB hcan
        rw [hes] at heB
        simp only [List.mem_append, List.mem_singleton] at heB
        rcases heB with (ht | heq) | hd
        · exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R,
            List.mem_append_left _ (List.mem_append_left _ ht), hpR⟩
        · rw [← heq] at hsplit
          simp only [splitProjRegionsEntry?] at hsplit
          split at hsplit <;> try contradiction
          injection hsplit with hr
          rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hcov := List.all_eq_true.mp hcond.1.1.2 p.2 hpR
          simp only [Bool.or_eq_true, List.contains_iff_mem] at hcov
          rcases hcov with hr1 | hr2
          · exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R₁,
              List.mem_append_left _ (List.mem_append_right _ (hr ▸ .head _)), hr1⟩
          · exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R₂,
              List.mem_append_left _ (List.mem_append_right _ (hr ▸ .tail _ (.head _))), hr2⟩
        · exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R,
            List.mem_append_right _ hd, hpR⟩
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, τ, R, heB, hpR⟩)

private theorem cntCount_map_subst (ℓ_new ℓ_old ℓ : Nat) (xs : List Nat) (hz : xs.count ℓ_new = 0) :
    (xs.map (fun x => if x == ℓ_old then ℓ_new else x)).count ℓ =
      if ℓ = ℓ_new then xs.count ℓ_old else if ℓ = ℓ_old then 0 else xs.count ℓ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons] at hz ⊢
    have hzx : xs.count ℓ_new = 0 := by omega
    rw [ih hzx]
    by_cases hx : x = ℓ_old <;> by_cases h1 : ℓ = ℓ_new <;> by_cases h2 : ℓ = ℓ_old <;>
      by_cases hxn : x = ℓ_new <;> by_cases hno : ℓ_new = ℓ_old <;>
      simp [hx, h1, h2, hxn, hno, Ne.symm] at hz ⊢

private theorem cntSubstLoan_val_counts (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) :
    mutLoansInVal (v.substLoan ℓ_new ℓ_old) = (mutLoansInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    mutBorrowsInVal (v.substLoan ℓ_new ℓ_old) = (mutBorrowsInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    shrLoansInVal (v.substLoan ℓ_new ℓ_old) = (shrLoansInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    shrBorrowsInVal (v.substLoan ℓ_new ℓ_old) = (shrBorrowsInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    resBorrowsInVal (v.substLoan ℓ_new ℓ_old) = (resBorrowsInVal v).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) ∧
    (∀ σ ρ, (v.substLoan ℓ_new ℓ_old).countSymBRegion σ ρ = v.countSymBRegion σ ρ) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal, resBorrowsInVal, collectInVal]
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp only [SymVal.substLoan, mutLoansInVal, mutBorrowsInVal, shrLoansInVal, shrBorrowsInVal, resBorrowsInVal]
    simp only [collectInVal.eq_def]; simp [SymVal.countSymBRegion]
  | box inner ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
    · simp [SymVal.substLoan, mutLoansInVal, collectInVal_box, h1]
    · simp [SymVal.substLoan, mutBorrowsInVal, collectInVal_box, h2]
    · simp [SymVal.substLoan, shrLoansInVal, collectInVal_box, h3]
    · simp [SymVal.substLoan, shrBorrowsInVal, collectInVal_box, h4]
    · simp [SymVal.substLoan, resBorrowsInVal, collectInVal_box, h5]
    · simp only [SymVal.substLoan]; conv => lhs; rw [SymVal.countSymBRegion.eq_def]
      conv => rhs; rw [SymVal.countSymBRegion.eq_def]
      exact h6 σ ρ
  | borrowMut _ inner ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
    · simp [SymVal.substLoan, mutLoansInVal, collectInVal_borrowMut, h1]
    · simp [SymVal.substLoan, h2]
    · simp [SymVal.substLoan, shrLoansInVal, collectInVal_borrowMut, h3]
    · simp [SymVal.substLoan, shrBorrowsInVal, collectInVal_borrowMut, h4]
    · simp [SymVal.substLoan, resBorrowsInVal, collectInVal_borrowMut, h5]
    · simp only [SymVal.substLoan]; conv => lhs; rw [SymVal.countSymBRegion.eq_def]
      conv => rhs; rw [SymVal.countSymBRegion.eq_def]
      exact h6 σ ρ
  | loanShr _ snap ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
    · simp [SymVal.substLoan, mutLoansInVal, collectInVal_loanShr, h1]
    · simp [SymVal.substLoan, mutBorrowsInVal, collectInVal_loanShr, h2]
    · simp [SymVal.substLoan, h3]
    · simp [SymVal.substLoan, shrBorrowsInVal, collectInVal_loanShr, h4]
    · simp [SymVal.substLoan, resBorrowsInVal, collectInVal_loanShr, h5]
    · simp only [SymVal.substLoan]; conv => lhs; rw [SymVal.countSymBRegion.eq_def]
      conv => rhs; rw [SymVal.countSymBRegion.eq_def]
      exact h6 σ ρ
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hfl : ∀ (g : SymVal → List Nat),
        (∀ f ∈ fs, g (f.substLoan ℓ_new ℓ_old) = (g f).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ)) →
        (fs.map (·.substLoan ℓ_new ℓ_old)).flatMap g = (fs.flatMap g).map (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) := by
      intro g hg; rw [List.flatMap_map]; clear ih; induction fs with
      | nil => rfl
      | cons f rest ihr => simp [hg f (.head _), List.map_append, ihr (fun y hy => hg y (.tail _ hy))]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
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
    · simp only [SymVal.substLoan]
      rw [SymVal.countSymBRegion.eq_def, SymVal.countSymBRegion.eq_def]
      simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]
      congr 1; apply List.map_congr_left; intro f hf; exact (ih f hf).2.2.2.2.2 σ ρ

theorem CountingWF.substLoan {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {ℓ_new ℓ_old : LLBC.Loan}
    (hfresh : Ω.LoanFresh ℓ_new) (hnotExtMut : ℓ_old ∉ ext.mutLoans)
    (hnotExtShr : ℓ_old ∉ ext.shrLoans) (hnotStatic : Ω.getStaticLoan? ℓ_old = none) :
    CountingWF ext (Ω.substLoan ℓ_new ℓ_old) := by
  have hpL := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hpA := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  let fn := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  have hloc_map : ∀ (g : SymVal → List LLBC.Loan) (gl : LocalSlot → List LLBC.Loan),
      (∀ v, g (v.substLoan ℓ_new ℓ_old) = (g v).map fn) →
      (∀ ty, gl (.dead ty) = []) → (∀ v, gl (.live v) = g v) →
      ((Ω.substLoan ℓ_new ℓ_old).locals.toList.flatMap (fun p => gl p.2)).Perm
        ((Ω.locals.toList.flatMap (fun p => gl p.2)).map fn) := by
    intro g gl hg hd hl
    refine (cntPerm_flatMap hpL _).trans ?_
    rw [List.flatMap_map, List.map_flatMap]
    induction Ω.locals.toList with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons]
      cases p.2 with
      | dead _ => simp [LocalSlot.substLoan, hd]; exact ih
      | live v => simp [LocalSlot.substLoan, hl, hg v]; exact List.Perm.append_left _ ih
  have han_map : ∀ (g : SymVal → List LLBC.Loan),
      (∀ v, g (v.substLoan ℓ_new ℓ_old) = (g v).map fn) →
      ((Ω.substLoan ℓ_new ℓ_old).anons.toList.flatMap (fun p => g p.2)).Perm
        ((Ω.anons.toList.flatMap (fun p => g p.2)).map fn) := by
    intro g hg
    refine (cntPerm_flatMap hpA _).trans ?_
    rw [List.flatMap_map, List.map_flatMap]
    induction Ω.anons.toList with
    | nil => simp
    | cons p ps ih => simp only [List.flatMap_cons, hg p.2]; exact List.Perm.append_left _ ih
  have habs_map : ∀ (ga : RegionAbs → List LLBC.Loan) (ge : AbsProjEntry → List LLBC.Loan),
      (∀ A : RegionAbs, ga A = A.entries.flatMap ge) →
      (∀ e, ge (e.substLoan ℓ_new ℓ_old) = (ge e).map fn) →
      ((Ω.substLoan ℓ_new ℓ_old).abs.flatMap ga) = (Ω.abs.flatMap ga).map fn := by
    intro ga ge hga hge
    simp only [SymState.substLoan, List.flatMap_map, List.map_flatMap]
    congr 1; funext A
    rw [hga (RegionAbs.substLoan ℓ_new ℓ_old A), hga A, RegionAbs.substLoan]
    dsimp only; rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext e; exact hge e
  have hML_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allMutLoans.count ℓ =
      if ℓ = ℓ_new then Ω.allMutLoans.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allMutLoans.count ℓ := fun ℓ => by
    have hz : Ω.allMutLoans.count ℓ_new = 0 :=
      List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ_new).mp hfresh.not_containsLoanMut)
    have hp : (Ω.substLoan ℓ_new ℓ_old).allMutLoans.Perm (Ω.allMutLoans.map fn) := by
      simp only [SymState.allMutLoans, List.map_append]
      refine List.Perm.append (List.Perm.append (hloc_map mutLoansInVal LocalSlot.mutLoans
        (fun v => (cntSubstLoan_val_counts ℓ_new ℓ_old v).1) (fun _ => rfl) (fun _ => rfl))
        (han_map mutLoansInVal (fun v => (cntSubstLoan_val_counts ℓ_new ℓ_old v).1))) ?_
      rw [habs_map mutLoansInAbs mutLoansInAbsEntry (fun _ => rfl) (fun e => by
        cases e <;> simp [fn, AbsProjEntry.substLoan, mutLoansInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).1])]
    rw [hp.count_eq ℓ]; exact cntCount_map_subst ℓ_new ℓ_old ℓ Ω.allMutLoans hz
  have hMB_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allMutBorrows.count ℓ =
      if ℓ = ℓ_new then Ω.allMutBorrows.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allMutBorrows.count ℓ := fun ℓ => by
    have hz : Ω.allMutBorrows.count ℓ_new = 0 :=
      List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ_new).mp hfresh.not_containsBorrowMut)
    have hp : (Ω.substLoan ℓ_new ℓ_old).allMutBorrows.Perm (Ω.allMutBorrows.map fn) := by
      simp only [SymState.allMutBorrows, List.map_append]
      refine List.Perm.append (List.Perm.append (hloc_map mutBorrowsInVal LocalSlot.mutBorrows
        (fun v => (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.1) (fun _ => rfl) (fun _ => rfl))
        (han_map mutBorrowsInVal (fun v => (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.1))) ?_
      rw [habs_map mutBorrowsInAbs mutBorrowsInAbsEntry (fun _ => rfl) (fun e => by
        cases e <;> simp [fn, AbsProjEntry.substLoan, mutBorrowsInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).2.1])]
    rw [hp.count_eq ℓ]; exact cntCount_map_subst ℓ_new ℓ_old ℓ Ω.allMutBorrows hz
  have hSL_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allShrLoans.count ℓ =
      if ℓ = ℓ_new then Ω.allShrLoans.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allShrLoans.count ℓ := fun ℓ => by
    have hz : Ω.allShrLoans.count ℓ_new = 0 :=
      List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω ℓ_new).mp hfresh.not_containsLoanShr)
    have hst_new : (Ω.staticLoans.toList.map Prod.fst).count ℓ_new = 0 := by
      apply List.count_eq_zero.mpr; intro hm
      obtain ⟨⟨k, ty⟩, hkm, rfl⟩ := List.mem_map.mp hm
      have hst := (Ω.getStaticLoan?_eq_some_iff_mem_toList k ty).mpr hkm
      exact hfresh (Or.inr (Or.inr (Or.inl (by simp [hst]))))
    have hst_old : (Ω.staticLoans.toList.map Prod.fst).count ℓ_old = 0 := by
      apply List.count_eq_zero.mpr; intro hm
      obtain ⟨⟨k, ty⟩, hkm, rfl⟩ := List.mem_map.mp hm
      have hst := (Ω.getStaticLoan?_eq_some_iff_mem_toList k ty).mpr hkm
      rw [hnotStatic] at hst; cases hst
    have h1 := (hloc_map shrLoansInVal LocalSlot.shrLoans
      (fun v => (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.1) (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
    have h2 := (han_map shrLoansInVal (fun v => (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.1)).count_eq ℓ
    have h3 := habs_map shrLoansInAbs shrLoansInAbsEntry (fun _ => rfl) (fun e => by
      cases e <;> simp [fn, AbsProjEntry.substLoan, shrLoansInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).2.2.1])
    rw [count_allShrLoans_eq] at hz
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have h1c := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.locals.toList.flatMap fun p => p.2.shrLoans) (by omega)
    have h2c := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2) (by omega)
    have h3c := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.abs.flatMap shrLoansInAbs) (by omega)
    change _ + _ + (Ω.staticLoans.toList.map Prod.fst).count ℓ + ((Ω.substLoan ℓ_new ℓ_old).abs.flatMap shrLoansInAbs).count ℓ = _
    rw [h1, h2, h3, h1c, h2c, h3c]
    by_cases hn : ℓ = ℓ_new
    · subst hn; simp only [↓reduceIte] at h1c h2c h3c ⊢; rw [hst_new, hst_old]
    · by_cases ho : ℓ = ℓ_old
      · subst ho; simp only [hn, ↓reduceIte] at h1c h2c h3c ⊢; rw [hst_old]
      · simp only [hn, ho, ↓reduceIte] at h1c h2c h3c ⊢; rw [count_allShrLoans_eq Ω ℓ]
  have hSRB_loc_an :
      ((Ω.substLoan ℓ_new ℓ_old).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).Perm
        ((Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).map fn) ∧
      ((Ω.substLoan ℓ_new ℓ_old).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).Perm
        ((Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).map fn) :=
    ⟨hloc_map (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) (fun s => s.shrBorrows ++ s.resBorrows)
      (fun v => by simp [fn, List.map_append, (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.1, (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.2.1])
      (fun _ => rfl) (fun _ => rfl),
     han_map (fun v => shrBorrowsInVal v ++ resBorrowsInVal v)
      (fun v => by simp [fn, List.map_append, (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.1, (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.2.1])⟩
  have hSRB_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allShrResBorrows.count ℓ =
      if ℓ = ℓ_new then Ω.allShrResBorrows.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allShrResBorrows.count ℓ := fun ℓ => by
    have hz : Ω.allShrResBorrows.count ℓ_new = 0 :=
      List.count_eq_zero.mpr (mt (mem_allShrResBorrows_iff_containsBorrowShrRes Ω ℓ_new).mp hfresh.not_containsBorrowShrRes)
    have hsplit : ∀ (ℓ' : LLBC.Loan) (As : List RegionAbs),
        (As.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A)).count ℓ' =
        (As.flatMap shrBorrowsInAbs).count ℓ' + (As.flatMap resBorrowsInAbs).count ℓ' := by
      intro ℓ' As; induction As with
      | nil => simp
      | cons A rest ih => simp only [List.flatMap_cons, List.count_append, ih]; omega
    have h1 := hSRB_loc_an.1.count_eq ℓ
    have h2 := hSRB_loc_an.2.count_eq ℓ
    have h3a := habs_map shrBorrowsInAbs shrBorrowsInAbsEntry (fun _ => rfl) (fun e => by
      cases e <;> simp [fn, AbsProjEntry.substLoan, shrBorrowsInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).2.2.2.1])
    have h3b := habs_map resBorrowsInAbs resBorrowsInAbsEntry (fun _ => rfl) (fun e => by
      cases e <;> simp [fn, AbsProjEntry.substLoan, resBorrowsInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).2.2.2.2.1])
    have hsplit_new := hsplit ℓ_new Ω.abs
    rw [count_allShrResBorrows_eq, hsplit_new] at hz
    rw [count_allShrResBorrows_eq (Ω.substLoan ℓ_new ℓ_old) ℓ, count_allShrResBorrows_eq Ω ℓ_old,
      count_allShrResBorrows_eq Ω ℓ, hsplit ℓ (Ω.substLoan ℓ_new ℓ_old).abs, hsplit ℓ_old Ω.abs, hsplit ℓ Ω.abs]
    have h1c := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.locals.toList.flatMap fun p => p.2.shrBorrows ++ p.2.resBorrows) (by omega)
    have h2c := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2) (by omega)
    have h3ac := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.abs.flatMap shrBorrowsInAbs) (by omega)
    have h3bc := cntCount_map_subst ℓ_new ℓ_old ℓ (Ω.abs.flatMap resBorrowsInAbs) (by omega)
    change _ + _ + (((Ω.substLoan ℓ_new ℓ_old).abs.flatMap shrBorrowsInAbs).count ℓ +
      ((Ω.substLoan ℓ_new ℓ_old).abs.flatMap resBorrowsInAbs).count ℓ) = _
    rw [h1, h2, h3a, h3b, h1c, h2c, h3ac, h3bc]
    by_cases hn : ℓ = ℓ_new
    · subst hn; by_cases ho : ℓ = ℓ_old
      · subst ho; simp
      · simp
    · by_cases ho : ℓ = ℓ_old
      · subst ho; simp [hn]
      · simp [hn, ho]
  have hnotExtNewMut : ℓ_new ∉ ext.mutLoans := hc.mutCons.loanFresh_not_mem_extLoans hfresh
  have hnotExtNewShr : ℓ_new ∉ ext.shrLoans := cntLoanFresh_not_mem_extShr hc hfresh
  have hA_srb_eq : ∀ (A : RegionAbs), A ∈ Ω.abs → ∀ ℓ ∈ ext.shrLoans,
      (shrBorrowsInAbs (A.substLoan ℓ_new ℓ_old) ++ resBorrowsInAbs (A.substLoan ℓ_new ℓ_old)).count ℓ =
      (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun A hA ℓ hl => by
    have hneN : ℓ ≠ ℓ_new := fun he => hnotExtNewShr (he ▸ hl)
    have hneO : ℓ ≠ ℓ_old := fun he => hnotExtShr (he ▸ hl)
    have hnc : A.containsBorrowShrRes ℓ_new = false := by
      cases hcA : A.containsBorrowShrRes ℓ_new with
      | false => rfl
      | true => exact absurd (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hcA⟩))) hfresh
    have hcnt0 : (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ_new = 0 :=
      List.count_eq_zero.mpr fun hm => by
        have h1 : 1 ≤ (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ_new := List.count_pos_iff.mpr hm
        rw [← cntRegionAbs_containsBorrowShrRes_iff, hnc] at h1; cases h1
    simp only [List.count_append] at hcnt0 ⊢
    have hmapS : shrBorrowsInAbs (A.substLoan ℓ_new ℓ_old) = (shrBorrowsInAbs A).map fn := by
      simp only [shrBorrowsInAbs, RegionAbs.substLoan, List.flatMap_map, List.map_flatMap]
      congr 1; funext e; cases e <;> simp [fn, AbsProjEntry.substLoan, shrBorrowsInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).2.2.2.1]
    have hmapR : resBorrowsInAbs (A.substLoan ℓ_new ℓ_old) = (resBorrowsInAbs A).map fn := by
      simp only [resBorrowsInAbs, RegionAbs.substLoan, List.flatMap_map, List.map_flatMap]
      congr 1; funext e; cases e <;> simp [fn, AbsProjEntry.substLoan, resBorrowsInAbsEntry, (cntSubstLoan_val_counts ℓ_new ℓ_old _).2.2.2.2.1]
    rw [hmapS, hmapR, cntCount_map_subst ℓ_new ℓ_old ℓ _ (by omega), cntCount_map_subst ℓ_new ℓ_old ℓ _ (by omega)]
    simp [hneN, hneO]
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            rw [← mem_allMutLoans_iff_containsLoanMut, ← List.count_pos_iff, hML_eq ℓ] at hm
            by_cases hn : ℓ = ℓ_new
            · subst hn; exact hnotExtNewShr hl
            · by_cases ho : ℓ = ℓ_old
              · subst ho; exact hnotExtShr hl
              · simp only [hn, ho, ↓reduceIte] at hm
                apply hc.shrBacked.extShrDisjMut ℓ hl
                rw [← mem_allMutLoans_iff_containsLoanMut, ← List.count_pos_iff]; exact hm
          extShrDisjShr := fun ℓ hl hs => by
            rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff, hSL_eq ℓ] at hs
            by_cases hn : ℓ = ℓ_new
            · subst hn; exact hnotExtNewShr hl
            · by_cases ho : ℓ = ℓ_old
              · subst ho; exact hnotExtShr hl
              · simp only [hn, ho, ↓reduceIte] at hs
                apply hc.shrBacked.extShrDisjShr ℓ hl
                rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff]; exact hs
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
            refine ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, ?_⟩
            rw [cntRegionAbs_containsBorrowShrRes_iff, hA_srb_eq A hA ℓ hl, ← cntRegionAbs_containsBorrowShrRes_iff]
            exact hcA
          extShrNotOutside := fun ℓ hl => by
            have hneN : ℓ ≠ ℓ_new := fun he => hnotExtNewShr (he ▸ hl)
            have hneO : ℓ ≠ ℓ_old := fun he => hnotExtShr (he ▸ hl)
            have hloc_nz : (Ω.locals.toList.flatMap fun p => p.2.shrBorrows ++ p.2.resBorrows).count ℓ_new = 0 :=
              List.count_eq_zero.mpr (by
                intro hm; rw [List.mem_flatMap] at hm; rcases hm with ⟨⟨x, s⟩, hm, hmem⟩
                cases s with
                | dead _ => simp [LocalSlot.shrBorrows, LocalSlot.resBorrows] at hmem
                | live v =>
                  exact hfresh (SymState.containsLoan_of_containsBorrowShrRes (Or.inl ⟨x, v,
                    (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm,
                    by simpa [LocalSlot.shrBorrows, LocalSlot.resBorrows, List.mem_append, mem_shrOrResBorrowsInVal_iff] using hmem⟩)))
            have han_nz : (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ_new = 0 :=
              List.count_eq_zero.mpr (by
                intro hm; rw [List.mem_flatMap] at hm; rcases hm with ⟨⟨u, v⟩, hu, hmem⟩
                exact hfresh (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inl ⟨u, v,
                  (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu,
                  by simpa [List.mem_append, mem_shrOrResBorrowsInVal_iff] using hmem⟩))))
            have hloc0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
            have han0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
            have hloc' : ((Ω.substLoan ℓ_new ℓ_old).locals.toList.flatMap fun p => p.2.shrBorrows ++ p.2.resBorrows).count ℓ = 0 := by
              rw [hSRB_loc_an.1.count_eq ℓ, cntCount_map_subst ℓ_new ℓ_old ℓ _ hloc_nz]; simp [hneN, hneO, hloc0]
            have han' : ((Ω.substLoan ℓ_new ℓ_old).anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ = 0 := by
              rw [hSRB_loc_an.2.count_eq ℓ, cntCount_map_subst ℓ_new ℓ_old ℓ _ han_nz]; simp [hneN, hneO, han0]
            refine ⟨(cntLocalShrResCount_eq_zero_iff _ ℓ).mp hloc',
                    (cntAnonShrResCount_eq_zero_iff _ ℓ).mp han', ?_⟩
            rintro ⟨B, hB, hcan, hcB⟩
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
            rw [cntRegionAbs_containsBorrowShrRes_iff, hA_srb_eq A hA ℓ hl, ← cntRegionAbs_containsBorrowShrRes_iff] at hcB
            exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, hA, hcan, hcB⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
            rw [hSRB_eq ℓ] at hpos; rw [hSL_eq ℓ]
            by_cases hn : ℓ = ℓ_new
            · subst hn; simp only [↓reduceIte] at hpos ⊢
              have hSΩ := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ_old hpos
              have hcEO : ext.shrLoans.count ℓ_old = 0 := List.count_eq_zero.mpr hnotExtShr
              have hcEN : ext.shrLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExtNewShr
              omega
            · by_cases ho : ℓ = ℓ_old
              · subst ho; simp [hn] at hpos
              · simp only [hn, ho, ↓reduceIte] at hpos ⊢
                exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            rw [← mem_allMutLoans_iff_containsLoanMut, ← List.count_pos_iff, hML_eq ℓ] at hm
            by_cases hn : ℓ = ℓ_new
            · subst hn; exact hnotExtNewMut hl
            · by_cases ho : ℓ = ℓ_old
              · subst ho; exact hnotExtMut hl
              · simp only [hn, ho, ↓reduceIte] at hm
                apply hc.mutCons.extDisjMut ℓ hl
                rw [← mem_allMutLoans_iff_containsLoanMut, ← List.count_pos_iff]; exact hm
          extDisjShr := fun ℓ hl hs => by
            rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff, hSL_eq ℓ] at hs
            by_cases hn : ℓ = ℓ_new
            · subst hn; exact hnotExtNewMut hl
            · by_cases ho : ℓ = ℓ_old
              · subst ho; exact hnotExtMut hl
              · simp only [hn, ho, ↓reduceIte] at hs
                apply hc.mutCons.extDisjShr ℓ hl
                rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff]; exact hs
          countEq := fun ℓ => by
            dsimp only [mutBorrowCount, mutLoanCount]
            rw [hMB_eq ℓ, hML_eq ℓ]
            by_cases hn : ℓ = ℓ_new
            · subst hn
              have he1 := hc.mutCons.countEq ℓ_old
              dsimp only [mutBorrowCount, mutLoanCount] at he1
              have hcEN : ext.mutLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExtNewMut
              have hcEO : ext.mutLoans.count ℓ_old = 0 := List.count_eq_zero.mpr hnotExtMut
              simp only [↓reduceIte]; omega
            · by_cases ho : ℓ = ℓ_old
              · subst ho
                have hcEO : ext.mutLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExtMut
                simp [hn, hcEO]
              · simp only [hn, ho, ↓reduceIte]; exact hc.mutCons.countEq ℓ
          loanCountLe := fun ℓ => by
            dsimp only [mutLoanCount]
            rw [hML_eq ℓ]
            by_cases hn : ℓ = ℓ_new
            · subst hn
              have hle := hc.mutCons.loanCountLe ℓ_old
              dsimp only [mutLoanCount] at hle
              have hcEN : ext.mutLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExtNewMut
              simp only [↓reduceIte]; omega
            · by_cases ho : ℓ = ℓ_old
              · subst ho
                have hcEO : ext.mutLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExtMut
                simp [hn, hcEO]
              · simp only [hn, ho, ↓reduceIte]; exact hc.mutCons.loanCountLe ℓ }
      projCov :=
        { maskWF := fun B hB e he => by
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            have hm := hc.projCov.maskWF A hA e₀ he₀
            cases e₀ <;> simp [AbsProjEntry.substLoan, AbsEntryMaskWF] at hm ⊢ <;> exact hm
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have habsL : projLoanRegionCount (Ω.substLoan ℓ_new ℓ_old) p.1 p.2 = projLoanRegionCount Ω p.1 p.2 := by
              dsimp only [projLoanRegionCount, SymState.substLoan, RegionAbs.substLoan, RegionAbs.countProjLoanRegion]
              rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro A _
              dsimp only [Function.comp_def, RegionAbs.substLoan, RegionAbs.countProjLoanRegion]
              rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro e _; cases e <;> rfl
            rw [habsL]; exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨A, hA, hcan, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
            exact ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, τ, R,
              List.mem_map.mpr ⟨.projBorrows p.1 τ R, he, rfl⟩, hpR⟩
          conservation := fun σ ρ hne => by
            have hloc : ((Ω.substLoan ℓ_new ℓ_old).locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
                (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
              dsimp only [SymState.substLoan]
              rw [cntPerm_sum_map hpL _, List.map_map]
              apply congrArg List.sum; apply List.map_congr_left; rintro ⟨x, s⟩ _
              cases s with
              | dead _ => rfl
              | live v => exact (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.2.2 σ ρ
            have han : ((Ω.substLoan ℓ_new ℓ_old).anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
                (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
              dsimp only [SymState.substLoan]
              rw [cntPerm_sum_map hpA _, List.map_map]
              apply congrArg List.sum; apply List.map_congr_left; rintro ⟨u, v⟩ _
              exact (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.2.2 σ ρ
            have habsL : projLoanRegionCount (Ω.substLoan ℓ_new ℓ_old) σ ρ = projLoanRegionCount Ω σ ρ := by
              dsimp only [projLoanRegionCount, SymState.substLoan, RegionAbs.substLoan, RegionAbs.countProjLoanRegion]
              rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro A _
              dsimp only [Function.comp_def, RegionAbs.substLoan, RegionAbs.countProjLoanRegion]
              rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro e _; cases e <;> rfl
            have habsB : ((Ω.substLoan ℓ_new ℓ_old).abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
                (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
              dsimp only [SymState.substLoan, RegionAbs.substLoan, RegionAbs.countProjBorrowRegion]
              rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro A _
              dsimp only [Function.comp_def, RegionAbs.substLoan, RegionAbs.countProjBorrowRegion]
              rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro e _; cases e with
              | borrowMut _ v | loanShr _ v => exact (cntSubstLoan_val_counts ℓ_new ℓ_old v).2.2.2.2.2 σ ρ
              | _ => rfl
            have hpb : projBorrowRegionCount (Ω.substLoan ℓ_new ℓ_old) σ ρ = projBorrowRegionCount Ω σ ρ := by
              dsimp only [projBorrowRegionCount]; rw [hloc, han, habsB]
            dsimp only [ProjRegionConservation]
            rw [habsL, hpb]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

private theorem cntSubstSymB_val_counts (σ_new σ_old : SymId) (v : SymVal) :
    mutLoansInVal (v.substSymB σ_new σ_old) = mutLoansInVal v ∧
    mutBorrowsInVal (v.substSymB σ_new σ_old) = mutBorrowsInVal v ∧
    shrLoansInVal (v.substSymB σ_new σ_old) = shrLoansInVal v ∧
    shrBorrowsInVal (v.substSymB σ_new σ_old) = shrBorrowsInVal v ∧
    resBorrowsInVal (v.substSymB σ_new σ_old) = resBorrowsInVal v ∧
    (∀ σ ρ, (v.substSymB σ_new σ_old).countSymBRegion σ ρ =
      if σ = σ_new then
        (if σ_new = σ_old then v.countSymBRegion σ_old ρ else v.countSymBRegion σ_new ρ + v.countSymBRegion σ_old ρ)
      else if σ = σ_old then 0
      else v.countSymBRegion σ ρ) := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [SymVal.substSymB, SymVal.countSymBRegion]
  | symB σ₀ ty₀ =>
    refine ⟨by simp only [SymVal.substSymB]; split <;> simp [mutLoansInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [mutBorrowsInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [shrLoansInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [shrBorrowsInVal, collectInVal],
            by simp only [SymVal.substSymB]; split <;> simp [resBorrowsInVal, collectInVal], fun σ ρ => ?_⟩
    simp only [SymVal.substSymB]; rw [SymVal.countSymBRegion.eq_def]
    by_cases h0 : σ₀ = σ_old <;> by_cases h1 : σ = σ_new <;> by_cases h2 : σ = σ_old <;>
      by_cases h3 : σ_new = σ_old <;> by_cases h4 : σ₀ = σ_new <;> by_cases h5 : σ₀ = σ <;>
      cases hρ : ρ == .erased <;> cases hτ : ty₀.containsRegion ρ <;>
      simp_all [SymVal.countSymBRegion, Ne.symm]
  | box inner ih | borrowMut _ inner ih | loanShr _ inner ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
    · simp [SymVal.substSymB, mutLoansInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h1]
    · simp [SymVal.substSymB, mutBorrowsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h2]
    · simp [SymVal.substSymB, shrLoansInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h3]
    · simp [SymVal.substSymB, shrBorrowsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h4]
    · simp [SymVal.substSymB, resBorrowsInVal, collectInVal_box, collectInVal_borrowMut, collectInVal_loanShr, h5]
    · simp only [SymVal.substSymB]
      conv => lhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only
      rw [h6 σ ρ]
      by_cases h1' : σ = σ_new <;> simp only [h1', ↓reduceIte]
      · by_cases h2' : σ_new = σ_old <;> simp only [h2', ↓reduceIte]
        · conv => rhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only
        · conv => rhs; lhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only
          conv => rhs; rhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only
      · by_cases h3' : σ = σ_old <;> simp only [h3', ↓reduceIte]
        · conv => rhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hfl : ∀ (g : SymVal → List Nat), (∀ f ∈ fs, g (f.substSymB σ_new σ_old) = g f) →
        (fs.map (·.substSymB σ_new σ_old)).flatMap g = fs.flatMap g := by
      intro g hg; rw [List.flatMap_map]; clear ih; induction fs with
      | nil => rfl
      | cons f rest ihr => simp [hg f (.head _), ihr (fun y hy => hg y (.tail _ hy))]
    have hsum : ∀ σ ρ,
        (fs.map (fun f => (f.substSymB σ_new σ_old).countSymBRegion σ ρ)).sum =
        if σ = σ_new then
          (if σ_new = σ_old then (fs.map (SymVal.countSymBRegion σ_old ρ)).sum
           else (fs.map (SymVal.countSymBRegion σ_new ρ)).sum + (fs.map (SymVal.countSymBRegion σ_old ρ)).sum)
        else if σ = σ_old then 0
        else (fs.map (SymVal.countSymBRegion σ ρ)).sum := by
      intro σ ρ
      have hih : ∀ f ∈ fs, (f.substSymB σ_new σ_old).countSymBRegion σ ρ =
          if σ = σ_new then
            (if σ_new = σ_old then f.countSymBRegion σ_old ρ else f.countSymBRegion σ_new ρ + f.countSymBRegion σ_old ρ)
          else if σ = σ_old then 0 else f.countSymBRegion σ ρ := fun f hf => (ih f hf).2.2.2.2.2 σ ρ
      clear ih hfl
      induction fs with
      | nil => simp
      | cons f rest ihr =>
        simp only [List.map_cons, List.sum_cons, hih f (.head _), ihr (fun y hy => hih y (.tail _ hy))]
        split <;> try split <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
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
    · simp only [SymVal.substSymB]
      conv => lhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only
      simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def, hsum σ ρ]
      by_cases h1' : σ = σ_new <;> simp only [h1', ↓reduceIte]
      · by_cases h2' : σ_new = σ_old <;> simp only [h2', ↓reduceIte]
        · conv => rhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
        · conv => rhs; lhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
          conv => rhs; rhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      · by_cases h3' : σ = σ_old <;> simp only [h3', ↓reduceIte]
        · conv => rhs; rw [SymVal.countSymBRegion.eq_def]; dsimp only; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

theorem CountingWF.substSymB {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {σ_new σ_old : SymId} (hfresh : Ω.SymFresh σ_new)
    (hnotExtProj : ∀ ρ, (σ_old, ρ) ∉ ext.projs) :
    CountingWF ext (Ω.substSymB σ_new σ_old) := by
  have hpL := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old)
  have hpA := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old)
  have hloc_eq : ∀ (g : SymVal → List LLBC.Loan),
      (∀ v, g (v.substSymB σ_new σ_old) = g v) →
      ∀ (gl : LocalSlot → List LLBC.Loan), (∀ ty, gl (.dead ty) = []) → (∀ v, gl (.live v) = g v) →
      ((Ω.substSymB σ_new σ_old).locals.toList.flatMap (fun p => gl p.2)).Perm
        (Ω.locals.toList.flatMap (fun p => gl p.2)) := by
    intro g hg gl hd hl
    refine (cntPerm_flatMap hpL _).trans ?_
    rw [List.flatMap_map]
    have heq : (fun p : LocalId × LocalSlot => gl (p.2.substSymB σ_new σ_old)) = (fun p => gl p.2) := by
      funext ⟨x, s⟩; cases s with | dead ty => simp [LocalSlot.substSymB, hd] | live v => simp [LocalSlot.substSymB, hl, hg v]
    rw [heq]
  have han_eq : ∀ (g : SymVal → List LLBC.Loan),
      (∀ v, g (v.substSymB σ_new σ_old) = g v) →
      ((Ω.substSymB σ_new σ_old).anons.toList.flatMap (fun p => g p.2)).Perm
        (Ω.anons.toList.flatMap (fun p => g p.2)) := by
    intro g hg
    refine (cntPerm_flatMap hpA _).trans ?_
    rw [List.flatMap_map]
    have heq : (fun p : LLBC.Unnamed × SymVal => g (p.2.substSymB σ_new σ_old)) = (fun p => g p.2) := by
      funext ⟨u, v⟩; exact hg v
    rw [heq]
  have habs_eq : ∀ (ge : AbsProjEntry → List LLBC.Loan),
      (∀ e, ge (e.substSymB σ_new σ_old) = ge e) →
      ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap ge)) =
        (Ω.abs.flatMap (fun A => A.entries.flatMap ge)) := by
    intro ge hge
    simp only [SymState.substSymB, List.flatMap_map, RegionAbs.substSymB]
    congr 1; funext A; congr 1; funext e; exact hge e
  have hSL : ∀ ℓ, (Ω.substSymB σ_new σ_old).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have h1 := (hloc_eq shrLoansInVal (fun v => (cntSubstSymB_val_counts σ_new σ_old v).2.2.1)
      LocalSlot.shrLoans (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
    have h2 := (han_eq shrLoansInVal (fun v => (cntSubstSymB_val_counts σ_new σ_old v).2.2.1)).count_eq ℓ
    have h3 := habs_eq shrLoansInAbsEntry (fun e => by
      cases e <;> simp [AbsProjEntry.substSymB, shrLoansInAbsEntry, (cntSubstSymB_val_counts σ_new σ_old _).2.2.1])
    change _ + _ + _ + ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry)).count ℓ = _
    rw [h1, h2, h3]; rfl
  have hML : ∀ ℓ, (Ω.substSymB σ_new σ_old).allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq]
    have h1 := (hloc_eq mutLoansInVal (fun v => (cntSubstSymB_val_counts σ_new σ_old v).1)
      LocalSlot.mutLoans (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
    have h2 := (han_eq mutLoansInVal (fun v => (cntSubstSymB_val_counts σ_new σ_old v).1)).count_eq ℓ
    have h3 := habs_eq mutLoansInAbsEntry (fun e => by
      cases e <;> simp [AbsProjEntry.substSymB, mutLoansInAbsEntry, (cntSubstSymB_val_counts σ_new σ_old _).1])
    change _ + _ + ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry)).count ℓ = _
    rw [h1, h2, h3]; rfl
  have hMB : ∀ ℓ, (Ω.substSymB σ_new σ_old).allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
    have h1 := (hloc_eq mutBorrowsInVal (fun v => (cntSubstSymB_val_counts σ_new σ_old v).2.1)
      LocalSlot.mutBorrows (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
    have h2 := (han_eq mutBorrowsInVal (fun v => (cntSubstSymB_val_counts σ_new σ_old v).2.1)).count_eq ℓ
    have h3 := habs_eq mutBorrowsInAbsEntry (fun e => by
      cases e <;> simp [AbsProjEntry.substSymB, mutBorrowsInAbsEntry, (cntSubstSymB_val_counts σ_new σ_old _).2.1])
    change _ + _ + ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry)).count ℓ = _
    rw [h1, h2, h3]; rfl
  have hSRB_loc_an :
      ((Ω.substSymB σ_new σ_old).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).Perm
        (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)) ∧
      ((Ω.substSymB σ_new σ_old).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).Perm
        (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)) :=
    ⟨hloc_eq (fun v => shrBorrowsInVal v ++ resBorrowsInVal v)
      (fun v => by simp [(cntSubstSymB_val_counts σ_new σ_old v).2.2.2.1, (cntSubstSymB_val_counts σ_new σ_old v).2.2.2.2.1])
      (fun s => s.shrBorrows ++ s.resBorrows) (fun _ => rfl) (fun _ => rfl),
     han_eq (fun v => shrBorrowsInVal v ++ resBorrowsInVal v)
      (fun v => by simp [(cntSubstSymB_val_counts σ_new σ_old v).2.2.2.1, (cntSubstSymB_val_counts σ_new σ_old v).2.2.2.2.1])⟩
  have hA_srb_eq : ∀ (A : RegionAbs) ℓ,
      (shrBorrowsInAbs (A.substSymB σ_new σ_old) ++ resBorrowsInAbs (A.substSymB σ_new σ_old)).count ℓ =
      (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun A ℓ => by
    simp only [shrBorrowsInAbs, resBorrowsInAbs, RegionAbs.substSymB, List.count_append]
    have hs : (A.entries.map (AbsProjEntry.substSymB σ_new σ_old)).flatMap shrBorrowsInAbsEntry =
        A.entries.flatMap shrBorrowsInAbsEntry := by
      rw [List.flatMap_map]; congr 1; funext e
      cases e <;> simp [AbsProjEntry.substSymB, shrBorrowsInAbsEntry, (cntSubstSymB_val_counts σ_new σ_old _).2.2.2.1]
    have hr : (A.entries.map (AbsProjEntry.substSymB σ_new σ_old)).flatMap resBorrowsInAbsEntry =
        A.entries.flatMap resBorrowsInAbsEntry := by
      rw [List.flatMap_map]; congr 1; funext e
      cases e <;> simp [AbsProjEntry.substSymB, resBorrowsInAbsEntry, (cntSubstSymB_val_counts σ_new σ_old _).2.2.2.2.1]
    rw [hs, hr]
  have hSRB : ∀ ℓ, (Ω.substSymB σ_new σ_old).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
    have h1 := hSRB_loc_an.1.count_eq ℓ
    have h2 := hSRB_loc_an.2.count_eq ℓ
    have h3 := habs_eq (fun e => shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e) (fun e => by
      cases e <;> simp [AbsProjEntry.substSymB, shrBorrowsInAbsEntry, resBorrowsInAbsEntry,
        (cntSubstSymB_val_counts σ_new σ_old _).2.2.2.1, (cntSubstSymB_val_counts σ_new σ_old _).2.2.2.2.1])
    have h4_entry : ∀ (es : List AbsProjEntry),
        (es.flatMap shrBorrowsInAbsEntry).count ℓ + (es.flatMap resBorrowsInAbsEntry).count ℓ =
        (es.flatMap fun e => shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).count ℓ := fun es => by
      induction es with
      | nil => simp
      | cons e es ihe => simp only [List.flatMap_cons, List.count_append] at *; omega
    have h4 : ∀ (As : List RegionAbs),
        (As.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A)).count ℓ =
        (As.flatMap (fun A => A.entries.flatMap (fun e => shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e))).count ℓ := by
      intro As; induction As with
      | nil => simp
      | cons A rest ih =>
        simp only [List.flatMap_cons, List.count_append, ih]
        have he := h4_entry A.entries
        dsimp only [shrBorrowsInAbs, resBorrowsInAbs]
        omega
    rw [h4, h4, h3, h1, h2]
  have hpl_eq : ∀ σ' ρ, projLoanRegionCount (Ω.substSymB σ_new σ_old) σ' ρ =
      if σ' = σ_new then (if σ_new = σ_old then projLoanRegionCount Ω σ_old ρ else projLoanRegionCount Ω σ_new ρ + projLoanRegionCount Ω σ_old ρ)
      else if σ' = σ_old then 0 else projLoanRegionCount Ω σ' ρ := fun σ' ρ => by
    dsimp only [projLoanRegionCount, SymState.substSymB]
    induction Ω.abs with
    | nil => simp
    | cons A As ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      suffices hA : (A.substSymB σ_new σ_old).countProjLoanRegion σ' ρ =
          if σ' = σ_new then (if σ_new = σ_old then A.countProjLoanRegion σ_old ρ
            else A.countProjLoanRegion σ_new ρ + A.countProjLoanRegion σ_old ρ)
          else if σ' = σ_old then 0 else A.countProjLoanRegion σ' ρ by
        rw [hA]; split <;> try split <;> omega
      dsimp only [RegionAbs.countProjLoanRegion, RegionAbs.substSymB]
      induction A.entries with
      | nil => simp
      | cons e es ihe =>
        simp only [List.map_cons, List.sum_cons, ihe]
        have he_eq : (e.substSymB σ_new σ_old).countProjLoanRegion σ' ρ =
            if σ' = σ_new then (if σ_new = σ_old then e.countProjLoanRegion σ_old ρ
              else e.countProjLoanRegion σ_new ρ + e.countProjLoanRegion σ_old ρ)
            else if σ' = σ_old then 0 else e.countProjLoanRegion σ' ρ := by
          cases e with
          | projLoans σ₀ _ regions =>
            simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjLoanRegion]
            by_cases hr : ρ ∈ regions <;> by_cases h0 : σ₀ = σ_old <;> by_cases h1 : σ' = σ_new <;>
              by_cases h2 : σ' = σ_old <;> by_cases h3 : σ_new = σ_old <;> simp [hr, h0, h1, h2, h3, Ne.symm]
          | symProj σ₀ _ regions il =>
            cases il <;> simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjLoanRegion]
            · split <;> try split <;> rfl
            · by_cases hr : ρ ∈ regions <;> by_cases h0 : σ₀ = σ_old <;> by_cases h1 : σ' = σ_new <;>
                by_cases h2 : σ' = σ_old <;> by_cases h3 : σ_new = σ_old <;> simp [hr, h0, h1, h2, h3, Ne.symm]
          | _ => simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjLoanRegion]; split <;> try split <;> rfl
        rw [he_eq]; split <;> try split <;> omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            rw [hML ℓ] at hm'
            exact hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hm'))
          extShrDisjShr := fun ℓ hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            rw [hSL ℓ] at hs'
            exact hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp hs'))
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
            refine ⟨A.substSymB σ_new σ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, ?_⟩
            rw [cntRegionAbs_containsBorrowShrRes_iff, hA_srb_eq A ℓ, ← cntRegionAbs_containsBorrowShrRes_iff]
            exact hcA
          extShrNotOutside := fun ℓ hl => by
            have hloc0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
            have han0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
            have hloc' : ((Ω.substSymB σ_new σ_old).locals.toList.flatMap fun p => p.2.shrBorrows ++ p.2.resBorrows).count ℓ = 0 := by
              rw [hSRB_loc_an.1.count_eq ℓ]; exact hloc0
            have han' : ((Ω.substSymB σ_new σ_old).anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ = 0 := by
              rw [hSRB_loc_an.2.count_eq ℓ]; exact han0
            refine ⟨(cntLocalShrResCount_eq_zero_iff _ ℓ).mp hloc',
                    (cntAnonShrResCount_eq_zero_iff _ ℓ).mp han', ?_⟩
            rintro ⟨B, hB, hcan, hcB⟩
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
            rw [cntRegionAbs_containsBorrowShrRes_iff, hA_srb_eq A ℓ, ← cntRegionAbs_containsBorrowShrRes_iff] at hcB
            exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, hA, hcan, hcB⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
            rw [hSL ℓ]; rw [hSRB ℓ] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            rw [hML ℓ] at hm'
            exact hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hm'))
          extDisjShr := fun ℓ hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            rw [hSL ℓ] at hs'
            exact hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp hs'))
          countEq := fun ℓ => by
            dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ, hML ℓ]; exact hc.mutCons.countEq ℓ
          loanCountLe := fun ℓ => by
            dsimp only [mutLoanCount]; rw [hML ℓ]; exact hc.mutCons.loanCountLe ℓ }
      projCov :=
        { maskWF := fun B hB e he => by
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
            have hm := hc.projCov.maskWF A hA e₀ he₀
            cases e₀ <;> simp [AbsProjEntry.substSymB, AbsEntryMaskWF] at hm ⊢ <;> exact hm
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have hneO : p.1 ≠ σ_old := fun he => hnotExtProj p.2 (he ▸ hp)
            have hneN : p.1 ≠ σ_new := by
              intro he; subst he
              obtain ⟨A, hA, _, τ, R, heA, _⟩ := hc.projCov.extProjInNonEndAbs p hp
              exact hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.projBorrows p.1 τ R, heA, by simp [AbsProjEntry.containsSym]⟩⟩))
            rw [hpl_eq p.1 p.2]; simp [hneN, hneO]
            exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            have hneO : p.1 ≠ σ_old := fun he => hnotExtProj p.2 (he ▸ hp)
            obtain ⟨A, hA, hcan, τ, R, heA, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
            refine ⟨A.substSymB σ_new σ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hcan, τ, R, ?_, hpR⟩
            refine List.mem_map.mpr ⟨.projBorrows p.1 τ R, heA, ?_⟩
            simp [AbsProjEntry.substSymB, hneO]
          conservation := fun σ ρ hne => by
            have hzL := projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ_new) ρ hfresh
            have hzB := projBorrowRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ_new) ρ hfresh
            have hloc_sum : ((Ω.locals.map (fun _ s => s.substSymB σ_new σ_old)).toList.map fun p => p.2.countSymBRegion σ ρ).sum =
                if σ = σ_new then (if σ_new = σ_old then (Ω.locals.toList.map fun p => p.2.countSymBRegion σ_old ρ).sum
                  else (Ω.locals.toList.map fun p => p.2.countSymBRegion σ_new ρ).sum + (Ω.locals.toList.map fun p => p.2.countSymBRegion σ_old ρ).sum)
                else if σ = σ_old then 0 else (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
              rw [cntPerm_sum_map hpL _, List.map_map]; dsimp only [Function.comp_def]
              induction Ω.locals.toList with
              | nil => simp
              | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons]; rw [ih]
                cases p.2 with
                | dead _ => simp only [LocalSlot.substSymB, LocalSlot.countSymBRegion]; split <;> try split <;> omega
                | live v =>
                  simp only [LocalSlot.substSymB, LocalSlot.countSymBRegion, (cntSubstSymB_val_counts σ_new σ_old v).2.2.2.2.2 σ ρ]
                  split <;> try split <;> omega
            have han_sum : ((Ω.anons.map (fun _ v => v.substSymB σ_new σ_old)).toList.map fun p => p.2.countSymBRegion σ ρ).sum =
                if σ = σ_new then (if σ_new = σ_old then (Ω.anons.toList.map fun p => p.2.countSymBRegion σ_old ρ).sum
                  else (Ω.anons.toList.map fun p => p.2.countSymBRegion σ_new ρ).sum + (Ω.anons.toList.map fun p => p.2.countSymBRegion σ_old ρ).sum)
                else if σ = σ_old then 0 else (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
              rw [cntPerm_sum_map hpA _, List.map_map]; dsimp only [Function.comp_def]
              induction Ω.anons.toList with
              | nil => simp
              | cons p ps ih =>
                simp only [List.map_cons, List.sum_cons, (cntSubstSymB_val_counts σ_new σ_old p.2).2.2.2.2.2 σ ρ]; rw [ih]
                split <;> try split <;> omega
            have habs_sum : (Ω.abs.map (fun A => (A.substSymB σ_new σ_old).countProjBorrowRegion σ ρ)).sum =
                if σ = σ_new then (if σ_new = σ_old then (Ω.abs.map (RegionAbs.countProjBorrowRegion σ_old ρ)).sum
                  else (Ω.abs.map (RegionAbs.countProjBorrowRegion σ_new ρ)).sum + (Ω.abs.map (RegionAbs.countProjBorrowRegion σ_old ρ)).sum)
                else if σ = σ_old then 0 else (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
              induction Ω.abs with
              | nil => simp
              | cons A As ih =>
                simp only [List.map_cons, List.sum_cons]; rw [ih]
                suffices hA : (A.substSymB σ_new σ_old).countProjBorrowRegion σ ρ =
                    if σ = σ_new then (if σ_new = σ_old then A.countProjBorrowRegion σ_old ρ
                      else A.countProjBorrowRegion σ_new ρ + A.countProjBorrowRegion σ_old ρ)
                    else if σ = σ_old then 0 else A.countProjBorrowRegion σ ρ by
                  rw [hA]; split <;> try split <;> omega
                dsimp only [RegionAbs.countProjBorrowRegion, RegionAbs.substSymB]; rw [List.map_map]; dsimp only [Function.comp_def]
                induction A.entries with
                | nil => simp
                | cons e es ihe =>
                  simp only [List.map_cons, List.sum_cons, ihe]
                  have he_eq : (e.substSymB σ_new σ_old).countProjBorrowRegion σ ρ =
                      if σ = σ_new then (if σ_new = σ_old then e.countProjBorrowRegion σ_old ρ
                        else e.countProjBorrowRegion σ_new ρ + e.countProjBorrowRegion σ_old ρ)
                      else if σ = σ_old then 0 else e.countProjBorrowRegion σ ρ := by
                    cases e with
                    | projBorrows σ₀ _ regions =>
                      simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjBorrowRegion]
                      by_cases hr : ρ ∈ regions <;> by_cases h0 : σ₀ = σ_old <;> by_cases h1 : σ = σ_new <;>
                        by_cases h2 : σ = σ_old <;> by_cases h3 : σ_new = σ_old <;> simp [hr, h0, h1, h2, h3, Ne.symm]
                    | symProj σ₀ _ regions il =>
                      cases il <;> simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjBorrowRegion]
                      · by_cases hr : ρ ∈ regions <;> by_cases h0 : σ₀ = σ_old <;> by_cases h1 : σ = σ_new <;>
                          by_cases h2 : σ = σ_old <;> by_cases h3 : σ_new = σ_old <;> simp [hr, h0, h1, h2, h3, Ne.symm]
                      · split <;> try split <;> rfl
                    | borrowMut _ v | loanShr _ v =>
                      simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjBorrowRegion]
                      exact (cntSubstSymB_val_counts σ_new σ_old v).2.2.2.2.2 σ ρ
                    | _ => simp only [AbsProjEntry.substSymB, AbsProjEntry.countProjBorrowRegion]; split <;> try split <;> rfl
                  rw [he_eq]; split <;> try split <;> omega
            have hpb : projBorrowRegionCount (Ω.substSymB σ_new σ_old) σ ρ =
                if σ = σ_new then (if σ_new = σ_old then projBorrowRegionCount Ω σ_old ρ
                  else projBorrowRegionCount Ω σ_new ρ + projBorrowRegionCount Ω σ_old ρ)
                else if σ = σ_old then 0 else projBorrowRegionCount Ω σ ρ := by
              dsimp only [projBorrowRegionCount, SymState.substSymB]
              rw [List.map_map]; dsimp only [Function.comp_def]
              rw [hloc_sum, han_sum, habs_sum]
              split <;> try split <;> omega
            dsimp only [ProjRegionConservation]
            rw [hpl_eq σ ρ, hpb]
            by_cases h1 : σ = σ_new
            · by_cases h2 : σ_new = σ_old
              · rw [h1, h2]; simp only [↓reduceIte]; exact hc.projCov.conservation σ_old ρ hne
              · have hnotN : (σ_new, ρ) ∉ ext.projs := by
                  intro hm; obtain ⟨A, hA, _, τ, R, heA, _⟩ := hc.projCov.extProjInNonEndAbs (σ_new, ρ) hm
                  exact hfresh (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.projBorrows σ_new τ R, heA, by simp [AbsProjEntry.containsSym]⟩⟩))
                have hc_old := hc.projCov.conservation σ_old ρ hne
                dsimp only [ProjRegionConservation] at hc_old
                have hcO : ext.projs.count (σ_old, ρ) = 0 := List.count_eq_zero.mpr (hnotExtProj ρ)
                rw [hcO, Nat.add_zero] at hc_old
                simp only [h1, ↓reduceIte, h2, hzL, hzB, Nat.zero_add, List.count_eq_zero.mpr hnotN]
                exact hc_old
            · by_cases h2 : σ = σ_old
              · subst h2; simp [h1, List.count_eq_zero.mpr (hnotExtProj ρ)]
              · simp [h1, h2]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

/-! ## Section 5: Kernel-Checked Sanity Canary -/

section CanaryExamples

private example :
    let i32 := SymTy.scalar (.Integer (.Signed .I32))
    let r0 := RegionVar.free 0
    let r1 := RegionVar.free 1
    let refTy := SymTy.ref r1 i32 .Mut
    let A₀ : RegionAbs :=
      { id := 100, regions := [r0], parents := [],
        entries := [.borrowMut 1 (.ignored refTy), .loanMut 2 refTy], canEnd := false }
    let A₁ : RegionAbs :=
      { id := 101, regions := [r1], parents := [100],
        entries := [.projLoans 1 refTy [r1], .loanShr 3 (.sym 2 i32)], canEnd := true }
    let Ω₀ : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live (.bot i32)))
          |>.insert 1 (.live (.borrowMut 2 (.symB 1 refTy)))
          |>.insert 2 (.live (.borrowShr 3 i32)),
        anons := ∅, staticLoans := ∅, abs := [A₀, A₁] }
    CountingWF { mutLoans := [1] } Ω₀ := by
  intro i32 r0 r1 refTy A₀ A₁ Ω₀
  have hloc_list : Ω₀.locals.toList.Perm
      [(0, .live (.bot i32)), (1, .live (.borrowMut 2 (.symB 1 refTy))), (2, .live (.borrowShr 3 i32))] := by
    apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup _)
    · decide
    · intro ⟨k, s⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      simp only [Ω₀, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases h2 : k = 2
      · subst h2; simp [eq_comm]
      · by_cases h1 : k = 1
        · subst h1; simp [Ne.symm h2, eq_comm]
        · by_cases h0 : k = 0
          · subst h0; simp [Ne.symm h1, Ne.symm h2, eq_comm]
          · simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, h0, h1, h2]
  refine
    { shrBacked :=
        { extShrNodup := .nil
          extShrDisjMut := fun _ h => by cases h
          extShrDisjShr := fun _ h => by cases h
          extShrInNonEndAbs := fun _ h => by cases h
          extShrNotOutside := fun _ h => by cases h
          backed := fun ℓ h => by
            rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hcA⟩
            · simp only [Ω₀, SymState.getLocal?, Std.ExtTreeMap.getElem?_insert] at hx
              split at hx
              · injection hx with hx'; cases hx'; simp [SymVal.containsBorrowShrRes] at hv; subst hv
                exact Or.inl (Or.inr (Or.inr (Or.inr ⟨A₁, by simp [Ω₀],
                  List.any_eq_true.mpr ⟨.loanShr 3 (.sym 2 i32), by simp [A₁], by simp [AbsProjEntry.containsLoanShr]⟩⟩)))
              · split at hx
                · injection hx with hx'; cases hx'; simp [SymVal.containsBorrowShrRes] at hv
                · split at hx
                  · injection hx with hx'; cases hx'; simp [SymVal.containsBorrowShrRes] at hv
                  · simp at hx
            · simp [Ω₀, SymState.getAnon?] at hu
            · simp only [Ω₀, List.mem_cons, List.not_mem_nil, or_false] at hA
              rcases hA with rfl | rfl <;> simp [A₀, A₁, RegionAbs.containsBorrowShrRes, AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] at hcA }
      mutCons :=
        { extNodup := by decide
          extDisjMut := fun ℓ hl hm => by
            simp only [List.mem_singleton] at hl; subst hl
            rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hcA⟩
            · simp only [Ω₀, SymState.getLocal?, Std.ExtTreeMap.getElem?_insert] at hx
              split at hx <;> try split at hx <;> try split at hx
              all_goals first | (injection hx with hx'; cases hx'; simp [SymVal.containsLoanMut] at hv) | simp at hx
            · simp [Ω₀, SymState.getAnon?] at hu
            · simp only [Ω₀, List.mem_cons, List.not_mem_nil, or_false] at hA
              rcases hA with rfl | rfl <;> simp [A₀, A₁, RegionAbs.containsLoanMut, AbsProjEntry.containsLoanMut, SymVal.containsLoanMut] at hcA
          extDisjShr := fun ℓ hl hs => by
            simp only [List.mem_singleton] at hl; subst hl
            rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hcA⟩
            · simp only [Ω₀, SymState.getLocal?, Std.ExtTreeMap.getElem?_insert] at hx
              split at hx <;> try split at hx <;> try split at hx
              all_goals first | (injection hx with hx'; cases hx'; simp [SymVal.containsLoanShr] at hv) | simp at hx
            · simp [Ω₀, SymState.getAnon?] at hu
            · simp [Ω₀, SymState.getStaticLoan?] at hst
            · simp only [Ω₀, List.mem_cons, List.not_mem_nil, or_false] at hA
              rcases hA with rfl | rfl <;> simp [A₀, A₁, RegionAbs.containsLoanShr, AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] at hcA
          countEq := fun ℓ => by
            dsimp only [mutBorrowCount, mutLoanCount]
            rw [SymState.count_allMutBorrows_eq, count_allMutLoans_eq]
            rw [(cntPerm_flatMap hloc_list (fun p => p.2.mutBorrows)).count_eq ℓ,
                (cntPerm_flatMap hloc_list (fun p => p.2.mutLoans)).count_eq ℓ]
            simp only [Ω₀, cntExtTreeMap_empty_toList, List.flatMap_nil, List.count_nil, Nat.add_zero,
              List.flatMap_cons, List.count_append, LocalSlot.mutBorrows, LocalSlot.mutLoans,
              cntMutBorrowsInVal_borrowMut, cntMutLoansInVal_borrowShr, mutBorrowsInVal, mutLoansInVal,
              collectInVal, mutBorrowsInAbs, mutLoansInAbs, mutBorrowsInAbsEntry, mutLoansInAbsEntry, A₀, A₁]
            by_cases h1 : ℓ = 1 <;> by_cases h2 : ℓ = 2 <;> simp [h1, h2, Ne.symm]
          loanCountLe := fun ℓ => by
            dsimp only [mutLoanCount]
            rw [count_allMutLoans_eq, (cntPerm_flatMap hloc_list (fun p => p.2.mutLoans)).count_eq ℓ]
            simp only [Ω₀, cntExtTreeMap_empty_toList, List.flatMap_nil, List.count_nil, Nat.add_zero,
              List.flatMap_cons, List.count_append, LocalSlot.mutLoans, cntMutLoansInVal_borrowShr,
              mutLoansInVal, collectInVal, collectInVal_borrowMut, mutLoansInAbs, mutLoansInAbsEntry, A₀, A₁]
            by_cases h1 : ℓ = 1 <;> by_cases h2 : ℓ = 2 <;> simp [h1, h2, Ne.symm] }
      projCov :=
        { maskWF := fun A hA e he => by
            simp only [Ω₀, List.mem_cons, List.not_mem_nil, or_false] at hA
            rcases hA with rfl | rfl
            · simp only [A₀, List.mem_cons] at he; rcases he with rfl | he <;> first | simp | (rcases he with rfl | he <;> first | simp | cases he)
            · simp only [A₁, List.mem_cons] at he; rcases he with rfl | he
              · simp [AbsEntryMaskWF, r1, refTy, SymTy.containsRegion, SymTy.allRegions]
              · rcases he with rfl | he <;> first | simp | cases he
          extProjNodup := .nil
          extProjNoErased := fun _ h => by cases h
          extProjDisjLoan := fun _ h => by cases h
          extProjInNonEndAbs := fun _ h => by cases h
          conservation := fun σ ρ hne => by
            dsimp only [ProjRegionConservation, projLoanRegionCount, projBorrowRegionCount]
            rw [cntPerm_sum_map hloc_list (fun p => p.2.countSymBRegion σ ρ)]
            simp only [Ω₀, cntExtTreeMap_empty_toList, List.map_nil, List.sum_nil, Nat.add_zero,
              List.map_cons, List.sum_cons, LocalSlot.countSymBRegion, RegionAbs.countProjLoanRegion,
              RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion, A₀, A₁]
            rw [SymVal.countSymBRegion.eq_def]
            simp only [SymVal.countSymBRegion, refTy, SymTy.containsRegion,
              SymTy.allRegions, r1, i32, List.contains_cons, List.contains_nil, Bool.or_false]
            by_cases hs : σ = 1 <;> by_cases hr : ρ = RegionVar.free 1 <;> simp [hs, hr, Ne.symm, hne] }
      extMutShrDisj := fun _ _ h => by cases h }

end CanaryExamples

end Aeneas.Sym
