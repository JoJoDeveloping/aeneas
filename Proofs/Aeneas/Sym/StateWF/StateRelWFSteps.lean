import Proofs.Aeneas.Sym.StateWF.StateRelWFCore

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

section StepPreservation

/-! ### 2.2 `PartialStateWF` Preservation Across All `StateRelStepRel` Constructors -/

theorem srelWF_mutLoansInVal_sym (σ : SymId) (ty : SymTy) : mutLoansInVal (.sym σ ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem srelWF_shrLoansInVal_sym (σ : SymId) (ty : SymTy) : shrLoansInVal (.sym σ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
theorem srelWF_mutBorrowsInVal_sym (σ : SymId) (ty : SymTy) : mutBorrowsInVal (.sym σ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
theorem srelWF_mutLoansInVal_symB (σ : SymId) (ty : SymTy) : mutLoansInVal (.symB σ ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem srelWF_shrLoansInVal_symB (σ : SymId) (ty : SymTy) : shrLoansInVal (.symB σ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
theorem srelWF_mutBorrowsInVal_symB (σ : SymId) (ty : SymTy) : mutBorrowsInVal (.symB σ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
private theorem srelWF_symsInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) : symsInVal (.borrowShr ℓ ty) = [] := by rw [symsInVal, collectInVal.eq_def]
private theorem srelWF_mutLoansInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) : mutLoansInVal (.borrowShr ℓ ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
private theorem srelWF_shrLoansInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) : shrLoansInVal (.borrowShr ℓ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
private theorem srelWF_mutBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) : mutBorrowsInVal (.borrowShr ℓ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]

private theorem srelWF_partialStateWF_updateAbsEntries_shrink {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {A : RegionAbs} {es' : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hWF : ∀ x ∈ es', AbsEntryWF krate x)
    (hsub : ∀ (P : AbsProjEntry → Bool) (g : AbsProjEntry → List Nat) (ℓ : Nat),
      (∀ x, ℓ ∈ g x ↔ P x = true) → ∀ x ∈ es', P x = true → ∃ y ∈ A.entries, P y = true)
    (hle : ∀ (g : AbsProjEntry → List Nat) (a : Nat), (es'.flatMap g).count a ≤ (A.entries.flatMap g).count a) :
    PartialStateWF krate (Ω.updateAbsEntries A.id es') := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? es' hA huniq
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAWF := hwf.absWF A hA_mem
  have hsub_entry : ∀ (P : AbsProjEntry → Bool) (g : AbsProjEntry → List Nat) (ℓ : Nat),
      (∀ x, ℓ ∈ g x ↔ P x = true) →
      (∃ B ∈ (Ω.updateAbsEntries A.id es').abs, B.entries.any P = true) →
      ∃ B ∈ Ω.abs, B.entries.any P = true := fun P g ℓ hiff ⟨B, hB, hBc⟩ => by
    rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
    · simp only [List.any_eq_true] at hBc; obtain ⟨x, hx, hPx⟩ := hBc
      obtain ⟨y, hy, hPy⟩ := hsub P g ℓ hiff x hx hPx
      exact ⟨A, hA_mem, List.any_eq_true.mpr ⟨y, hy, hPy⟩⟩
    · exact ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBc⟩
  have hle_abs : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      ((Ω.updateAbsEntries A.id es').abs.flatMap (fun B => B.entries.flatMap g)).count a ≤
      (Ω.abs.flatMap (fun B => B.entries.flatMap g)).count a := fun g a => by
    rw [(cntPerm_flatMap hpΩ' (fun B => B.entries.flatMap g)).count_eq a,
        (cntPerm_flatMap hpΩ (fun B => B.entries.flatMap g)).count_eq a]
    simp only [List.flatMap_cons, List.count_append]
    have hs := hle g a; omega
  exact srelWF_partialStateWF_of_abs_shrink hwf rfl rfl rfl
    (fun B hB => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · exact hAWF.withEntries hWF
      · exact hwf.absWF B (hpΩ.symm.subset (.tail _ hBrem)))
    (hwf.allUniqueAbs.updateAbsEntries A.id _) (hwf.parentsWF.updateAbsEntries A.id _)
    (fun ℓ => hsub_entry _ shrLoansInAbsEntry ℓ (mem_shrLoansInAbsEntry_iff ℓ))
    (fun ℓ => hsub_entry _ mutLoansInAbsEntry ℓ (mem_mutLoansInAbsEntry_iff ℓ))
    (fun ℓ => hsub_entry _ mutBorrowsInAbsEntry ℓ (mem_mutBorrowsInAbsEntry_iff ℓ))
    (hle_abs valSymsInAbsEntry) (hle_abs mutLoansInAbsEntry) (hle_abs shrLoansInAbsEntry) (hle_abs mutBorrowsInAbsEntry)

theorem PartialStateWF.stateRelStep {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {step : StateRelStep}
    (hwf : PartialStateWF krate Ω)
    (hstep : StateRelStepRel krate opaqueAdts Ω step Ω') :
    PartialStateWF krate Ω' := by
  cases hstep with
  | @valToSym Ω' h v σ ty hread hnoLB _ _ _ hfresh hwrite =>
    obtain ⟨hl1, hl2, hb1, _, _, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp _ hnoLB
    refine PartialStateWF_write?_hole hwf hread hwrite (ValWF.sym σ ty) (Or.inr rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro σ'; by_cases hEq : σ' = σ
      · subst hEq; right; exact ⟨srelWF_not_containsValSym_of_symFresh hfresh, by simp [srelWF_symsInVal_sym]⟩
      · left; simp [srelWF_symsInVal_sym, Ne.symm hEq]
    · intro ℓ; left; simp [hl1, srelWF_mutLoansInVal_sym]
    · intro ℓ; left; simp [hl2, srelWF_shrLoansInVal_sym]
    · intro ℓ; left; simp [hb1, srelWF_mutBorrowsInVal_sym]
    · intro ℓ hc; simp [SymVal.containsLoanShr] at hc
    · intro ℓ hc; simp [SymVal.containsLoanMut, SymVal.containsBorrowMut] at hc
    · intro ℓ hc; simp [SymVal.containsBorrowRes] at hc
  | @valToSymB Ω_mid h v σ ty aid regions As hread _ _ hnoLoans _ _ _ hbor _ _ hnoEr _ hfreshSym hfreshAbs htoAbs hwrite =>
    have hvWF := PartialStateWF_read?_hole hwf hread
    have hAsWF := ToAbs.absWF htoAbs hvWF
    have hl_v := (SymVal.hasLoans_false_iff v).mp (by simpa [SymVal.hasNoLoans] using hnoLoans)
    have hcnts := ToAbs.counts htoAbs
    let A_new : RegionAbs :=
      { id := aid, regions, entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    have hAWF : AbsWF krate A_new := ⟨hnoEr, .nil, fun e he => by
      rcases List.mem_append.mp he with he1 | he2
      · obtain ⟨B, hB, heB⟩ := List.mem_flatMap.mp he1; exact (hAsWF B hB).entriesWF e heB
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp he2; exact hbor⟩
    have hs_A : ∀ σ', (valSymsInAbs A_new).count σ' ≤ (symsInVal v).count σ' := fun σ' => by
      simp only [A_new, valSymsInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
      have h0 : (ty.projRegions.flatMap (fun r => valSymsInAbsEntry (.projLoans σ ty [r]))).count σ' = 0 := by
        simp [valSymsInAbsEntry, srelWF_flatMap_const_nil]
      rw [h0, Nat.add_zero, srelWF_flatMap_entries_count valSymsInAbsEntry]
      exact hcnts.2.2.2.2.2.2.2 σ'
    have hmL_A : ∀ ℓ, (mutLoansInAbs A_new).count ℓ = 0 := fun ℓ => by
      simp only [A_new, mutLoansInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
      have h0 : (ty.projRegions.flatMap (fun r => mutLoansInAbsEntry (.projLoans σ ty [r]))).count ℓ = 0 := by
        simp [mutLoansInAbsEntry, srelWF_flatMap_const_nil]
      rw [h0, Nat.add_zero, srelWF_flatMap_entries_count mutLoansInAbsEntry]
      have hc := hcnts.1 ℓ; rw [show (As.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry)).count ℓ =
        (As.flatMap mutLoansInAbs).count ℓ from rfl, hc, hl_v.1]; rfl
    have hsL_A : ∀ ℓ, (shrLoansInAbs A_new).count ℓ = 0 := fun ℓ => by
      simp only [A_new, shrLoansInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
      have h0 : (ty.projRegions.flatMap (fun r => shrLoansInAbsEntry (.projLoans σ ty [r]))).count ℓ = 0 := by
        simp [shrLoansInAbsEntry, srelWF_flatMap_const_nil]
      rw [h0, Nat.add_zero, srelWF_flatMap_entries_count shrLoansInAbsEntry]
      have hc := hcnts.2.2.1 ℓ; rw [show (As.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry)).count ℓ =
        (As.flatMap shrLoansInAbs).count ℓ from rfl, hc, hl_v.2]; rfl
    have hmB_A : ∀ ℓ, (mutBorrowsInAbs A_new).count ℓ = (mutBorrowsInVal v).count ℓ := fun ℓ => by
      simp only [A_new, mutBorrowsInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
      have h0 : (ty.projRegions.flatMap (fun r => mutBorrowsInAbsEntry (.projLoans σ ty [r]))).count ℓ = 0 := by
        simp [mutBorrowsInAbsEntry, srelWF_flatMap_const_nil]
      rw [h0, Nat.add_zero, srelWF_flatMap_entries_count mutBorrowsInAbsEntry]
      exact hcnts.2.1 ℓ
    have hcM_A_false : ∀ ℓ, A_new.containsLoanMut ℓ = false := fun ℓ => by
      cases hc : A_new.containsLoanMut ℓ with | false => rfl | true =>
      exfalso; have := List.count_pos_iff.mpr ((mem_mutLoansInAbs_iff ℓ A_new).mpr hc); have := hmL_A ℓ; omega
    have hcS_A_false : ∀ ℓ, A_new.containsLoanShr ℓ = false := fun ℓ => by
      cases hc : A_new.containsLoanShr ℓ with | false => rfl | true =>
      exfalso; have := List.count_pos_iff.mpr ((mem_shrLoansInAbs_iff ℓ A_new).mpr hc); have := hsL_A ℓ; omega
    have hnotMem_v : (symsInVal v).count σ = 0 := List.count_eq_zero.mpr fun hm =>
      srelWF_not_containsValSym_of_symFresh hfreshSym ((srelWF_hole_read?_contains_env hread (SymVal.containsSym σ)
        symsInVal σ (fun _ => mem_symsInVal_iff σ _)
        (fun C hx => (mem_symsInVal_plug C v σ).mpr (Or.inr hx)) ((mem_symsInVal_iff σ v).mp hm)).elim
        Or.inl (fun h => Or.inr (Or.inl h)))
    refine srelWF_partialStateWF_write?_and_pushAbsList (As := [A_new]) hwf hread hwrite
      (by simp [ValWF, SymVal.wf, hbor]) (Or.inr rfl)
      (fun B hB => by simp at hB; subst hB; exact hAWF) (by simp)
      (fun B hB => by simp at hB; subst hB; exact hfreshAbs) (fun B hB => by simp at hB; subst hB; rfl)
      ?_ ?_ ?_ ?_ ?_ (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
    · intro σ'
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hEq : σ' = σ
      · subst hEq; right
        have h0 : (valSymsInAbs A_new).count σ' = 0 := by have := hs_A σ'; omega
        exact ⟨srelWF_not_containsValSym_of_symFresh hfreshSym, by simp [srelWF_symsInVal_symB, h0]⟩
      · left; have h1 := hs_A σ'; simp [srelWF_symsInVal_symB, Ne.symm hEq]; omega
    · intro ℓ; left
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmL_A ℓ, hsL_A ℓ]
      simp [srelWF_mutLoansInVal_symB, srelWF_shrLoansInVal_symB]
    · intro ℓ; left
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmB_A ℓ]
      simp [srelWF_mutBorrowsInVal_symB]
    · intro ℓ hor; exfalso
      rcases hor with hc | ⟨B, hB, hc⟩
      · simp [SymVal.containsLoanShr] at hc
      · simp at hB; subst hB; rw [hcS_A_false ℓ] at hc; cases hc
    · intro ℓ hor
      rcases hor with hc | ⟨B, hB, hc⟩ | hc | ⟨B, hB, hc⟩
      · simp [SymVal.containsLoanMut] at hc
      · simp at hB; subst hB; rw [hcM_A_false ℓ] at hc; cases hc
      · simp [SymVal.containsBorrowMut] at hc
      · simp at hB; subst hB
        have hpos : 1 ≤ (mutBorrowsInVal v).count ℓ := by
          rw [← hmB_A ℓ]; exact List.count_pos_iff.mpr ((mem_mutBorrowsInAbs_iff ℓ A_new).mpr hc)
        exact Or.inr (Or.inl ((mem_mutBorrowsInVal_iff ℓ v).mp (List.count_pos_iff.mp hpos)))
  | weakenToBot hread _ _ hnoLB _ hwrite =>
    obtain ⟨hl1, hl2, hb1, _, _, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp _ hnoLB
    refine PartialStateWF_write?_hole hwf hread hwrite (ValWF.bot _) (Or.inr rfl)
      (fun _ => Or.inl (by simp [srelWF_symsInVal_bot]))
      (fun _ => Or.inl (by simp [hl1, srelWF_mutLoansInVal_bot]))
      (fun _ => Or.inl (by simp [hl2, srelWF_shrLoansInVal_bot]))
      (fun _ => Or.inl (by simp [hb1, srelWF_mutBorrowsInVal_bot]))
      (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
      (fun _ hc => by simp [SymVal.containsLoanMut, SymVal.containsBorrowMut] at hc)
      (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
  | @substSymB σ_new σ_old _ hfresh _ =>
    have hc_val := srelWF_substSymB_val_counts σ_new σ_old
    have hspec : ∀ ℓ,
        ((Ω.substSymB σ_new σ_old).containsLoanShr ℓ → Ω.containsLoanShr ℓ) ∧
        ((Ω.substSymB σ_new σ_old).containsLoanMut ℓ → Ω.containsLoanMut ℓ) ∧
        ((Ω.substSymB σ_new σ_old).containsBorrowMut ℓ → Ω.containsBorrowMut ℓ) ∧
        ((Ω.substSymB σ_new σ_old).containsBorrowRes ℓ → Ω.containsBorrowRes ℓ) := fun ℓ =>
      ⟨fun hr => by
        rcases hr with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hcA⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
          rcases hx with ⟨s, hs, hsEq⟩; cases s with
          | dead _ => simp [LocalSlot.substSymB] at hsEq
          | live v₀ =>
            simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at hsEq; subst hsEq
            exact Or.inl ⟨x, v₀, hs, by simpa [← mem_shrLoansInVal_iff, (hc_val v₀).2.2.1] using hv⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
          rcases hu with ⟨v₀, hv₀, rfl⟩
          exact Or.inr (Or.inl ⟨u, v₀, hv₀, by simpa [← mem_shrLoansInVal_iff, (hc_val v₀).2.2.1] using hv⟩)
        · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.substSymB_getStaticLoan?] using hst)))
        · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
          refine Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, ?_⟩))
          rw [← mem_shrLoansInAbs_iff] at hcA ⊢
          simp only [shrLoansInAbs, RegionAbs.substSymB, List.flatMap_map] at hcA ⊢
          obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hcA
          refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
          cases e <;> simp [AbsProjEntry.substSymB, shrLoansInAbsEntry, (hc_val _).2.2.1] at hce ⊢ <;> exact hce,
       fun hr => by
        rcases hr with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hcA⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
          rcases hx with ⟨s, hs, hsEq⟩; cases s with
          | dead _ => simp [LocalSlot.substSymB] at hsEq
          | live v₀ =>
            simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at hsEq; subst hsEq
            exact Or.inl ⟨x, v₀, hs, by simpa [← mem_mutLoansInVal_iff, (hc_val v₀).1] using hv⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
          rcases hu with ⟨v₀, hv₀, rfl⟩
          exact Or.inr (Or.inl ⟨u, v₀, hv₀, by simpa [← mem_mutLoansInVal_iff, (hc_val v₀).1] using hv⟩)
        · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
          refine Or.inr (Or.inr ⟨A₀, hA₀, ?_⟩)
          rw [← mem_mutLoansInAbs_iff] at hcA ⊢
          simp only [mutLoansInAbs, RegionAbs.substSymB, List.flatMap_map] at hcA ⊢
          obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hcA
          refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
          cases e <;> simp [AbsProjEntry.substSymB, mutLoansInAbsEntry, (hc_val _).1] at hce ⊢ <;> exact hce,
       fun hr => by
        rcases hr with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hcA⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
          rcases hx with ⟨s, hs, hsEq⟩; cases s with
          | dead _ => simp [LocalSlot.substSymB] at hsEq
          | live v₀ =>
            simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at hsEq; subst hsEq
            exact Or.inl ⟨x, v₀, hs, by simpa [← mem_mutBorrowsInVal_iff, (hc_val v₀).2.1] using hv⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
          rcases hu with ⟨v₀, hv₀, rfl⟩
          exact Or.inr (Or.inl ⟨u, v₀, hv₀, by simpa [← mem_mutBorrowsInVal_iff, (hc_val v₀).2.1] using hv⟩)
        · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
          refine Or.inr (Or.inr ⟨A₀, hA₀, ?_⟩)
          rw [← mem_mutBorrowsInAbs_iff] at hcA ⊢
          simp only [mutBorrowsInAbs, RegionAbs.substSymB, List.flatMap_map] at hcA ⊢
          obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hcA
          refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
          cases e <;> simp [AbsProjEntry.substSymB, mutBorrowsInAbsEntry, (hc_val _).2.1] at hce ⊢ <;> exact hce,
       fun hr => by
        rcases hr with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
        · simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
          rcases hx with ⟨s, hs, hsEq⟩; cases s with
          | dead _ => simp [LocalSlot.substSymB] at hsEq
          | live v₀ =>
            simp only [LocalSlot.substSymB, LocalSlot.live.injEq] at hsEq; subst hsEq
            exact Or.inl ⟨x, v₀, hs, by simpa [← mem_resBorrowsInVal_iff, (hc_val v₀).2.2.2.2.1] using hv⟩
        · simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
          rcases hu with ⟨v₀, hv₀, rfl⟩
          exact Or.inr ⟨u, v₀, hv₀, by simpa [← mem_resBorrowsInVal_iff, (hc_val v₀).2.2.2.2.1] using hv⟩⟩
    have hnoMix' : (Ω.substSymB σ_new σ_old).NoMixedLoans :=
      srelWF_noMixedLoans_of_sub hwf.noMixedLoans (fun ℓ => (hspec ℓ).1) (fun ℓ => (hspec ℓ).2.1) (fun ℓ => (hspec ℓ).2.2.1)
    have hpL := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substSymB σ_new σ_old)
    have hpA := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substSymB σ_new σ_old)
    have hloc_map : ∀ (g : SymVal → List Nat) (gl : LocalSlot → List Nat),
        (∀ v, g (v.substSymB σ_new σ_old) = g v) → (∀ ty, gl (.dead ty) = []) → (∀ v, gl (.live v) = g v) →
        ((Ω.substSymB σ_new σ_old).locals.toList.flatMap (fun p => gl p.2)).Perm
          (Ω.locals.toList.flatMap (fun p => gl p.2)) := fun g gl hg hd hl => by
      refine (cntPerm_flatMap hpL _).trans ?_; rw [List.flatMap_map]
      have heq : (fun p : LocalId × LocalSlot => gl (p.2.substSymB σ_new σ_old)) = (fun p => gl p.2) := by
        funext ⟨_, s⟩; cases s with | dead ty => simp [LocalSlot.substSymB, hd] | live v => simp [LocalSlot.substSymB, hl, hg v]
      rw [heq]
    have han_map : ∀ (g : SymVal → List Nat), (∀ v, g (v.substSymB σ_new σ_old) = g v) →
        ((Ω.substSymB σ_new σ_old).anons.toList.flatMap (fun p => g p.2)).Perm
          (Ω.anons.toList.flatMap (fun p => g p.2)) := fun g hg => by
      refine (cntPerm_flatMap hpA _).trans ?_; rw [List.flatMap_map]
      have heq : (fun p : LLBC.Unnamed × SymVal => g (p.2.substSymB σ_new σ_old)) = (fun p => g p.2) := by
        funext ⟨_, v⟩; exact hg v
      rw [heq]
    have habs_eq : ∀ (ge : AbsProjEntry → List Nat), (∀ e, ge (e.substSymB σ_new σ_old) = ge e) →
        ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap ge)) =
          (Ω.abs.flatMap (fun A => A.entries.flatMap ge)) := fun ge hge => by
      simp only [SymState.substSymB, List.flatMap_map, RegionAbs.substSymB]; congr 1; funext A; congr 1; funext e; exact hge e
    refine
      { localsWF := fun x s hx => by
          simp only [SymState.substSymB_getLocal?, Option.map_eq_some_iff] at hx
          rcases hx with ⟨s₀, hs₀, rfl⟩; exact (hwf.localsWF x s₀ hs₀).substSymB σ_new σ_old
        anonsWF := fun u v hu => by
          simp only [SymState.substSymB_getAnon?, Option.map_eq_some_iff] at hu
          rcases hu with ⟨v₀, hv₀, rfl⟩; exact (hwf.anonsWF u v₀ hv₀).substSymB σ_new σ_old
        absWF := fun A hA => by
          obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA; exact (hwf.absWF A₀ hA₀).substSymB σ_new σ_old
        allUniqueAbs := hwf.allUniqueAbs.substSymB σ_new σ_old
        parentsWF := hwf.parentsWF.substSymB σ_new σ_old
        noMixedLoans := hnoMix'
        staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix'
          (fun ℓ => by simp [SymState.substSymB_getStaticLoan?]) (fun ℓ hr => Or.inl ((hspec ℓ).2.2.2 hr)) (fun _ _ _ hf => hf)
        uniqueSym := by
          rw [SymState.UniqueSym, nodup_iff_count_le_one]
          intro σ
          have hloc_le : ((Ω.substSymB σ_new σ_old).locals.toList.flatMap (fun p => p.2.syms)).count σ ≤
              if σ = σ_new then (Ω.locals.toList.flatMap (fun p => p.2.syms)).count σ_new +
                (Ω.locals.toList.flatMap (fun p => p.2.syms)).count σ_old
              else (Ω.locals.toList.flatMap (fun p => p.2.syms)).count σ := by
            have hslot : ∀ s : LocalSlot, (s.substSymB σ_new σ_old).syms.count σ ≤
                if σ = σ_new then s.syms.count σ_new + s.syms.count σ_old else s.syms.count σ := by
              intro s; cases s with
              | dead _ => simp only [LocalSlot.substSymB, LocalSlot.syms, List.count_nil]; split <;> omega
              | live v => exact (hc_val v).2.2.2.2.2 σ
            dsimp only [SymState.substSymB]
            rw [(cntPerm_flatMap hpL _).count_eq σ, List.flatMap_map]
            simp only [count_flatMap_eq_sum]
            induction Ω.locals.toList with
            | nil => simp
            | cons p ps ih =>
              simp only [List.map_cons, List.sum_cons]
              have hv := hslot p.2
              by_cases hσ : σ = σ_new <;> simp only [hσ, ↓reduceIte] at ih hv ⊢ <;> omega
          have han_le : ((Ω.substSymB σ_new σ_old).anons.toList.flatMap (fun p => symsInVal p.2)).count σ ≤
              if σ = σ_new then (Ω.anons.toList.flatMap (fun p => symsInVal p.2)).count σ_new +
                (Ω.anons.toList.flatMap (fun p => symsInVal p.2)).count σ_old
              else (Ω.anons.toList.flatMap (fun p => symsInVal p.2)).count σ := by
            dsimp only [SymState.substSymB]
            rw [(cntPerm_flatMap hpA _).count_eq σ, List.flatMap_map]
            simp only [count_flatMap_eq_sum]
            induction Ω.anons.toList with
            | nil => simp
            | cons p ps ih =>
              simp only [List.map_cons, List.sum_cons]
              have hv := (hc_val p.2).2.2.2.2.2 σ
              by_cases hσ : σ = σ_new <;> simp only [hσ, ↓reduceIte] at ih hv ⊢ <;> omega
          have habs_le : (Ω.substSymB σ_new σ_old).absCountValSym σ ≤
              if σ = σ_new then Ω.absCountValSym σ_new + Ω.absCountValSym σ_old
              else Ω.absCountValSym σ := by
            simp only [SymState.absCountValSym, SymState.substSymB, List.map_map, Function.comp_def]
            induction Ω.abs with
            | nil => simp
            | cons A As ih =>
              simp only [List.map_cons, List.sum_cons]
              have hA : (valSymsInAbs (A.substSymB σ_new σ_old)).count σ ≤
                  if σ = σ_new then (valSymsInAbs A).count σ_new + (valSymsInAbs A).count σ_old
                  else (valSymsInAbs A).count σ := by
                simp only [valSymsInAbs, RegionAbs.substSymB, List.flatMap_map, count_flatMap_eq_sum]
                induction A.entries with
                | nil => simp
                | cons e es ihe =>
                  simp only [List.map_cons, List.sum_cons]
                  have he : (valSymsInAbsEntry (e.substSymB σ_new σ_old)).count σ ≤
                      if σ = σ_new then (valSymsInAbsEntry e).count σ_new + (valSymsInAbsEntry e).count σ_old
                      else (valSymsInAbsEntry e).count σ := by
                    cases e with
                    | borrowMut _ v | loanShr _ v => exact (hc_val v).2.2.2.2.2 σ
                    | _ => simp [AbsProjEntry.substSymB, valSymsInAbsEntry]
                  split at ihe <;> split at he <;> simp_all <;> omega
              split at ih <;> split at hA <;> simp_all <;> omega
          rw [SymState.count_allValSyms_eq]
          have huni := (nodup_iff_count_le_one Ω.allValSyms).mp hwf.uniqueSym
          by_cases hn : σ = σ_new
          · subst hn
            have hz := srelWF_allValSyms_count_zero_of_not_containsValSym (srelWF_not_containsValSym_of_symFresh hfresh)
            rw [SymState.count_allValSyms_eq] at hz
            have ho := huni σ_old; rw [SymState.count_allValSyms_eq] at ho
            simp only [↓reduceIte] at hloc_le han_le habs_le; omega
          · have hσ := huni σ; rw [SymState.count_allValSyms_eq] at hσ
            simp only [hn, ↓reduceIte] at hloc_le han_le habs_le; omega
        uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
          rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
          have h1 := (hloc_map mutLoansInVal LocalSlot.mutLoans (fun v => (hc_val v).1) (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
          have h2 := (han_map mutLoansInVal (fun v => (hc_val v).1)).count_eq ℓ
          have h3 := habs_eq mutLoansInAbsEntry (fun e => by cases e <;> simp [AbsProjEntry.substSymB, mutLoansInAbsEntry, (hc_val _).1])
          have h4 := (hloc_map shrLoansInVal LocalSlot.shrLoans (fun v => (hc_val v).2.2.1) (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
          have h5 := (han_map shrLoansInVal (fun v => (hc_val v).2.2.1)).count_eq ℓ
          have h6 := habs_eq shrLoansInAbsEntry (fun e => by cases e <;> simp [AbsProjEntry.substSymB, shrLoansInAbsEntry, (hc_val _).2.2.1])
          change _ + _ + ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry)).count ℓ +
            (_ + _ + _ + ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry)).count ℓ) ≤ _
          rw [h1, h2, h3, h4, h5, h6, SymState.substSymB_getStaticLoan?]; exact Nat.le_refl _
        uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
          rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
          have h1 := (hloc_map mutBorrowsInVal LocalSlot.mutBorrows (fun v => (hc_val v).2.1) (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
          have h2 := (han_map mutBorrowsInVal (fun v => (hc_val v).2.1)).count_eq ℓ
          have h3 := habs_eq mutBorrowsInAbsEntry (fun e => by cases e <;> simp [AbsProjEntry.substSymB, mutBorrowsInAbsEntry, (hc_val _).2.1])
          change _ + _ + ((Ω.substSymB σ_new σ_old).abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry)).count ℓ ≤ _
          rw [h1, h2, h3]; exact Nat.le_refl _ }
  | @moveToAnon Ω₁ h v u ty hread _ _ _ _ hfresh _ hwrite =>
    have hrc := cntWrite?_root_replace hread hwrite
    have habs₁ := SymHole.write?_abs_eq hwrite
    have hstat₁ := SymHole.write?_staticLoans_eq hwrite
    have hvWF := PartialStateWF_read?_hole hwf hread
    have hΩ₁WF : PartialStateWF krate Ω₁ := PartialStateWF_write?_hole hwf hread hwrite (ValWF.bot ty) (Or.inr rfl)
      (fun _ => Or.inl (by simp [srelWF_symsInVal_bot]))
      (fun _ => Or.inl (by simp [srelWF_mutLoansInVal_bot]))
      (fun _ => Or.inl (by simp [srelWF_shrLoansInVal_bot]))
      (fun _ => Or.inl (by simp [srelWF_mutBorrowsInVal_bot]))
      (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
      (fun _ hc => by simp [SymVal.containsLoanMut, SymVal.containsBorrowMut] at hc)
      (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
    have han₁ : Ω₁.anons[u]? = none := by
      simp only [SymState.AnonFresh, SymState.getAnon?] at hfresh
      rcases hrc with ⟨_, _, _, _, _, rfl⟩ | ⟨u', _, _, hu', _, rfl⟩
      · exact hfresh
      · have hne : u ≠ u' := fun he => by subst he; simp only [SymState.getAnon?] at hu'; rw [hu'] at hfresh; cases hfresh
        change (Ω.anons.insert u' _)[u]? = none; rw [Std.ExtTreeMap.getElem?_insert]
        split; exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne; exact hfresh
    have hbal_eq : ∀ (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
        (∀ w, fs (.live w) = fv w) → fv (.bot ty) = [] →
        (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
        ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)).count a +
          ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a =
        (Ω.locals.toList.flatMap (fun p => fs p.2)).count a +
          (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := fun fs fv a hl hb hp => by
      have hbal := cntWrite?_hole_count_bal hread hwrite fs fv a hl hp
      have hinsA := count_flatMap_extTreeMap_insert Ω₁.anons fv u v a
      rw [han₁] at hinsA; dsimp only at hinsA; rw [hb, List.count_nil] at hbal; simp only [SymState.setAnon]; omega
    have hsub_env : ∀ (P : SymVal → Bool) (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
        (∀ w, a ∈ fv w ↔ P w = true) → (∀ ty₀, fs (.dead ty₀) = []) → (∀ w, fs (.live w) = fv w) →
        fv (.bot ty) = [] →
        (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
        ((∃ x w, (Ω₁.setAnon u v).getLocal? x = some (.live w) ∧ P w = true) ∨
         (∃ u' w, (Ω₁.setAnon u v).getAnon? u' = some w ∧ P w = true)) →
        ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w = true) ∨
         (∃ u' w, Ω.getAnon? u' = some w ∧ P w = true)) := by
      intro P fs fv a hiff hdead hlive hbot hplug hr
      have hpos : 1 ≤ ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)).count a +
          ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a := by
        rcases hr with ⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩
        · have hm : a ∈ ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)) :=
            List.mem_flatMap.mpr ⟨(x, .live w), ((Ω₁.setAnon u v).getLocal?_eq_some_iff_mem_toList x (.live w)).mp hx,
              by rw [hlive]; exact (hiff w).mpr hc⟩
          have := List.count_pos_iff.mpr hm; omega
        · have hm : a ∈ ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)) :=
            List.mem_flatMap.mpr ⟨(u', w), ((Ω₁.setAnon u v).getAnon?_eq_some_iff_mem_toList u' w).mp hu',
              (hiff w).mpr hc⟩
          have := List.count_pos_iff.mpr hm; omega
      rw [hbal_eq fs fv a hlive hbot hplug] at hpos
      by_cases h1 : 1 ≤ (Ω.locals.toList.flatMap (fun p => fs p.2)).count a
      · obtain ⟨⟨x, s⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
        cases s with
        | dead ty₀ => rw [hdead ty₀] at ha; cases ha
        | live w =>
          rw [hlive] at ha
          exact Or.inl ⟨x, w, (Ω.getLocal?_eq_some_iff_mem_toList x (.live w)).mpr hm, (hiff w).mp ha⟩
      · have h2 : 1 ≤ (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := by omega
        obtain ⟨⟨u', w⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
        exact Or.inr ⟨u', w, (Ω.getAnon?_eq_some_iff_mem_toList u' w).mpr hm, (hiff w).mp ha⟩
    have hnoMix' : (Ω₁.setAnon u v).NoMixedLoans :=
      srelWF_noMixedLoans_of_sub hwf.noMixedLoans
        (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.shrLoans shrLoansInVal ℓ
            (mem_shrLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [shrLoansInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
            (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.shrLoans shrLoansInVal ℓ
              (mem_shrLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [shrLoansInVal, collectInVal.eq_def])
              (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
              (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
            (fun h3 => h3.elim (fun h3' => Or.inr (Or.inr (Or.inl (by
                have hst_anon : (Ω₁.setAnon u v).staticLoans = Ω₁.staticLoans := rfl
                rw [SymState.getStaticLoan?, hst_anon, hstat₁] at h3'; exact h3'))))
              (fun h4 => Or.inr (Or.inr (Or.inr (by simpa [SymState.setAnon_abs, habs₁] using h4)))))))
        (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.mutLoans mutLoansInVal ℓ
            (mem_mutLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutLoansInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
            (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.mutLoans mutLoansInVal ℓ
              (mem_mutLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutLoansInVal, collectInVal.eq_def])
              (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
              (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
            (fun h3 => Or.inr (Or.inr (by simpa [SymState.setAnon_abs, habs₁] using h3)))))
        (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.mutBorrows mutBorrowsInVal ℓ
            (mem_mutBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
            (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.mutBorrows mutBorrowsInVal ℓ
              (mem_mutBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal.eq_def])
              (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
              (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
            (fun h3 => Or.inr (Or.inr (by simpa [SymState.setAnon_abs, habs₁] using h3)))))
    exact
      { localsWF := hΩ₁WF.localsWF
        anonsWF := fun u' w hu' => by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hvWF
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hΩ₁WF.anonsWF u' w hu'
        absWF := by simpa [SymState.setAnon_abs, habs₁] using hwf.absWF
        allUniqueAbs := hΩ₁WF.allUniqueAbs
        parentsWF := hΩ₁WF.parentsWF.of_abs_eq rfl
        noMixedLoans := hnoMix'
        staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix'
          (fun ℓ => by change (Ω₁.setAnon u v).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ; simp only [SymState.getStaticLoan?, SymState.setAnon]; rw [hstat₁])
          (fun ℓ hr => Or.inl (hsub_env _ LocalSlot.resBorrows resBorrowsInVal ℓ
            (mem_resBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [resBorrowsInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_resBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ; omega)
            hr))
          (fun _ _ _ hf => hf)
        uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
          rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
          have hb := hbal_eq LocalSlot.syms symsInVal σ (fun _ => rfl) (by simp [symsInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_symsInVal_plug C w σ; have h2 := count_symsInVal_plug C v σ; omega)
          have hab : (Ω₁.setAnon u v).absCountValSym σ = Ω.absCountValSym σ := by
            simp [SymState.absCountValSym, habs₁]
          rw [hab, hb]
        uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
          rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
          have hbM := hbal_eq LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl) (by simp [mutLoansInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
          have hbS := hbal_eq LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl) (by simp [shrLoansInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
          have hab : (Ω₁.setAnon u v).abs = Ω.abs := habs₁
          have hst : (Ω₁.setAnon u v).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by
            simp only [SymState.getStaticLoan?, SymState.setAnon]; rw [hstat₁]
          rw [hab, hst]; omega
        uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
          rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
          have hb := hbal_eq LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
          have hab : (Ω₁.setAnon u v).abs = Ω.abs := habs₁
          rw [hab]; omega }
  | @eraseAnon u _ _ _ => exact srelWF_partialStateWF_eraseAnon hwf u
  | @eraseAllAnons Ω'' hclean =>
    rw [hclean]
    exact srelWF_partialStateWF_eraseAllAnons_aux Ω.anons.toList Ω hwf
      (by
        have hpw := cntExtTreeMap_toList_pairwise_ne Ω.anons
        generalize Ω.anons.toList = ps at hpw
        induction ps with
        | nil => exact .nil
        | cons p ps ih =>
          rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩)
      (fun p hp => (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp)
  | @anonToAbs u v aidBase regions As hlook _ htoAbs hfresh =>
    have hvWF := hwf.anonsWF u v hlook
    have hAsWF := ToAbs.absWF htoAbs hvWF
    have hpars := ToAbs.parents_nil_canEnd_true htoAbs
    have hnoRes := ToAbs.hasResBorrow_false htoAbs
    have hcnts := ToAbs.counts htoAbs
    have hΩ₁WF := srelWF_partialStateWF_eraseAnon hwf u
    have han_bal : ∀ (fv : SymVal → List Nat) (ga : RegionAbs → List Nat) (a : Nat),
        (As.flatMap ga).count a = (fv v).count a →
        (((Ω.eraseAnon u).pushAbsList As).anons.toList.flatMap (fun p => fv p.2)).count a +
          (((Ω.eraseAnon u).pushAbsList As).abs.flatMap ga).count a =
        (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (Ω.abs.flatMap ga).count a := fun fv ga a heq => by
      have her := count_flatMap_extTreeMap_erase Ω.anons fv u a
      simp only [SymState.getAnon?] at hlook; rw [hlook] at her; dsimp only at her
      simp only [SymState.pushAbsList, SymState.eraseAnon, List.flatMap_append, List.count_append]
      omega
    have hsub_anon_abs : ∀ (P : SymVal → Bool) (Pa : RegionAbs → Bool) (fv : SymVal → List Nat) (ga : RegionAbs → List Nat) (a : Nat),
        (∀ w, a ∈ fv w ↔ P w = true) → (∀ A, a ∈ ga A ↔ Pa A = true) →
        (As.flatMap ga).count a = (fv v).count a →
        ((∃ u' w, ((Ω.eraseAnon u).pushAbsList As).getAnon? u' = some w ∧ P w = true) ∨
         (∃ B ∈ ((Ω.eraseAnon u).pushAbsList As).abs, Pa B = true)) →
        (∃ u' w, Ω.getAnon? u' = some w ∧ P w = true) ∨ (∃ B ∈ Ω.abs, Pa B = true) := fun P Pa fv ga a h1 h2 heq hr => by
      have hpos : 1 ≤ (((Ω.eraseAnon u).pushAbsList As).anons.toList.flatMap (fun p => fv p.2)).count a +
          (((Ω.eraseAnon u).pushAbsList As).abs.flatMap ga).count a := by
        rcases hr with ⟨u', w, hu', hc⟩ | ⟨B, hB, hc⟩
        · have hm : a ∈ (((Ω.eraseAnon u).pushAbsList As).anons.toList.flatMap (fun p => fv p.2)) :=
            List.mem_flatMap.mpr ⟨(u', w), (((Ω.eraseAnon u).pushAbsList As).getAnon?_eq_some_iff_mem_toList u' w).mp hu', (h1 w).mpr hc⟩
          have := List.count_pos_iff.mpr hm; omega
        · have hm : a ∈ (((Ω.eraseAnon u).pushAbsList As).abs.flatMap ga) :=
            List.mem_flatMap.mpr ⟨B, hB, (h2 B).mpr hc⟩
          have := List.count_pos_iff.mpr hm; omega
      rw [han_bal fv ga a heq] at hpos
      by_cases ha : 1 ≤ (Ω.anons.toList.flatMap (fun p => fv p.2)).count a
      · obtain ⟨⟨u', w⟩, hm, ha'⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp ha)
        exact Or.inl ⟨u', w, (Ω.getAnon?_eq_some_iff_mem_toList u' w).mpr hm, (h1 w).mp ha'⟩
      · have hb : 1 ≤ (Ω.abs.flatMap ga).count a := by omega
        obtain ⟨B, hB, hb'⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp hb)
        exact Or.inr ⟨B, hB, (h2 B).mp hb'⟩
    have hnoMix' : ((Ω.eraseAnon u).pushAbsList As).NoMixedLoans :=
      srelWF_noMixedLoans_of_sub hwf.noMixedLoans
        (fun ℓ hr => hr.elim (fun h1 => Or.inl h1) (fun h2 => h2.elim
          (fun h2' => (hsub_anon_abs _ _ shrLoansInVal shrLoansInAbs ℓ (mem_shrLoansInVal_iff ℓ) (mem_shrLoansInAbs_iff ℓ)
            (hcnts.2.2.1 ℓ) (Or.inl h2')).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
          (fun h3 => h3.elim (fun h3' => Or.inr (Or.inr (Or.inl h3')))
            (fun h4 => (hsub_anon_abs _ _ shrLoansInVal shrLoansInAbs ℓ (mem_shrLoansInVal_iff ℓ) (mem_shrLoansInAbs_iff ℓ)
              (hcnts.2.2.1 ℓ) (Or.inr h4)).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)))))
        (fun ℓ hr => hr.elim (fun h1 => Or.inl h1) (fun h2 => h2.elim
          (fun h2' => (hsub_anon_abs _ _ mutLoansInVal mutLoansInAbs ℓ (mem_mutLoansInVal_iff ℓ) (mem_mutLoansInAbs_iff ℓ)
            (hcnts.1 ℓ) (Or.inl h2')).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
          (fun h3 => (hsub_anon_abs _ _ mutLoansInVal mutLoansInAbs ℓ (mem_mutLoansInVal_iff ℓ) (mem_mutLoansInAbs_iff ℓ)
            (hcnts.1 ℓ) (Or.inr h3)).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))))
        (fun ℓ hr => hr.elim (fun h1 => Or.inl h1) (fun h2 => h2.elim
          (fun h2' => (hsub_anon_abs _ _ mutBorrowsInVal mutBorrowsInAbs ℓ (mem_mutBorrowsInVal_iff ℓ) (mem_mutBorrowsInAbs_iff ℓ)
            (hcnts.2.1 ℓ) (Or.inl h2')).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
          (fun h3 => (hsub_anon_abs _ _ mutBorrowsInVal mutBorrowsInAbs ℓ (mem_mutBorrowsInVal_iff ℓ) (mem_mutBorrowsInAbs_iff ℓ)
            (hcnts.2.1 ℓ) (Or.inr h3)).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))))
    exact
      { localsWF := hwf.localsWF
        anonsWF := hΩ₁WF.anonsWF
        absWF := fun A hA => (List.mem_append.mp hA).elim (hwf.absWF A) (hAsWF A)
        allUniqueAbs := hΩ₁WF.allUniqueAbs.pushAbsList (ToAbs.nodup_id htoAbs) (fun A hA => hfresh A hA)
        parentsWF := srelWF_parentsWF_pushAbsList_nil hΩ₁WF.parentsWF (fun A hA => (hpars A hA).1)
        noMixedLoans := hnoMix'
        staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix' (fun _ => rfl)
          (fun ℓ hr => Or.inl (hr.elim Or.inl (fun ⟨u', w, hu', hc⟩ => Or.inr (by
            by_cases huu : u' = u
            · subst huu; simp at hu'
            · rw [SymState.getAnon?_pushAbsList, SymState.getAnon?_eraseAnon_ne _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩))))
          (fun _ _ _ hf => hf)
        uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
          rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
          have hloc : ((Ω.eraseAnon u).pushAbsList As).locals = Ω.locals := rfl
          have her := count_flatMap_extTreeMap_erase Ω.anons symsInVal u σ
          simp only [SymState.getAnon?] at hlook; rw [hlook] at her; dsimp only at her
          have hab : ((Ω.eraseAnon u).pushAbsList As).absCountValSym σ = Ω.absCountValSym σ + (As.flatMap valSymsInAbs).count σ := by
            simp [SymState.absCountValSym, SymState.pushAbsList, count_flatMap_eq_sum]
          have hle := hcnts.2.2.2.2.2.2.2 σ
          change _ + ((Ω.anons.erase u).toList.flatMap (fun p => symsInVal p.2)).count σ + _ ≤ _
          rw [hloc, hab]; omega
        uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
          rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
          have h1 := han_bal mutLoansInVal mutLoansInAbs ℓ (hcnts.1 ℓ)
          have h2 := han_bal shrLoansInVal shrLoansInAbs ℓ (hcnts.2.2.1 ℓ)
          have hloc : ((Ω.eraseAnon u).pushAbsList As).locals = Ω.locals := rfl
          have hst : ((Ω.eraseAnon u).pushAbsList As).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
          rw [hloc, hst]; omega
        uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
          rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
          have h1 := han_bal mutBorrowsInVal mutBorrowsInAbs ℓ (hcnts.2.1 ℓ)
          have hloc : ((Ω.eraseAnon u).pushAbsList As).locals = Ω.locals := rfl
          rw [hloc]; omega }
  | @borToAbs Ω₁ h v aidBase regions ty As hread _ _ _ _ _ _ htoAbs hfresh hwrite =>
    have hvWF := PartialStateWF_read?_hole hwf hread
    have hAsWF := ToAbs.absWF htoAbs hvWF
    have hpars := ToAbs.parents_nil_canEnd_true htoAbs
    have hcnts := ToAbs.counts htoAbs
    have hnoRes := ToAbs.hasResBorrow_false htoAbs
    have hres_v : resBorrowsInVal v = [] := SymVal.hasResBorrow_false_imp v hnoRes
    refine srelWF_partialStateWF_write?_and_pushAbsList hwf hread hwrite (ValWF.bot ty) (Or.inr rfl)
      hAsWF (ToAbs.nodup_id htoAbs) hfresh (fun A hA => (hpars A hA).1)
      (fun σ => Or.inl (by simp [srelWF_symsInVal_bot, hcnts.2.2.2.2.2.2.2 σ]))
      (fun ℓ => Or.inl (by simp [srelWF_mutLoansInVal_bot, srelWF_shrLoansInVal_bot, hcnts.1 ℓ, hcnts.2.2.1 ℓ]))
      (fun ℓ => Or.inl (by simp [srelWF_mutBorrowsInVal_bot, hcnts.2.1 ℓ]))
      (fun ℓ hor => by
        rcases hor with hc | ⟨A, hA, hc⟩
        · simp [SymVal.containsLoanShr] at hc
        · have hpos : 1 ≤ (shrLoansInVal v).count ℓ := by
            rw [← hcnts.2.2.1 ℓ]; exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨A, hA, (mem_shrLoansInAbs_iff ℓ A).mpr hc⟩)
          have hnotM : ∀ B ∈ As, B.containsLoanMut ℓ = false := fun B hB => by
            cases hcB : B.containsLoanMut ℓ with | false => rfl | true =>
            exfalso
            have hmB : 1 ≤ (mutLoansInVal v).count ℓ := by
              rw [← hcnts.1 ℓ]; exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, (mem_mutLoansInAbs_iff ℓ B).mpr hcB⟩)
            have hv_shr : v.containsLoanShr ℓ = true := (mem_shrLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp hpos)
            have hv_mut : v.containsLoanMut ℓ = true := (mem_mutLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp hmB)
            have hΩs : Ω.containsLoanShr ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ)
              shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx)) hv_shr).elim
              Or.inl (Or.inr ∘ Or.inl)
            have hΩm : Ω.containsLoanMut ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsLoanMut ℓ)
              mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ) (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) hv_mut).elim
              Or.inl (Or.inr ∘ Or.inl)
            exact (hwf.noMixedLoans ℓ hΩs).1 hΩm
          have hnotB : ∀ B ∈ As, B.containsBorrowMut ℓ = false := fun B hB => by
            cases hcB : B.containsBorrowMut ℓ with | false => rfl | true =>
            exfalso
            have hmB : 1 ≤ (mutBorrowsInVal v).count ℓ := by
              rw [← hcnts.2.1 ℓ]; exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, (mem_mutBorrowsInAbs_iff ℓ B).mpr hcB⟩)
            have hv_shr : v.containsLoanShr ℓ = true := (mem_shrLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp hpos)
            have hv_bor : v.containsBorrowMut ℓ = true := (mem_mutBorrowsInVal_iff ℓ v).mp (List.count_pos_iff.mp hmB)
            have hΩs : Ω.containsLoanShr ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ)
              shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx)) hv_shr).elim
              Or.inl (Or.inr ∘ Or.inl)
            have hΩb : Ω.containsBorrowMut ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsBorrowMut ℓ)
              mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ) (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) hv_bor).elim
              Or.inl (Or.inr ∘ Or.inl)
            exact (hwf.noMixedLoans ℓ hΩs).2 hΩb
          exact ⟨by simp [SymVal.containsLoanMut], hnotM, by simp [SymVal.containsBorrowMut], hnotB, Or.inl ((mem_shrLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp hpos))⟩)
      (fun ℓ hor => by
        rcases hor with hc | ⟨A, hA, hc⟩ | hc | ⟨A, hA, hc⟩
        · simp [SymVal.containsLoanMut] at hc
        · have hpos : 1 ≤ (mutLoansInVal v).count ℓ := by
            rw [← hcnts.1 ℓ]; exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨A, hA, (mem_mutLoansInAbs_iff ℓ A).mpr hc⟩)
          exact Or.inl ((mem_mutLoansInVal_iff ℓ v).mp (List.count_pos_iff.mp hpos))
        · simp [SymVal.containsBorrowMut] at hc
        · have hpos : 1 ≤ (mutBorrowsInVal v).count ℓ := by
            rw [← hcnts.2.1 ℓ]; exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨A, hA, (mem_mutBorrowsInAbs_iff ℓ A).mpr hc⟩)
          exact Or.inr (Or.inl ((mem_mutBorrowsInVal_iff ℓ v).mp (List.count_pos_iff.mp hpos))))
      (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
  | @freshMutLoanAbs Ω₁ h v ℓ_new aid regions ty? ty hread _ _ hplain _ _ _ hnoEr hfreshLoan hfreshAbs hwrite =>
    have hnlb := SymVal.isPlain_imp_hasNoLoansOrBorrows v hplain
    obtain ⟨hl1, hl2, hb1, _, _, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp v hnlb
    let A_new : RegionAbs := { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty)] }
    have hAWF : AbsWF krate A_new := ⟨hnoEr, .nil, fun e he => by simp [A_new] at he; subst he; simp [AbsEntryWF]⟩
    refine srelWF_partialStateWF_write?_and_pushAbsList (As := [A_new]) hwf hread hwrite
      (ValWF.loanMut ℓ_new ty) (Or.inr rfl) (fun B hB => by simp at hB; subst hB; exact hAWF) (by simp)
      (fun B hB => by simp at hB; subst hB; exact hfreshAbs) (fun B hB => by simp at hB; subst hB; rfl)
      ?_ ?_ ?_ ?_ ?_ (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
    · intro σ; left; simp [A_new, valSymsInAbs, valSymsInAbsEntry, srelWF_symsInVal_ignored, srelWF_symsInVal_loanMut]
    · intro ℓ; by_cases hEq : ℓ = ℓ_new
      · subst hEq; right; exact ⟨hfreshLoan, by simp [A_new, srelWF_mutLoansInVal_loanMut, srelWF_shrLoansInVal_loanMut, mutLoansInAbs, shrLoansInAbs, mutLoansInAbsEntry, shrLoansInAbsEntry, srelWF_mutLoansInVal_ignored, srelWF_shrLoansInVal_ignored]⟩
      · left; simp [A_new, hl1, hl2, srelWF_mutLoansInVal_loanMut, srelWF_shrLoansInVal_loanMut, mutLoansInAbs, shrLoansInAbs, mutLoansInAbsEntry, shrLoansInAbsEntry, srelWF_mutLoansInVal_ignored, srelWF_shrLoansInVal_ignored, Ne.symm hEq]
    · intro ℓ; by_cases hEq : ℓ = ℓ_new
      · subst hEq; right; exact ⟨hfreshLoan.not_containsBorrowMut, hfreshLoan.not_containsLoanShr,
          by simp [A_new, srelWF_mutBorrowsInVal_loanMut, mutBorrowsInAbs, mutBorrowsInAbsEntry, srelWF_mutBorrowsInVal_ignored]⟩
      · left; simp [A_new, hb1, srelWF_mutBorrowsInVal_loanMut, mutBorrowsInAbs, mutBorrowsInAbsEntry, srelWF_mutBorrowsInVal_ignored, Ne.symm hEq]
    · intro ℓ hor; exfalso
      rcases hor with hc | ⟨B, hB, hc⟩
      · simp [SymVal.containsLoanShr] at hc
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanShr, AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] at hc
    · intro ℓ hor
      rcases hor with hc | ⟨B, hB, hc⟩ | hc | ⟨B, hB, hc⟩
      · simp [SymVal.containsLoanMut] at hc; subst hc; exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanMut, AbsProjEntry.containsLoanMut, SymVal.containsLoanMut] at hc
      · simp [SymVal.containsBorrowMut] at hc
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] at hc
        subst hc; exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
  | @reborrowMutBorAbs Ω₁ h ℓ₀ ℓ_new v aid regions ty? ty hread _ _ _ _ _ hnoEr hfreshLoan hfreshAbs hwrite =>
    have hvWF := (ValWF.borrowMut_iff _ _).mp (PartialStateWF_read?_hole hwf hread)
    let A_new : RegionAbs := { id := aid, regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }
    have hAWF : AbsWF krate A_new := ⟨hnoEr, .nil, fun e he => by
      simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [AbsEntryWF]⟩
    have hnot_v_ML : (mutLoansInVal v).count ℓ_new = 0 := List.count_eq_zero.mpr fun hm => hfreshLoan
      (SymState.containsLoan_of_containsLoanMut ((srelWF_hole_read?_contains_env hread (SymVal.containsLoanMut ℓ_new)
        mutLoansInVal ℓ_new (mem_mutLoansInVal_iff ℓ_new) (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx))
        (by simp [SymVal.containsLoanMut, (mem_mutLoansInVal_iff ℓ_new v).mp hm])).elim Or.inl (Or.inr ∘ Or.inl)))
    have hnot_v_SL : (shrLoansInVal v).count ℓ_new = 0 := List.count_eq_zero.mpr fun hm => hfreshLoan
      (SymState.containsLoan_of_containsLoanShr ((srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ_new)
        shrLoansInVal ℓ_new (mem_shrLoansInVal_iff ℓ_new) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx))
        (by simp [SymVal.containsLoanShr, (mem_shrLoansInVal_iff ℓ_new v).mp hm])).elim Or.inl (Or.inr ∘ Or.inl)))
    have hnot_v_MB : (mutBorrowsInVal v).count ℓ_new = 0 := List.count_eq_zero.mpr fun hm => hfreshLoan
      (SymState.containsLoan_of_containsBorrowMut ((srelWF_hole_read?_contains_env hread (SymVal.containsBorrowMut ℓ_new)
        mutBorrowsInVal ℓ_new (mem_mutBorrowsInVal_iff ℓ_new) (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx))
        (by simp [SymVal.containsBorrowMut, (mem_mutBorrowsInVal_iff ℓ_new v).mp hm])).elim Or.inl (Or.inr ∘ Or.inl)))
    have hne_nl : ℓ_new ≠ ℓ₀ := fun he => hfreshLoan
      (SymState.containsLoan_of_containsBorrowMut ((srelWF_hole_read?_contains_env hread (SymVal.containsBorrowMut ℓ_new)
        mutBorrowsInVal ℓ_new (mem_mutBorrowsInVal_iff ℓ_new) (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx))
        (by simp [SymVal.containsBorrowMut, he])).elim Or.inl (Or.inr ∘ Or.inl)))
    refine srelWF_partialStateWF_write?_and_pushAbsList (As := [A_new]) hwf hread hwrite
      ((ValWF.borrowMut_iff _ _).mpr hvWF) (Or.inr rfl) (fun B hB => by simp at hB; subst hB; exact hAWF) (by simp)
      (fun B hB => by simp at hB; subst hB; exact hfreshAbs) (fun B hB => by simp at hB; subst hB; rfl)
      ?_ ?_ ?_ ?_ ?_ (fun ℓ hc => by
        simp only [SymVal.containsBorrowRes] at hc
        cases hg : Ω.getStaticLoan? ℓ with | none => rfl | some ty₀ =>
        exfalso; exact (hwf.staticLoansWF ℓ ty₀ hg).2.2
          ((srelWF_hole_read?_contains_env hread (SymVal.containsBorrowRes ℓ) resBorrowsInVal ℓ
            (mem_resBorrowsInVal_iff ℓ) (fun C hx => (mem_resBorrowsInVal_plug _ _ _).mpr (Or.inr hx))
            (by simpa [SymVal.containsBorrowRes] using hc)).elim Or.inl Or.inr))
    · intro σ; left
      simp [A_new, valSymsInAbs, valSymsInAbsEntry, srelWF_symsInVal_ignored, symsInVal, collectInVal_borrowMut]
    · intro ℓ; by_cases hEq : ℓ = ℓ_new
      · subst hEq; right; refine ⟨hfreshLoan, ?_⟩
        simp [A_new, mutLoansInVal, shrLoansInVal, collectInVal_borrowMut, mutLoansInAbs, shrLoansInAbs,
          mutLoansInAbsEntry, shrLoansInAbsEntry, srelWF_mutLoansInVal_ignored, srelWF_shrLoansInVal_ignored, hnot_v_ML, hnot_v_SL]
      · left
        simp [A_new, mutLoansInVal, shrLoansInVal, collectInVal_borrowMut, mutLoansInAbs, shrLoansInAbs,
          mutLoansInAbsEntry, shrLoansInAbsEntry, srelWF_mutLoansInVal_ignored, srelWF_shrLoansInVal_ignored, Ne.symm hEq]
    · intro ℓ; by_cases hEq : ℓ = ℓ_new
      · subst hEq; right; refine ⟨hfreshLoan.not_containsBorrowMut, hfreshLoan.not_containsLoanShr, ?_⟩
        simp [A_new, mutBorrowsInVal, collectInVal_borrowMut, mutBorrowsInAbs, mutBorrowsInAbsEntry,
          srelWF_mutBorrowsInVal_ignored, hnot_v_MB, hne_nl.symm]
      · left
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, A_new, mutBorrowsInVal,
          collectInVal_borrowMut, mutBorrowsInAbs, mutBorrowsInAbsEntry, srelWF_mutBorrowsInVal_ignored,
          List.count_append, List.count_cons, List.count_nil]
        have hne_sym : ℓ_new ≠ ℓ := Ne.symm hEq
        by_cases h0 : ℓ = ℓ₀
        · subst h0; simp [hne_sym]; omega
        · simp [hne_sym, h0, Ne.symm]
    · intro ℓ hor
      rcases hor with hc | ⟨B, hB, hc⟩
      · simp only [SymVal.containsLoanShr] at hc
        have hne_l : ℓ ≠ ℓ_new := fun he => hfreshLoan.not_containsLoanShr (he ▸
          ((srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ) shrLoansInVal ℓ
            (mem_shrLoansInVal_iff ℓ) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx))
            (by simpa [SymVal.containsLoanShr] using hc)).elim Or.inl (Or.inr ∘ Or.inl)))
        have hv_s : v.containsLoanShr ℓ = true := hc
        have hΩs : Ω.containsLoanShr ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ) shrLoansInVal ℓ
            (mem_shrLoansInVal_iff ℓ) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx))
            (by simpa [SymVal.containsLoanShr] using hv_s)).elim Or.inl (Or.inr ∘ Or.inl)
        have hnm := hwf.noMixedLoans ℓ hΩs
        have hvm : v.containsLoanMut ℓ = false := by
          cases hcM : v.containsLoanMut ℓ with | false => rfl | true =>
          exact absurd ((srelWF_hole_read?_contains_env hread (SymVal.containsLoanMut ℓ) mutLoansInVal ℓ
            (mem_mutLoansInVal_iff ℓ) (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx))
            (by simpa [SymVal.containsLoanMut] using hcM)).elim Or.inl (Or.inr ∘ Or.inl)) hnm.1
        have hvb : v.containsBorrowMut ℓ = false := by
          cases hcB : v.containsBorrowMut ℓ with | false => rfl | true =>
          exact absurd ((srelWF_hole_read?_contains_env hread (SymVal.containsBorrowMut ℓ) mutBorrowsInVal ℓ
            (mem_mutBorrowsInVal_iff ℓ) (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx))
            (by simp [SymVal.containsBorrowMut, hcB])).elim Or.inl (Or.inr ∘ Or.inl)) hnm.2
        have hne0 : ℓ ≠ ℓ₀ := fun he => by
          subst he; exact hnm.2 ((srelWF_hole_read?_contains_env hread (SymVal.containsBorrowMut ℓ) mutBorrowsInVal ℓ
            (mem_mutBorrowsInVal_iff ℓ) (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx))
            (by simp [SymVal.containsBorrowMut])).elim Or.inl (Or.inr ∘ Or.inl))
        refine ⟨by simpa [SymVal.containsLoanMut] using hvm, fun B hB => by
            simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanMut, AbsProjEntry.containsLoanMut, SymVal.containsLoanMut]; exact hne_l,
          by simp [SymVal.containsBorrowMut, hvb]; exact hne_l, fun B hB => by
            simp at hB; subst hB; simp [A_new, RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut]; exact hne0,
          Or.inl (by simpa [SymVal.containsLoanShr] using hv_s)⟩
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanShr, AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] at hc
    · intro ℓ hor
      rcases hor with hc | ⟨B, hB, hc⟩ | hc | ⟨B, hB, hc⟩
      · simp only [SymVal.containsLoanMut] at hc; exact Or.inl (by simpa [SymVal.containsLoanMut] using hc)
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanMut, AbsProjEntry.containsLoanMut, SymVal.containsLoanMut] at hc
        subst hc; exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
      · simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | hc
        · exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
        · exact Or.inr (Or.inl (by simp [SymVal.containsBorrowMut, hc]))
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] at hc
        subst hc; exact Or.inr (Or.inl (by simp [SymVal.containsBorrowMut]))
  | @reborrowMutLoanAbs Ω₁ h ℓ₀ ℓ_new ty aid regions hread _ _ _ hnoEr hfreshLoan hfreshAbs hwrite =>
    let A_new : RegionAbs := { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }
    have hAWF : AbsWF krate A_new := ⟨hnoEr, .nil, fun e he => by
      simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [AbsEntryWF]⟩
    have hne_nl : ℓ_new ≠ ℓ₀ := fun he => hfreshLoan
      (SymState.containsLoan_of_containsLoanMut ((srelWF_hole_read?_contains_env hread (SymVal.containsLoanMut ℓ_new)
        mutLoansInVal ℓ_new (mem_mutLoansInVal_iff ℓ_new) (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx))
        (by simp [SymVal.containsLoanMut, he])).elim Or.inl (Or.inr ∘ Or.inl)))
    refine srelWF_partialStateWF_write?_and_pushAbsList (As := [A_new]) hwf hread hwrite
      (ValWF.loanMut ℓ_new ty) (Or.inr rfl) (fun B hB => by simp at hB; subst hB; exact hAWF) (by simp)
      (fun B hB => by simp at hB; subst hB; exact hfreshAbs) (fun B hB => by simp at hB; subst hB; rfl)
      ?_ ?_ ?_ ?_ ?_ (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
    · intro σ; left; simp [A_new, valSymsInAbs, valSymsInAbsEntry, srelWF_symsInVal_ignored, srelWF_symsInVal_loanMut]
    · intro ℓ; by_cases hEq : ℓ = ℓ_new
      · subst hEq; right; exact ⟨hfreshLoan, by simp [A_new, srelWF_mutLoansInVal_loanMut, srelWF_shrLoansInVal_loanMut, mutLoansInAbs, shrLoansInAbs,
          mutLoansInAbsEntry, shrLoansInAbsEntry, srelWF_mutLoansInVal_ignored, srelWF_shrLoansInVal_ignored, hne_nl.symm]⟩
      · left; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, A_new, srelWF_mutLoansInVal_loanMut, srelWF_shrLoansInVal_loanMut,
          mutLoansInAbs, shrLoansInAbs, mutLoansInAbsEntry, shrLoansInAbsEntry, srelWF_mutLoansInVal_ignored,
          srelWF_shrLoansInVal_ignored, List.count_cons, List.count_nil]
        by_cases h0 : ℓ = ℓ₀ <;> (simp [hEq, h0, Ne.symm]; try omega)
    · intro ℓ; by_cases hEq : ℓ = ℓ_new
      · subst hEq; right; exact ⟨hfreshLoan.not_containsBorrowMut, hfreshLoan.not_containsLoanShr,
          by simp [A_new, srelWF_mutBorrowsInVal_loanMut, mutBorrowsInAbs, mutBorrowsInAbsEntry, srelWF_mutBorrowsInVal_ignored]⟩
      · left; simp [A_new, srelWF_mutBorrowsInVal_loanMut, mutBorrowsInAbs, mutBorrowsInAbsEntry, srelWF_mutBorrowsInVal_ignored, Ne.symm hEq]
    · intro ℓ hor; exfalso
      rcases hor with hc | ⟨B, hB, hc⟩
      · simp [SymVal.containsLoanShr] at hc
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanShr, AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] at hc
    · intro ℓ hor
      rcases hor with hc | ⟨B, hB, hc⟩ | hc | ⟨B, hB, hc⟩
      · simp [SymVal.containsLoanMut] at hc; subst hc; exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsLoanMut, AbsProjEntry.containsLoanMut, SymVal.containsLoanMut] at hc
        subst hc; exact Or.inl (by simp [SymVal.containsLoanMut])
      · simp [SymVal.containsBorrowMut] at hc
      · simp at hB; subst hB; simp [A_new, RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] at hc
        subst hc; exact Or.inr (Or.inr hfreshLoan.not_containsLoanShr)
  | @freshSharedLoan Ω' h v ℓ_new hread _ hnotInShr hnotLoanShr hnoLoans _ hnoRes _ _ hfreshLoan hwrite =>
    have hvWF := PartialStateWF_read?_hole hwf hread
    have hl := (SymVal.hasLoans_false_iff v).mp hnoLoans
    refine PartialStateWF_write?_hole hwf hread hwrite
      ((ValWF.loanShr_iff ℓ_new v).mpr ⟨hnotLoanShr, hvWF⟩)
      (Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInShr))
      (fun σ => Or.inl (by simp [symsInVal, collectInVal_loanShr]))
      (fun ℓ => Or.inl (by simp [mutLoansInVal, collectInVal_loanShr]))
      (fun ℓ => by
        by_cases hEq : ℓ = ℓ_new
        · subst hEq; right; exact ⟨hfreshLoan, by simp [shrLoansInVal, collectInVal_loanShr, hl.2]⟩
        · left; simp [shrLoansInVal, collectInVal_loanShr, Ne.symm hEq])
      (fun ℓ => Or.inl (by simp [mutBorrowsInVal, collectInVal_loanShr]))
      (fun ℓ hc => by
        simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | hv
        · exact ⟨by
              cases hcm : v.containsLoanMut ℓ with | false => exact by simp [SymVal.containsLoanMut, hcm] | true =>
              exact absurd ((srelWF_hole_read?_contains_env hread (SymVal.containsLoanMut ℓ) mutLoansInVal ℓ
                (mem_mutLoansInVal_iff ℓ) (fun C hx => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr hx)) hcm).elim
                Or.inl (Or.inr ∘ Or.inl)) hfreshLoan.not_containsLoanMut,
            by
              cases hcb : v.containsBorrowMut ℓ with | false => exact by simp [SymVal.containsBorrowMut, hcb] | true =>
              exact absurd ((srelWF_hole_read?_contains_env hread (SymVal.containsBorrowMut ℓ) mutBorrowsInVal ℓ
                (mem_mutBorrowsInVal_iff ℓ) (fun C hx => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr hx)) hcb).elim
                Or.inl (Or.inr ∘ Or.inl)) hfreshLoan.not_containsBorrowMut,
            Or.inr ⟨hfreshLoan.not_containsLoanMut, hfreshLoan.not_containsBorrowMut⟩⟩
        · have hv' : v.containsLoanShr ℓ = true := hv
          rw [← mem_shrLoansInVal_iff, hl.2] at hv'; cases hv')
      (fun ℓ hor => by
        rcases hor with hc | hc
        · exact Or.inl (by simpa [SymVal.containsLoanMut] using hc)
        · exact Or.inr (Or.inl (by simpa [SymVal.containsBorrowMut] using hc)))
      (fun ℓ hc => by
        have hres : v.containsBorrowRes ℓ = true := by simpa [SymVal.containsBorrowRes] using hc
        rw [← mem_resBorrowsInVal_iff, SymVal.hasResBorrow_false_imp v hnoRes] at hres; cases hres)
  | @freshSharedBorrow h ℓ snap u ty hread hfreshAnon _ =>
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfreshAnon
    have hΩs : Ω.containsLoanShr ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ)
      shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx))
      (by simp [SymVal.containsLoanShr])).elim Or.inl (Or.inr ∘ Or.inl)
    have hnoMix' : (Ω.setAnon u (.borrowShr ℓ ty)).NoMixedLoans :=
      srelWF_noMixedLoans_of_sub hwf.noMixedLoans
        (fun ℓ' hr => hr.elim Or.inl (fun h => h.elim (fun ⟨u', w, hu', hc⟩ => Or.inr (Or.inl (by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsLoanShr] at hc
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩)))
          (Or.inr ∘ Or.inr)))
        (fun ℓ' hr => hr.elim Or.inl (fun h => h.elim (fun ⟨u', w, hu', hc⟩ => Or.inr (Or.inl (by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsLoanMut] at hc
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩)))
          (Or.inr ∘ Or.inr)))
        (fun ℓ' hr => hr.elim Or.inl (fun h => h.elim (fun ⟨u', w, hu', hc⟩ => Or.inr (Or.inl (by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsBorrowMut] at hc
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩)))
          (Or.inr ∘ Or.inr)))
    exact
      { localsWF := hwf.localsWF
        anonsWF := fun u' w hu' => by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact ValWF.borrowShr ℓ ty
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hwf.anonsWF u' w hu'
        absWF := hwf.absWF
        allUniqueAbs := hwf.allUniqueAbs
        parentsWF := hwf.parentsWF.of_abs_eq rfl
        noMixedLoans := hnoMix'
        staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix' (fun _ => rfl)
          (fun ℓ' hr => Or.inl (hr.elim Or.inl (fun ⟨u', w, hu', hc⟩ => Or.inr (by
            by_cases huu : u' = u
            · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsBorrowRes] at hc
            · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩))))
          (fun _ _ _ hf => hf)
        uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
          rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
          have hins := count_flatMap_extTreeMap_insert Ω.anons symsInVal u (.borrowShr ℓ ty) σ
          rw [hfreshAnon] at hins; dsimp only at hins
          rw [srelWF_symsInVal_borrowShr, List.count_nil] at hins
          have hloc : (Ω.setAnon u (.borrowShr ℓ ty)).locals = Ω.locals := rfl
          have hab : (Ω.setAnon u (.borrowShr ℓ ty)).abs = Ω.abs := rfl
          simp only [SymState.absCountValSym, hloc, hab] at *
          change _ + ((Ω.anons.insert u _).toList.flatMap fun p => symsInVal p.2).count σ + _ ≤ _; omega
        uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ' => by
          rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
          have hM := count_flatMap_extTreeMap_insert Ω.anons mutLoansInVal u (.borrowShr ℓ ty) ℓ'
          have hS := count_flatMap_extTreeMap_insert Ω.anons shrLoansInVal u (.borrowShr ℓ ty) ℓ'
          rw [hfreshAnon] at hM hS; dsimp only at hM hS
          rw [srelWF_mutLoansInVal_borrowShr, List.count_nil] at hM
          rw [srelWF_shrLoansInVal_borrowShr, List.count_nil] at hS
          have hloc : (Ω.setAnon u (.borrowShr ℓ ty)).locals = Ω.locals := rfl
          have hab : (Ω.setAnon u (.borrowShr ℓ ty)).abs = Ω.abs := rfl
          have hst : (Ω.setAnon u (.borrowShr ℓ ty)).getStaticLoan? ℓ' = Ω.getStaticLoan? ℓ' := rfl
          rw [hloc, hab, hst]
          change _ + ((Ω.anons.insert u _).toList.flatMap fun p => mutLoansInVal p.2).count ℓ' + _ +
            (_ + ((Ω.anons.insert u _).toList.flatMap fun p => shrLoansInVal p.2).count ℓ' + _ + _) ≤ _; omega
        uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ' => by
          rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
          have hins := count_flatMap_extTreeMap_insert Ω.anons mutBorrowsInVal u (.borrowShr ℓ ty) ℓ'
          rw [hfreshAnon] at hins; dsimp only at hins
          rw [srelWF_mutBorrowsInVal_borrowShr, List.count_nil] at hins
          have hloc : (Ω.setAnon u (.borrowShr ℓ ty)).locals = Ω.locals := rfl
          have hab : (Ω.setAnon u (.borrowShr ℓ ty)).abs = Ω.abs := rfl
          rw [hloc, hab]
          change _ + ((Ω.anons.insert u _).toList.flatMap fun p => mutBorrowsInVal p.2).count ℓ' + _ ≤ _; omega }
  | @splitProjTuple A idx e pre suf repl hA huniq hes _ hsplit =>
    have hforTys : ∀ (isLoan : Bool) (σ : SymId) (rs : List RegionVar) (tys : List SymTy),
        ∀ x ∈ splitProjEntriesForTys isLoan σ rs tys,
          AbsEntryWF krate x ∧ valSymsInAbsEntry x = [] ∧ mutLoansInAbsEntry x = [] ∧
          shrLoansInAbsEntry x = [] ∧ mutBorrowsInAbsEntry x = [] := fun isLoan σ rs tys x hx => by
      simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
      rcases hx with ⟨ty, _, hty⟩
      split at hty <;> try contradiction
      injection hty with hx'; subst hx'
      rename_i hc; simp only [Bool.and_eq_true] at hc
      cases isLoan <;> exact ⟨hc.1, rfl, rfl, rfl, rfl⟩
    cases e with
    | projLoans σ ty rs =>
      cases ty <;> simp only [splitProjTupleEntry?] at hsplit <;> try contradiction
      split at hsplit <;> try contradiction
      injection hsplit with hr; subst hr
      exact srelWF_partialStateWF_updateAbsEntries_proj hwf hA huniq hes
        (fun x hx => (hforTys true σ rs _ x hx).1) ⟨rfl, rfl, rfl, rfl⟩
        (fun x hx => (hforTys true σ rs _ x hx).2)
    | projBorrows σ ty rs =>
      cases ty <;> simp only [splitProjTupleEntry?] at hsplit <;> try contradiction
      split at hsplit <;> try contradiction
      injection hsplit with hr; subst hr
      exact srelWF_partialStateWF_updateAbsEntries_proj hwf hA huniq hes
        (fun x hx => (hforTys false σ rs _ x hx).1) ⟨rfl, rfl, rfl, rfl⟩
        (fun x hx => (hforTys false σ rs _ x hx).2)
    | _ => simp [splitProjTupleEntry?] at hsplit
  | @splitProjAdt A idx e pre suf repl hA huniq hes _ hsplit =>
    have hforTys : ∀ (isLoan : Bool) (σ : SymId) (rs : List RegionVar) (tys : List SymTy),
        ∀ x ∈ splitProjEntriesForTys isLoan σ rs tys,
          AbsEntryWF krate x ∧ valSymsInAbsEntry x = [] ∧ mutLoansInAbsEntry x = [] ∧
          shrLoansInAbsEntry x = [] ∧ mutBorrowsInAbsEntry x = [] := fun isLoan σ rs tys x hx => by
      simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
      rcases hx with ⟨ty, _, hty⟩
      split at hty <;> try contradiction
      injection hty with hx'; subst hx'
      rename_i hc; simp only [Bool.and_eq_true] at hc
      cases isLoan <;> exact ⟨hc.1, rfl, rfl, rfl, rfl⟩
    cases e with
    | projLoans σ ty rs =>
      cases ty <;> simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit <;> try contradiction
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      injection hsp with hr; subst hr
      exact srelWF_partialStateWF_updateAbsEntries_proj hwf hA huniq hes
        (fun x hx => (hforTys true σ rs _ x hx).1) ⟨rfl, rfl, rfl, rfl⟩
        (fun x hx => (hforTys true σ rs _ x hx).2)
    | projBorrows σ ty rs =>
      cases ty <;> simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit <;> try contradiction
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      injection hsp with hr; subst hr
      exact srelWF_partialStateWF_updateAbsEntries_proj hwf hA huniq hes
        (fun x hx => (hforTys false σ rs _ x hx).1) ⟨rfl, rfl, rfl, rfl⟩
        (fun x hx => (hforTys false σ rs _ x hx).2)
    | _ => simp [splitProjAdtEntry?] at hsplit
  | @splitProjRegions A idx e pre suf repl R₁ R₂ hA huniq hes _ hsplit =>
    have hAWF := (hwf.absWF A (List.mem_of_find?_eq_some hA)).entriesWF e (hes ▸ by simp)
    have hprops : (valSymsInAbsEntry e = [] ∧ mutLoansInAbsEntry e = [] ∧ shrLoansInAbsEntry e = [] ∧ mutBorrowsInAbsEntry e = []) ∧
        (∀ x ∈ repl, AbsEntryWF krate x ∧ valSymsInAbsEntry x = [] ∧ mutLoansInAbsEntry x = [] ∧ shrLoansInAbsEntry x = [] ∧ mutBorrowsInAbsEntry x = []) := by
      cases e <;> simp only [splitProjRegionsEntry?] at hsplit <;> try contradiction
      all_goals split at hsplit <;> try contradiction
      all_goals injection hsplit with hr; subst hr
      all_goals
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hAWF, rfl, rfl, rfl, rfl⟩
        · simp only [List.mem_singleton] at hx'; subst hx'; exact ⟨hAWF, rfl, rfl, rfl, rfl⟩
    exact srelWF_partialStateWF_updateAbsEntries_proj hwf hA huniq hes
      (fun x hx => (hprops.2 x hx).1) hprops.1 (fun x hx => (hprops.2 x hx).2)
  | @mergeAbs A₁ A₂ A_merged hA₁ hA₂ hne huniq₁ huniq₂ hacyc hfresh hmerge _ _ _ _ =>
    exact srelWF_partialStateWF_merge_aux hwf hA₁ hA₂ hne huniq₁ huniq₂ hfresh rfl rfl (Or.inl rfl)
      hmerge (fun p hp hne₂ => by
        cases hr : Ω.parentsReachable p A₂.id with
        | false => rfl
        | true =>
          obtain ⟨rank, hrank⟩ := hwf.parentsWF.acyclic
          have h12 := srelWF_parentsReachable_of_parent hwf.allUniqueAbs hwf.parentsWF hrank
            (List.mem_of_find?_eq_some hA₁) hp hr
          rw [hacyc.1] at h12; cases h12) hacyc.2
  | @mergeParentChild A₁ A₂ A_merged hA₁ hA₂ hne _ _ huniq₁ huniq₂ hnoBack hnoIndirect hfresh hmerge _ _ _ _ =>
    exact srelWF_partialStateWF_merge_aux hwf hA₁ hA₂ hne huniq₁ huniq₂ hfresh
      (B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }) rfl rfl (Or.inr rfl)
      hmerge hnoIndirect hnoBack
  | @absEndSharedLoanDrop A idx ℓ snap pre suf hA huniq hes _ _ _ _ _ _ =>
    have hAWF := hwf.absWF A (List.mem_of_find?_eq_some hA)
    refine srelWF_partialStateWF_updateAbsEntries_shrink hwf hA huniq
      (fun x hx => hAWF.entriesWF x (hes ▸ (List.mem_append.mp hx).elim
        (fun h1 => List.mem_append_left _ (List.mem_append_left _ h1)) (fun h2 => List.mem_append_right _ h2)))
      (fun P _ _ _ x hx hPx => ⟨x, hes ▸ (List.mem_append.mp hx).elim
        (fun h1 => List.mem_append_left _ (List.mem_append_left _ h1)) (fun h2 => List.mem_append_right _ h2), hPx⟩)
      (fun g a => by rw [hes]; exact srelWF_flatMap_drop_one_le g pre (.loanShr ℓ snap) suf a)
  | @absEndDupSharedBorrow A idx ℓ ty₁ ty₂ pre suf hA huniq hes _ _ =>
    have hAWF := hwf.absWF A (List.mem_of_find?_eq_some hA)
    have hmem_sub : ∀ x ∈ pre ++ [.borrowShr ℓ ty₁] ++ suf, x ∈ A.entries := fun x hx => by
      rw [hes]; simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (h1 | (h1 | h1)) | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h1))
      · cases h1
      · exact Or.inr h2
    refine srelWF_partialStateWF_updateAbsEntries_shrink hwf hA huniq
      (fun x hx => hAWF.entriesWF x (hmem_sub x hx))
      (fun P _ _ _ x hx hPx => ⟨x, hmem_sub x hx, hPx⟩)
      (fun g a => by
        rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega)
  | @absPerm A es' hA huniq hperm =>
    have hAWF := hwf.absWF A (List.mem_of_find?_eq_some hA)
    refine srelWF_partialStateWF_updateAbsEntries_shrink hwf hA huniq
      (fun x hx => hAWF.entriesWF x (hperm.symm.subset hx))
      (fun P _ _ _ x hx hPx => ⟨x, hperm.symm.subset hx, hPx⟩)
      (fun g a => by rw [(cntPerm_flatMap hperm g).count_eq a])
  | @clearAbs A hA huniq hempty hparents _ hnoWaiter =>
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
    have hle_abs : ∀ (g : RegionAbs → List Nat) (a : Nat),
        ((Ω.removeAbs A.id).abs.flatMap g).count a ≤ (Ω.abs.flatMap g).count a := fun g a => by
      rw [(cntPerm_flatMap hpΩ g).count_eq a]; simp only [List.flatMap_cons, List.count_append]; omega
    exact srelWF_partialStateWF_of_abs_shrink hwf rfl rfl rfl
      (fun B hB => hwf.absWF B (hpΩ.symm.subset (.tail _ hB)))
      (hwf.allUniqueAbs.removeAbs A.id) (hwf.parentsWF.removeAbs_noWaiter hnoWaiter)
      (fun ℓ ⟨B, hB, hBc⟩ => ⟨B, hpΩ.symm.subset (.tail _ hB), hBc⟩)
      (fun ℓ ⟨B, hB, hBc⟩ => ⟨B, hpΩ.symm.subset (.tail _ hB), hBc⟩)
      (fun ℓ ⟨B, hB, hBc⟩ => ⟨B, hpΩ.symm.subset (.tail _ hB), hBc⟩)
      (hle_abs valSymsInAbs) (hle_abs mutLoansInAbs) (hle_abs shrLoansInAbs) (hle_abs mutBorrowsInAbs)
  | pushEmptyAbs hfresh hnoEr =>
    exact hwf.pushAbs ⟨hnoEr, .nil, fun _ h => by cases h⟩ hfresh (fun _ h => by cases h) (by simp)
      (fun _ h => by cases h) .nil (fun _ h => by cases h) .nil .nil (fun _ h => by cases h)
      .nil (fun _ h => by cases h) (fun _ h => by cases h)
  | @substLoan ℓ_new ℓ_old hfresh hvalid hnotStatic =>
    have hc_val := srelWF_substLoan_val_counts ℓ_new ℓ_old
    have hpL := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
    have hpA := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
    let fn := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
    have hloc_map : ∀ (g : SymVal → List Nat) (gl : LocalSlot → List Nat),
        (∀ v, g (v.substLoan ℓ_new ℓ_old) = (g v).map fn) →
        (∀ ty, gl (.dead ty) = []) → (∀ v, gl (.live v) = g v) →
        ((Ω.substLoan ℓ_new ℓ_old).locals.toList.flatMap (fun p => gl p.2)).Perm
          ((Ω.locals.toList.flatMap (fun p => gl p.2)).map fn) := fun g gl hg hd hl => by
      refine (cntPerm_flatMap hpL _).trans ?_; rw [List.flatMap_map, List.map_flatMap]
      induction Ω.locals.toList with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons]
        cases p.2 with
        | dead _ => simp [LocalSlot.substLoan, hd]; exact ih
        | live v => simp [LocalSlot.substLoan, hl, hg v]; exact List.Perm.append_left _ ih
    have han_map : ∀ (g : SymVal → List Nat),
        (∀ v, g (v.substLoan ℓ_new ℓ_old) = (g v).map fn) →
        ((Ω.substLoan ℓ_new ℓ_old).anons.toList.flatMap (fun p => g p.2)).Perm
          ((Ω.anons.toList.flatMap (fun p => g p.2)).map fn) := fun g hg => by
      refine (cntPerm_flatMap hpA _).trans ?_; rw [List.flatMap_map, List.map_flatMap]
      induction Ω.anons.toList with
      | nil => simp
      | cons p ps ih => simp only [List.flatMap_cons, hg p.2]; exact List.Perm.append_left _ ih
    have habs_map : ∀ (ga : RegionAbs → List Nat) (ge : AbsProjEntry → List Nat),
        (∀ A, ga A = A.entries.flatMap ge) → (∀ e, ge (e.substLoan ℓ_new ℓ_old) = (ge e).map fn) →
        ((Ω.substLoan ℓ_new ℓ_old).abs.flatMap ga) = (Ω.abs.flatMap ga).map fn := fun ga ge hga hge => by
      simp only [SymState.substLoan, List.flatMap_map, List.map_flatMap]; congr 1; funext A
      rw [hga (RegionAbs.substLoan ℓ_new ℓ_old A), hga A, RegionAbs.substLoan]; dsimp only
      rw [List.flatMap_map, List.map_flatMap]; congr 1; funext e; exact hge e
    have hML_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allMutLoans.count ℓ =
        if ℓ = ℓ_new then Ω.allMutLoans.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allMutLoans.count ℓ := fun ℓ => by
      have hz : Ω.allMutLoans.count ℓ_new = 0 :=
        List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ_new).mp hfresh.not_containsLoanMut)
      have hp : (Ω.substLoan ℓ_new ℓ_old).allMutLoans.Perm (Ω.allMutLoans.map fn) := by
        simp only [SymState.allMutLoans, List.map_append]
        refine List.Perm.append (List.Perm.append (hloc_map mutLoansInVal LocalSlot.mutLoans
          (fun v => (hc_val v).1) (fun _ => rfl) (fun _ => rfl))
          (han_map mutLoansInVal (fun v => (hc_val v).1))) ?_
        rw [habs_map mutLoansInAbs mutLoansInAbsEntry (fun _ => rfl) (fun e => by
          cases e <;> simp [fn, AbsProjEntry.substLoan, mutLoansInAbsEntry, (hc_val _).1])]
      rw [hp.count_eq ℓ]; exact srelWF_count_map_subst ℓ_new ℓ_old ℓ Ω.allMutLoans hz
    have hMB_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allMutBorrows.count ℓ =
        if ℓ = ℓ_new then Ω.allMutBorrows.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allMutBorrows.count ℓ := fun ℓ => by
      have hz : Ω.allMutBorrows.count ℓ_new = 0 :=
        List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ_new).mp hfresh.not_containsBorrowMut)
      have hp : (Ω.substLoan ℓ_new ℓ_old).allMutBorrows.Perm (Ω.allMutBorrows.map fn) := by
        simp only [SymState.allMutBorrows, List.map_append]
        refine List.Perm.append (List.Perm.append (hloc_map mutBorrowsInVal LocalSlot.mutBorrows
          (fun v => (hc_val v).2.1) (fun _ => rfl) (fun _ => rfl))
          (han_map mutBorrowsInVal (fun v => (hc_val v).2.1))) ?_
        rw [habs_map mutBorrowsInAbs mutBorrowsInAbsEntry (fun _ => rfl) (fun e => by
          cases e <;> simp [fn, AbsProjEntry.substLoan, mutBorrowsInAbsEntry, (hc_val _).2.1])]
      rw [hp.count_eq ℓ]; exact srelWF_count_map_subst ℓ_new ℓ_old ℓ Ω.allMutBorrows hz
    have hSL_eq : ∀ ℓ, (Ω.substLoan ℓ_new ℓ_old).allShrLoans.count ℓ =
        if ℓ = ℓ_new then Ω.allShrLoans.count ℓ_old else if ℓ = ℓ_old then 0 else Ω.allShrLoans.count ℓ := fun ℓ => by
      have hz : Ω.allShrLoans.count ℓ_new = 0 :=
        List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω ℓ_new).mp hfresh.not_containsLoanShr)
      have hst_new : (Ω.staticLoans.toList.map Prod.fst).count ℓ_new = 0 := by
        apply List.count_eq_zero.mpr; intro hm; obtain ⟨⟨k, ty⟩, hkm, rfl⟩ := List.mem_map.mp hm
        exact hfresh (Or.inr (Or.inr (Or.inl (by simp [(Ω.getStaticLoan?_eq_some_iff_mem_toList k ty).mpr hkm]))))
      have hst_old : (Ω.staticLoans.toList.map Prod.fst).count ℓ_old = 0 := by
        apply List.count_eq_zero.mpr; intro hm; obtain ⟨⟨k, ty⟩, hkm, rfl⟩ := List.mem_map.mp hm
        have hst := (Ω.getStaticLoan?_eq_some_iff_mem_toList k ty).mpr hkm; rw [hnotStatic] at hst; cases hst
      have h1 := (hloc_map shrLoansInVal LocalSlot.shrLoans (fun v => (hc_val v).2.2.1) (fun _ => rfl) (fun _ => rfl)).count_eq ℓ
      have h2 := (han_map shrLoansInVal (fun v => (hc_val v).2.2.1)).count_eq ℓ
      have h3 := habs_map shrLoansInAbs shrLoansInAbsEntry (fun _ => rfl) (fun e => by
        cases e <;> simp [fn, AbsProjEntry.substLoan, shrLoansInAbsEntry, (hc_val _).2.2.1])
      rw [count_allShrLoans_eq] at hz; rw [count_allShrLoans_eq, count_allShrLoans_eq]
      have h1c := srelWF_count_map_subst ℓ_new ℓ_old ℓ (Ω.locals.toList.flatMap fun p => p.2.shrLoans) (by omega)
      have h2c := srelWF_count_map_subst ℓ_new ℓ_old ℓ (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2) (by omega)
      have h3c := srelWF_count_map_subst ℓ_new ℓ_old ℓ (Ω.abs.flatMap shrLoansInAbs) (by omega)
      change _ + _ + (Ω.staticLoans.toList.map Prod.fst).count ℓ + ((Ω.substLoan ℓ_new ℓ_old).abs.flatMap shrLoansInAbs).count ℓ = _
      rw [h1, h2, h3, h1c, h2c, h3c]
      by_cases hn : ℓ = ℓ_new
      · subst hn; simp only [↓reduceIte] at h1c h2c h3c ⊢; rw [hst_new, hst_old]
      · by_cases ho : ℓ = ℓ_old
        · subst ho; simp only [hn, ↓reduceIte] at h1c h2c h3c ⊢; rw [hst_old]
        · simp only [hn, ho, ↓reduceIte] at h1c h2c h3c ⊢; rw [count_allShrLoans_eq Ω ℓ]
    have hcontains_subst : ∀ ℓ,
        ((Ω.substLoan ℓ_new ℓ_old).containsLoanShr ℓ ↔ if ℓ = ℓ_new then Ω.containsLoanShr ℓ_old else if ℓ = ℓ_old then False else Ω.containsLoanShr ℓ) ∧
        ((Ω.substLoan ℓ_new ℓ_old).containsLoanMut ℓ ↔ if ℓ = ℓ_new then Ω.containsLoanMut ℓ_old else if ℓ = ℓ_old then False else Ω.containsLoanMut ℓ) ∧
        ((Ω.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ ↔ if ℓ = ℓ_new then Ω.containsBorrowMut ℓ_old else if ℓ = ℓ_old then False else Ω.containsBorrowMut ℓ) := fun ℓ => by
      rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff, hSL_eq ℓ]
      rw [← mem_allMutLoans_iff_containsLoanMut, ← List.count_pos_iff, hML_eq ℓ]
      rw [← mem_allMutBorrows_iff_containsBorrowMut, ← List.count_pos_iff, hMB_eq ℓ]
      refine ⟨?_, ?_, ?_⟩
      all_goals
        by_cases hn : ℓ = ℓ_new
        · subst hn; simp only [↓reduceIte, List.count_pos_iff, mem_allShrLoans_iff_containsLoanShr,
            mem_allMutLoans_iff_containsLoanMut, mem_allMutBorrows_iff_containsBorrowMut]
        · by_cases ho : ℓ = ℓ_old
          · subst ho; simp [hn]
          · simp only [hn, ho, ↓reduceIte, List.count_pos_iff, mem_allShrLoans_iff_containsLoanShr,
              mem_allMutLoans_iff_containsLoanMut, mem_allMutBorrows_iff_containsBorrowMut]
    have hnoMix' : (Ω.substLoan ℓ_new ℓ_old).NoMixedLoans := fun ℓ hs => by
      rw [(hcontains_subst ℓ).1] at hs
      rw [(hcontains_subst ℓ).2.1, (hcontains_subst ℓ).2.2]
      by_cases hn : ℓ = ℓ_new
      · subst hn; simp only [↓reduceIte] at hs ⊢; exact hwf.noMixedLoans ℓ_old hs
      · by_cases ho : ℓ = ℓ_old
        · subst ho; simp [hn] at hs
        · simp only [hn, ho, ↓reduceIte] at hs ⊢; exact hwf.noMixedLoans ℓ hs
    refine
      { localsWF := fun x s hx => by
          simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
          rcases hx with ⟨s₀, hs₀, rfl⟩; exact (hwf.localsWF x s₀ hs₀).substLoan ℓ_new ℓ_old
        anonsWF := fun u v hu => by
          simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
          rcases hu with ⟨v₀, hv₀, rfl⟩; exact (hwf.anonsWF u v₀ hv₀).substLoan ℓ_new ℓ_old
        absWF := fun A hA => by
          obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA; exact (hwf.absWF A₀ hA₀).substLoan ℓ_new ℓ_old
        allUniqueAbs := hwf.allUniqueAbs.substLoan ℓ_new ℓ_old
        parentsWF := hwf.parentsWF.substLoan ℓ_new ℓ_old
        noMixedLoans := hnoMix'
        staticLoansWF := fun ℓ ty hget => by
          simp only [SymState.substLoan_getStaticLoan?] at hget
          have hne_n : ℓ ≠ ℓ_new := fun he => by subst he; exact hfresh (Or.inr (Or.inr (Or.inl (by simp [hget]))))
          have hne_o : ℓ ≠ ℓ_old := fun he => by subst he; rw [hnotStatic] at hget; cases hget
          have hs0 := hwf.staticLoansWF ℓ ty hget
          refine ⟨by rw [(hcontains_subst ℓ).2.1]; simp [hne_n, hne_o, hs0.1],
                  by rw [(hcontains_subst ℓ).2.2]; simp [hne_n, hne_o, hs0.2.1], ?_⟩
          rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩)
          · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
            rcases hx with ⟨s₀, hs₀, hsEq⟩; cases s₀ with
            | dead _ => simp [LocalSlot.substLoan] at hsEq
            | live v₀ =>
              simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at hsEq; subst hsEq
              rw [← mem_resBorrowsInVal_iff, (hc_val v₀).2.2.2.2.1, List.mem_map] at hv
              rcases hv with ⟨ℓ', hℓ', hfn⟩
              have hℓeq : ℓ' = ℓ := by
                change (if ℓ' == ℓ_old then ℓ_new else ℓ') = ℓ at hfn
                split at hfn; exact absurd hfn.symm hne_n; exact hfn
              subst hℓeq; exact hs0.2.2 (Or.inl ⟨x, v₀, hs₀, (mem_resBorrowsInVal_iff ℓ' v₀).mp hℓ'⟩)
          · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
            rcases hu with ⟨v₀, hv₀, rfl⟩
            rw [← mem_resBorrowsInVal_iff, (hc_val v₀).2.2.2.2.1, List.mem_map] at hv
            rcases hv with ⟨ℓ', hℓ', hfn⟩
            have hℓeq : ℓ' = ℓ := by
              change (if ℓ' == ℓ_old then ℓ_new else ℓ') = ℓ at hfn
              split at hfn; exact absurd hfn.symm hne_n; exact hfn
            subst hℓeq; exact hs0.2.2 (Or.inr ⟨u, v₀, hv₀, (mem_resBorrowsInVal_iff ℓ' v₀).mp hℓ'⟩)
        uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
          rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
          have h1 : ((Ω.substLoan ℓ_new ℓ_old).locals.toList.flatMap (fun p => p.2.syms)).Perm
              (Ω.locals.toList.flatMap (fun p => p.2.syms)) := by
            refine (cntPerm_flatMap hpL _).trans ?_; rw [List.flatMap_map]
            have heq : (fun p : LocalId × LocalSlot => (p.2.substLoan ℓ_new ℓ_old).syms) = (fun p => p.2.syms) := by
              funext ⟨_, s⟩; cases s with
              | dead _ => rfl
              | live v => simp [LocalSlot.substLoan, LocalSlot.syms, (hc_val v).2.2.2.2.2]
            rw [heq]
          have h2 : ((Ω.substLoan ℓ_new ℓ_old).anons.toList.flatMap (fun p => symsInVal p.2)).Perm
              (Ω.anons.toList.flatMap (fun p => symsInVal p.2)) := by
            refine (cntPerm_flatMap hpA _).trans ?_; rw [List.flatMap_map]
            have heq : (fun p : LLBC.Unnamed × SymVal => symsInVal (p.2.substLoan ℓ_new ℓ_old)) = (fun p => symsInVal p.2) := by
              funext ⟨_, v⟩; exact (hc_val v).2.2.2.2.2
            rw [heq]
          have h3 : (Ω.substLoan ℓ_new ℓ_old).absCountValSym σ = Ω.absCountValSym σ := by
            simp only [SymState.absCountValSym, SymState.substLoan, List.map_map, Function.comp_def]
            congr 1; apply List.map_congr_left; intro A _; congr 1
            simp only [valSymsInAbs, RegionAbs.substLoan, List.flatMap_map]
            congr 1; funext e; cases e <;> simp [AbsProjEntry.substLoan, valSymsInAbsEntry, (hc_val _).2.2.2.2.2]
          rw [h1.count_eq σ, h2.count_eq σ, h3]
        uniqueLoanDefs := by
          rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]
          intro ℓ; rw [SymState.allLoanDefs, List.count_append, hML_eq ℓ, hSL_eq ℓ]
          have hu := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs
          have hO := hu ℓ_old; have hℓ := hu ℓ
          simp only [SymState.allLoanDefs, List.count_append] at hO hℓ
          by_cases hn : ℓ = ℓ_new
          · subst hn; simp [hO]
          · by_cases ho : ℓ = ℓ_old
            · subst ho; simp [hn]
            · simp [hn, ho, hℓ]
        uniqueBorrowMut := by
          rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one]
          intro ℓ; rw [hMB_eq ℓ]
          have hu := (nodup_iff_count_le_one Ω.allMutBorrows).mp
            ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut)
          split <;> try split
          · exact hu ℓ_old
          · omega
          · exact hu ℓ }

/-! ### 2.3 `CountingWF` & `StateWF` Preservation Across All `StateRelStepRel` Constructors -/

private theorem srelWF_shrBorrowsInVal_bot (ty : SymTy) : shrBorrowsInVal (.bot ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]

private theorem srelWF_countSymBRegion_eq_zero_of_hasNoSymB :
    ∀ {v : SymVal}, v.hasNoSymB = true → ∀ σ ρ, v.countSymBRegion σ ρ = 0 := by
  intro v h σ ρ
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB] at h
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [SymVal.countSymBRegion]
  | box inner ih | borrowMut _ inner ih | loanShr _ inner ih =>
    have hb := ih (by simpa [SymVal.hasNoSymB] using h)
    conv => lhs; rw [SymVal.countSymBRegion.eq_def]
    exact hb
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
    rw [SymVal.countSymBRegion.eq_def]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
    have hmem : ∀ f ∈ fs, f.countSymBRegion σ ρ = 0 := fun f hf => ih f hf (by
      cases hx : f.hasNoSymB
      · exact absurd hx (h ⟨f, hf⟩)
      · rfl)
    clear ih h
    induction fs with
    | nil => simp
    | cons f rest ihr =>
      simp [hmem f (.head _), ihr (fun g hg => hmem g (.tail _ hg))]

private theorem srelWF_countingWF_valToSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal}
    {σ : SymId} {ty : SymTy} {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v)
    (hnoLoans : v.hasNoLoans = true) (hnoSymB : v.hasNoSymB = true)
    (hfreshSym : Ω.SymFresh σ) (htoAbs : ToAbs krate opaqueAdts v As)
    (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid) :
    CountingWF ext (Ω_mid.pushAbs
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }) := by
  let A_new : RegionAbs :=
    { id := aid, regions, entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
  have habs₁ := SymHole.write?_abs_eq hwrite
  have hstat₁ := SymHole.write?_staticLoans_eq hwrite
  have hl_v := (SymVal.hasLoans_false_iff v).mp (by simpa [SymVal.hasNoLoans] using hnoLoans)
  have hcnts := ToAbs.counts htoAbs
  have hmaskAs := ToAbs.maskWF htoAbs
  have hmL_A : ∀ ℓ, (mutLoansInAbs A_new).count ℓ = 0 := fun ℓ => by
    simp only [A_new, mutLoansInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
    rw [show (ty.projRegions.flatMap fun r => mutLoansInAbsEntry (.projLoans σ ty [r])).count ℓ = 0 from by
      simp [mutLoansInAbsEntry, srelWF_flatMap_const_nil], Nat.add_zero,
      srelWF_flatMap_entries_count mutLoansInAbsEntry]
    have h1 := hcnts.1 ℓ; rw [show (As.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry)).count ℓ =
      (As.flatMap mutLoansInAbs).count ℓ from rfl, h1, hl_v.1]; rfl
  have hsL_A : ∀ ℓ, (shrLoansInAbs A_new).count ℓ = 0 := fun ℓ => by
    simp only [A_new, shrLoansInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
    rw [show (ty.projRegions.flatMap fun r => shrLoansInAbsEntry (.projLoans σ ty [r])).count ℓ = 0 from by
      simp [shrLoansInAbsEntry, srelWF_flatMap_const_nil], Nat.add_zero,
      srelWF_flatMap_entries_count shrLoansInAbsEntry]
    have h1 := hcnts.2.2.1 ℓ; rw [show (As.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry)).count ℓ =
      (As.flatMap shrLoansInAbs).count ℓ from rfl, h1, hl_v.2]; rfl
  have hmB_A : ∀ ℓ, (mutBorrowsInAbs A_new).count ℓ = (mutBorrowsInVal v).count ℓ := fun ℓ => by
    simp only [A_new, mutBorrowsInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
    rw [show (ty.projRegions.flatMap fun r => mutBorrowsInAbsEntry (.projLoans σ ty [r])).count ℓ = 0 from by
      simp [mutBorrowsInAbsEntry, srelWF_flatMap_const_nil], Nat.add_zero,
      srelWF_flatMap_entries_count mutBorrowsInAbsEntry]
    exact hcnts.2.1 ℓ
  have hsB_A : ∀ ℓ, (shrBorrowsInAbs A_new ++ resBorrowsInAbs A_new).count ℓ = (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ := fun ℓ => by
    simp only [A_new, shrBorrowsInAbs, resBorrowsInAbs, List.flatMap_append, List.count_append, List.flatMap_map]
    rw [show (ty.projRegions.flatMap fun r => shrBorrowsInAbsEntry (.projLoans σ ty [r])).count ℓ = 0 from by
      simp [shrBorrowsInAbsEntry, srelWF_flatMap_const_nil],
      show (ty.projRegions.flatMap fun r => resBorrowsInAbsEntry (.projLoans σ ty [r])).count ℓ = 0 from by
      simp [resBorrowsInAbsEntry, srelWF_flatMap_const_nil]]
    rw [Nat.add_zero, Nat.add_zero, srelWF_flatMap_entries_count shrBorrowsInAbsEntry, srelWF_flatMap_entries_count resBorrowsInAbsEntry]
    have h1 := hcnts.2.2.2.1 ℓ; have h2 := hcnts.2.2.2.2.1 ℓ
    change (As.flatMap shrBorrowsInAbs).count ℓ + (As.flatMap resBorrowsInAbs).count ℓ =
      (shrBorrowsInVal v).count ℓ + (resBorrowsInVal v).count ℓ
    omega
  have hML_eq : ∀ ℓ, (Ω_mid.pushAbs A_new).allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
    rw [count_allMutLoans_eq, count_allMutLoans_eq]
    simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, habs₁, hmL_A ℓ, hl_v.1, srelWF_mutLoansInVal_symB, List.count_nil] at hb ⊢; omega
  have hMB_eq : ∀ ℓ, (Ω_mid.pushAbs A_new).allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
    simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, habs₁, hmB_A ℓ, srelWF_mutBorrowsInVal_symB, List.count_nil] at hb ⊢; omega
  have hSL_eq : ∀ ℓ, (Ω_mid.pushAbs A_new).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, habs₁, hstat₁, hsL_A ℓ, hl_v.2, srelWF_shrLoansInVal_symB, List.count_nil] at hb ⊢; omega
  have hsrb_bal : ∀ ℓ,
      ((Ω_mid.pushAbs A_new).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      ((Ω_mid.pushAbs A_new).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ +
      (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite (fun s => s.shrBorrows ++ s.resBorrows)
      (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ (fun _ => rfl)
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C v ℓ; have h4 := count_resBorrowsInVal_plug C v ℓ
        simp only [List.count_append] at *; omega)
    have h0 : shrBorrowsInVal (.symB σ ty) ++ resBorrowsInVal (.symB σ ty) = [] := by
      rw [shrBorrowsInVal, resBorrowsInVal, collectInVal.eq_def]; simp [collectInVal]
    rw [h0, List.count_nil] at hb
    exact hb
  have hSRB_eq : ∀ ℓ, (Ω_mid.pushAbs A_new).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
    have hb := hsrb_bal ℓ
    have hA := hsB_A ℓ
    rw [List.count_append] at hA
    dsimp only [SymState.pushAbs] at hb ⊢
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, habs₁]
    omega
  have hv_ext0 : ∀ ℓ ∈ ext.shrLoans, (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0 :=
    srelWF_hole_read?_extShr_zero hc.shrBacked hread
  have hnotExtProj : ∀ ρ, (σ, ρ) ∉ ext.projs := fun ρ hm => by
    obtain ⟨B, hB, _, τ, R, heB, _⟩ := hc.projCov.extProjInNonEndAbs (σ, ρ) hm
    exact hfreshSym (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ τ R, heB, by simp [AbsProjEntry.containsSym]⟩⟩))
  have hprojL_A : ∀ σ' ρ, A_new.countProjLoanRegion σ' ρ =
      if σ' = σ ∧ ρ ∈ ty.projRegions then 1 else 0 := fun σ' ρ => by
    simp only [A_new, RegionAbs.countProjLoanRegion, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have h0 : (As.flatMap RegionAbs.entries |>.map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum = 0 := by
      rw [srelWF_sum_map_entries]; exact hcnts.2.2.2.2.2.1 σ' ρ
    rw [h0, Nat.zero_add]
    simp only [AbsProjEntry.countProjLoanRegion]
    by_cases hs : σ' = σ
    · subst hs; simp only [beq_self_eq_true, Bool.true_and, true_and]
      exact srelWF_sum_if_nodup (SymTy.projRegions_nodup ty) ρ
    · simp only [hs, false_and, ↓reduceIte, beq_false_of_ne (Ne.symm hs), Bool.false_and, Bool.false_eq_true]
      exact srelWF_sum_const_zero ty.projRegions
  have hprojB_A : ∀ σ' ρ, ρ ≠ .erased → A_new.countProjBorrowRegion σ' ρ = 0 := fun σ' ρ hne => by
    simp only [A_new, RegionAbs.countProjBorrowRegion, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have h1 : (As.flatMap RegionAbs.entries |>.map (AbsProjEntry.countProjBorrowRegion σ' ρ)).sum = v.countSymBRegion σ' ρ := by
      rw [srelWF_sum_map_entries]; exact hcnts.2.2.2.2.2.2.1 σ' ρ hne
    have h2 : (ty.projRegions.map (fun r => AbsProjEntry.countProjBorrowRegion σ' ρ (.projLoans σ ty [r]))).sum = 0 := by
      simp [AbsProjEntry.countProjBorrowRegion, srelWF_sum_const_zero]
    rw [h1, h2, srelWF_countSymBRegion_eq_zero_of_hasNoSymB hnoSymB]
  exact
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            rw [hML_eq ℓ] at hp
            exact hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            rw [hSL_eq ℓ] at hp
            exact hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
            exact ⟨B, by simp [SymState.pushAbs, habs₁, hB], hcan, hcB⟩
          extShrNotOutside := fun ℓ hl => by
            have hb := hsrb_bal ℓ; have hz := hv_ext0 ℓ hl
            have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
            have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
            dsimp only [SymState.pushAbs] at hb
            refine ⟨(cntLocalShrResCount_eq_zero_iff _ ℓ).mp (by change (Ω_mid.locals.toList.flatMap _).count ℓ = 0; omega),
                    (cntAnonShrResCount_eq_zero_iff _ ℓ).mp (by change (Ω_mid.anons.toList.flatMap _).count ℓ = 0; omega), ?_⟩
            rintro ⟨B, hB, hcan, hcB⟩
            simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, habs₁] at hB
            rcases hB with hB | rfl
            · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hB, hcan, hcB⟩
            · have hpos := (cntRegionAbs_containsBorrowShrRes_iff A_new ℓ).mp hcB
              have hA := hsB_A ℓ
              have hz' := hv_ext0 ℓ hl
              omega
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
            rw [hSRB_eq ℓ] at hpos; rw [hSL_eq ℓ]
            exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            rw [hML_eq ℓ] at hp
            exact hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            rw [hSL_eq ℓ] at hp
            exact hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ => by
            dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB_eq ℓ, hML_eq ℓ]; exact hc.mutCons.countEq ℓ
          loanCountLe := fun ℓ => by
            dsimp only [mutLoanCount]; rw [hML_eq ℓ]; exact hc.mutCons.loanCountLe ℓ }
      projCov :=
        { maskWF := fun B hB e he => by
            simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, habs₁] at hB
            rcases hB with hB | rfl
            · exact hc.projCov.maskWF B hB e he
            · rcases List.mem_append.mp he with he1 | he2
              · obtain ⟨C, hC, heC⟩ := List.mem_flatMap.mp he1
                exact hmaskAs C hC e heC
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he2
                have hner : r ≠ .erased := fun h' => SymTy.not_erased_mem_projRegions ty (h' ▸ hr)
                exact ⟨by simp, by simp, by simp [hner.symm], fun ρ hρ => by
                  simp only [List.mem_singleton] at hρ; subst hρ; exact (srelWF_mem_projRegions_iff hner).mp hr⟩
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have hne : p.1 ≠ σ := fun he => hnotExtProj p.2 (he ▸ hp)
            simp only [projLoanRegionCount, SymState.pushAbs, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, habs₁]
            rw [hprojL_A p.1 p.2]; simp only [hne, false_and, ↓reduceIte, Nat.add_zero]
            exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
            exact ⟨B, by simp [SymState.pushAbs, habs₁, hB], hcan, τ, R, heB, hpR⟩
          conservation := fun σ' ρ hne => by
            have hbal := cntWrite?_hole_sum_bal hread hwrite (LocalSlot.countSymBRegion σ' ρ) (SymVal.countSymBRegion σ' ρ)
              (fun _ => rfl) (fun C w => by
                have h1 := SymVal.countSymBRegion_plug σ' ρ C w
                have h2 := SymVal.countSymBRegion_plug σ' ρ C v; omega)
            rw [srelWF_countSymBRegion_eq_zero_of_hasNoSymB hnoSymB σ' ρ] at hbal
            have hw_sb : (SymVal.symB σ ty).countSymBRegion σ' ρ =
                if σ' = σ ∧ ρ ∈ ty.projRegions then 1 else 0 := by
              rw [SymVal.countSymBRegion.eq_def]
              simp only [bne_iff_ne.mpr hne, Bool.and_true]
              by_cases hs : σ' = σ
              · subst hs; simp only [beq_self_eq_true, Bool.true_and, true_and]
                by_cases hcon : ty.containsRegion ρ = true
                · simp [hcon, (srelWF_mem_projRegions_iff hne).mpr hcon]
                · have hnm : ρ ∉ ty.projRegions := fun hm => hcon ((srelWF_mem_projRegions_iff hne).mp hm)
                  simp [Bool.eq_false_iff.mpr hcon, hnm]
              · simp [hs, beq_false_of_ne (Ne.symm hs)]
            have hpl : projLoanRegionCount (Ω_mid.pushAbs A_new) σ' ρ =
                projLoanRegionCount Ω σ' ρ + (if σ' = σ ∧ ρ ∈ ty.projRegions then 1 else 0) := by
              simp only [projLoanRegionCount, SymState.pushAbs, List.map_append, List.map_cons, List.map_nil,
                List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, habs₁, hprojL_A σ' ρ]
            have hpb : projBorrowRegionCount (Ω_mid.pushAbs A_new) σ' ρ =
                projBorrowRegionCount Ω σ' ρ + (if σ' = σ ∧ ρ ∈ ty.projRegions then 1 else 0) := by
              dsimp only [projBorrowRegionCount]
              have hloc : (Ω_mid.pushAbs A_new).locals = Ω_mid.locals := rfl
              have han : (Ω_mid.pushAbs A_new).anons = Ω_mid.anons := rfl
              rw [hloc, han]
              simp only [SymState.pushAbs, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                List.sum_cons, List.sum_nil, Nat.add_zero, habs₁, hprojB_A σ' ρ hne]
              rw [hw_sb] at hbal; omega
            have hc0 := hc.projCov.conservation σ' ρ hne
            dsimp only [A_new] at hpl hpb
            by_cases hs : σ' = σ ∧ ρ ∈ ty.projRegions
            · rcases hs with ⟨rfl, hr⟩
              have hzL := projLoanRegionCount_eq_zero_of_symFresh ρ hfreshSym
              have hcE : ext.projs.count (σ', ρ) = 0 := List.count_eq_zero.mpr (hnotExtProj ρ)
              simp only [and_self, hr, ↓reduceIte] at hpl hpb
              exact ⟨by omega, by omega⟩
            · simp only [hs, ↓reduceIte, Nat.add_zero] at hpl hpb
              exact ⟨by omega, by omega⟩ }
      extMutShrDisj := hc.extMutShrDisj }

private theorem srelWF_countingWF_eraseAllAnons_aux {ext : ExtSigEnv} :
    ∀ (xs : List (LLBC.Unnamed × SymVal)) (Ω : SymState),
      CountingWF ext Ω → (xs.map Prod.fst).Nodup → (∀ p ∈ xs, Ω.getAnon? p.1 = some p.2) →
      CountingWF ext
        { Ω with anons := xs.foldl (fun acc (p : LLBC.Unnamed × SymVal) =>
          if p.2.hasNoLoansOrBorrows then acc.erase p.1 else acc) Ω.anons }
  | [], _, hc, _, _ => hc
  | (u, v) :: rest, Ω, hc, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hnlb : v.hasNoLoansOrBorrows = true
    · simp only [hnlb, ↓reduceIte]
      change CountingWF ext { (Ω.eraseAnon u) with anons := rest.foldl (fun acc (p : LLBC.Unnamed × SymVal) =>
        if p.2.hasNoLoansOrBorrows then acc.erase p.1 else acc) (Ω.eraseAnon u).anons }
      refine srelWF_countingWF_eraseAllAnons_aux rest (Ω.eraseAnon u)
        (hc.eraseAnon (hmem (u, v) (.head _)) hnlb) hnd.2 fun p hp => ?_
      have hne : p.1 ≠ u := fun h => hnd.1 (List.mem_map.mpr ⟨p, hp, h⟩)
      rw [SymState.getAnon?_eraseAnon_ne Ω hne.symm]; exact hmem p (.tail _ hp)
    · have hf : v.hasNoLoansOrBorrows = false := Bool.eq_false_iff.mpr hnlb
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact srelWF_countingWF_eraseAllAnons_aux rest Ω hc hnd.2 fun p hp => hmem p (.tail _ hp)

private theorem srelWF_countingWF_of_toAbs_counts {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {v : SymVal} {As : List RegionAbs}
    (hc : CountingWF ext Ω) (hto : ToAbs krate opaqueAdts v As)
    (hML : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ)
    (hMB : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ)
    (hSL : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ)
    (hSRB : ∀ ℓ, Ω'.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ)
    (hLoc0 : ∀ ℓ ∈ ext.shrLoans, (Ω'.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ = 0)
    (hAn0 : ∀ ℓ ∈ ext.shrLoans, (Ω'.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ = 0)
    (hPL : ∀ σ ρ, projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ)
    (hPB : ∀ σ ρ, ρ ≠ .erased → projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ)
    (habs_sub : ∀ B ∈ Ω.abs, B.canEnd = false → B ∈ Ω'.abs)
    (habs_mem : ∀ B ∈ Ω'.abs, B ∈ Ω.abs ∨ B ∈ As)
    (hv_ext : ∀ ℓ ∈ ext.shrLoans, (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0) :
    CountingWF ext Ω' := by
  have hcnts := ToAbs.counts hto
  have hpars := ToAbs.parents_nil_canEnd_true hto
  have hmask := ToAbs.maskWF hto
  refine cntCountingWF_of_counts hc hML hMB (fun ℓ => Nat.le_of_eq (hSL ℓ))
    (fun ℓ hpos => by
      rw [hSL ℓ]; rw [hSRB ℓ] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => let ⟨B, hB, hcB, hb⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl; ⟨B, habs_sub B hB hcB, hcB, hb⟩)
    (fun ℓ hl => ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ).mp (hLoc0 ℓ hl),
      (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mp (hAn0 ℓ hl),
      fun ⟨B, hB, hcB, hb⟩ => (habs_mem B hB).elim
        (fun h1 => (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, h1, hcB, hb⟩)
        (fun h2 => by
          rw [cntRegionAbs_containsBorrowShrRes_iff] at hb
          have h0 : (As.flatMap shrBorrowsInAbs).count ℓ + (As.flatMap resBorrowsInAbs).count ℓ = 0 := by
            rw [hcnts.2.2.2.1 ℓ, hcnts.2.2.2.2.1 ℓ]; simpa [List.count_append] using hv_ext ℓ hl
          have hle_mem : ∀ {g : RegionAbs → List Nat} {B : RegionAbs} (Xs : List RegionAbs) {ℓ : Nat},
              B ∈ Xs → (g B).count ℓ ≤ (Xs.flatMap g).count ℓ := fun {g B} Xs {ℓ} hB => by
            induction Xs with
            | nil => cases hB
            | cons X Xs ih =>
              simp only [List.flatMap_cons, List.count_append]
              rcases List.mem_cons.mp hB with rfl | htl
              · omega
              · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)
          have hle1 := hle_mem (g := shrBorrowsInAbs) As (ℓ := ℓ) h2
          have hle2 := hle_mem (g := resBorrowsInAbs) As (ℓ := ℓ) h2
          rw [List.count_append] at hb; omega)⟩)
    (fun B hB e he => (habs_mem B hB).elim (fun h1 => hc.projCov.maskWF B h1 e he) (fun h2 => hmask B h2 e he))
    (fun σ ρ _ => hPL σ ρ) hPB
    (fun p hp => let ⟨B, hB, hcB, τ, R, he, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      ⟨B, habs_sub B hB hcB, hcB, τ, R, he, hpR⟩)

private theorem srelWF_countingWF_anonToAbs {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {As : List RegionAbs}
    (hc : CountingWF ext Ω) (hlook : Ω.getAnon? u = some v) (hto : ToAbs krate opaqueAdts v As) :
    CountingWF ext ((Ω.eraseAnon u).pushAbsList As) := by
  have hcnts := ToAbs.counts hto
  have hbal : ∀ (fv : SymVal → List Nat) (ga : RegionAbs → List Nat) (a : Nat),
      (As.flatMap ga).count a = (fv v).count a →
      (((Ω.eraseAnon u).pushAbsList As).anons.toList.flatMap (fun p => fv p.2)).count a +
        (((Ω.eraseAnon u).pushAbsList As).abs.flatMap ga).count a =
      (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (Ω.abs.flatMap ga).count a := fun fv ga a heq => by
    have her := count_flatMap_extTreeMap_erase Ω.anons fv u a
    simp only [SymState.getAnon?] at hlook; rw [hlook] at her; dsimp only at her
    simp only [SymState.pushAbsList, SymState.eraseAnon, List.flatMap_append, List.count_append]; omega
  refine srelWF_countingWF_of_toAbs_counts hc hto
    (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq]; have := hbal mutLoansInVal mutLoansInAbs ℓ (hcnts.1 ℓ); simp only [SymState.pushAbsList, SymState.eraseAnon] at this ⊢; omega)
    (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]; have := hbal mutBorrowsInVal mutBorrowsInAbs ℓ (hcnts.2.1 ℓ); simp only [SymState.pushAbsList, SymState.eraseAnon] at this ⊢; omega)
    (fun ℓ => by rw [count_allShrLoans_eq, count_allShrLoans_eq]; have := hbal shrLoansInVal shrLoansInAbs ℓ (hcnts.2.2.1 ℓ); simp only [SymState.pushAbsList, SymState.eraseAnon] at this ⊢; omega)
    (fun ℓ => by
      rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
      have := hbal (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A) ℓ (by
        have ha : ∀ (Xs : List RegionAbs), (Xs.flatMap fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ =
            (Xs.flatMap shrBorrowsInAbs).count ℓ + (Xs.flatMap resBorrowsInAbs).count ℓ := fun Xs => by
          induction Xs with | nil => simp | cons _ _ ih => simp only [List.flatMap_cons, List.count_append] at *; omega
        rw [ha, List.count_append, hcnts.2.2.2.1 ℓ, hcnts.2.2.2.2.1 ℓ])
      simp only [SymState.pushAbsList, SymState.eraseAnon] at this ⊢; omega)
    (fun ℓ hl => (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1)
    (fun ℓ hl => by
      have her := count_flatMap_extTreeMap_erase Ω.anons (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) u ℓ
      simp only [SymState.getAnon?] at hlook; rw [hlook] at her; dsimp only at her
      have h0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      change ((Ω.anons.erase u).toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ = 0; omega)
    (fun σ ρ => by
      simp only [projLoanRegionCount, SymState.pushAbsList, SymState.eraseAnon, List.map_append, List.sum_append, hcnts.2.2.2.2.2.1 σ ρ, Nat.add_zero])
    (fun σ ρ hne => by
      dsimp only [projBorrowRegionCount]
      have her := cntSum_extTreeMap_erase Ω.anons (SymVal.countSymBRegion σ ρ) u
      simp only [SymState.getAnon?] at hlook; rw [hlook] at her; dsimp only at her
      simp only [SymState.pushAbsList, SymState.eraseAnon, List.map_append, List.sum_append, hcnts.2.2.2.2.2.2.1 σ ρ hne]; omega)
    (fun B hB _ => List.mem_append_left _ hB)
    (fun B hB => List.mem_append.mp hB)
    (fun ℓ hl => by
      have her := count_flatMap_extTreeMap_erase Ω.anons (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) u ℓ
      simp only [SymState.getAnon?] at hlook; rw [hlook] at her; dsimp only at her
      have h0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1; omega)

private theorem srelWF_countingWF_borToAbs {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {ty : SymTy} {As : List RegionAbs}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v)
    (hto : ToAbs krate opaqueAdts v As) (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
    CountingWF ext (Ω₁.pushAbsList As) := by
  have hcnts := ToAbs.counts hto
  have habs₁ := SymHole.write?_abs_eq hwrite
  have hstat₁ := SymHole.write?_staticLoans_eq hwrite
  have hv_ext : ∀ ℓ ∈ ext.shrLoans, (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0 :=
    srelWF_hole_read?_extShr_zero hc.shrBacked hread
  have hsrb_bal : ∀ ℓ,
      ((Ω₁.pushAbsList As).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      ((Ω₁.pushAbsList As).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ +
      (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite (fun s => s.shrBorrows ++ s.resBorrows)
      (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ (fun _ => rfl)
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C v ℓ; have h4 := count_resBorrowsInVal_plug C v ℓ
        simp only [List.count_append] at *; omega)
    have hloc : (Ω₁.pushAbsList As).locals = Ω₁.locals := rfl
    have han : (Ω₁.pushAbsList As).anons = Ω₁.anons := rfl
    rw [srelWF_shrBorrowsInVal_bot, srelWF_resBorrowsInVal_bot, List.append_nil, List.count_nil] at hb
    rw [hloc, han]; exact hb
  refine srelWF_countingWF_of_toAbs_counts hc hto
    (fun ℓ => by
      have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
        (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
      rw [count_allMutLoans_eq, count_allMutLoans_eq]
      simp only [SymState.pushAbsList, List.flatMap_append, List.count_append, habs₁, srelWF_mutLoansInVal_bot, List.count_nil, hcnts.1 ℓ] at hb ⊢
      omega)
    (fun ℓ => by
      have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
        (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      simp only [SymState.pushAbsList, List.flatMap_append, List.count_append, habs₁, srelWF_mutBorrowsInVal_bot, List.count_nil, hcnts.2.1 ℓ] at hb ⊢
      omega)
    (fun ℓ => by
      have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
        (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
      rw [count_allShrLoans_eq, count_allShrLoans_eq]
      simp only [SymState.pushAbsList, List.flatMap_append, List.count_append, habs₁, hstat₁, srelWF_shrLoansInVal_bot, List.count_nil, hcnts.2.2.1 ℓ] at hb ⊢
      omega)
    (fun ℓ => by
      rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
      have hb := hsrb_bal ℓ
      have hloc : (Ω₁.pushAbsList As).locals = Ω₁.locals := rfl
      have han : (Ω₁.pushAbsList As).anons = Ω₁.anons := rfl
      rw [hloc, han, List.count_append] at hb
      have ha : ∀ (Xs : List RegionAbs), (Xs.flatMap fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ =
          (Xs.flatMap shrBorrowsInAbs).count ℓ + (Xs.flatMap resBorrowsInAbs).count ℓ := fun Xs => by
        induction Xs with
        | nil => simp
        | cons _ _ ih => rw [List.flatMap_cons, List.count_append, List.count_append, ih, List.flatMap_cons, List.count_append, List.flatMap_cons, List.count_append]; omega
      simp only [SymState.pushAbsList, List.flatMap_append, List.count_append, habs₁, ha Ω.abs, ha As, hcnts.2.2.2.1 ℓ, hcnts.2.2.2.2.1 ℓ]
      omega)
    (fun ℓ hl => by
      have hb := hsrb_bal ℓ; have hz := hv_ext ℓ hl
      have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
      have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      omega)
    (fun ℓ hl => by
      have hb := hsrb_bal ℓ; have hz := hv_ext ℓ hl
      have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
      have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      omega)
    (fun σ ρ => by
      simp only [projLoanRegionCount, SymState.pushAbsList, List.map_append, List.sum_append, habs₁, hcnts.2.2.2.2.2.1 σ ρ, Nat.add_zero])
    (fun σ ρ hne => by
      have hb := cntWrite?_hole_sum_bal hread hwrite (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
        (fun _ => rfl) (fun C w => by
          have h1 := SymVal.countSymBRegion_plug σ ρ C w; have h2 := SymVal.countSymBRegion_plug σ ρ C v; omega)
      rw [show (SymVal.bot ty).countSymBRegion σ ρ = 0 from by simp [SymVal.countSymBRegion]] at hb
      dsimp only [projBorrowRegionCount]
      simp only [SymState.pushAbsList, List.map_append, List.sum_append, habs₁, hcnts.2.2.2.2.2.2.1 σ ρ hne]
      omega)
    (fun B hB _ => List.mem_append_left _ (habs₁ ▸ hB))
    (fun B hB => by simpa [SymState.pushAbsList, List.mem_append, habs₁] using hB)
    hv_ext

private theorem srelWF_splitProjEntriesForTys_sums (isLoan : Bool) (σ σ' : SymId)
    (rs : List RegionVar) (tys : List SymTy) (ρ : RegionVar)
    (h1 : ρ ∈ rs → tys.countP (fun ty => ty.hasBorrows && ty.containsRegion ρ) = 1) :
    ((splitProjEntriesForTys isLoan σ rs tys).map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum =
      (if isLoan && σ == σ' && ρ ∈ rs then 1 else 0) ∧
    ((splitProjEntriesForTys isLoan σ rs tys).map (AbsProjEntry.countProjBorrowRegion σ' ρ)).sum =
      (if !isLoan && σ == σ' && ρ ∈ rs then 1 else 0) := by
  have hsum : ∀ (f : List SymTy → Nat),
      ((splitProjEntriesForTys isLoan σ rs tys).map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum =
        (if isLoan && σ == σ' && ρ ∈ rs then tys.countP (fun ty => ty.hasBorrows && ty.containsRegion ρ) else 0) ∧
      ((splitProjEntriesForTys isLoan σ rs tys).map (AbsProjEntry.countProjBorrowRegion σ' ρ)).sum =
        (if !isLoan && σ == σ' && ρ ∈ rs then tys.countP (fun ty => ty.hasBorrows && ty.containsRegion ρ) else 0) := by
    intro _; clear h1
    have hcons : ∀ (ty : SymTy) (rest : List SymTy),
        splitProjEntriesForTys isLoan σ rs (ty :: rest) =
        (if ty.hasBorrows && !(rs.filter (ty.containsRegion ·)).isEmpty then
          [if isLoan then .projLoans σ ty (rs.filter (ty.containsRegion ·))
           else .projBorrows σ ty (rs.filter (ty.containsRegion ·))]
         else []) ++ splitProjEntriesForTys isLoan σ rs rest := fun ty rest => by
      dsimp only [splitProjEntriesForTys]; simp only [List.filterMap_cons]
      cases hcnd : (ty.hasBorrows && !(rs.filter (ty.containsRegion ·)).isEmpty) <;> simp
    induction tys with
    | nil => simp [splitProjEntriesForTys]
    | cons ty rest ih =>
      rw [hcons ty rest, List.countP_cons, List.map_append, List.map_append, List.sum_append, List.sum_append]
      by_cases hcond : (ty.hasBorrows && !(rs.filter (ty.containsRegion ·)).isEmpty) = true
      · simp only [hcond, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
        cases isLoan <;> simp only [↓reduceIte, Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true,
          AbsProjEntry.countProjLoanRegion, AbsProjEntry.countProjBorrowRegion, List.contains_eq_mem,
          List.mem_filter]
        · constructor
          · rw [ih.1]; by_cases hρ : ρ ∈ rs <;> simp [hρ]
          · rw [ih.2]
            by_cases hσ : σ == σ' <;> by_cases hρ : ρ ∈ rs <;> by_cases htr : ty.containsRegion ρ = true
            all_goals (simp [hσ, hρ, htr, hcond.1]; try omega)
        · constructor
          · rw [ih.1]
            by_cases hσ : σ == σ' <;> by_cases hρ : ρ ∈ rs <;> by_cases htr : ty.containsRegion ρ = true
            all_goals (simp [hσ, hρ, htr, hcond.1]; try omega)
          · rw [ih.2]; by_cases hρ : ρ ∈ rs <;> simp [hρ]
      · have hf : (ty.hasBorrows && !(rs.filter (ty.containsRegion ·)).isEmpty) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_add]
        have hnot : ¬ (ty.hasBorrows = true ∧ ty.containsRegion ρ = true ∧ ρ ∈ rs) := by
          rintro ⟨hb, hc, hr⟩
          have hne : (rs.filter (ty.containsRegion ·)).isEmpty = false := by
            cases he : (rs.filter (ty.containsRegion ·)).isEmpty with
            | false => rfl
            | true =>
              simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true] at he
              rw [he ρ hr] at hc; cases hc
          simp [hb, hne] at hf
        rw [ih.1, ih.2]
        constructor
        · by_cases hσ : σ == σ' <;> by_cases hρ : ρ ∈ rs <;> by_cases hb : ty.hasBorrows <;>
            by_cases hc : ty.containsRegion ρ <;> cases isLoan <;> simp_all
        · by_cases hσ : σ == σ' <;> by_cases hρ : ρ ∈ rs <;> by_cases hb : ty.hasBorrows <;>
            by_cases hc : ty.containsRegion ρ <;> cases isLoan <;> simp_all
  have hs := hsum (fun _ => 0)
  by_cases hρ : ρ ∈ rs
  · have := h1 hρ; rw [this] at hs; simp [hρ] at hs ⊢; exact hs
  · simp [hρ] at hs ⊢; exact hs

private theorem srelWF_countingWF_splitProjForTys {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {pre suf : List AbsProjEntry}
    {e : AbsProjEntry} {isLoan : Bool} {σ : SymId} {rs : List RegionVar} {tys : List SymTy}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf)
    (he : (isLoan = true ∧ ∃ ty_e, e = .projLoans σ ty_e rs) ∨
          (isLoan = false ∧ ∃ ty_e, e = .projBorrows σ ty_e rs))
    (hcount1 : rs.all (fun r => tys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true) :
    CountingWF ext (Ω.updateAbsEntries A.id (pre ++ splitProjEntriesForTys isLoan σ rs tys ++ suf)) := by
  let repl := splitProjEntriesForTys isLoan σ rs tys
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ repl ++ suf) hA huniq
  have h1_fn : ∀ r ∈ rs, tys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1 := fun r hr =>
    beq_iff_eq.mp (List.all_eq_true.mp hcount1 r hr)
  have he_empty : mutLoansInAbsEntry e = [] ∧ mutBorrowsInAbsEntry e = [] ∧
      shrLoansInAbsEntry e = [] ∧ shrBorrowsInAbsEntry e = [] ∧ resBorrowsInAbsEntry e = [] := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hrepl_empty : ∀ x ∈ repl, mutLoansInAbsEntry x = [] ∧ mutBorrowsInAbsEntry x = [] ∧
      shrLoansInAbsEntry x = [] ∧ shrBorrowsInAbsEntry x = [] ∧ resBorrowsInAbsEntry x = [] := fun x hx => by
    simp only [repl, splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨ty, _, hty⟩; split at hty <;> try contradiction
    injection hty with hx'; subst hx'; cases isLoan <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hflat : ∀ (g : AbsProjEntry → List Nat), g e = [] → (∀ x ∈ repl, g x = []) →
      (pre ++ repl ++ suf).flatMap g = A.entries.flatMap g := fun g hg hr => by
    rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hg, List.flatMap_eq_nil_iff.mpr hr]
  have hm_e : AbsEntryMaskWF e := hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) e (hes ▸ by simp)
  have hmasks : ∀ x ∈ repl, AbsEntryMaskWF x := fun x hx => by
    have ⟨hrs_nd, hrs_noEr⟩ : rs.Nodup ∧ .erased ∉ rs := by
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨hm_e.2.1, hm_e.2.2.1⟩
    simp only [repl, splitProjEntriesForTys, List.mem_filterMap] at hx
    rcases hx with ⟨ty, _, hty⟩; split at hty <;> try contradiction
    injection hty with hx'; subst hx'
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    cases isLoan <;> exact ⟨List.isEmpty_eq_false_iff.mp hcond.2, hrs_nd.filter _,
      fun hm => hrs_noEr (List.mem_filter.mp hm).1,
      fun ρ hρ => of_decide_eq_true (List.mem_filter.mp hρ).2⟩
  have hSL : ∀ ℓ, (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ,
      (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ]
    simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans,
      List.flatMap_cons, List.count_append]
    rw [show shrLoansInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap shrLoansInAbsEntry from rfl,
      hflat shrLoansInAbsEntry he_empty.2.2.1 (fun x hx => (hrepl_empty x hx).2.2.1)]; rfl
  have hA_srb : ∀ ℓ,
      (shrBorrowsInAbs { A with entries := pre ++ repl ++ suf } ++ resBorrowsInAbs { A with entries := pre ++ repl ++ suf }).count ℓ =
      (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun ℓ => by
    simp only [shrBorrowsInAbs, resBorrowsInAbs, List.count_append]
    rw [hflat shrBorrowsInAbsEntry he_empty.2.2.2.1 (fun x hx => (hrepl_empty x hx).2.2.2.1),
      hflat resBorrowsInAbsEntry he_empty.2.2.2.2 (fun x hx => (hrepl_empty x hx).2.2.2.2)]
  refine cntCountingWF_of_counts hc
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ,
        (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ]
      simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
      rw [show mutLoansInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap mutLoansInAbsEntry from rfl,
        hflat mutLoansInAbsEntry he_empty.1 (fun x hx => (hrepl_empty x hx).1)]; rfl)
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
        (cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ, (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ]
      simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
      rw [show mutBorrowsInAbs { A with entries := pre ++ repl ++ suf } = (pre ++ repl ++ suf).flatMap mutBorrowsInAbsEntry from rfl,
        hflat mutBorrowsInAbsEntry he_empty.2.1 (fun x hx => (hrepl_empty x hx).2.1)]; rfl)
    (fun ℓ => Nat.le_of_eq (hSL ℓ))
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
          (cntPerm_flatMap hpΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ,
          (cntPerm_flatMap hpΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ]
        simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, List.flatMap_cons, List.count_append]
        have hs := hA_srb ℓ; simp only [List.count_append] at hs; omega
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
        · exact hmasks x hx
        · exact hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) x (hes ▸ List.mem_append_right _ hx)
      · exact hc.projCov.maskWF B (hpΩ.symm.subset (.tail _ hBrem)) x hx)
    (fun σ' ρ _ => by
      dsimp only [projLoanRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjLoanRegion σ' ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjLoanRegion σ' ρ)]
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, hes, List.map_append, List.map_nil,
        List.sum_append, List.sum_nil, Nat.add_zero]
      have hsum : (repl.map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum = e.countProjLoanRegion σ' ρ := by
        rw [(srelWF_splitProjEntriesForTys_sums isLoan σ σ' rs tys ρ (h1_fn ρ)).1]
        rcases he with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · by_cases hs : σ = σ' <;> by_cases hρ : ρ ∈ rs <;> simp [AbsProjEntry.countProjLoanRegion, hs, hρ, Eq.symm]
        · simp [AbsProjEntry.countProjLoanRegion]
      omega)
    (fun σ' ρ _ => by
      dsimp only [projBorrowRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion σ' ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjBorrowRegion σ' ρ)]
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion, hes, List.map_append, List.map_nil,
        List.sum_append, List.sum_nil, Nat.add_zero, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
      have hsum : (repl.map (AbsProjEntry.countProjBorrowRegion σ' ρ)).sum = e.countProjBorrowRegion σ' ρ := by
        rw [(srelWF_splitProjEntriesForTys_sums isLoan σ σ' rs tys ρ (h1_fn ρ)).2]
        rcases he with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · simp [AbsProjEntry.countProjBorrowRegion]
        · by_cases hs : σ = σ' <;> by_cases hρ : ρ ∈ rs <;> simp [AbsProjEntry.countProjBorrowRegion, hs, hρ, Eq.symm]
      omega)
    (fun p hp => by
      obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at heB hcan
        rw [hes] at heB; simp only [List.mem_append, List.mem_singleton] at heB
        rcases heB with (ht | rfl) | hd
        · exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R,
            List.mem_append_left _ (List.mem_append_left _ ht), hpR⟩
        · rcases he with ⟨_, _, he_eq⟩ | ⟨_, _, he_eq⟩
          · cases he_eq
          · injection he_eq with h1 h2 h3; subst h1 h3
            have hsum := (srelWF_splitProjEntriesForTys_sums false p.1 p.1 R tys p.2 (h1_fn p.2)).2
            have hpos : 0 < ((splitProjEntriesForTys false p.1 R tys).map (AbsProjEntry.countProjBorrowRegion p.1 p.2)).sum := by
              rw [hsum]; simp [hpR]
            have hexists : ∀ (xs : List AbsProjEntry),
                0 < (xs.map (AbsProjEntry.countProjBorrowRegion p.1 p.2)).sum →
                ∃ x ∈ xs, 0 < x.countProjBorrowRegion p.1 p.2 := fun xs => by
              induction xs with
              | nil => intro h; simp at h
              | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons]; intro hp'
                by_cases hxp : 0 < x.countProjBorrowRegion p.1 p.2
                · exact ⟨x, .head _, hxp⟩
                · obtain ⟨y, hy, hyp⟩ := ih (by omega); exact ⟨y, .tail _ hy, hyp⟩
            obtain ⟨x, hx, hxpos⟩ := hexists _ hpos
            have hx_repl : x ∈ repl := by dsimp only [repl]; rwa [‹isLoan = false›]
            cases x with
            | projBorrows σ_x τ_x R_x =>
              simp only [AbsProjEntry.countProjBorrowRegion] at hxpos
              have hcnd : σ_x = p.1 ∧ p.2 ∈ R_x := by
                by_cases h1 : σ_x = p.1
                · by_cases h2 : p.2 ∈ R_x
                  · exact ⟨h1, h2⟩
                  · simp [h1, h2] at hxpos
                · simp [h1] at hxpos
              rcases hcnd with ⟨rfl, hm⟩
              exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ_x, R_x,
                List.mem_append_left _ (List.mem_append_right _ hx_repl), hm⟩
            | _ =>
              exfalso; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
              rcases hx with ⟨_, _, hty⟩; split at hty <;> simp at hty
        · exact ⟨{ A with entries := pre ++ repl ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R,
            List.mem_append_right _ hd, hpR⟩
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, τ, R, heB, hpR⟩)

private theorem srelWF_isShrDropVal_counts :
    ∀ {v : SymVal}, v.isShrDropVal = true →
      mutLoansInVal v = [] ∧ shrLoansInVal v = [] ∧ mutBorrowsInVal v = [] ∧ resBorrowsInVal v = [] ∧
      ∀ σ ρ, v.countSymBRegion σ ρ = 0 := by
  intro v hd
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | ignored _ | sym _ _ | borrowShr _ _ | borrowFake _ =>
    simp [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, resBorrowsInVal, collectInVal, SymVal.countSymBRegion]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [SymVal.isShrDropVal] at hd
  | box inner ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by simpa [SymVal.isShrDropVal] using hd)
    refine ⟨by simp [mutLoansInVal, collectInVal_box, h1], by simp [shrLoansInVal, collectInVal_box, h2],
      by simp [mutBorrowsInVal, collectInVal_box, h3], by simp [resBorrowsInVal, collectInVal_box, h4], fun σ ρ => ?_⟩
    conv => lhs; rw [SymVal.countSymBRegion.eq_def]
    exact h5 σ ρ
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at hd
    have hmem : ∀ f ∈ fs, mutLoansInVal f = [] ∧ shrLoansInVal f = [] ∧ mutBorrowsInVal f = [] ∧
        resBorrowsInVal f = [] ∧ ∀ σ ρ, f.countSymBRegion σ ρ = 0 := fun f hf => ih f hf (hd ⟨f, hf⟩)
    refine ⟨?_, ?_, ?_, ?_, fun σ ρ => ?_⟩
    · first | rw [mutLoansInVal, collectInVal_tuple] | rw [mutLoansInVal, collectInVal_variant] | rw [mutLoansInVal, collectInVal_array] | rw [mutLoansInVal, collectInVal_slice]
      exact List.flatMap_eq_nil_iff.mpr fun f hf => (hmem f hf).1
    · first | rw [shrLoansInVal, collectInVal_tuple] | rw [shrLoansInVal, collectInVal_variant] | rw [shrLoansInVal, collectInVal_array] | rw [shrLoansInVal, collectInVal_slice]
      exact List.flatMap_eq_nil_iff.mpr fun f hf => (hmem f hf).2.1
    · first | rw [mutBorrowsInVal, collectInVal_tuple] | rw [mutBorrowsInVal, collectInVal_variant] | rw [mutBorrowsInVal, collectInVal_array] | rw [mutBorrowsInVal, collectInVal_slice]
      exact List.flatMap_eq_nil_iff.mpr fun f hf => (hmem f hf).2.2.1
    · first | rw [resBorrowsInVal, collectInVal_tuple] | rw [resBorrowsInVal, collectInVal_variant] | rw [resBorrowsInVal, collectInVal_array] | rw [resBorrowsInVal, collectInVal_slice]
      exact List.flatMap_eq_nil_iff.mpr fun f hf => (hmem f hf).2.2.2.1
    · rw [SymVal.countSymBRegion.eq_def]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      clear ih hd
      induction fs with
      | nil => simp
      | cons f rest ihr =>
        simp only [List.map_cons, List.sum_cons]
        rw [(hmem f (.head _)).2.2.2.2 σ ρ, ihr (fun g hg => hmem g (.tail _ hg))]

private theorem srelWF_countingWF_absEndSharedLoanDrop {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hdrop : snap.isShrDropVal = true)
    (hfresh : (Ω.updateAbsEntries A.id (pre ++ suf)).LoanFresh ℓ)
    (hbacked : ∀ ℓ₂ ∈ shrBorrowsInVal snap, (Ω.updateAbsEntries A.id (pre ++ suf)).containsLoanShr ℓ₂) :
    CountingWF ext (Ω.updateAbsEntries A.id (pre ++ suf)) := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hA huniq
  obtain ⟨hML_s, hSL_s, hMB_s, hRB_s, hSB_s⟩ := srelWF_isShrDropVal_counts hdrop
  have hflat : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      (A.entries.flatMap g).count a = ((pre ++ suf).flatMap g).count a + (g (.loanShr ℓ snap)).count a := fun g a => by
    rw [hes]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega
  have hloc : (Ω.updateAbsEntries A.id (pre ++ suf)).locals = Ω.locals := rfl
  have han : (Ω.updateAbsEntries A.id (pre ++ suf)).anons = Ω.anons := rfl
  have hstat : (Ω.updateAbsEntries A.id (pre ++ suf)).staticLoans = Ω.staticLoans := rfl
  have hSL : ∀ ℓ', (Ω.updateAbsEntries A.id (pre ++ suf)).allShrLoans.count ℓ' + (if ℓ' = ℓ then 1 else 0) =
      Ω.allShrLoans.count ℓ' := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ',
      (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ']
    have hf := hflat shrLoansInAbsEntry ℓ'
    simp only [shrLoansInAbsEntry, hSL_s, List.count_cons, List.count_nil] at hf
    simp only [List.flatMap_cons, List.count_append]
    rw [hloc, han, hstat]; dsimp only [shrLoansInAbs] at *
    by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm] at hf ⊢ <;> omega
  have hSRB : ∀ ℓ', (Ω.updateAbsEntries A.id (pre ++ suf)).allShrResBorrows.count ℓ' + (shrBorrowsInVal snap).count ℓ' =
      Ω.allShrResBorrows.count ℓ' := fun ℓ' => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
      (cntPerm_flatMap hpΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ',
      (cntPerm_flatMap hpΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ']
    have hf1 := hflat shrBorrowsInAbsEntry ℓ'; have hf2 := hflat resBorrowsInAbsEntry ℓ'
    simp only [shrBorrowsInAbsEntry, resBorrowsInAbsEntry, hRB_s, List.count_nil] at hf1 hf2
    simp only [List.flatMap_cons, List.count_append]
    rw [hloc, han]; change _ + _ + (List.count ℓ' ((pre ++ suf).flatMap shrBorrowsInAbsEntry) +
      List.count ℓ' ((pre ++ suf).flatMap resBorrowsInAbsEntry) + _) + _ =
      _ + _ + (List.count ℓ' (A.entries.flatMap shrBorrowsInAbsEntry) +
        List.count ℓ' (A.entries.flatMap resBorrowsInAbsEntry) + _)
    omega
  have hnotExt : ∀ ℓ' ∈ ext.shrLoans, ℓ' ≠ ℓ ∧ ℓ' ∉ shrBorrowsInVal snap := fun ℓ' hl' => by
    refine ⟨fun he => ?_, fun hm => ?_⟩
    · subst he; obtain ⟨B, hB, _, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ' hl'
      exact hnoBor (Or.inr (Or.inr ⟨B, hB, hcB⟩))
    · exact hc.shrBacked.extShrDisjShr ℓ' hl' (by
        have hpos := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr (hbacked ℓ' hm))
        have := hSL ℓ'
        exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp (by omega)))
  refine cntCountingWF_of_counts hc
    (fun ℓ' => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq, (cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ',
        (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ']
      have hf := hflat mutLoansInAbsEntry ℓ'
      simp only [mutLoansInAbsEntry, hML_s, List.count_nil, Nat.add_zero] at hf
      simp only [List.flatMap_cons, List.count_append]
      rw [hloc, han]; change _ + _ + (List.count ℓ' ((pre ++ suf).flatMap mutLoansInAbsEntry) + _) =
        _ + _ + (List.count ℓ' (A.entries.flatMap mutLoansInAbsEntry) + _); rw [hf])
    (fun ℓ' => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
        (cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ', (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ']
      have hf := hflat mutBorrowsInAbsEntry ℓ'
      simp only [mutBorrowsInAbsEntry, hMB_s, List.count_nil, Nat.add_zero] at hf
      simp only [List.flatMap_cons, List.count_append]
      rw [hloc, han]; change _ + _ + (List.count ℓ' ((pre ++ suf).flatMap mutBorrowsInAbsEntry) + _) =
        _ + _ + (List.count ℓ' (A.entries.flatMap mutBorrowsInAbsEntry) + _); rw [hf])
    (fun ℓ' => by have := hSL ℓ'; omega)
    (fun ℓ' hpos => by
      by_cases hm : ℓ' ∈ shrBorrowsInVal snap
      · exact Nat.le_trans (List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr (hbacked ℓ' hm)))
          (Nat.le_add_right _ _)
      · have hne : ℓ' ≠ ℓ := fun he => by subst he; exact hfresh (SymState.containsLoan_of_containsBorrowShrRes
          ((mem_allShrResBorrows_iff_containsBorrowShrRes _ ℓ').mp (List.count_pos_iff.mp hpos)))
        have hposΩ : 1 ≤ Ω.allShrResBorrows.count ℓ' := by have := hSRB ℓ'; omega
        have hb := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' hposΩ
        have := hSL ℓ'; simp [hne] at this; omega)
    (fun ℓ' hl' => by
      obtain ⟨_, hnotS⟩ := hnotExt ℓ' hl'
      obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ' hl'
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at hcB hcan
        refine ⟨{ A with entries := pre ++ suf }, hpΩ'.symm.subset (.head _), hcan, ?_⟩
        rw [cntRegionAbs_containsBorrowShrRes_iff] at hcB ⊢
        have h1 := hflat shrBorrowsInAbsEntry ℓ'; have h2 := hflat resBorrowsInAbsEntry ℓ'
        have hz : (shrBorrowsInVal snap).count ℓ' = 0 := List.count_eq_zero.mpr hnotS
        simp only [shrBorrowsInAbsEntry, resBorrowsInAbsEntry, hRB_s, hz, List.count_nil, Nat.add_zero] at h1 h2
        change 1 ≤ List.count ℓ' ((pre ++ suf).flatMap shrBorrowsInAbsEntry ++ (pre ++ suf).flatMap resBorrowsInAbsEntry)
        change 1 ≤ List.count ℓ' (A.entries.flatMap shrBorrowsInAbsEntry ++ A.entries.flatMap resBorrowsInAbsEntry) at hcB
        simp only [List.count_append] at hcB ⊢; omega
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, hcB⟩)
    (fun ℓ' hl' => ⟨(hc.shrBacked.extShrNotOutside ℓ' hl').1, (hc.shrBacked.extShrNotOutside ℓ' hl').2.1,
      fun ⟨B, hB, hcan, hcB⟩ => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · have hcA : A.containsBorrowShrRes ℓ' = true := by
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB ⊢
            obtain ⟨e, he, hce⟩ := hcB
            exact ⟨e, hes ▸ (List.mem_append.mp he).elim (fun h1 => List.mem_append_left _ (List.mem_append_left _ h1))
              (fun h2 => List.mem_append_right _ h2), hce⟩
          exact (hc.shrBacked.extShrNotOutside ℓ' hl').2.2 ⟨A, List.mem_of_find?_eq_some hA, hcan, hcA⟩
        · exact (hc.shrBacked.extShrNotOutside ℓ' hl').2.2 ⟨B, hpΩ.symm.subset (.tail _ hBrem), hcan, hcB⟩⟩)
    (fun B hB e he => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · exact hc.projCov.maskWF A (List.mem_of_find?_eq_some hA) e (hes ▸ (List.mem_append.mp he).elim
          (fun h1 => List.mem_append_left _ (List.mem_append_left _ h1)) (fun h2 => List.mem_append_right _ h2))
      · exact hc.projCov.maskWF B (hpΩ.symm.subset (.tail _ hBrem)) e he)
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjLoanRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjLoanRegion σ ρ)]
      simp [hes, RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion])
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjBorrowRegion σ ρ)]
      simp [hes, RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion, hSB_s σ ρ,
        cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons])
    (fun p hp => by
      obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hpΩ.subset hB) with hBA | hBrem
      · rw [hBA] at heB hcan
        rw [hes] at heB; simp only [List.mem_append, List.mem_singleton] at heB
        rcases heB with (ht | heq) | hd
        · exact ⟨{ A with entries := pre ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R, List.mem_append_left _ ht, hpR⟩
        · cases heq
        · exact ⟨{ A with entries := pre ++ suf }, hpΩ'.symm.subset (.head _), hcan, τ, R, List.mem_append_right _ hd, hpR⟩
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, τ, R, heB, hpR⟩)

theorem CountingWF.stateRelStep {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {step : StateRelStep}
    (hc : CountingWF ext Ω)
    (hstep : StateRelStepRel krate opaqueAdts Ω step Ω') :
    CountingWF ext Ω' := by
  cases hstep with
  | valToSym hread hnoLB _ hnoBorTy _ _ hwrite =>
    have hnl := (SymVal.hasNoLoansOrBorrows_iff _).mp hnoLB
    exact CountingWF_write?_plain hc hread hwrite hnl.1 hnl.2
      (by simp [SymVal.hasLoans]) (by simp [SymVal.hasBorrows])
  | valToSymB hread _ _ hnoLoans hnoSymB _ _ _ _ _ _ _ hfreshSym _ htoAbs hwrite =>
    exact srelWF_countingWF_valToSymB hc hread hnoLoans hnoSymB hfreshSym htoAbs hwrite
  | weakenToBot hread _ _ hnoLB _ hwrite =>
    have hnl := (SymVal.hasNoLoansOrBorrows_iff _).mp hnoLB
    exact CountingWF_write?_plain hc hread hwrite hnl.1 hnl.2 (by simp [SymVal.hasLoans]) (by simp [SymVal.hasBorrows])
  | @substSymB σ_new σ_old _ hfresh hvalid =>
    exact hc.substSymB hfresh fun ρ hm => by
      obtain ⟨A, hA, hcan, τ, R, he, _⟩ := hc.projCov.extProjInNonEndAbs (σ_old, ρ) hm
      exact hvalid A hA hcan (.projBorrows σ_old τ R) he rfl
  | moveToAnon hread _ _ _ _ hfresh _ hwrite =>
    exact hc.moveToAnon hread hfresh hwrite
  | eraseAnon hlook hnoLB =>
    exact hc.eraseAnon hlook hnoLB
  | @eraseAllAnons Ω'' hclean =>
    rw [hclean]
    exact srelWF_countingWF_eraseAllAnons_aux Ω.anons.toList Ω hc
      (by
        have hpw := cntExtTreeMap_toList_pairwise_ne Ω.anons
        generalize Ω.anons.toList = ps at hpw
        induction ps with
        | nil => exact .nil
        | cons p ps ih =>
          rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩)
      (fun p hp => (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp)
  | anonToAbs hlook _ htoAbs _ =>
    exact srelWF_countingWF_anonToAbs hc hlook htoAbs
  | borToAbs hread _ _ _ _ _ _ htoAbs _ hwrite =>
    exact srelWF_countingWF_borToAbs hc hread htoAbs hwrite
  | freshMutLoanAbs hread _ _ hplain _ _ _ _ hfreshLoan _ hwrite =>
    have hnl := (SymVal.hasNoLoansOrBorrows_iff _).mp (SymVal.isPlain_imp_hasNoLoansOrBorrows _ hplain)
    exact hc.freshMutLoanAbs hread hnl.1 hnl.2 hfreshLoan hwrite
  | reborrowMutBorAbs hread _ _ _ _ _ _ hfreshLoan _ hwrite =>
    exact hc.reborrowMutBorAbs hread hfreshLoan hwrite
  | reborrowMutLoanAbs hread _ _ _ _ hfreshLoan _ hwrite =>
    exact hc.reborrowMutLoanAbs hread hfreshLoan hwrite
  | freshSharedLoan hread _ _ _ _ _ _ _ _ hfreshLoan hwrite =>
    exact hc.freshSharedLoan hread hfreshLoan hwrite
  | @freshSharedBorrow h ℓ snap u ty hread hfreshAnon _ =>
    have hΩs : Ω.containsLoanShr ℓ := (srelWF_hole_read?_contains_env hread (SymVal.containsLoanShr ℓ)
      shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ) (fun C hx => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr hx))
      (by simp [SymVal.containsLoanShr])).elim Or.inl (Or.inr ∘ Or.inl)
    exact hc.freshSharedBorrow hΩs hfreshAnon
  | @splitProjTuple A idx e pre suf repl hA huniq hes _ hsplit =>
    cases e with
    | projLoans σ ty rs =>
      cases ty <;> simp only [splitProjTupleEntry?] at hsplit <;> try contradiction
      split at hsplit <;> try contradiction
      rename_i hcond; injection hsplit with hr; subst hr
      exact srelWF_countingWF_splitProjForTys hc hA huniq hes (Or.inl ⟨rfl, _, rfl⟩) hcond
    | projBorrows σ ty rs =>
      cases ty <;> simp only [splitProjTupleEntry?] at hsplit <;> try contradiction
      split at hsplit <;> try contradiction
      rename_i hcond; injection hsplit with hr; subst hr
      exact srelWF_countingWF_splitProjForTys hc hA huniq hes (Or.inr ⟨rfl, _, rfl⟩) hcond
    | _ => simp [splitProjTupleEntry?] at hsplit
  | @splitProjAdt A idx e pre suf repl hA huniq hes _ hsplit =>
    cases e with
    | projLoans σ ty rs =>
      cases ty <;> simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit <;> try contradiction
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      rename_i hcond; injection hsp with hr; subst hr
      exact srelWF_countingWF_splitProjForTys hc hA huniq hes (Or.inl ⟨rfl, _, rfl⟩) hcond
    | projBorrows σ ty rs =>
      cases ty <;> simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit <;> try contradiction
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      rename_i hcond; injection hsp with hr; subst hr
      exact srelWF_countingWF_splitProjForTys hc hA huniq hes (Or.inr ⟨rfl, _, rfl⟩) hcond
    | _ => simp [splitProjAdtEntry?] at hsplit
  | @splitProjRegions A idx e pre suf repl R₁ R₂ hA huniq hes _ hsplit =>
    have hnds : R₁.Nodup ∧ R₂.Nodup := by
      cases e <;> simp only [splitProjRegionsEntry?] at hsplit <;> try contradiction
      all_goals split at hsplit <;> try contradiction
      all_goals
        rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨hcond.1.2 ▸ nodup_eraseDups_local R₁, hcond.2 ▸ nodup_eraseDups_local R₂⟩
    exact hc.splitProjRegions hA huniq hes hsplit hnds.1 hnds.2
  | @mergeAbs A₁ A₂ A_merged hA₁ hA₂ hne huniq₁ huniq₂ _ hfresh hmerge _ _ _ _ =>
    exact MergeAbs.countingWF hc hA₁ hA₂ hne huniq₁ huniq₂ hfresh rfl rfl rfl hmerge
  | @mergeParentChild A₁ A₂ A_merged hA₁ hA₂ hne _ _ huniq₁ huniq₂ _ _ hfresh hmerge _ _ _ _ =>
    exact MergeAbs.countingWF hc hA₁ hA₂ hne huniq₁ huniq₂ hfresh
      (B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }) rfl rfl rfl hmerge
  | absEndSharedLoanDrop hA huniq hes _ hnoBor hdrop hfresh hbacked _ =>
    exact srelWF_countingWF_absEndSharedLoanDrop hc hA huniq hes hnoBor hdrop hfresh (fun ℓ₂ hm => (hbacked ℓ₂ hm).1)
  | @absEndDupSharedBorrow A idx ℓ ty₁ ty₂ pre suf hA huniq hes _ hloan =>
    have hperm : A.entries.Perm (.borrowShr ℓ ty₂ :: (pre ++ [.borrowShr ℓ ty₁] ++ suf)) := by
      rw [hes]
      have h1 : (pre ++ [AbsProjEntry.borrowShr ℓ ty₁, AbsProjEntry.borrowShr ℓ ty₂] ++ suf).Perm
          (AbsProjEntry.borrowShr ℓ ty₁ :: (pre ++ AbsProjEntry.borrowShr ℓ ty₂ :: suf)) := by
        rw [List.append_assoc]; exact List.perm_middle
      have h2 : (pre ++ AbsProjEntry.borrowShr ℓ ty₂ :: suf).Perm (AbsProjEntry.borrowShr ℓ ty₂ :: (pre ++ suf)) :=
        List.perm_middle
      have h3 : (AbsProjEntry.borrowShr ℓ ty₂ :: (pre ++ [AbsProjEntry.borrowShr ℓ ty₁] ++ suf)).Perm
          (AbsProjEntry.borrowShr ℓ ty₂ :: AbsProjEntry.borrowShr ℓ ty₁ :: (pre ++ suf)) :=
        List.Perm.cons _ (by rw [List.append_assoc]; exact List.perm_middle)
      exact (h1.trans (List.Perm.cons _ h2)).trans ((List.Perm.swap _ _ _).trans h3.symm)
    have hbacked : (Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf)).containsLoanShr ℓ := by
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
      have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ [.borrowShr ℓ ty₁] ++ suf) hA huniq
      have hpos := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mpr hloan)
      rw [count_allShrLoans_eq, (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ] at hpos
      have hpos' : 1 ≤ (Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf)).allShrLoans.count ℓ := by
        rw [count_allShrLoans_eq, (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ]
        simp only [cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans,
          List.flatMap_cons, List.count_append] at hpos ⊢
        have heq : (shrLoansInAbs { A with entries := pre ++ [.borrowShr ℓ ty₁] ++ suf }).count ℓ = (shrLoansInAbs A).count ℓ := by
          simp [shrLoansInAbs, hes, List.flatMap_append, List.count_append, shrLoansInAbsEntry]
        omega
      exact (mem_allShrLoans_iff_containsLoanShr _ ℓ).mp (List.count_pos_iff.mp hpos')
    exact hc.shrCancel_inAbs hA huniq hperm hbacked
  | absPerm hA huniq hperm =>
    exact hc.absPerm hA huniq hperm
  | clearAbs hA huniq hempty _ _ _ =>
    exact hc.clearAbs hA huniq hempty
  | pushEmptyAbs _ _ =>
    exact hc.pushEmptyAbs _ _
  | @substLoan ℓ_new ℓ_old hfresh hvalid hnotStatic =>
    have hnot : ℓ_old ∉ ext.mutLoans ∧ ℓ_old ∉ ext.shrLoans := by
      rcases hvalid with ⟨hlm, _, _, _⟩ | ⟨hls, _, _⟩
      · exact ⟨fun hm => hc.mutCons.extDisjMut ℓ_old hm hlm, fun hs => hc.shrBacked.extShrDisjMut ℓ_old hs hlm⟩
      · exact ⟨fun hm => hc.mutCons.extDisjShr ℓ_old hm hls, fun hs => hc.shrBacked.extShrDisjShr ℓ_old hs hls⟩
    exact hc.substLoan hfresh hnot.1 hnot.2 hnotStatic

theorem StateWF.stateRelStep {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {step : StateRelStep}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hstep : StateRelStepRel krate opaqueAdts Ω step Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.stateRelStep hstep, hwf.countingWF.stateRelStep hstep⟩

end StepPreservation

end Aeneas.Sym
