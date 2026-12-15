import Proofs.Aeneas.Sym.StateWF.ReorgWFPartial

/-!
# Symbolic Reorganization `CountingWF` & `StateWF` Preservation (`Aeneas.Sym.StateWF.ReorgWF`)

Completes `M24` on top of `ReorgWFCore` (`PartialStateWF` for borrow/loan, expansion, ref-split)
and `ReorgWFPartial` (`PartialStateWF` for pending splitting & flat/DAG abstraction ending):

1. **Section 3**: Unblocked `CountingWF` preservation for borrow/loan lifecycle, borrows-free
   symbolic expansion (`expandSymTuple`, `expandSymStruct`, `expandSymBox`), and flat/DAG
   region-abstraction ending (`endAbsFlat`, `endAbsDag`).
2. **Section 4**: Guarded `CountingWF` preservation for the 7 `.symB` / `splitPendingMutBorrow*`
   constructors pending Pass B2-5 `Reorg.lean` mask/region filtering.
3. **Section 5**: Bundled `ReorgOneWFGuard`, `ReorgWFGuard`, `PartialStateWF.reorgOne_of_guard`,
   `CountingWF.reorgOne_of_guard`, `StateWF.reorgOne_of_guard`, `StateWF.reorg_of_guard`,
   `StateWF.of_runReorgTrace?_of_guard`, and kernel-checked `private example` canaries.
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

/-! ## Section 3: Unblocked `CountingWF` Preservation -/

section UnblockedCountingWF

theorem CountingWF.endShrLoan_reorg {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hc : CountingWF ext Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
    CountingWF ext Ω' :=
  CountingWF.endShrLoan hc hloan hnoBor hnoSelf huniqLoan hupd
    (fun _ _ _ _ hes => valToAbsEntries?_maskWF_uncond hes)

theorem CountingWF.endShrBorHole_reorg {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h_bor : SymHole} {v v_bot : SymVal}
    (hc : CountingWF ext Ω) (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
          (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
          (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
    (hupd : h_bor.write? Ω v_bot = some Ω') :
    CountingWF ext Ω' := by
  rcases hv with ⟨ℓ, ty, rfl, _, rfl⟩ | ⟨ℓ, ty, rfl, _, rfl⟩ | ⟨ty, rfl, rfl⟩
  · exact CountingWF.endShrBorHole hc hlook (.inl ⟨ℓ, ty, rfl⟩) rfl hupd
  · exact CountingWF.endShrBorHole hc hlook (.inr (.inl ⟨ℓ, ty, rfl⟩)) rfl hupd
  · exact CountingWF.endShrBorHole hc hlook (.inr (.inr ⟨ty, rfl⟩)) rfl hupd

theorem CountingWF.activateResBor_reorg {ext : ExtSigEnv} {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState}
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hc : CountingWF ext Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hcompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      ∃ elemTy elemTy' elemTy₀ es,
        ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
        elemTy'.eqUpToRegions elemTy = true)
    (hvalid : v.canEndMutBor = true)
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂)
    (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    CountingWF ext Ω' :=
  CountingWF.activateResBor hc hloan hbor hcompat (SymVal.canEndMutBor_imp_hasLoans_false v hvalid)
    (SymVal.canEndMutBor_imp_hasResBorrow_false v hvalid) hclear₁ hclear₂ hfresh hupd₁ hupd₂

theorem reorgWF_absEntry_loanVal?_counts {e : AbsProjEntry} {v : SymVal}
    (hv : e.loanVal? = some v) :
    (∀ ℓ, (mutLoansInAbsEntry e).count ℓ = (mutLoansInVal v).count ℓ) ∧
    (∀ ℓ, (mutBorrowsInAbsEntry e).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (shrLoansInAbsEntry e).count ℓ = (shrLoansInVal v).count ℓ) ∧
    (∀ ℓ, (shrBorrowsInAbsEntry e).count ℓ = (shrBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (resBorrowsInAbsEntry e).count ℓ = (resBorrowsInVal v).count ℓ) ∧
    (∀ σ ρ, e.countProjLoanRegion σ ρ = 0) ∧
    (∀ σ ρ, e.countProjBorrowRegion σ ρ = v.countSymBRegion σ ρ) ∧
    AbsEntryMaskWF e := by
  cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
  all_goals injection hv with heq; subst heq
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal],
           fun _ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
           fun _ => by simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal],
           fun _ _ => rfl, fun _ _ => by simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion], trivial⟩
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_borrowMut],
           fun _ => by rw [mutBorrowsInAbsEntry, cntMutBorrowsInVal_borrowMut],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_borrowMut],
           fun _ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_borrowMut],
           fun _ => by simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_borrowMut],
           fun _ _ => rfl, fun σ ρ => by simp [AbsProjEntry.countProjBorrowRegion]; conv => rhs; rw [SymVal.countSymBRegion.eq_def], trivial⟩
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_loanShr],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_loanShr],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr],
           fun _ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_loanShr],
           fun _ => by simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_loanShr],
           fun _ _ => rfl, fun σ ρ => by simp [AbsProjEntry.countProjBorrowRegion]; conv => rhs; rw [SymVal.countSymBRegion.eq_def], trivial⟩
  · exact ⟨fun _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal],
           fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
           fun _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal],
           fun _ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
           fun _ => by simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal],
           fun _ _ => rfl, fun _ _ => by simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion], trivial⟩

theorem reorgWF_replaceWithVal?_counts_full {Ω Ω' : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hmwf : ProjMaskWF Ω) :
    (∀ ℓ, Ω'.allMutLoans.count ℓ + (mutLoansInVal v_old).count ℓ = Ω.allMutLoans.count ℓ + (mutLoansInVal w).count ℓ) ∧
    (∀ ℓ, Ω'.allMutBorrows.count ℓ + (mutBorrowsInVal v_old).count ℓ = Ω.allMutBorrows.count ℓ + (mutBorrowsInVal w).count ℓ) ∧
    (∀ ℓ, Ω'.allShrLoans.count ℓ + (shrLoansInVal v_old).count ℓ = Ω.allShrLoans.count ℓ + (shrLoansInVal w).count ℓ) ∧
    (∀ ℓ, Ω'.allShrResBorrows.count ℓ + (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ =
      Ω.allShrResBorrows.count ℓ + (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ) ∧
    (∀ σ ρ, projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ) ∧
    (∀ σ ρ, ρ ≠ .erased →
      projBorrowRegionCount Ω' σ ρ + v_old.countSymBRegion σ ρ =
      projBorrowRegionCount Ω σ ρ + w.countSymBRegion σ ρ) ∧
    ProjMaskWF Ω' := by
  cases t with
  | symHole h =>
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hrep
    have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hrep
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ ρ => ?_, fun σ ρ _ => ?_, ?_⟩
    · have hb := cntWrite?_hole_count_bal hread hrep LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
        (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
      rw [count_allMutLoans_eq, count_allMutLoans_eq, habs]; omega
    · have hb := cntWrite?_hole_count_bal hread hrep LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
        (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, habs]; omega
    · have hb := cntWrite?_hole_count_bal hread hrep LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
        (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
      rw [count_allShrLoans_eq, count_allShrLoans_eq, habs, hstat]; omega
    · have hb := cntWrite?_hole_count_bal hread hrep
        (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ (fun _ => rfl)
        (fun C v => by
          have h1 := count_shrBorrowsInVal_plug C v ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ
          have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
          simp only [List.count_append] at *; omega)
      rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, habs]; omega
    · simp [projLoanRegionCount, habs]
    · have hb := cntWrite?_hole_sum_bal hread hrep (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
        (fun _ => rfl) (fun C v => by
          have h1 := SymVal.countSymBRegion_plug σ ρ C v
          have h2 := SymVal.countSymBRegion_plug σ ρ C v_old; omega)
      dsimp only [projBorrowRegionCount]; rw [habs]; omega
    · intro B hB; rw [habs] at hB; exact hmwf B hB
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, hfa, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    have hu := huniq aid rfl
    rw [SymValCtx.extract?_eq_some_iff] at hex
    simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, SymValCtx.extract?_eq_some_iff.mpr hex,
      Option.isSome_some, ↓reduceIte] at hrep
    have step_slice : ∀ (es : List AbsProjEntry),
        (∀ ℓ, (es.flatMap mutLoansInAbsEntry).count ℓ + (mutLoansInVal v_old).count ℓ = (mutLoansInAbsEntry e).count ℓ + (mutLoansInVal w).count ℓ) →
        (∀ ℓ, (es.flatMap mutBorrowsInAbsEntry).count ℓ + (mutBorrowsInVal v_old).count ℓ = (mutBorrowsInAbsEntry e).count ℓ + (mutBorrowsInVal w).count ℓ) →
        (∀ ℓ, (es.flatMap shrLoansInAbsEntry).count ℓ + (shrLoansInVal v_old).count ℓ = (shrLoansInAbsEntry e).count ℓ + (shrLoansInVal w).count ℓ) →
        (∀ ℓ, (es.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ + (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ =
          (shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).count ℓ + (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ) →
        (∀ σ ρ, (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = e.countProjLoanRegion σ ρ) →
        (∀ σ ρ, ρ ≠ .erased → (es.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum + v_old.countSymBRegion σ ρ =
          e.countProjBorrowRegion σ ρ + w.countSymBRegion σ ρ) →
        (∀ x ∈ es, AbsEntryMaskWF x) →
        (∀ ℓ, (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))).allMutLoans.count ℓ + (mutLoansInVal v_old).count ℓ =
            Ω.allMutLoans.count ℓ + (mutLoansInVal w).count ℓ) ∧
        (∀ ℓ, (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))).allMutBorrows.count ℓ + (mutBorrowsInVal v_old).count ℓ =
            Ω.allMutBorrows.count ℓ + (mutBorrowsInVal w).count ℓ) ∧
        (∀ ℓ, (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))).allShrLoans.count ℓ + (shrLoansInVal v_old).count ℓ =
            Ω.allShrLoans.count ℓ + (shrLoansInVal w).count ℓ) ∧
        (∀ ℓ, (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))).allShrResBorrows.count ℓ +
              (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ =
            Ω.allShrResBorrows.count ℓ + (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ) ∧
        (∀ σ ρ, projLoanRegionCount (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))) σ ρ =
            projLoanRegionCount Ω σ ρ) ∧
        (∀ σ ρ, ρ ≠ .erased →
          projBorrowRegionCount (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))) σ ρ + v_old.countSymBRegion σ ρ =
          projBorrowRegionCount Ω σ ρ + w.countSymBRegion σ ρ) ∧
        ProjMaskWF (Ω.updateAbsEntries aid (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))) := by
      intro es c1 c2 c3 c4 c5 c6 cmask
      obtain ⟨hA_eq, _⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e he
      have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
      have hpermΩ' := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es ++ A.entries.drop (idx + 1)) hfa hu
      have hsplit_count : ∀ (g : AbsProjEntry → List LLBC.Loan) (ℓ : LLBC.Loan),
          (A.entries.flatMap g).count ℓ + (es.flatMap g).count ℓ =
          ((A.entries.take idx ++ es ++ A.entries.drop (idx + 1)).flatMap g).count ℓ + (g e).count ℓ := fun g ℓ => by
        conv => lhs; rw [hA_eq]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]; omega
      have hsplit_sum : ∀ (g : AbsProjEntry → Nat),
          (A.entries.map g).sum + (es.map g).sum =
          ((A.entries.take idx ++ es ++ A.entries.drop (idx + 1)).map g).sum + g e := fun g => by
        conv => lhs; rw [hA_eq]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ ρ => ?_, fun σ ρ hne => ?_, ?_⟩
      · rw [count_allMutLoans_eq, count_allMutLoans_eq]
        have hp1 := (cntPerm_flatMap hpermΩ mutLoansInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' mutLoansInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        dsimp only [mutLoansInAbs] at hp1 hp2
        have hs := hsplit_count mutLoansInAbsEntry ℓ; have hc := c1 ℓ; omega
      · rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hp1 := (cntPerm_flatMap hpermΩ mutBorrowsInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' mutBorrowsInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        dsimp only [mutBorrowsInAbs] at hp1 hp2
        have hs := hsplit_count mutBorrowsInAbsEntry ℓ; have hc := c2 ℓ; omega
      · rw [count_allShrLoans_eq, count_allShrLoans_eq]
        have hp1 := (cntPerm_flatMap hpermΩ shrLoansInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' shrLoansInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans] at hp1 hp2 ⊢
        dsimp only [shrLoansInAbs] at hp1 hp2
        have hs := hsplit_count shrLoansInAbsEntry ℓ; have hc := c3 ℓ; omega
      · rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
        have hp1 := (cntPerm_flatMap hpermΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpermΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ
        have hflat_eq : ∀ (xs : List AbsProjEntry),
            (xs.flatMap shrBorrowsInAbsEntry ++ xs.flatMap resBorrowsInAbsEntry).count ℓ =
            (xs.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ := fun xs => by
          induction xs with | nil => simp | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
        have hflatB : ∀ B : RegionAbs,
            (shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ =
            (B.entries.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ := fun B => hflat_eq B.entries
        simp only [List.flatMap_cons, List.count_append, hflatB, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        have hs := hsplit_count (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x) ℓ
        have hc := c4 ℓ; simp only [List.count_append] at hs hc; omega
      · dsimp only [projLoanRegionCount]
        have hp1 := cntPerm_sum_map hpermΩ (RegionAbs.countProjLoanRegion σ ρ)
        have hp2 := cntPerm_sum_map hpermΩ' (RegionAbs.countProjLoanRegion σ ρ)
        simp only [List.map_cons, List.sum_cons] at hp1 hp2
        dsimp only [RegionAbs.countProjLoanRegion] at hp1 hp2
        have hs := hsplit_sum (AbsProjEntry.countProjLoanRegion σ ρ); have hc := c5 σ ρ; omega
      · dsimp only [projBorrowRegionCount]
        have hp1 := cntPerm_sum_map hpermΩ (RegionAbs.countProjBorrowRegion σ ρ)
        have hp2 := cntPerm_sum_map hpermΩ' (RegionAbs.countProjBorrowRegion σ ρ)
        simp only [List.map_cons, List.sum_cons, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        dsimp only [RegionAbs.countProjBorrowRegion] at hp1 hp2
        have hs := hsplit_sum (AbsProjEntry.countProjBorrowRegion σ ρ); have hc := c6 σ ρ hne; omega
      · intro B hB x hx
        rcases List.mem_cons.mp (hpermΩ'.subset hB) with rfl | hBrem
        · simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact hmwf A hA_mem x (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hx))
          · exact cmask x hx
          · exact hmwf A hA_mem x (hA_eq ▸ List.mem_append_right _ hx)
        · exact hmwf B (hpermΩ.symm.subset (.tail _ hBrem)) x hx
    by_cases hCh : C = .hole
    · subst hCh; simp only [SymValCtx.plug] at hex; subst hex
      simp only [Option.map_eq_some_iff] at hrep
      rcases hrep with ⟨es, hes, rfl⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := valToAbsEntries?_counts w es hes
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := reorgWF_absEntry_loanVal?_counts hv
      refine step_slice es (fun ℓ => by rw [c1 ℓ, e1 ℓ]; omega) (fun ℓ => by rw [c2 ℓ, e2 ℓ]; omega)
        (fun ℓ => by rw [c3 ℓ, e3 ℓ]; omega) (fun ℓ => by
          have hrb : (es.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ =
              (es.flatMap shrBorrowsInAbsEntry).count ℓ + (es.flatMap resBorrowsInAbsEntry).count ℓ := by
            clear c1 c2 c3 c4 c5 c6 c7 hes
            induction es with | nil => simp | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
          rw [hrb, c4 ℓ, c5 ℓ, List.count_append, List.count_append, e4 ℓ, e5 ℓ]; simp only [List.count_append]; omega)
        (fun σ ρ => by rw [c6 σ ρ, e6 σ ρ]) (fun σ ρ hne => by rw [c7 σ ρ hne, e7 σ ρ]; omega)
        (valToAbsEntries?_maskWF_uncond hes)
    · have ⟨e', he', hΩ'⟩ : ∃ e', (match e, C.plug w with
          | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
          | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
          | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
          | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
          | _, _ => none) = some e' ∧ Ω.updateAbsEntries aid (A.entries.set idx e') = Ω' := by
        rcases C with _ | _ | _ | _ | _ | _ | _ | _
        · exact absurd rfl hCh
        all_goals (simp only [Option.map_eq_some_iff] at hrep; exact hrep)
      subst hΩ'
      have hv' : e'.loanVal? = some (C.plug w) := by
        cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
        all_goals (cases hpw : C.plug w <;> simp only [hpw] at he' <;> try contradiction)
        all_goals (injection he' with heq; subst heq; rfl)
      obtain ⟨_, hset_eq⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e' he
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := reorgWF_absEntry_loanVal?_counts hv
      obtain ⟨e1', e2', e3', e4', e5', e6', e7', hm'⟩ := reorgWF_absEntry_loanVal?_counts hv'
      rw [show Ω.updateAbsEntries aid (A.entries.set idx e') =
          Ω.updateAbsEntries aid (A.entries.take idx ++ [e'] ++ A.entries.drop (idx + 1)) from by rw [hset_eq]]
      refine step_slice [e'] ?_ ?_ ?_ ?_ ?_ ?_ (fun x hx => by simp at hx; subst hx; exact hm')
      · intro ℓ; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1', e1, hex]
        have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega
      · intro ℓ; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2', e2, hex]
        have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega
      · intro ℓ; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e3', e3, hex]
        have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega
      · intro ℓ; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, e4', e5', e4, e5, hex]
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ; omega
      · intro σ ρ; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, e6', e6]
      · intro σ ρ _; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, e7', e7, hex]
        have h1 := SymVal.countSymBRegion_plug σ ρ C w; have h2 := SymVal.countSymBRegion_plug σ ρ C v_old; omega

theorem reorgWF_replaceWithVal?_extPreserved_full {ext : ExtSigEnv} {Ω Ω' : SymState}
    {t : SymLoanTarget} {v_old w : SymVal}
    (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hExtShrIn0 : ∀ ℓ ∈ ext.shrLoans, ∃ A ∈ Ω.abs, A.canEnd = false ∧ A.containsBorrowShrRes ℓ = true)
    (hExtShrOut0 : ∀ ℓ ∈ ext.shrLoans,
      ¬ (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ A ∈ Ω.abs, A.canEnd = true ∧ A.containsBorrowShrRes ℓ = true))
    (hExtProjIn0 : ∀ p ∈ ext.projs,
      ∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ τ R, .projBorrows p.1 τ R ∈ A.entries ∧ p.2 ∈ R)
    (hw_extShr : ∀ ℓ ∈ ext.shrLoans,
      (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ =
      (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ) :
    (∀ ℓ ∈ ext.shrLoans, ∃ A ∈ Ω'.abs, A.canEnd = false ∧ A.containsBorrowShrRes ℓ = true) ∧
    (∀ ℓ ∈ ext.shrLoans,
      ¬ (∃ x v, Ω'.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ u v, Ω'.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ A ∈ Ω'.abs, A.canEnd = true ∧ A.containsBorrowShrRes ℓ = true)) ∧
    (∀ p ∈ ext.projs,
      ∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ τ R, .projBorrows p.1 τ R ∈ A.entries ∧ p.2 ∈ R) := by
  cases t with
  | symHole h =>
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hrep
    have hsrb_bal : ∀ ℓ ∈ ext.shrLoans,
        ((Ω'.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
         (Ω'.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ) +
        (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ =
        ((Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
         (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ) +
        (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ := fun ℓ _ =>
      cntWrite?_hole_count_bal hread hrep
        (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ
        (fun _ => rfl) (fun C v => by
          have h1 := count_shrBorrowsInVal_plug C v ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ
          have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
          simp only [List.count_append] at *; omega)
    refine ⟨fun ℓ hl => by simpa [habs] using hExtShrIn0 ℓ hl, fun ℓ hl => ?_,
      fun p hp => by simpa [habs] using hExtProjIn0 p hp⟩
    have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hExtShrOut0 ℓ hl).1
    have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hExtShrOut0 ℓ hl).2.1
    have hbal := hsrb_bal ℓ hl; have heq := hw_extShr ℓ hl
    exact ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
           (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
           by simpa [habs] using (hExtShrOut0 ℓ hl).2.2⟩
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, hfa, _, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    have hu := huniq aid rfl
    rw [SymValCtx.extract?_eq_some_iff] at hex
    simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, SymValCtx.extract?_eq_some_iff.mpr hex,
      Option.isSome_some, ↓reduceIte] at hrep
    have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
    obtain ⟨hA_eq, _⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e he
    have he_ne_proj : ∀ σ τ R, e ≠ .projBorrows σ τ R := fun σ τ R heq => by
      subst heq; simp [AbsProjEntry.loanVal?] at hv
    have hex_slice : ∃ es' : List AbsProjEntry,
        Ω' = Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) ∧
        (∀ ℓ ∈ ext.shrLoans,
          (es'.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ =
          (shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).count ℓ) := by
      have hsplit_list : ∀ (ℓ : LLBC.Loan) (xs : List AbsProjEntry),
          (xs.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ =
          (xs.flatMap shrBorrowsInAbsEntry).count ℓ + (xs.flatMap resBorrowsInAbsEntry).count ℓ := fun ℓ xs => by
        induction xs with | nil => simp | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
      by_cases hCh : C = .hole
      · subst hCh; simp only [SymValCtx.plug] at hex; subst hex
        simp only [Option.map_eq_some_iff] at hrep
        rcases hrep with ⟨es, hes, rfl⟩
        obtain ⟨_, _, _, c4, c5, _, _⟩ := valToAbsEntries?_counts w es hes
        obtain ⟨_, _, _, e4, e5, _, _, _⟩ := reorgWF_absEntry_loanVal?_counts hv
        refine ⟨es, rfl, fun ℓ hl => ?_⟩
        rw [hsplit_list ℓ es, c4 ℓ, c5 ℓ, List.count_append, e4 ℓ, e5 ℓ]
        have := hw_extShr ℓ hl; simp only [List.count_append] at this; exact this
      · have ⟨e', he', hΩ'⟩ : ∃ e', (match e, C.plug w with
            | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
            | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
            | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
            | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
            | _, _ => none) = some e' ∧ Ω.updateAbsEntries aid (A.entries.set idx e') = Ω' := by
          rcases C with _ | _ | _ | _ | _ | _ | _ | _
          · exact absurd rfl hCh
          all_goals (simp only [Option.map_eq_some_iff] at hrep; exact hrep)
        subst hΩ'
        have hv' : e'.loanVal? = some (C.plug w) := by
          cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
          all_goals (cases hpw : C.plug w <;> simp only [hpw] at he' <;> try contradiction)
          all_goals (injection he' with heq; subst heq; rfl)
        obtain ⟨_, hset_eq⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e' he
        obtain ⟨_, _, _, e4, e5, _, _, _⟩ := reorgWF_absEntry_loanVal?_counts hv
        obtain ⟨_, _, _, e4', e5', _, _, _⟩ := reorgWF_absEntry_loanVal?_counts hv'
        refine ⟨[e'], by rw [hset_eq], fun ℓ hl => ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, e4', e5', e4, e5, hex]
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
        have := hw_extShr ℓ hl; simp only [List.count_append] at *; omega
    rcases hex_slice with ⟨es', hΩ'_eq, hes'_srb⟩
    subst hΩ'_eq
    let A' : RegionAbs := { A with entries := A.entries.take idx ++ es' ++ A.entries.drop (idx + 1) }
    have hpermΩ' := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) hfa hu
    have hloc_eq : (Ω.updateAbsEntries aid A'.entries).locals = Ω.locals := rfl
    have han_eq : (Ω.updateAbsEntries aid A'.entries).anons = Ω.anons := rfl
    have hA'_srb : ∀ ℓ ∈ ext.shrLoans,
        (shrBorrowsInAbs A' ++ resBorrowsInAbs A').count ℓ = (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun ℓ hl => by
      have hsplit_list : ∀ (xs : List AbsProjEntry),
          (xs.flatMap shrBorrowsInAbsEntry ++ xs.flatMap resBorrowsInAbsEntry).count ℓ =
          (xs.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ := fun xs => by
        induction xs with | nil => simp | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
      dsimp only [shrBorrowsInAbs, resBorrowsInAbs]
      rw [hsplit_list A'.entries, hsplit_list A.entries]
      have hL : (A'.entries.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ =
          ((A.entries.take idx).flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ +
          (es'.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ +
          ((A.entries.drop (idx + 1)).flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ := by
        simp only [A', List.flatMap_append, List.count_append]
      have hR : (A.entries.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ =
          ((A.entries.take idx).flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ +
          (shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).count ℓ +
          ((A.entries.drop (idx + 1)).flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ := by
        conv => lhs; rw [hA_eq]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      rw [hL, hR, hes'_srb ℓ hl]
    refine ⟨fun ℓ hl => ?_, fun ℓ hl => ⟨?_, ?_, ?_⟩, fun p hp => ?_⟩
    · obtain ⟨B, hB, hBcan, hBc⟩ := hExtShrIn0 ℓ hl
      rcases List.mem_cons.mp (hpermΩ.subset hB) with rfl | hBrem
      · rw [cntRegionAbs_containsBorrowShrRes_iff, ← hA'_srb ℓ hl, ← cntRegionAbs_containsBorrowShrRes_iff] at hBc
        exact ⟨A', hpermΩ'.symm.subset (.head _), hBcan, hBc⟩
      · exact ⟨B, hpermΩ'.symm.subset (.tail _ hBrem), hBcan, hBc⟩
    · simpa [hloc_eq] using (hExtShrOut0 ℓ hl).1
    · simpa [han_eq] using (hExtShrOut0 ℓ hl).2.1
    · rintro ⟨B, hB, hBcan, hBc⟩
      rcases List.mem_cons.mp (hpermΩ'.subset hB) with rfl | hBrem
      · rw [cntRegionAbs_containsBorrowShrRes_iff, hA'_srb ℓ hl, ← cntRegionAbs_containsBorrowShrRes_iff] at hBc
        exact (hExtShrOut0 ℓ hl).2.2 ⟨A, hpermΩ.symm.subset (.head _), hBcan, hBc⟩
      · exact (hExtShrOut0 ℓ hl).2.2 ⟨B, hpermΩ.symm.subset (.tail _ hBrem), hBcan, hBc⟩
    · obtain ⟨B, hB, hBcan, τ, R, heB, hpR⟩ := hExtProjIn0 p hp
      rcases List.mem_cons.mp (hpermΩ.subset hB) with rfl | hBrem
      · refine ⟨A', hpermΩ'.symm.subset (.head _), hBcan, τ, R, ?_, hpR⟩
        rw [hA_eq] at heB; simp only [List.mem_append, List.mem_singleton] at heB
        rcases heB with (ht | heq) | hd
        · exact List.mem_append_left _ (List.mem_append_left _ ht)
        · exact absurd heq.symm (he_ne_proj p.1 τ R)
        · exact List.mem_append_right _ hd
      · exact ⟨B, hpermΩ'.symm.subset (.tail _ hBrem), hBcan, τ, R, heB, hpR⟩

theorem CountingWF.endMutLoan_reorg {ext : ExtSigEnv} {Ω Ω₁ Ω' : SymState}
    {h_loan : SymLoanTarget} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hc : CountingWF ext Ω)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hvalid : v_in.canEndMutBor = true)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
    CountingWF ext Ω' := by
  have hnoLoans : v_in.hasLoans = false := SymVal.canEndMutBor_imp_hasLoans_false v_in hvalid
  have hnoRes : v_in.hasResBorrow = false := SymVal.canEndMutBor_imp_hasResBorrow_false v_in hvalid
  let emptyCrate : Crate :=
    { crateName := "", targets := [], typeDecls := #[], funDecls := #[],
      globalDecls := #[], traitDecls := #[], traitImpls := #[] }
  obtain ⟨_, _, _, _, _, hv_ml, hv_sl, hv_mb, hv_sb, hv_rb, hv_symB⟩ :=
    reorgWF_coerceEndedMutVal_props (krate := emptyCrate) hcoerce
  have hloan₁ := SymLoanTarget.read?_loanMut_write?_borrowMut hloan hbor hnoLoans hupd₁ hupd₂
  have habs₁ := SymHole.write?_abs_eq hupd₁
  have hstat₁ := SymHole.write?_staticLoans_eq hupd₁
  have huniq₁ : ∀ aid, h_loan.absId? = some aid → Ω₁.UniqueAbsAt aid := fun aid ha => by
    simpa [SymState.UniqueAbsAt, habs₁] using huniqLoan aid ha
  obtain ⟨cML2, cMB2, cSL2, cSRB2, cPL2, cPB2, hmwf'⟩ :=
    reorgWF_replaceWithVal?_counts_full hloan₁ huniq₁ hupd₂ (fun A hA => hc.projCov.maskWF A (habs₁ ▸ hA))
  have hl_in := (SymVal.hasLoans_false_iff v_in).mp hnoLoans
  have hbot_ml : ∀ ℓ', (mutLoansInVal (.bot (.ref .erased ty .Mut))).count ℓ' = 0 := fun _ => by simp [mutLoansInVal, collectInVal]
  have hbot_mb : ∀ ℓ', (mutBorrowsInVal (.bot (.ref .erased ty .Mut))).count ℓ' = 0 := fun _ => by simp [mutBorrowsInVal, collectInVal]
  have hbot_sl : ∀ ℓ', (shrLoansInVal (.bot (.ref .erased ty .Mut))).count ℓ' = 0 := fun _ => by simp [shrLoansInVal, collectInVal]
  have hbot_sb : ∀ ℓ', (shrBorrowsInVal (.bot (.ref .erased ty .Mut)) ++ resBorrowsInVal (.bot (.ref .erased ty .Mut))).count ℓ' = 0 :=
    fun _ => by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
  have hbot_sy : ∀ σ ρ, (SymVal.bot (.ref .erased ty .Mut)).countSymBRegion σ ρ = 0 :=
    fun _ _ => by simp [SymVal.countSymBRegion]
  have hsb₁ : ShrBorrowsBacked ext.shrLoans Ω₁ :=
    cntShrBacked_of_hole_write? hc.shrBacked hbor hupd₁
      (fun ℓ' => by
        rw [hbot_sl ℓ']
        have h0 : (shrLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [shrLoansInVal, collectInVal_borrowMut, hl_in.2]
        omega)
      (fun ℓ' _ => by
        rw [hbot_ml ℓ']
        have h0 : (mutLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [mutLoansInVal, collectInVal_borrowMut, hl_in.1]
        omega)
      (fun ℓ' _ => by
        rw [hbot_sl ℓ']
        have h0 : (shrLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [shrLoansInVal, collectInVal_borrowMut, hl_in.2]
        omega)
      (fun ℓ' => Or.inl (by rw [hbot_sb ℓ']; omega))
      (fun ℓ' _ => by rw [hbot_sb ℓ']; omega)
  have hvin_not_extShr : ∀ ℓ' ∈ ext.shrLoans,
      (shrBorrowsInVal v_in ++ resBorrowsInVal v_in).count ℓ' = 0 := fun ℓ' hl' => by
    apply List.count_eq_zero.mpr; intro hm
    rw [List.mem_append, mem_shrOrResBorrowsInVal_iff] at hm
    rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with
      ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · have hmem : ℓ' ∈ shrBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_in)) ++ resBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_in)) := by
        rw [List.mem_append, mem_shrBorrowsInVal_plug, mem_resBorrowsInVal_plug]
        rcases (by simpa [mem_shrOrResBorrowsInVal_iff] using hm : ℓ' ∈ shrBorrowsInVal v_in ∨ ℓ' ∈ resBorrowsInVal v_in) with h1 | h2
        · exact Or.inl (Or.inr (by simp [shrBorrowsInVal, collectInVal_borrowMut, h1]))
        · exact Or.inr (Or.inr (by simp [resBorrowsInVal, collectInVal_borrowMut, h2]))
      rw [List.mem_append, mem_shrOrResBorrowsInVal_iff] at hmem
      exact (hc.shrBacked.extShrNotOutside ℓ' hl').1 ⟨x, _, hx, hmem⟩
    · have hmem : ℓ' ∈ shrBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_in)) ++ resBorrowsInVal (h_bor.ctx.plug (.borrowMut ℓ v_in)) := by
        rw [List.mem_append, mem_shrBorrowsInVal_plug, mem_resBorrowsInVal_plug]
        rcases (by simpa [mem_shrOrResBorrowsInVal_iff] using hm : ℓ' ∈ shrBorrowsInVal v_in ∨ ℓ' ∈ resBorrowsInVal v_in) with h1 | h2
        · exact Or.inl (Or.inr (by simp [shrBorrowsInVal, collectInVal_borrowMut, h1]))
        · exact Or.inr (Or.inr (by simp [resBorrowsInVal, collectInVal_borrowMut, h2]))
      rw [List.mem_append, mem_shrOrResBorrowsInVal_iff] at hmem
      exact (hc.shrBacked.extShrNotOutside ℓ' hl').2.1 ⟨u, _, hu, hmem⟩
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full hloan₁ huniq₁ hupd₂
      hsb₁.extShrInNonEndAbs hsb₁.extShrNotOutside
      (fun p hp => by simpa [habs₁] using hc.projCov.extProjInNonEndAbs p hp)
      (fun ℓ' hl' => by
        rw [hv_sb, hv_rb, hvin_not_extShr ℓ' hl']
        simp [shrBorrowsInVal, resBorrowsInVal, collectInVal])
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' + (if ℓ' = ℓ then 1 else 0) = Ω.allMutLoans.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutLoans mutLoansInVal ℓ' (fun _ => rfl)
      (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ'; have h2 := count_mutLoansInVal_plug C (.borrowMut ℓ v_in) ℓ'; omega)
    have hcΩ := count_allMutLoans_eq Ω ℓ'
    have hcΩ₁ := count_allMutLoans_eq Ω₁ ℓ'
    have h1 := cML2 ℓ'
    have hl0 : (mutLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [mutLoansInVal, collectInVal_borrowMut, hl_in.1]
    have hl1 : (mutLoansInVal (.loanMut ℓ ty)).count ℓ' = if ℓ' = ℓ then 1 else 0 := by
      simp only [mutLoansInVal, collectInVal, List.count_cons, List.count_nil]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]
    have hl2 : (mutLoansInVal v_out).count ℓ' = 0 := by simp [hv_ml, hl_in.1]
    rw [habs₁] at hcΩ₁
    simp only [hbot_ml, hl0, hl1, hl2] at hb1 h1
    omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' + (if ℓ' = ℓ then 1 else 0) = Ω.allMutBorrows.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutBorrows mutBorrowsInVal ℓ' (fun _ => rfl)
      (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ'; have h2 := count_mutBorrowsInVal_plug C (.borrowMut ℓ v_in) ℓ'; omega)
    have h1 := cMB2 ℓ'
    have hcΩ := SymState.count_allMutBorrows_eq Ω ℓ'
    have hcΩ₁ := SymState.count_allMutBorrows_eq Ω₁ ℓ'
    have hm0 : (mutBorrowsInVal (.loanMut ℓ ty)).count ℓ' = 0 := by simp [mutBorrowsInVal, collectInVal]
    have hm1 : (mutBorrowsInVal (.borrowMut ℓ v_in)).count ℓ' = (if ℓ' = ℓ then 1 else 0) + (mutBorrowsInVal v_in).count ℓ' := by
      simp only [cntMutBorrowsInVal_borrowMut, List.count_cons]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]; omega
    rw [habs₁] at hcΩ₁; rw [hv_mb] at h1
    simp only [hbot_mb, hm0, hm1] at hb1 h1
    omega
  have hSL : ∀ ℓ', Ω'.allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.shrLoans shrLoansInVal ℓ' (fun _ => rfl)
      (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ'; have h2 := count_shrLoansInVal_plug C (.borrowMut ℓ v_in) ℓ'; omega)
    have h1 := cSL2 ℓ'
    have hcΩ := count_allShrLoans_eq Ω ℓ'
    have hcΩ₁ := count_allShrLoans_eq Ω₁ ℓ'
    have hs0 : (shrLoansInVal (.loanMut ℓ ty)).count ℓ' = 0 := by simp [shrLoansInVal, collectInVal]
    have hs1 : (shrLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [shrLoansInVal, collectInVal_borrowMut, hl_in.2]
    have hs2 : (shrLoansInVal v_out).count ℓ' = 0 := by simp [hv_sl, hl_in.2]
    rw [habs₁, hstat₁] at hcΩ₁
    simp only [hbot_sl, hs0, hs1, hs2] at hb1 h1
    omega
  have hSRB : ∀ ℓ', Ω'.allShrResBorrows.count ℓ' = Ω.allShrResBorrows.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁
      (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ' (fun _ => rfl)
      (fun C v => by
        have h1 := count_shrBorrowsInVal_plug C v ℓ'; have h2 := count_resBorrowsInVal_plug C v ℓ'
        have h3 := count_shrBorrowsInVal_plug C (.borrowMut ℓ v_in) ℓ'; have h4 := count_resBorrowsInVal_plug C (.borrowMut ℓ v_in) ℓ'
        simp only [List.count_append] at *; omega)
    have h1 := cSRB2 ℓ'
    have hcΩ := count_allShrResBorrows_eq Ω ℓ'
    have hcΩ₁ := count_allShrResBorrows_eq Ω₁ ℓ'
    have hs0 : (shrBorrowsInVal (.loanMut ℓ ty) ++ resBorrowsInVal (.loanMut ℓ ty)).count ℓ' = 0 := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
    have hs1 : (shrBorrowsInVal (.borrowMut ℓ v_in) ++ resBorrowsInVal (.borrowMut ℓ v_in)).count ℓ' =
        (shrBorrowsInVal v_in ++ resBorrowsInVal v_in).count ℓ' := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut]
    rw [habs₁] at hcΩ₁; rw [hv_sb, hv_rb] at h1
    simp only [hbot_sb, hs0, hs1] at hb1 h1
    omega
  have hnotExt : ℓ ∉ ext.mutLoans := by
    intro hm
    apply hc.mutCons.extDisjMut ℓ hm
    have hc1 := List.count_pos_iff.mp (by have := hML ℓ; simp only [↓reduceIte] at this; omega : 0 < Ω.allMutLoans.count ℓ)
    exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hc1
  exact
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl' hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have := hML ℓ'
            apply hc.shrBacked.extShrDisjMut ℓ' hl'
            exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp (by omega))
          extShrDisjShr := fun ℓ' hl' hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            apply hc.shrBacked.extShrDisjShr ℓ' hl'
            exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp (by rw [hSL ℓ'] at hs'; exact hs'))
          extShrInNonEndAbs := hExtShrIn
          extShrNotOutside := hExtShrOut
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω').mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos
            exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have := hML ℓ'
            apply hc.mutCons.extDisjMut ℓ' hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp (by omega))
          extDisjShr := fun ℓ' hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            apply hc.mutCons.extDisjShr ℓ' hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp (by rw [hSL ℓ'] at hs'; exact hs'))
          countEq := fun ℓ' => by
            dsimp only [mutBorrowCount, mutLoanCount]
            have hce := hc.mutCons.countEq ℓ'
            dsimp only [mutBorrowCount, mutLoanCount] at hce
            have h1 := hML ℓ'; have h2 := hMB ℓ'
            by_cases he : ℓ' = ℓ
            · subst he
              have hcExt0 : ext.mutLoans.count ℓ' = 0 := List.count_eq_zero.mpr hnotExt
              simp only [↓reduceIte] at h1 h2; omega
            · simp only [he, ↓reduceIte] at h1 h2; omega
          loanCountLe := fun ℓ' => by
            dsimp only [mutLoanCount]
            have hle := hc.mutCons.loanCountLe ℓ'
            dsimp only [mutLoanCount] at hle
            have h1 := hML ℓ'; omega }
      projCov :=
        { maskWF := hmwf'
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have h1 := cPL2 p.1 p.2
            have hpl1 : projLoanRegionCount Ω₁ p.1 p.2 = projLoanRegionCount Ω p.1 p.2 := by
              simp [projLoanRegionCount, habs₁]
            rw [h1, hpl1]; exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := hExtProjIn
          conservation := fun σ ρ hne => by
            have hbal1 := cntWrite?_hole_sum_bal hbor hupd₁ (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
              (fun _ => rfl) (fun C v => by
                have h1 := SymVal.countSymBRegion_plug σ ρ C v
                have h2 := SymVal.countSymBRegion_plug σ ρ C (.borrowMut ℓ v_in); omega)
            have h1 := cPL2 σ ρ
            have h2 := cPB2 σ ρ hne
            have hpl1 : projLoanRegionCount Ω₁ σ ρ = projLoanRegionCount Ω σ ρ := by simp [projLoanRegionCount, habs₁]
            have hpb1 : projBorrowRegionCount Ω₁ σ ρ + v_in.countSymBRegion σ ρ = projBorrowRegionCount Ω σ ρ := by
              dsimp only [projBorrowRegionCount]; rw [habs₁]
              have hs1 : (SymVal.borrowMut ℓ v_in).countSymBRegion σ ρ = v_in.countSymBRegion σ ρ := by
                rw [SymVal.countSymBRegion.eq_def]
              rw [hs1, hbot_sy] at hbal1; omega
            have hs0 : (SymVal.loanMut ℓ ty).countSymBRegion σ ρ = 0 := by simp [SymVal.countSymBRegion]
            rw [hs0, hv_symB σ ρ] at h2
            have hpl : projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ := by omega
            have hpb : projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ := by omega
            dsimp only [ProjRegionConservation] at *
            rw [hpl, hpb]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

private theorem reorgWF_counting_replace_noLoansNoBor {ext : ExtSigEnv} {Ω Ω' : SymState}
    {t : SymLoanTarget} {v_old w : SymVal}
    (hc : CountingWF ext Ω)
    (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hnoL_old : v_old.hasLoans = false) (hnoB_old : v_old.hasBorrows = false)
    (hnoL_new : w.hasLoans = false) (hnoB_new : w.hasBorrows = false) :
    CountingWF ext Ω' := by
  have hlO := (SymVal.hasLoans_false_iff v_old).mp hnoL_old
  have hbO := SymVal.hasBorrows_false_imp v_old hnoB_old
  have hlN := (SymVal.hasLoans_false_iff w).mp hnoL_new
  have hbN := SymVal.hasBorrows_false_imp w hnoB_new
  obtain ⟨cML, cMB, cSL, cSRB, cPL, cPB, hmwf'⟩ := reorgWF_replaceWithVal?_counts_full hread huniq hrep hc.projCov.maskWF
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full hread huniq hrep
      hc.shrBacked.extShrInNonEndAbs hc.shrBacked.extShrNotOutside hc.projCov.extProjInNonEndAbs
      (fun ℓ _ => by simp [hbO.2.1, hbO.2.2.1, hbN.2.1, hbN.2.2.1])
  have hML : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
    have := cML ℓ; simp only [hlO.1, hlN.1, List.count_nil] at this; omega
  have hMB : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
    have := cMB ℓ; simp only [hbO.1, hbN.1, List.count_nil] at this; omega
  have hSL : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    have := cSL ℓ; simp only [hlO.2, hlN.2, List.count_nil] at this; omega
  have hSRB : ∀ ℓ, Ω'.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := fun ℓ => by
    have := cSRB ℓ; simp only [hbO.2.1, hbO.2.2.1, hbN.2.1, hbN.2.2.1, List.append_nil, List.count_nil] at this; omega
  refine cntCountingWF_of_counts hc hML hMB (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]; rw [hSRB ℓ] at hpos
      exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    hExtShrIn hExtShrOut hmwf' (fun σ ρ _ => cPL σ ρ)
    (fun σ ρ hne => by
      have := cPB σ ρ hne
      rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoB_old,
          SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoB_new] at this
      omega)
    hExtProjIn

theorem CountingWF.expandSymTuple {ext : ExtSigEnv} {Ω Ω' : SymState}
    {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hlook : t.read? Ω = some (.sym σ (.tuple elemTys)))
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω') :
    CountingWF ext Ω' := by
  refine reorgWF_counting_replace_noLoansNoBor hc hlook huniq hupd (by simp [SymVal.hasLoans]) (by simp [SymVal.hasBorrows]) ?_ ?_
  · simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; simp [SymVal.hasLoans]
  · simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; simp [SymVal.hasBorrows]

theorem CountingWF.expandSymStruct {ext : ExtSigEnv} {Ω Ω' : SymState}
    {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs)))
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω') :
    CountingWF ext Ω' := by
  refine reorgWF_counting_replace_noLoansNoBor hc hlook huniq hupd (by simp [SymVal.hasLoans]) (by simp [SymVal.hasBorrows]) ?_ ?_
  · dsimp only; cases var? <;>
    · simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨f, hf⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; simp [SymVal.hasLoans]
  · dsimp only; cases var? <;>
    · simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨f, hf⟩; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hf; simp [SymVal.hasBorrows]

theorem CountingWF.expandSymBox {ext : ExtSigEnv} {Ω Ω' : SymState}
    {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hlook : t.read? Ω = some (.sym σ (.box innerTy)))
    (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω') :
    CountingWF ext Ω' :=
  reorgWF_counting_replace_noLoansNoBor hc hlook huniq hupd
    (by simp [SymVal.hasLoans]) (by simp [SymVal.hasBorrows])
    (by simp [SymVal.hasLoans]) (by simp [SymVal.hasBorrows])

private theorem reorgWF_absIdFresh_uniqueAbsAt_pushAbs {Ω : SymState} {A : RegionAbs}
    (h : Ω.AbsIdFresh A.id) : (Ω.pushAbs A).UniqueAbsAt A.id := by
  dsimp only [SymState.UniqueAbsAt, SymState.pushAbs]
  have hz : Ω.abs.countP (fun B => B.id == A.id) = 0 :=
    List.countP_eq_zero.mpr fun B hB he => h ⟨B, hB, beq_iff_eq.mp he⟩
  simp [List.countP_append, hz]

private theorem reorgWF_findAbs?_pushAbs_self {Ω : SymState} {A : RegionAbs}
    (h : Ω.AbsIdFresh A.id) : (Ω.pushAbs A).findAbs? A.id = some A := by
  dsimp only [SymState.findAbs?, SymState.pushAbs]
  rw [List.find?_append, List.find?_eq_none.mpr (fun B hB he => h ⟨B, hB, beq_iff_eq.mp he⟩)]
  simp

private theorem reorgWF_removeAbs_pushAbs_self {Ω : SymState} {A : RegionAbs}
    (h : Ω.AbsIdFresh A.id) : (Ω.pushAbs A).removeAbs A.id = Ω := by
  refine SymState.ext rfl rfl rfl ?_
  dsimp only [SymState.removeAbs, SymState.pushAbs]
  rw [List.filter_append]
  have hf : Ω.abs.filter (fun B => B.id != A.id) = Ω.abs :=
    List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr fun he => h ⟨B, hB, he⟩
  simp [hf]

private theorem reorgWF_releaseProjCancel {ext : ExtSigEnv} {Ω : SymState} {aid ancId : AbsId}
    {A_anc : RegionAbs} {pre suf : List AbsProjEntry} {e_virt e_anc : AbsProjEntry}
    {es : List AbsProjEntry} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
    (hc : CountingWF ext (Ω.pushAbs { id := aid, regions := [], parents := [], entries := e_virt :: es, canEnd := true }))
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hentries : A_anc.entries = pre ++ [e_anc] ++ suf)
    (hmask : projMaskMatch ty R ty' R' = true)
    (he_v : e_virt = .projBorrows σ ty R ∨ e_virt = .symProj σ ty R false)
    (he_a : e_anc = .projLoans σ ty' R' ∨ e_anc = .symProj σ ty' R' true) :
    CountingWF ext ((Ω.updateAbsEntries ancId (pre ++ suf)).pushAbs
      { id := aid, regions := [], parents := [], entries := es, canEnd := true }) := by
  let A₀ : RegionAbs := { id := aid, regions := [], parents := [], entries := e_virt :: es, canEnd := true }
  let A₁ : RegionAbs := { id := aid, regions := [], parents := [], entries := es, canEnd := true }
  let Ω₁ := Ω.updateAbsEntries ancId (pre ++ suf)
  let S₀ := Ω.pushAbs A₀
  let S₁ := Ω₁.pushAbs A₁
  have hreq : ∀ ρ, R.contains ρ = R'.contains ρ := fun ρ => by
    simp only [projMaskMatch, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmask
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hm => List.contains_iff_mem.mpr (hmask.1.1.2 ρ (List.contains_iff_mem.mp hm)),
           fun hm => List.contains_iff_mem.mpr (hmask.1.2 ρ (List.contains_iff_mem.mp hm))⟩
  have hA_id : A_anc.id = ancId := beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.id == ancId) hanc)
  have hne_id : ancId ≠ aid := fun he => hfreshAbs ⟨A_anc, List.mem_of_find?_eq_some hanc, hA_id.trans he⟩
  have hA_mem : A_anc ∈ Ω.abs := List.mem_of_find?_eq_some hanc
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hanc huniq
  have hpermΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq
  have hpermS₀ : S₀.abs.Perm (A₀ :: A_anc :: (Ω.removeAbs ancId).abs) :=
    (List.perm_append_singleton A₀ Ω.abs).trans (List.Perm.cons A₀ hpermΩ)
  have hpermS₁ : S₁.abs.Perm (A₁ :: { A_anc with entries := pre ++ suf } :: (Ω.removeAbs ancId).abs) :=
    (List.perm_append_singleton A₁ Ω₁.abs).trans (List.Perm.cons A₁ hpermΩ₁)
  have hzero_va : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      g e_virt = [] → g e_anc = [] →
      (S₁.abs.flatMap (fun B => B.entries.flatMap g)).count a =
      (S₀.abs.flatMap (fun B => B.entries.flatMap g)).count a := fun g a hv ha => by
    have h1 := (cntPerm_flatMap hpermS₀ (fun B : RegionAbs => B.entries.flatMap g)).count_eq a
    have h2 := (cntPerm_flatMap hpermS₁ (fun B : RegionAbs => B.entries.flatMap g)).count_eq a
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append,
      List.count_nil, A₀, A₁, hentries, List.flatMap_append, hv, ha] at h1 h2
    omega
  have hML : ∀ ℓ, S₁.allMutLoans.count ℓ = S₀.allMutLoans.count ℓ := fun ℓ => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq]
    have h1 := hzero_va mutLoansInAbsEntry ℓ
      (by rcases he_v with rfl | rfl <;> rfl) (by rcases he_a with rfl | rfl <;> rfl)
    simp only [S₁, S₀, Ω₁, SymState.pushAbs_locals, SymState.pushAbs_anons, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
    change _ + _ + (S₁.abs.flatMap fun B => B.entries.flatMap mutLoansInAbsEntry).count ℓ =
      _ + _ + (S₀.abs.flatMap fun B => B.entries.flatMap mutLoansInAbsEntry).count ℓ
    rw [h1]
  have hMB : ∀ ℓ, S₁.allMutBorrows.count ℓ = S₀.allMutBorrows.count ℓ := fun ℓ => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
    have h1 := hzero_va mutBorrowsInAbsEntry ℓ
      (by rcases he_v with rfl | rfl <;> rfl) (by rcases he_a with rfl | rfl <;> rfl)
    simp only [S₁, S₀, Ω₁, SymState.pushAbs_locals, SymState.pushAbs_anons, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
    change _ + _ + (S₁.abs.flatMap fun B => B.entries.flatMap mutBorrowsInAbsEntry).count ℓ =
      _ + _ + (S₀.abs.flatMap fun B => B.entries.flatMap mutBorrowsInAbsEntry).count ℓ
    rw [h1]
  have hSL : ∀ ℓ, S₁.allShrLoans.count ℓ = S₀.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have h1 := hzero_va shrLoansInAbsEntry ℓ
      (by rcases he_v with rfl | rfl <;> rfl) (by rcases he_a with rfl | rfl <;> rfl)
    simp only [S₁, S₀, Ω₁, SymState.pushAbs_locals, SymState.pushAbs_anons, SymState.pushAbs_staticLoans,
      cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans]
    change _ + _ + _ + (S₁.abs.flatMap fun B => B.entries.flatMap shrLoansInAbsEntry).count ℓ =
      _ + _ + _ + (S₀.abs.flatMap fun B => B.entries.flatMap shrLoansInAbsEntry).count ℓ
    rw [h1]
  have hSRB : ∀ ℓ, S₁.allShrResBorrows.count ℓ = S₀.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
    have h1 := hzero_va (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x) ℓ
      (by rcases he_v with rfl | rfl <;> rfl) (by rcases he_a with rfl | rfl <;> rfl)
    have hconv : ∀ As : List RegionAbs,
        (As.flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ =
        (As.flatMap fun B => B.entries.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ := fun As => by
      induction As with | nil => simp | cons B Bs ih =>
        simp only [List.flatMap_cons, List.count_append]
        rw [ih]; simp only [shrBorrowsInAbs, resBorrowsInAbs]
        have he : ∀ xs : List AbsProjEntry, (xs.flatMap shrBorrowsInAbsEntry).count ℓ + (xs.flatMap resBorrowsInAbsEntry).count ℓ =
            (xs.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ := fun xs => by
          induction xs with | nil => simp | cons y ys ihy => simp only [List.flatMap_cons, List.count_append] at *; omega
        have := he B.entries; omega
    simp only [S₁, S₀, Ω₁, SymState.pushAbs_locals, SymState.pushAbs_anons, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
    rw [hconv, hconv, h1]
  have he_v_noSB : ∀ ℓ, e_virt.containsBorrowShrRes ℓ = false := fun ℓ => by rcases he_v with rfl | rfl <;> rfl
  have he_a_noSB : ∀ ℓ, e_anc.containsBorrowShrRes ℓ = false := fun ℓ => by rcases he_a with rfl | rfl <;> rfl
  have hPL_delta : ∀ σ' ρ,
      projLoanRegionCount S₁ σ' ρ + (if σ' == σ && R'.contains ρ then 1 else 0) =
      projLoanRegionCount S₀ σ' ρ := fun σ' ρ => by
    dsimp only [projLoanRegionCount]
    rw [cntPerm_sum_map hpermS₀ (RegionAbs.countProjLoanRegion σ' ρ),
        cntPerm_sum_map hpermS₁ (RegionAbs.countProjLoanRegion σ' ρ)]
    simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, A₀, A₁, hentries, List.map_append, List.sum_append]
    have hv0 : e_virt.countProjLoanRegion σ' ρ = 0 := by rcases he_v with rfl | rfl <;> rfl
    have ha1 : e_anc.countProjLoanRegion σ' ρ = if σ' == σ && R'.contains ρ then 1 else 0 := by
      rcases he_a with rfl | rfl <;> (simp only [AbsProjEntry.countProjLoanRegion]; by_cases hσ : σ' = σ <;> simp [hσ, Ne.symm])
    simp only [hv0, ha1, List.map_nil, List.sum_nil, Nat.add_zero]; omega
  have hPB_delta : ∀ σ' ρ,
      projBorrowRegionCount S₁ σ' ρ + (if σ' == σ && R.contains ρ then 1 else 0) =
      projBorrowRegionCount S₀ σ' ρ := fun σ' ρ => by
    dsimp only [projBorrowRegionCount]
    rw [cntPerm_sum_map hpermS₀ (RegionAbs.countProjBorrowRegion σ' ρ),
        cntPerm_sum_map hpermS₁ (RegionAbs.countProjBorrowRegion σ' ρ)]
    simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion, A₀, A₁, hentries,
      List.map_append, List.sum_append, S₁, S₀, Ω₁, SymState.pushAbs_locals, SymState.pushAbs_anons,
      cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons]
    have ha0 : e_anc.countProjBorrowRegion σ' ρ = 0 := by rcases he_a with rfl | rfl <;> rfl
    have hv1 : e_virt.countProjBorrowRegion σ' ρ = if σ' == σ && R.contains ρ then 1 else 0 := by
      rcases he_v with rfl | rfl <;> (simp only [AbsProjEntry.countProjBorrowRegion]; by_cases hσ : σ' = σ <;> simp [hσ, Ne.symm])
    simp only [ha0, hv1, List.map_nil, List.sum_nil, Nat.add_zero]; omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut S₁ ℓ).mpr hm)
            rw [hML ℓ] at hp; exact hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut S₀ ℓ).mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr S₁ ℓ).mpr hs)
            rw [hSL ℓ] at hp; exact hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr S₀ ℓ).mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
            rcases List.mem_cons.mp (hpermS₀.subset hB) with rfl | hB12
            · simp [A₀] at hcan
            · rcases List.mem_cons.mp hB12 with rfl | hBrem
              · refine ⟨{ B with entries := pre ++ suf }, hpermS₁.symm.subset (.tail _ (.head _)), hcan, ?_⟩
                simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hentries, List.mem_append, List.mem_singleton] at hcB ⊢
                obtain ⟨e, he, hce⟩ := hcB
                rcases he with (h1 | rfl) | h2
                · exact ⟨e, Or.inl h1, hce⟩
                · rw [he_a_noSB] at hce; cases hce
                · exact ⟨e, Or.inr h2, hce⟩
              · exact ⟨B, hpermS₁.symm.subset (.tail _ (.tail _ hBrem)), hcan, hcB⟩
          extShrNotOutside := fun ℓ hl =>
            ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1, fun ⟨B, hB, hcan, hcB⟩ => by
              rcases List.mem_cons.mp (hpermS₁.subset hB) with rfl | hB12
              · have hc0 : A₀.containsBorrowShrRes ℓ = true := by
                  simp only [A₀, A₁, RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_cons] at hcB ⊢
                  obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, Or.inr he, hce⟩
                exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A₀, hpermS₀.symm.subset (.head _), rfl, hc0⟩
              · rcases List.mem_cons.mp hB12 with rfl | hBrem
                · have hc0 : A_anc.containsBorrowShrRes ℓ = true := by
                    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true, hentries, List.mem_append] at hcB ⊢
                    obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, he.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr, hce⟩
                  exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A_anc, hpermS₀.symm.subset (.tail _ (.head _)), hcan, hc0⟩
                · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hpermS₀.symm.subset (.tail _ (.tail _ hBrem)), hcan, hcB⟩⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans S₁).mpr fun ℓ hpos => by
            rw [hSL ℓ]; rw [hSRB ℓ] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans S₀).mp hc.shrBacked.backed ℓ hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut S₁ ℓ).mpr hm)
            rw [hML ℓ] at hp; exact hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut S₀ ℓ).mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr S₁ ℓ).mpr hs)
            rw [hSL ℓ] at hp; exact hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr S₀ ℓ).mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ, hML ℓ]; exact hc.mutCons.countEq ℓ
          loanCountLe := fun ℓ => by dsimp only [mutLoanCount]; rw [hML ℓ]; exact hc.mutCons.loanCountLe ℓ }
      projCov :=
        { maskWF := fun B hB e he => by
            rcases List.mem_cons.mp (hpermS₁.subset hB) with rfl | hB12
            · exact hc.projCov.maskWF A₀ (hpermS₀.symm.subset (.head _)) e (.tail _ he)
            · rcases List.mem_cons.mp hB12 with rfl | hBrem
              · exact hc.projCov.maskWF A_anc (hpermS₀.symm.subset (.tail _ (.head _))) e
                  (by rw [hentries]; simp only [List.mem_append] at he ⊢; exact he.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr)
              · exact hc.projCov.maskWF B (hpermS₀.symm.subset (.tail _ (.tail _ hBrem))) e he
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            have h1 := hPL_delta p.1 p.2
            dsimp only [S₁, Ω₁, A₁, S₀, A₀] at h1
            have := hc.projCov.extProjDisjLoan p hp; omega
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R₀, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
            rcases List.mem_cons.mp (hpermS₀.subset hB) with rfl | hB12
            · simp [A₀] at hcan
            · rcases List.mem_cons.mp hB12 with rfl | hBrem
              · refine ⟨{ B with entries := pre ++ suf }, hpermS₁.symm.subset (.tail _ (.head _)), hcan, τ, R₀, ?_, hpR⟩
                rw [hentries] at heB; simp only [List.mem_append, List.mem_singleton] at heB ⊢
                rcases heB with (h1 | heq) | h2
                · exact Or.inl h1
                · exfalso; rcases he_a with rfl | rfl <;> cases heq
                · exact Or.inr h2
              · exact ⟨B, hpermS₁.symm.subset (.tail _ (.tail _ hBrem)), hcan, τ, R₀, heB, hpR⟩
          conservation := fun σ' ρ hne => by
            have hc1 := hc.projCov.conservation σ' ρ hne
            have h1 := hPL_delta σ' ρ
            have h2 := hPB_delta σ' ρ
            have hr := hreq ρ
            dsimp only [ProjRegionConservation] at hc1 ⊢
            dsimp only [S₁, Ω₁, A₁, S₀, A₀] at h1 h2
            by_cases hσ : σ' = σ
            · subst hσ
              by_cases hρ : R'.contains ρ = true
              · simp only [beq_self_eq_true, Bool.true_and, hρ, hr, ↓reduceIte] at h1 h2; omega
              · simp only [beq_self_eq_true, Bool.true_and, hρ, hr, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
            · simp only [beq_false_of_ne hσ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega }
      extMutShrDisj := hc.extMutShrDisj }

private theorem reorgWF_releaseAbsEntries_CountingWF {ext : ExtSigEnv} {allowNested : Bool}
    {aid : AbsId} {Ω Ω' : SymState} {es : List AbsProjEntry}
    (hrel : ReleaseAbsEntries allowNested aid Ω es Ω')
    (hc : CountingWF ext (Ω.pushAbs { id := aid, regions := [], parents := [], entries := es, canEnd := true }))
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hnoLoan : ∀ e ∈ es, e.isActiveLoan = false) :
    CountingWF ext Ω' := by
  induction hrel with
  | nil Ω =>
    have hc' := hc.clearAbs (reorgWF_findAbs?_pushAbs_self hfreshAbs) (reorgWF_absIdFresh_uniqueAbsAt_pushAbs hfreshAbs) rfl
    rwa [reorgWF_removeAbs_pushAbs_self hfreshAbs] at hc'
  | @borrowShr Ω Ω' ℓ ty es u hfresh hrest ih =>
    let Ω₁ := Ω.setAnon u (.borrowShr ℓ ty)
    let A₀ : RegionAbs := { id := aid, regions := [], parents := [], entries := .borrowShr ℓ ty :: es, canEnd := true }
    let A₁ : RegionAbs := { id := aid, regions := [], parents := [], entries := es, canEnd := true }
    let S₀ := Ω.pushAbs A₀
    let S₁ := Ω₁.pushAbs A₁
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfresh
    have hloc : S₁.locals = Ω.locals := rfl
    have hst : S₁.staticLoans = Ω.staticLoans := rfl
    have hb_ml : mutLoansInVal (.borrowShr ℓ ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
    have hb_mb : mutBorrowsInVal (.borrowShr ℓ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
    have hb_sl : shrLoansInVal (.borrowShr ℓ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
    have hb_bs : shrBorrowsInVal (.borrowShr ℓ ty) = [ℓ] := by rw [shrBorrowsInVal, collectInVal.eq_def]
    have hb_rs : resBorrowsInVal (.borrowShr ℓ ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]
    have han : ∀ (fv : SymVal → List Nat) (a : Nat),
        (Ω₁.anons.toList.flatMap fun p => fv p.2).count a =
        (Ω.anons.toList.flatMap fun p => fv p.2).count a + (fv (.borrowShr ℓ ty)).count a := fun fv a => by
      have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (.borrowShr ℓ ty) a
      simp only [Ω₁, SymState.setAnon]; rw [hfresh] at hins; dsimp only at hins; omega
    have hSL : ∀ ℓ', S₁.allShrLoans.count ℓ' = S₀.allShrLoans.count ℓ' := fun ℓ' => by
      rw [count_allShrLoans_eq, count_allShrLoans_eq]
      have h1 := han shrLoansInVal ℓ'
      rw [hb_sl, List.count_nil, Nat.add_zero] at h1
      dsimp only [S₁, S₀]
      rw [SymState.pushAbs_locals, SymState.pushAbs_anons, SymState.pushAbs_staticLoans,
          SymState.pushAbs_locals, SymState.pushAbs_anons, SymState.pushAbs_staticLoans]
      have hloc₁ : Ω₁.locals = Ω.locals := rfl
      have hst₁ : Ω₁.staticLoans = Ω.staticLoans := rfl
      have habs₁ : Ω₁.abs = Ω.abs := rfl
      rw [hloc₁, hst₁, h1]
      simp [SymState.pushAbs, habs₁, A₁, A₀, shrLoansInAbs, shrLoansInAbsEntry]
    have hnotExt : ℓ ∉ ext.shrLoans := fun hm =>
      (hc.shrBacked.extShrNotOutside ℓ hm).2.2 ⟨A₀, List.mem_append_right _ (.head _), rfl,
        List.any_eq_true.mpr ⟨.borrowShr ℓ ty, .head _, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩
    have hc₁ : CountingWF ext S₁ := cntCountingWF_of_counts hc
      (fun ℓ' => by
        rw [count_allMutLoans_eq, count_allMutLoans_eq]
        have h1 := han mutLoansInVal ℓ'
        rw [hb_ml, List.count_nil, Nat.add_zero] at h1
        dsimp only [S₁, S₀]
        rw [SymState.pushAbs_locals, SymState.pushAbs_anons, SymState.pushAbs_locals, SymState.pushAbs_anons]
        have hloc₁ : Ω₁.locals = Ω.locals := rfl
        have habs₁ : Ω₁.abs = Ω.abs := rfl
        rw [hloc₁, h1]; simp [SymState.pushAbs, habs₁, A₁, mutLoansInAbs, mutLoansInAbsEntry])
      (fun ℓ' => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have h1 := han mutBorrowsInVal ℓ'
        rw [hb_mb, List.count_nil, Nat.add_zero] at h1
        dsimp only [S₁, S₀]
        rw [SymState.pushAbs_locals, SymState.pushAbs_anons, SymState.pushAbs_locals, SymState.pushAbs_anons]
        have hloc₁ : Ω₁.locals = Ω.locals := rfl
        have habs₁ : Ω₁.abs = Ω.abs := rfl
        rw [hloc₁, h1]; simp [SymState.pushAbs, habs₁, A₁, mutBorrowsInAbs, mutBorrowsInAbsEntry])
      (fun ℓ' => by rw [hSL ℓ'])
      (fun ℓ' hpos => by
        rw [hSL ℓ']
        have hSRB : S₁.allShrResBorrows.count ℓ' = S₀.allShrResBorrows.count ℓ' := by
          rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
          have h1 := han (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ'
          rw [hb_bs, hb_rs, List.append_nil] at h1
          dsimp only [S₁, S₀]
          rw [SymState.pushAbs_locals, SymState.pushAbs_anons, SymState.pushAbs_locals, SymState.pushAbs_anons]
          have hloc₁ : Ω₁.locals = Ω.locals := rfl
          rw [hloc₁, h1]
          simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.count_append, List.count_nil, shrBorrowsInAbs, resBorrowsInAbs, A₁, A₀,
            shrBorrowsInAbsEntry, resBorrowsInAbsEntry, Ω₁, SymState.setAnon_abs]
          omega
        rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans S₀).mp hc.shrBacked.backed ℓ' hpos)
      (fun ℓ' hl => by
        obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ' hl
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact ⟨B, by simp [S₁, Ω₁, SymState.pushAbs, hB], hcan, hcB⟩
        · cases hcan)
      (fun ℓ' hl => by
        have hne : ℓ' ≠ ℓ := fun he => hnotExt (he ▸ hl)
        have h0 := (cntLocalShrResCount_eq_zero_iff S₀ ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl).1
        have h1 := (cntAnonShrResCount_eq_zero_iff S₀ ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl).2.1
        have han' : (S₁.anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ' = 0 := by
          have hb := han (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ'
          rw [hb_bs, hb_rs, List.append_nil, List.count_singleton, beq_false_of_ne hne.symm] at hb; simp at hb
          dsimp only [S₁, SymState.pushAbs_anons]
          dsimp only [S₀, SymState.pushAbs_anons] at h1; omega
        refine ⟨(cntLocalShrResCount_eq_zero_iff S₁ ℓ').mp (by rw [hloc]; exact h0),
                (cntAnonShrResCount_eq_zero_iff S₁ ℓ').mp han', fun ⟨B, hB, hcan, hcB⟩ => ?_⟩
        simp only [S₁, Ω₁, SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact (hc.shrBacked.extShrNotOutside ℓ' hl).2.2 ⟨B, List.mem_append_left _ hB, hcan, hcB⟩
        · exact (hc.shrBacked.extShrNotOutside ℓ' hl).2.2 ⟨A₀, List.mem_append_right _ (.head _), rfl,
            by simp only [A₀, A₁, RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_cons] at hcB ⊢
               obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, Or.inr he, hce⟩⟩)
      (fun B hB e he => by
        simp only [S₁, Ω₁, SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hc.projCov.maskWF B (List.mem_append_left _ hB) e he
        · exact hc.projCov.maskWF A₀ (List.mem_append_right _ (.head _)) e (.tail _ he))
      (fun σ ρ _ => by simp [projLoanRegionCount, S₁, Ω₁, SymState.pushAbs, RegionAbs.countProjLoanRegion, A₁, AbsProjEntry.countProjLoanRegion])
      (fun σ ρ _ => by
        dsimp only [projBorrowRegionCount]
        have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) u (.borrowShr ℓ ty)
        simp only [S₁, Ω₁, SymState.setAnon] at hins ⊢
        rw [hfresh] at hins; dsimp only at hins
        rw [show (SymVal.borrowShr ℓ ty).countSymBRegion σ ρ = 0 from by simp [SymVal.countSymBRegion]] at hins
        simp only [SymState.pushAbs, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, Nat.add_zero, RegionAbs.countProjBorrowRegion, A₁,
          AbsProjEntry.countProjBorrowRegion]
        omega)
      (fun p hp => by
        obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact ⟨B, by simp [S₁, Ω₁, SymState.pushAbs, hB], hcan, τ, R, heB, hpR⟩
        · cases hcan)
    exact ih hc₁ (fun hc => hfreshAbs (by simpa [SymState.containsAbsId, Ω₁] using hc))
      (fun e he => hnoLoan e (.tail _ he))
  | @borrowMut Ω Ω' ℓ v' ty es u σ hty hclean hfl_ty hfreshAnon hfreshSym hcover hrest ih =>
    let w := SymVal.mkSym σ ty
    let Ω₁ := Ω.setAnon u (.borrowMut ℓ w)
    let Ω₂ := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    let A₀ : RegionAbs := { id := aid, regions := [], parents := [], entries := .borrowMut ℓ v' :: es, canEnd := true }
    let A₁ : RegionAbs := { id := aid, regions := [], parents := [], entries := es, canEnd := true }
    let S₀ := Ω.pushAbs A₀
    let S₂ := Ω₂.pushAbs A₁
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfreshAnon
    have hnl_v := (SymVal.hasLoans_false_iff v').mp hclean.1
    have hnb_v := SymVal.hasBorrows_false_imp v' hclean.2
    have hml_w : mutLoansInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [mutLoansInVal, collectInVal]
    have hsl_w : shrLoansInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [shrLoansInVal, collectInVal]
    have hmb_w : mutBorrowsInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [mutBorrowsInVal, collectInVal]
    have hsb_w : shrBorrowsInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [shrBorrowsInVal, collectInVal]
    have hrb_w : resBorrowsInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [resBorrowsInVal, collectInVal]
    have hbm_sb : shrBorrowsInVal (.borrowMut ℓ w) = [] := by simp [shrBorrowsInVal, collectInVal_borrowMut, hsb_w]
    have hbm_rb : resBorrowsInVal (.borrowMut ℓ w) = [] := by simp [resBorrowsInVal, collectInVal_borrowMut, hrb_w]
    have han : ∀ (fv : SymVal → List Nat) (a : Nat),
        (Ω₁.anons.toList.flatMap fun p => fv p.2).count a =
        (Ω.anons.toList.flatMap fun p => fv p.2).count a + (fv (.borrowMut ℓ w)).count a := fun fv a => by
      have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (.borrowMut ℓ w) a
      simp only [Ω₁, SymState.setAnon]; rw [hfreshAnon] at hins; dsimp only at hins; omega
    have hdep_flat : ∀ (g : AbsProjEntry → List Nat) (hg : ∀ R', g (.projLoans σ ty R') = []) (a : Nat) (As : List RegionAbs),
        ((depositChildProjLoans aid σ ty As).flatMap fun B => B.entries.flatMap g).count a =
        (As.flatMap fun B => B.entries.flatMap g).count a := by
      intro g hg a As; induction As with | nil => simp [depositChildProjLoans] | cons B Bs ihb =>
        simp only [depositChildProjLoans, List.map_cons, List.flatMap_cons, List.count_append] at ihb ⊢
        have hB : (((if B.parents.contains aid = true then if (childProjRegs ty B).isEmpty = true then B
            else { B with entries := B.entries ++ [.projLoans σ ty (childProjRegs ty B)] } else B).entries.flatMap g).count a) =
            (B.entries.flatMap g).count a := by
          by_cases hp : B.parents.contains aid = true
          · simp only [hp, ↓reduceIte]
            by_cases he : (childProjRegs ty B).isEmpty = true
            · simp only [he, ↓reduceIte]
            · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte,
                List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hg]
          · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
        omega
    have hΩ₂_abs_flat : ∀ (g : AbsProjEntry → List Nat) (hg : ∀ R', g (.projLoans σ ty R') = []) (a : Nat),
        (Ω₂.abs.flatMap fun B => B.entries.flatMap g).count a = (Ω.abs.flatMap fun B => B.entries.flatMap g).count a := fun g hg a => by
      dsimp only [Ω₂]; split
      · exact hdep_flat g hg a Ω₁.abs
      · rfl
    have hSL : ∀ ℓ', S₂.allShrLoans.count ℓ' = S₀.allShrLoans.count ℓ' := fun ℓ' => by
      rw [count_allShrLoans_eq, count_allShrLoans_eq]
      have h1 := han shrLoansInVal ℓ'
      have h2 := hΩ₂_abs_flat shrLoansInAbsEntry (fun _ => rfl) ℓ'
      have hloc : S₂.locals = S₀.locals := by dsimp only [S₂, Ω₂]; split <;> rfl
      have han' : S₂.anons = Ω₁.anons := by dsimp only [S₂, Ω₂]; split <;> rfl
      have hst : S₂.staticLoans = S₀.staticLoans := by dsimp only [S₂, Ω₂]; split <;> rfl
      have hsabs : ∀ As : List RegionAbs, (As.flatMap shrLoansInAbs).count ℓ' =
          (As.flatMap fun B => B.entries.flatMap shrLoansInAbsEntry).count ℓ' := fun _ => rfl
      rw [hloc, han', hst]; dsimp only [S₂, S₀, SymState.pushAbs]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      rw [hsabs Ω₂.abs, hsabs Ω.abs, h2, h1]
      simp [shrLoansInVal, collectInVal_borrowMut, hnl_v.2, hsl_w, shrLoansInAbs, shrLoansInAbsEntry, A₁, A₀]
    have hS₀_fresh_zero : ∀ {ρ : RegionVar}, ρ ≠ .erased →
        projLoanRegionCount S₀ σ ρ = 0 ∧ projBorrowRegionCount S₀ σ ρ = 0 ∧ (σ, ρ) ∉ ext.projs := by
      intro ρ hne
      have hL0 : projLoanRegionCount S₀ σ ρ = 0 := by
        dsimp only [projLoanRegionCount, S₀, SymState.pushAbs]
        rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hΩ0 : (Ω.abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum = 0 := by
          have := projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ) ρ hfreshSym
          dsimp only [projLoanRegionCount] at this; exact this
        have hA0 : A₀.countProjLoanRegion σ ρ = 0 := by
          dsimp only [RegionAbs.countProjLoanRegion, A₀]; simp only [List.map_cons, List.sum_cons, AbsProjEntry.countProjLoanRegion]
          rw [cntList_sum_eq_zero_of_all fun e he => by
            have hn := hnoLoan e (.tail _ he)
            cases e with
            | symProj _ _ _ il => cases il with | false => rfl | true => simp [AbsProjEntry.isActiveLoan] at hn
            | projLoans _ _ _ | loanMut _ _ | loanShr _ _ => simp [AbsProjEntry.isActiveLoan] at hn
            | _ => rfl]
        omega
      have hnotExt : (σ, ρ) ∉ ext.projs := fun hm => by
        obtain ⟨B, hB, hBcan, τ, R, heB, _⟩ := hc.projCov.extProjInNonEndAbs (σ, ρ) hm
        simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hfreshSym (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ τ R, heB, by simp [AbsProjEntry.containsSym]⟩⟩))
        · cases hBcan
      have hcons := hc.projCov.conservation σ ρ hne
      dsimp only [ProjRegionConservation] at hcons
      have hc0 : ext.projs.count (σ, ρ) = 0 := List.count_eq_zero.mpr hnotExt
      rw [hL0, hc0] at hcons
      exact ⟨hL0, hcons.1, hnotExt⟩
    have hML : ∀ ℓ', S₂.allMutLoans.count ℓ' = S₀.allMutLoans.count ℓ' := fun ℓ' => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq]
      have h1 := han mutLoansInVal ℓ'
      have h2 := hΩ₂_abs_flat mutLoansInAbsEntry (fun _ => rfl) ℓ'
      have hloc : S₂.locals = S₀.locals := by dsimp only [S₂, Ω₂]; split <;> rfl
      have han' : S₂.anons = Ω₁.anons := by dsimp only [S₂, Ω₂]; split <;> rfl
      have hmabs : ∀ As : List RegionAbs, (As.flatMap mutLoansInAbs).count ℓ' =
          (As.flatMap fun B => B.entries.flatMap mutLoansInAbsEntry).count ℓ' := fun _ => rfl
      rw [hloc, han']; dsimp only [S₂, S₀, SymState.pushAbs]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      rw [hmabs Ω₂.abs, hmabs Ω.abs, h2, h1]
      simp [mutLoansInVal, collectInVal_borrowMut, hnl_v.1, hml_w, mutLoansInAbs, mutLoansInAbsEntry, A₁, A₀]
    have hMB : ∀ ℓ', S₂.allMutBorrows.count ℓ' = S₀.allMutBorrows.count ℓ' := fun ℓ' => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      have h1 := han mutBorrowsInVal ℓ'
      have h2 := hΩ₂_abs_flat mutBorrowsInAbsEntry (fun _ => rfl) ℓ'
      have hloc : S₂.locals = S₀.locals := by dsimp only [S₂, Ω₂]; split <;> rfl
      have han' : S₂.anons = Ω₁.anons := by dsimp only [S₂, Ω₂]; split <;> rfl
      have hbabs : ∀ As : List RegionAbs, (As.flatMap mutBorrowsInAbs).count ℓ' =
          (As.flatMap fun B => B.entries.flatMap mutBorrowsInAbsEntry).count ℓ' := fun _ => rfl
      rw [hloc, han']; dsimp only [S₂, S₀, SymState.pushAbs]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      rw [hbabs Ω₂.abs, hbabs Ω.abs, h2, h1]
      simp only [cntMutBorrowsInVal_borrowMut, hmb_w, mutBorrowsInAbs, mutBorrowsInAbsEntry, hnb_v.1, A₁, A₀,
        List.flatMap_cons, List.count_cons, List.count_append]
      omega
    have hSRB : ∀ ℓ', S₂.allShrResBorrows.count ℓ' = S₀.allShrResBorrows.count ℓ' := fun ℓ' => by
      rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
      have h1 := han (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ'
      have h2 := hΩ₂_abs_flat (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x) (fun _ => rfl) ℓ'
      have hconv : ∀ As : List RegionAbs,
          (As.flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ' =
          (As.flatMap fun B => B.entries.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ' := fun As => by
        induction As with | nil => simp | cons B Bs ihb =>
          simp only [List.flatMap_cons, List.count_append]; rw [ihb]; simp only [shrBorrowsInAbs, resBorrowsInAbs]
          have he : ∀ xs : List AbsProjEntry, (xs.flatMap shrBorrowsInAbsEntry).count ℓ' + (xs.flatMap resBorrowsInAbsEntry).count ℓ' =
              (xs.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ' := fun xs => by
            induction xs with | nil => simp | cons y ys ihy => simp only [List.flatMap_cons, List.count_append] at *; omega
          have := he B.entries; omega
      have hloc : S₂.locals = S₀.locals := by dsimp only [S₂, Ω₂]; split <;> rfl
      have han' : S₂.anons = Ω₁.anons := by dsimp only [S₂, Ω₂]; split <;> rfl
      rw [hloc, han']; dsimp only [S₂, S₀, SymState.pushAbs]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      rw [hconv Ω₂.abs, hconv Ω.abs, h2, h1]
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut, hnb_v.2.1, hnb_v.2.2.1, hsb_w, hrb_w,
        shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, A₁, A₀]
    have hdep_pres : ∀ (P : AbsProjEntry → Bool) (hP : ∀ R', P (.projLoans σ ty R') = false)
        (B : RegionAbs), B ∈ Ω₂.abs → ∃ A ∈ Ω.abs, A.canEnd = B.canEnd ∧ (A.entries.any P = true ↔ B.entries.any P = true) := by
      intro P hP B hB; dsimp only [Ω₂] at hB; split at hB
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        refine ⟨A, hA, ?_, ?_⟩
        · by_cases hp : A.parents.contains aid = true
          · simp only [hp, ↓reduceIte]; split <;> rfl
          · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
        · by_cases hp : A.parents.contains aid = true
          · simp only [hp, ↓reduceIte]; split
            · exact Iff.rfl
            · simp [List.any_append, hP]
          · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨B, hB, rfl, Iff.rfl⟩
    have hc₂ : CountingWF ext S₂ :=
      { shrBacked :=
          { extShrNodup := hc.shrBacked.extShrNodup
            extShrDisjMut := fun ℓ' hl hm => by
              have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut S₂ ℓ').mpr hm)
              rw [hML ℓ'] at hp; exact hc.shrBacked.extShrDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut S₀ ℓ').mp (List.count_pos_iff.mp hp))
            extShrDisjShr := fun ℓ' hl hs => by
              have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr S₂ ℓ').mpr hs)
              rw [hSL ℓ'] at hp; exact hc.shrBacked.extShrDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr S₀ ℓ').mp (List.count_pos_iff.mp hp))
            extShrInNonEndAbs := fun ℓ' hl => by
              obtain ⟨B, hB, hcan, hcB⟩ := hc.shrBacked.extShrInNonEndAbs ℓ' hl
              simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
              rcases hB with hB | rfl
              · dsimp only [S₂, SymState.pushAbs, Ω₂]; split
                · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩), ?_, ?_⟩
                  · by_cases hp : B.parents.contains aid = true
                    · simp only [hp, ↓reduceIte]; split <;> exact hcan
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, hcan]
                  · simp only [RegionAbs.containsBorrowShrRes] at hcB ⊢
                    by_cases hp : B.parents.contains aid = true
                    · simp only [hp, ↓reduceIte]; split
                      · exact hcB
                      · simp only [List.any_append, hcB, Bool.true_or]
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, hcB]
                · exact ⟨B, List.mem_append_left _ hB, hcan, hcB⟩
              · cases hcan
            extShrNotOutside := fun ℓ' hl => by
              have h0 := (cntLocalShrResCount_eq_zero_iff S₀ ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl).1
              have h1 := (cntAnonShrResCount_eq_zero_iff S₀ ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl).2.1
              have hloc : S₂.locals = S₀.locals := by dsimp only [S₂, Ω₂]; split <;> rfl
              have han' : S₂.anons = Ω₁.anons := by dsimp only [S₂, Ω₂]; split <;> rfl
              have han0 : (S₂.anons.toList.flatMap fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2).count ℓ' = 0 := by
                rw [han']; have := han (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ'
                rw [hbm_sb, hbm_rb, List.append_nil, List.count_nil, Nat.add_zero] at this
                dsimp only [S₀, SymState.pushAbs_anons] at h1; omega
              refine ⟨(cntLocalShrResCount_eq_zero_iff S₂ ℓ').mp (by rw [hloc]; exact h0),
                      (cntAnonShrResCount_eq_zero_iff S₂ ℓ').mp han0, fun ⟨B, hB, hcan, hcB⟩ => ?_⟩
              simp only [S₂, SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
              rcases hB with hB | rfl
              · obtain ⟨A, hA, hce, hiff⟩ := hdep_pres (AbsProjEntry.containsBorrowShrRes ℓ') (fun _ => rfl) B hB
                exact (hc.shrBacked.extShrNotOutside ℓ' hl).2.2 ⟨A, List.mem_append_left _ hA, hce ▸ hcan, hiff.mpr hcB⟩
              · exact (hc.shrBacked.extShrNotOutside ℓ' hl).2.2 ⟨A₀, List.mem_append_right _ (.head _), rfl,
                  by simp only [A₀, A₁, RegionAbs.containsBorrowShrRes, List.any_eq_true, List.mem_cons] at hcB ⊢
                     obtain ⟨e, he, hce⟩ := hcB; exact ⟨e, Or.inr he, hce⟩⟩
            backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans S₂).mpr fun ℓ' hpos => by
              rw [hSL ℓ']; rw [hSRB ℓ'] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans S₀).mp hc.shrBacked.backed ℓ' hpos }
        mutCons :=
          { extNodup := hc.mutCons.extNodup
            extDisjMut := fun ℓ' hl hm => by
              have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut S₂ ℓ').mpr hm)
              rw [hML ℓ'] at hp; exact hc.mutCons.extDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut S₀ ℓ').mp (List.count_pos_iff.mp hp))
            extDisjShr := fun ℓ' hl hs => by
              have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr S₂ ℓ').mpr hs)
              rw [hSL ℓ'] at hp; exact hc.mutCons.extDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr S₀ ℓ').mp (List.count_pos_iff.mp hp))
            countEq := fun ℓ' => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ', hML ℓ']; exact hc.mutCons.countEq ℓ'
            loanCountLe := fun ℓ' => by dsimp only [mutLoanCount]; rw [hML ℓ']; exact hc.mutCons.loanCountLe ℓ' }
        projCov :=
          { maskWF := fun B hB e he => by
              simp only [S₂, SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
              rcases hB with hB | rfl
              · dsimp only [Ω₂] at hB; split at hB
                · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
                  have hm0 := fun x hx => hc.projCov.maskWF A (List.mem_append_left _ hA) x hx
                  split at he
                  · dsimp only at he; split at he
                    · exact hm0 e he
                    · rcases List.mem_append.mp he with he1 | he2
                      · exact hm0 e he1
                      · simp only [List.mem_singleton] at he2; subst he2
                        refine ⟨by simpa [List.isEmpty_iff] using ‹¬(childProjRegs ty A).isEmpty = true›,
                          cntNoDup_eraseDups _ _ (Nat.le_refl _), ?_, ?_⟩
                        · intro hm
                          have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
                          simp at hf
                        · intro ρ hρ
                          have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hρ)).2
                          simp only [Bool.and_eq_true] at hf; exact hf.2
                  · exact hm0 e he
                · exact hc.projCov.maskWF B (List.mem_append_left _ hB) e he
              · exact hc.projCov.maskWF A₀ (List.mem_append_right _ (.head _)) e (.tail _ he)
            extProjNodup := hc.projCov.extProjNodup
            extProjNoErased := hc.projCov.extProjNoErased
            extProjDisjLoan := fun p hp => by
              have hpne : p.1 ≠ σ := fun he => (hS₀_fresh_zero (hc.projCov.extProjNoErased p hp)).2.2 (he ▸ hp)
              have hL := hc.projCov.extProjDisjLoan p hp
              dsimp only [projLoanRegionCount, S₂, S₀, SymState.pushAbs] at hL ⊢
              have hL' : (Ω.abs.map (RegionAbs.countProjLoanRegion p.1 p.2)).sum + A₀.countProjLoanRegion p.1 p.2 = 0 := by
                simpa [projLoanRegionCount, S₀, SymState.pushAbs] using hL
              have hdep0 : (Ω₂.abs.map (RegionAbs.countProjLoanRegion p.1 p.2)).sum =
                  (Ω.abs.map (RegionAbs.countProjLoanRegion p.1 p.2)).sum := by
                dsimp only [Ω₂]; split
                · dsimp only [depositChildProjLoans]; rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro B _
                  dsimp only [Function.comp_def, RegionAbs.countProjLoanRegion]
                  by_cases hp : B.parents.contains aid = true
                  · simp only [hp, ↓reduceIte]; split
                    · rfl
                    · simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hpne.symm]
                  · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
                · rfl
              simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
              have hA_eq : A₁.countProjLoanRegion p.1 p.2 = A₀.countProjLoanRegion p.1 p.2 := by
                simp [RegionAbs.countProjLoanRegion, A₁, A₀, AbsProjEntry.countProjLoanRegion]
              rw [hdep0, hA_eq, hL']
            extProjInNonEndAbs := fun p hp => by
              obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
              simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
              rcases hB with hB | rfl
              · dsimp only [S₂, SymState.pushAbs, Ω₂]; split
                · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩), ?_, τ, R, ?_, hpR⟩
                  · by_cases hp : B.parents.contains aid = true
                    · simp only [hp, ↓reduceIte]; split <;> exact hcan
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, hcan]
                  · by_cases hp : B.parents.contains aid = true
                    · simp only [hp, ↓reduceIte]; split
                      · exact heB
                      · exact List.mem_append_left _ heB
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, heB]
                · exact ⟨B, List.mem_append_left _ hB, hcan, τ, R, heB, hpR⟩
              · cases hcan
            conservation := fun σ' ρ hne => by
              have hc1 := hc.projCov.conservation σ' ρ hne
              have hB_loc : (S₂.locals.toList.map fun p => p.2.countSymBRegion σ' ρ).sum =
                  (S₀.locals.toList.map fun p => p.2.countSymBRegion σ' ρ).sum := by
                have hloc : S₂.locals = S₀.locals := by dsimp only [S₂, Ω₂]; split <;> rfl
                rw [hloc]
              have hB_an : (S₂.anons.toList.map fun p => p.2.countSymBRegion σ' ρ).sum =
                  (Ω.anons.toList.map fun p => p.2.countSymBRegion σ' ρ).sum + w.countSymBRegion σ' ρ := by
                have han' : S₂.anons = Ω₁.anons := by dsimp only [S₂, Ω₂]; split <;> rfl
                rw [han']; have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ' ρ) u (.borrowMut ℓ w)
                simp only [Ω₁, SymState.setAnon] at hins ⊢; rw [hfreshAnon] at hins; dsimp only at hins
                have hm : (SymVal.borrowMut ℓ w).countSymBRegion σ' ρ = w.countSymBRegion σ' ρ := by
                  rw [SymVal.countSymBRegion.eq_def]
                rw [hm] at hins; omega
              have hB_abs_diff : (S₂.abs.map (RegionAbs.countProjBorrowRegion σ' ρ)).sum =
                  (S₀.abs.map (RegionAbs.countProjBorrowRegion σ' ρ)).sum := by
                have hdepB : (Ω₂.abs.map (RegionAbs.countProjBorrowRegion σ' ρ)).sum =
                    (Ω.abs.map (RegionAbs.countProjBorrowRegion σ' ρ)).sum := by
                  dsimp only [Ω₂]; split
                  · dsimp only [depositChildProjLoans]; rw [List.map_map]
                    apply congrArg List.sum; apply List.map_congr_left; intro B _
                    dsimp only [Function.comp_def, RegionAbs.countProjBorrowRegion]
                    by_cases hp : B.parents.contains aid = true
                    · simp only [hp, ↓reduceIte]; split
                      · rfl
                      · simp [AbsProjEntry.countProjBorrowRegion]
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
                  · rfl
                simp only [S₂, S₀, SymState.pushAbs, List.map_append, List.map_cons, List.map_nil,
                  List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, hdepB,
                  RegionAbs.countProjBorrowRegion, A₁, A₀, AbsProjEntry.countProjBorrowRegion,
                  SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hclean.2]
                omega
              have hB_eq : projBorrowRegionCount S₂ σ' ρ = projBorrowRegionCount S₀ σ' ρ + w.countSymBRegion σ' ρ := by
                dsimp only [projBorrowRegionCount]; rw [hB_loc, hB_an, hB_abs_diff]
                dsimp only [S₀, SymState.pushAbs_locals, SymState.pushAbs_anons]; omega
              by_cases hσ : σ' = σ
              · subst hσ
                obtain ⟨hL0, hB0, hnotExt⟩ := hS₀_fresh_zero hne
                have hc0 : ext.projs.count (σ', ρ) = 0 := List.count_eq_zero.mpr hnotExt
                have hL_eq : projLoanRegionCount S₂ σ' ρ =
                    if ty.hasBorrows = true then
                      (Ω.abs.map fun B => if B.parents.contains aid && (childProjRegs ty B).contains ρ then 1 else 0).sum
                    else 0 := by
                  dsimp only [projLoanRegionCount, S₂, SymState.pushAbs]
                  rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
                  have hA₁0 : A₁.countProjLoanRegion σ' ρ = 0 := by
                    have hA0_0 : A₀.countProjLoanRegion σ' ρ = 0 := by
                      dsimp only [projLoanRegionCount, S₀, SymState.pushAbs] at hL0
                      rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hL0; omega
                    simp [RegionAbs.countProjLoanRegion, A₁, A₀] at hA0_0 ⊢; omega
                  rw [hA₁0, Nat.add_zero]
                  dsimp only [Ω₂]; split
                  · dsimp only [depositChildProjLoans]; rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro B hB
                    dsimp only [Function.comp_def, RegionAbs.countProjLoanRegion]
                    have hB0 : (B.entries.map (AbsProjEntry.countProjLoanRegion σ' ρ)).sum = 0 :=
                      cntList_sum_eq_zero_of_all fun e he => by
                        have hns := projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ') ρ hfreshSym
                        dsimp only [projLoanRegionCount] at hns
                        have hB' : B ∈ Ω.abs := hB
                        have hle := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjLoanRegion σ' ρ) hB'
                        have hle2 := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjLoanRegion σ' ρ) he
                        dsimp only [RegionAbs.countProjLoanRegion] at hle hle2; omega
                    by_cases hp : B.parents.contains aid = true
                    · simp only [hp, ↓reduceIte]; split
                      · rename_i hempty
                        have hc_false : (childProjRegs ty B).contains ρ = false := by
                          rw [List.isEmpty_iff.mp hempty]; rfl
                        simp only [hc_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hB0]
                      · simp [List.map_append, hB0, AbsProjEntry.countProjLoanRegion]
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hB0]
                  · exact projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ') ρ hfreshSym
                dsimp only [ProjRegionConservation]
                rw [hB_eq, hB0, Nat.zero_add, hL_eq, hc0, Nat.add_zero]
                by_cases htb : ty.hasBorrows = true
                · simp only [htb, ↓reduceIte, w, SymVal.mkSym, SymVal.countSymBRegion, bne_iff_ne.mpr hne, Bool.true_and, beq_self_eq_true]
                  have hcov := hcover htb
                  simp only [childProjLoansCover, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
                  have hmap_count : ∀ (As : List RegionAbs),
                      (As.map fun B => if B.parents.contains aid && (childProjRegs ty B).contains ρ then 1 else 0).sum =
                      if ty.containsRegion ρ then As.countP (fun B => B.parents.contains aid && B.regions.contains ρ) else 0 := fun As => by
                    by_cases htr : ty.containsRegion ρ = true
                    · simp only [htr, ↓reduceIte]
                      induction As with | nil => simp | cons B Bs ihb =>
                        have hcreg : (childProjRegs ty B).contains ρ = B.regions.contains ρ := by
                          apply Bool.eq_iff_iff.mpr
                          simp [childProjRegs, List.mem_eraseDups, List.mem_filter, hne, htr]
                        simp only [List.map_cons, List.sum_cons, List.countP_cons, hcreg, ihb]
                        split <;> omega
                    · simp only [Bool.eq_false_iff.mpr htr, Bool.false_eq_true, ↓reduceIte]
                      apply cntList_sum_eq_zero_of_all; intro B _
                      have hcf : (childProjRegs ty B).contains ρ = false := by
                        apply Bool.eq_false_iff.mpr; intro hm
                        rw [List.contains_iff_mem] at hm
                        have := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
                        simp [htr] at this
                      simp only [hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hmap_count Ω.abs]
                  by_cases htr : ty.containsRegion ρ = true
                  · simp only [htr, ↓reduceIte]
                    have hc1 := hcov.2 ρ ((SymTy.containsRegion_iff_mem_allRegions ρ ty).mp htr)
                    rcases hc1 with he | hc1'
                    · exact absurd he hne
                    · rw [hc1']; simp
                  · simp [htr]
                · simp [htb, w, SymVal.mkSym, SymVal.countSymBRegion]
              · have hw0 : w.countSymBRegion σ' ρ = 0 := by
                  dsimp only [w, SymVal.mkSym]; split <;> simp [SymVal.countSymBRegion, beq_false_of_ne (Ne.symm hσ)]
                have hL_eq : projLoanRegionCount S₂ σ' ρ = projLoanRegionCount S₀ σ' ρ := by
                  dsimp only [projLoanRegionCount, S₂, S₀, SymState.pushAbs]
                  rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
                      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
                  have hdepL : (Ω₂.abs.map (RegionAbs.countProjLoanRegion σ' ρ)).sum =
                      (Ω.abs.map (RegionAbs.countProjLoanRegion σ' ρ)).sum := by
                    dsimp only [Ω₂]; split
                    · dsimp only [depositChildProjLoans]; rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro B _
                      dsimp only [Function.comp_def, RegionAbs.countProjLoanRegion]
                      by_cases hp : B.parents.contains aid = true
                      · simp only [hp, ↓reduceIte]; split
                        · rfl
                        · simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne (Ne.symm hσ)]
                      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
                    · rfl
                  have hA_eq : A₁.countProjLoanRegion σ' ρ = A₀.countProjLoanRegion σ' ρ := by
                    simp [RegionAbs.countProjLoanRegion, A₁, A₀, AbsProjEntry.countProjLoanRegion]
                  omega
                dsimp only [ProjRegionConservation] at hc1 ⊢
                rw [hB_eq, hw0, Nat.add_zero, hL_eq]; exact hc1 }
        extMutShrDisj := hc.extMutShrDisj }
    refine ih hc₂ (fun hc_id => hfreshAbs ?_) (fun e he => hnoLoan e (.tail _ he))
    rcases hc_id with ⟨C, hC, hCid⟩
    dsimp only [Ω₂] at hC; split at hC
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
      refine ⟨B, hB, ?_⟩; rw [← hCid]
      by_cases hp : B.parents.contains aid = true
      · simp only [hp, ↓reduceIte]; split <;> rfl
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨C, hC, hCid⟩
  | @projBorrows Ω Ω' σ ty ty' R R' es ancId A_anc pre suf hanc huniq hentries _ _ hmask hrest ih =>
    have hc₁ := reorgWF_releaseProjCancel hc hfreshAbs hanc huniq hentries hmask (.inl rfl) (.inl rfl)
    exact ih hc₁ (SymState.AbsIdFresh.of_abs_map_eq (by
      simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
      apply List.map_congr_left; intro B _; split <;> rfl) hfreshAbs)
      (fun e he => hnoLoan e (.tail _ he))
  | @symProjBorrow Ω Ω' σ ty ty' R R' es ancId A_anc pre suf hanc huniq hentries _ _ hmask hrest ih =>
    have hc₁ := reorgWF_releaseProjCancel hc hfreshAbs hanc huniq hentries hmask (.inr rfl) (.inr rfl)
    exact ih hc₁ (SymState.AbsIdFresh.of_abs_map_eq (by
      simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
      apply List.map_congr_left; intro B _; split <;> rfl) hfreshAbs)
      (fun e he => hnoLoan e (.tail _ he))

private theorem reorgWF_counting_virtual_of_removeAbs {ext : ExtSigEnv} {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hc : CountingWF ext Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcan : A.canEnd = true) :
    CountingWF ext ((Ω.removeAbs aid).pushAbs { id := aid, regions := [], parents := [], entries := A.entries, canEnd := true }) := by
  let A_v : RegionAbs := { id := aid, regions := [], parents := [], entries := A.entries, canEnd := true }
  let S₀ := (Ω.removeAbs aid).pushAbs A_v
  have hperm := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hpermS₀ : S₀.abs.Perm (A_v :: (Ω.removeAbs aid).abs) := List.perm_append_singleton A_v _
  have hflat_eq : ∀ {β : Type} [BEq β] (g : RegionAbs → List β) (hg : g A_v = g A) (x : β),
      (S₀.abs.flatMap g).count x = (Ω.abs.flatMap g).count x := fun g hg x => by
    have h1 := (cntPerm_flatMap hperm g).count_eq x
    have h2 := (cntPerm_flatMap hpermS₀ g).count_eq x
    simp only [List.flatMap_cons, List.count_append, hg] at h1 h2; omega
  have hSL : ∀ ℓ, S₀.allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, hflat_eq shrLoansInAbs rfl ℓ]; rfl
  refine cntCountingWF_of_counts hc
    (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq, hflat_eq mutLoansInAbs rfl ℓ]; rfl)
    (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, hflat_eq mutBorrowsInAbs rfl ℓ]; rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : S₀.allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, hflat_eq (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B) rfl ℓ]; rfl
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      obtain ⟨B, hB, hBcan, hBc⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
      rcases List.mem_cons.mp (hperm.subset hB) with rfl | hBrem
      · rw [hcan] at hBcan; cases hBcan
      · exact ⟨B, hpermS₀.symm.subset (.tail _ hBrem), hBcan, hBc⟩)
    (fun ℓ hl => ⟨(hc.shrBacked.extShrNotOutside ℓ hl).1, (hc.shrBacked.extShrNotOutside ℓ hl).2.1,
      fun ⟨B, hB, hBcan, hBc⟩ => by
        rcases List.mem_cons.mp (hpermS₀.subset hB) with rfl | hBrem
        · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨A, hA_mem, hcan, hBc⟩
        · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, hperm.symm.subset (.tail _ hBrem), hBcan, hBc⟩⟩)
    (fun B hB e he => by
      rcases List.mem_cons.mp (hpermS₀.subset hB) with rfl | hBrem
      · exact hc.projCov.maskWF A hA_mem e he
      · exact hc.projCov.maskWF B (hperm.symm.subset (.tail _ hBrem)) e he)
    (fun σ ρ _ => by
      dsimp only [projLoanRegionCount]
      rw [cntPerm_sum_map hperm (RegionAbs.countProjLoanRegion σ ρ),
          cntPerm_sum_map hpermS₀ (RegionAbs.countProjLoanRegion σ ρ)]
      rfl)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      rw [cntPerm_sum_map hperm (RegionAbs.countProjBorrowRegion σ ρ),
          cntPerm_sum_map hpermS₀ (RegionAbs.countProjBorrowRegion σ ρ)]
      rfl)
    (fun p hp => by
      obtain ⟨B, hB, hBcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
      rcases List.mem_cons.mp (hperm.subset hB) with rfl | hBrem
      · rw [hcan] at hBcan; cases hBcan
      · exact ⟨B, hpermS₀.symm.subset (.tail _ hBrem), hBcan, τ, R, heB, hpR⟩)

theorem CountingWF.endAbsFlat {ext : ExtSigEnv} {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    (hc : CountingWF ext Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntries false aid (Ω.removeAbs aid) A.entries Ω') :
    CountingWF ext Ω' := by
  have hcan : A.canEnd = true := by
    simp only [RegionAbs.canEndNow, Bool.and_eq_true] at hcanEnd; exact hcanEnd.1.1
  have hnoLoan : ∀ e ∈ A.entries, e.isActiveLoan = false := fun e he => by
    simp only [RegionAbs.canEndNow, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcanEnd
    exact hcanEnd.1.2 e he
  exact reorgWF_releaseAbsEntries_CountingWF hrel
    (reorgWF_counting_virtual_of_removeAbs hc hA huniq hcan)
    (fun ⟨B, hB, hid⟩ => by simp only [SymState.removeAbs, List.mem_filter, bne_iff_ne] at hB; exact hB.2 hid)
    hnoLoan

theorem CountingWF.endAbsDag {ext : ExtSigEnv} {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    (hc : CountingWF ext Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntries true aid (Ω.removeAbs aid) A.entries Ω_mid) :
    CountingWF ext (Ω_mid.removeParentAll aid) := by
  have hcan : A.canEnd = true := by
    simp only [RegionAbs.canEndNow, Bool.and_eq_true] at hcanEnd; exact hcanEnd.1.1
  have hnoLoan : ∀ e ∈ A.entries, e.isActiveLoan = false := fun e he => by
    simp only [RegionAbs.canEndNow, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcanEnd
    exact hcanEnd.1.2 e he
  have hc_mid := reorgWF_releaseAbsEntries_CountingWF hrel
    (reorgWF_counting_virtual_of_removeAbs hc hA huniq hcan)
    (fun ⟨B, hB, hid⟩ => by simp only [SymState.removeAbs, List.mem_filter, bne_iff_ne] at hB; exact hB.2 hid)
    hnoLoan
  exact hc_mid.removeParentAll aid

end UnblockedCountingWF

end Aeneas.Sym
