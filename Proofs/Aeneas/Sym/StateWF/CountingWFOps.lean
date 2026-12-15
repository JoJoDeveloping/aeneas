import Proofs.Aeneas.Sym.StateWF.CountingWFCore

/-!
# CountingWF Operation Preservation & Canary Verification (`Aeneas.Sym.StateWF.CountingWF`)

Preservation theorems for `CountingWF` & `StateWF` (`Proofs.Aeneas.Sym.StateWF.CountingWFCore`)
across symbolic borrow-checking operations (`AENEAS_LLBC_PORT_PLAN.md` `§5.2.2`, `§7.2`):
- **Subsection 4.2**: Shared & reserved borrow/loan preservation (`freshSharedLoan`,
  `freshSharedBorrow`, `endShrBorHole`, `endShrLoan`) via `cntReplaceWithVal?_counts`.
- **Subsection 4.3**: Mutable borrow/loan & reborrowing preservation (`endMutLoan`,
  `endMutLoan_loanFresh`, `activateResBor`, `freshMutLoanAbs`, `reborrowMutBorAbs`,
  `reborrowMutLoanAbs`).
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

/-! ### Local Leaf-Count & `updateAbsEntries` Frame Helpers -/

theorem cntUpdateAbsEntries_locals (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).locals = Ω.locals := rfl

theorem cntUpdateAbsEntries_anons (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).anons = Ω.anons := rfl

theorem cntUpdateAbsEntries_staticLoans (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).staticLoans = Ω.staticLoans := rfl

theorem cntRemoveAbs_locals (Ω : SymState) (aid : AbsId) :
    (Ω.removeAbs aid).locals = Ω.locals := rfl

theorem cntRemoveAbs_anons (Ω : SymState) (aid : AbsId) :
    (Ω.removeAbs aid).anons = Ω.anons := rfl

theorem cntRemoveAbs_staticLoans (Ω : SymState) (aid : AbsId) :
    (Ω.removeAbs aid).staticLoans = Ω.staticLoans := rfl

theorem cntUniqueAbsAt_updateAbsEntries {Ω : SymState} {aid aid' : AbsId} {es : List AbsProjEntry}
    (h : Ω.UniqueAbsAt aid') : (Ω.updateAbsEntries aid es).UniqueAbsAt aid' := by
  dsimp only [SymState.UniqueAbsAt, SymState.updateAbsEntries] at h ⊢
  suffices hs : ∀ (xs : List RegionAbs),
      (xs.map fun A => if A.id == aid then { A with entries := es } else A).countP (fun A => A.id == aid') =
      xs.countP (fun A => A.id == aid') by
    rw [hs]; exact h
  intro xs; induction xs with
  | nil => simp
  | cons B Bs ih =>
    have hid : ((if B.id == aid then { B with entries := es } else B).id == aid') = (B.id == aid') := by
      split <;> rfl
    simp only [List.map_cons, List.countP_cons, hid, ih]

private theorem cntMutLoansInVal_ignored (ty : SymTy) :
    mutLoansInVal (.ignored ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
private theorem cntMutBorrowsInVal_ignored (ty : SymTy) :
    mutBorrowsInVal (.ignored ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
private theorem cntShrLoansInVal_ignored (ty : SymTy) :
    shrLoansInVal (.ignored ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
private theorem cntShrBorrowsInVal_ignored (ty : SymTy) :
    shrBorrowsInVal (.ignored ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]
private theorem cntResBorrowsInVal_ignored (ty : SymTy) :
    resBorrowsInVal (.ignored ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]

private theorem cntMutLoansInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    mutLoansInVal (.loanMut ℓ ty) = [ℓ] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem cntMutLoansInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    mutLoansInVal (.borrowShr ℓ ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
private theorem cntMutLoansInVal_borrowRes (ℓ : LLBC.Loan) (ty : SymTy) :
    mutLoansInVal (.borrowRes ℓ ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]
private theorem cntMutLoansInVal_borrowFake (ty : SymTy) :
    mutLoansInVal (.borrowFake ty) = [] := by rw [mutLoansInVal, collectInVal.eq_def]

theorem cntMutBorrowsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    mutBorrowsInVal (.borrowMut ℓ v) = ℓ :: mutBorrowsInVal v := by
  simp only [mutBorrowsInVal, collectInVal_borrowMut]; rfl
private theorem cntMutBorrowsInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    mutBorrowsInVal (.loanMut ℓ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
private theorem cntMutBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    mutBorrowsInVal (.borrowShr ℓ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
private theorem cntMutBorrowsInVal_borrowRes (ℓ : LLBC.Loan) (ty : SymTy) :
    mutBorrowsInVal (.borrowRes ℓ ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]
private theorem cntMutBorrowsInVal_borrowFake (ty : SymTy) :
    mutBorrowsInVal (.borrowFake ty) = [] := by rw [mutBorrowsInVal, collectInVal.eq_def]

private theorem cntShrLoansInVal_loanShr (ℓ : LLBC.Loan) (v : SymVal) :
    shrLoansInVal (.loanShr ℓ v) = ℓ :: shrLoansInVal v := by
  simp only [shrLoansInVal, collectInVal_loanShr]; rfl
private theorem cntShrLoansInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    shrLoansInVal (.loanMut ℓ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
private theorem cntShrLoansInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    shrLoansInVal (.borrowShr ℓ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
private theorem cntShrLoansInVal_borrowRes (ℓ : LLBC.Loan) (ty : SymTy) :
    shrLoansInVal (.borrowRes ℓ ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]
private theorem cntShrLoansInVal_borrowFake (ty : SymTy) :
    shrLoansInVal (.borrowFake ty) = [] := by rw [shrLoansInVal, collectInVal.eq_def]

private theorem cntShrBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    shrBorrowsInVal (.borrowShr ℓ ty) = [ℓ] := by rw [shrBorrowsInVal, collectInVal.eq_def]
private theorem cntShrBorrowsInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    shrBorrowsInVal (.loanMut ℓ ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]
private theorem cntShrBorrowsInVal_borrowRes (ℓ : LLBC.Loan) (ty : SymTy) :
    shrBorrowsInVal (.borrowRes ℓ ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]
private theorem cntShrBorrowsInVal_borrowFake (ty : SymTy) :
    shrBorrowsInVal (.borrowFake ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]

private theorem cntResBorrowsInVal_borrowRes (ℓ : LLBC.Loan) (ty : SymTy) :
    resBorrowsInVal (.borrowRes ℓ ty) = [ℓ] := by rw [resBorrowsInVal, collectInVal.eq_def]
private theorem cntResBorrowsInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    resBorrowsInVal (.loanMut ℓ ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]
private theorem cntResBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    resBorrowsInVal (.borrowShr ℓ ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]
private theorem cntResBorrowsInVal_borrowFake (ty : SymTy) :
    resBorrowsInVal (.borrowFake ty) = [] := by rw [resBorrowsInVal, collectInVal.eq_def]

theorem cntRegionAbs_containsBorrowShrRes_iff (A : RegionAbs) (ℓ : LLBC.Loan) :
    A.containsBorrowShrRes ℓ = true ↔ 1 ≤ (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := by
  rw [Nat.succ_le_iff, List.count_pos_iff, List.mem_append]
  simp only [shrBorrowsInAbs, resBorrowsInAbs, List.mem_flatMap, RegionAbs.containsBorrowShrRes,
    List.any_eq_true, ← mem_shrOrResBorrowsInAbsEntry_iff]
  constructor
  · rintro ⟨e, he, h1 | h2⟩
    · exact Or.inl ⟨e, he, h1⟩
    · exact Or.inr ⟨e, he, h2⟩
  · rintro (⟨e, he, h1⟩ | ⟨e, he, h2⟩)
    · exact ⟨e, he, Or.inl h1⟩
    · exact ⟨e, he, Or.inr h2⟩

theorem cntLoanFresh_not_mem_extShr {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : ℓ ∉ ext.shrLoans := by
  intro hm
  obtain ⟨A, hA, _, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hm
  exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hcA⟩)))

/-! ### 4.2 Shared & Reserved Borrow/Loan Preservation (`freshSharedLoan`, `freshSharedBorrow`, `endShrBorHole`, `endShrLoan`) -/

theorem CountingWF.freshSharedLoan {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v)
    (hfresh : Ω.LoanFresh ℓ_new) (hwrite : h.write? Ω (.loanShr ℓ_new v) = some Ω') :
    CountingWF ext Ω' := by
  have hnotExtMut : ℓ_new ∉ ext.mutLoans := hc.mutCons.loanFresh_not_mem_extLoans hfresh
  have hnotExtShr : ℓ_new ∉ ext.shrLoans := cntLoanFresh_not_mem_extShr hc hfresh
  exact
    { shrBacked := cntShrBacked_of_hole_write? hc.shrBacked hread hwrite
        (fun ℓ => by rw [cntShrLoansInVal_loanShr, List.count_cons]; omega)
        (fun ℓ _ => by simp [mutLoansInVal, collectInVal_loanShr])
        (fun ℓ hl => by
          have hne : ℓ ≠ ℓ_new := fun he => hnotExtShr (he ▸ hl)
          rw [cntShrLoansInVal_loanShr, List.count_cons]; simp [hne.symm])
        (fun ℓ => Or.inl (by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_loanShr]))
        (fun ℓ _ => by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_loanShr])
      mutCons := cntMutCons_of_hole_write? hc.mutCons hread hwrite
        (fun ℓ => by simp [mutLoansInVal, collectInVal_loanShr])
        (fun ℓ => by simp [mutBorrowsInVal, collectInVal_loanShr])
        (fun ℓ hl => by
          have hne : ℓ ≠ ℓ_new := fun he => hnotExtMut (he ▸ hl)
          rw [cntShrLoansInVal_loanShr, List.count_cons]; simp [hne.symm])
      projCov := cntProjCov_of_hole_write? hc.projCov hread hwrite
        (fun σ ρ _ => by rw [SymVal.countSymBRegion.eq_def])
      extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.freshSharedBorrow {ext : ExtSigEnv} {Ω : SymState}
    {ℓ : LLBC.Loan} {u : LLBC.Unnamed} {ty : SymTy}
    (hc : CountingWF ext Ω) (hloan : Ω.containsLoanShr ℓ)
    (hfreshAnon : Ω.AnonFresh u) :
    CountingWF ext (Ω.setAnon u (.borrowShr ℓ ty)) := by
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfreshAnon
  have hnotExtShr : ℓ ∉ ext.shrLoans := fun hm => hc.shrBacked.extShrDisjShr ℓ hm hloan
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ω.setAnon u (.borrowShr ℓ ty)).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (fv (.borrowShr ℓ ty)).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (.borrowShr ℓ ty) a
    simp only [SymState.setAnon]
    rw [hfreshAnon] at hins; dsimp only at hins; omega
  have hSL : ∀ ℓ', (Ω.setAnon u (.borrowShr ℓ ty)).allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ', cntShrLoansInVal_borrowShr]; rfl
  refine cntCountingWF_of_counts_abs_eq hc rfl
    (fun ℓ' => by rw [count_allMutLoans_eq, count_allMutLoans_eq, han_count mutLoansInVal ℓ', cntMutLoansInVal_borrowShr]; rfl)
    (fun ℓ' => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, han_count mutBorrowsInVal ℓ', cntMutBorrowsInVal_borrowShr]; rfl)
    (fun ℓ' => by rw [hSL ℓ'])
    (fun ℓ' hpos => by
      rw [hSL ℓ']
      rw [count_allShrResBorrows_eq, han_count (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ'] at hpos
      by_cases heq : ℓ' = ℓ
      · subst heq
        have hc0 := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mpr hloan)
        omega
      · have hz : (shrBorrowsInVal (.borrowShr ℓ ty) ++ resBorrowsInVal (.borrowShr ℓ ty)).count ℓ' = 0 := by
          rw [cntShrBorrowsInVal_borrowShr, cntResBorrowsInVal_borrowShr]
          simp [Ne.symm heq]
        have hposΩ : 1 ≤ Ω.allShrResBorrows.count ℓ' := by
          rw [count_allShrResBorrows_eq]; simp only [SymState.setAnon] at hpos; omega
        exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' hposΩ)
    (fun ℓ' hl => (cntLocalShrResCount_eq_zero_iff Ω ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl).1)
    (fun ℓ' hl => by
      have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl)
      have hz : (shrBorrowsInVal (.borrowShr ℓ ty) ++ resBorrowsInVal (.borrowShr ℓ ty)).count ℓ' = 0 := by
        rw [cntShrBorrowsInVal_borrowShr, cntResBorrowsInVal_borrowShr]; simp [Ne.symm hne]
      have h0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl).2.1
      change ((Ω.setAnon u (.borrowShr ℓ ty)).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' = 0
      rw [han_count (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ', hz, h0])
    (fun _ _ _ => rfl)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) u (.borrowShr ℓ ty)
      simp only [SymState.setAnon]
      rw [hfreshAnon, show (SymVal.borrowShr ℓ ty).countSymBRegion σ ρ = 0 from by simp [SymVal.countSymBRegion]] at hins
      dsimp only at hins; omega)

theorem CountingWF.endShrBorHole {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h_bor : SymHole} {v v_bot : SymVal}
    (hc : CountingWF ext Ω) (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty) ∨ (∃ ℓ ty, v = .borrowRes ℓ ty) ∨ (∃ ty, v = .borrowFake ty))
    {ty_bot : SymTy} (hbot : v_bot = .bot ty_bot)
    (hupd : h_bor.write? Ω v_bot = some Ω') :
    CountingWF ext Ω' := by
  subst hbot
  have hnoLoans : v.hasLoans = false := by
    rcases hv with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨ty, rfl⟩ <;> simp [SymVal.hasLoans]
  have hl := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hmb : mutBorrowsInVal v = [] := by
    rcases hv with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨ty, rfl⟩
    · exact cntMutBorrowsInVal_borrowShr _ _
    · exact cntMutBorrowsInVal_borrowRes _ _
    · exact cntMutBorrowsInVal_borrowFake _
  have hsb : ∀ σ ρ, v.countSymBRegion σ ρ = 0 := by
    rcases hv with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨ty, rfl⟩ <;> intro σ ρ <;> simp [SymVal.countSymBRegion]
  exact
    { shrBacked := cntShrBacked_of_hole_write? hc.shrBacked hlook hupd
        (fun ℓ => by simp [hl.2, shrLoansInVal, collectInVal])
        (fun ℓ _ => by simp [hl.1, mutLoansInVal, collectInVal])
        (fun ℓ _ => by simp [hl.2, shrLoansInVal, collectInVal])
        (fun ℓ => Or.inl (by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]))
        (fun ℓ _ => by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal])
      mutCons := cntMutCons_of_hole_write? hc.mutCons hlook hupd
        (fun ℓ => by simp [hl.1, mutLoansInVal, collectInVal])
        (fun ℓ => by simp [hmb, mutBorrowsInVal, collectInVal])
        (fun ℓ _ => by simp [hl.2, shrLoansInVal, collectInVal])
      projCov := cntProjCov_of_hole_write? hc.projCov hlook hupd
        (fun σ ρ _ => by simp [hsb, SymVal.countSymBRegion])
      extMutShrDisj := hc.extMutShrDisj }

private theorem cntList_set_eq_take_append_drop {α : Type} :
    ∀ (xs : List α) (idx : Nat) (x y : α),
      xs[idx]? = some x →
      xs = xs.take idx ++ [x] ++ xs.drop (idx + 1) ∧
      xs.set idx y = xs.take idx ++ [y] ++ xs.drop (idx + 1)
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, _, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
  | a :: xs, idx + 1, x, y, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := cntList_set_eq_take_append_drop xs idx x y h
    exact ⟨by simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]; rw [← h1],
           by simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]; rw [← h2]⟩

private theorem cntAbsEntry_loanVal?_counts {e : AbsProjEntry} {v : SymVal}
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
  · exact ⟨fun ℓ => by simp [mutLoansInAbsEntry, cntMutLoansInVal_loanMut],
           fun ℓ => by simp [mutBorrowsInAbsEntry, cntMutBorrowsInVal_loanMut],
           fun ℓ => by simp [shrLoansInAbsEntry, cntShrLoansInVal_loanMut],
           fun ℓ => by simp [shrBorrowsInAbsEntry, cntShrBorrowsInVal_loanMut],
           fun ℓ => by simp [resBorrowsInAbsEntry, cntResBorrowsInVal_loanMut],
           fun _ _ => rfl, fun _ _ => by simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion], trivial⟩
  · exact ⟨fun ℓ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_borrowMut],
           fun ℓ => by rw [mutBorrowsInAbsEntry, cntMutBorrowsInVal_borrowMut],
           fun ℓ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_borrowMut],
           fun ℓ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_borrowMut],
           fun ℓ => by simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_borrowMut],
           fun _ _ => rfl, fun σ ρ => by simp [AbsProjEntry.countProjBorrowRegion]; conv => rhs; rw [SymVal.countSymBRegion.eq_def], trivial⟩
  · exact ⟨fun ℓ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_loanShr],
           fun ℓ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_loanShr],
           fun ℓ => by rw [shrLoansInAbsEntry, cntShrLoansInVal_loanShr],
           fun ℓ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_loanShr],
           fun ℓ => by simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_loanShr],
           fun _ _ => rfl, fun σ ρ => by simp [AbsProjEntry.countProjBorrowRegion]; conv => rhs; rw [SymVal.countSymBRegion.eq_def], trivial⟩
  · exact ⟨fun ℓ => by simp [mutLoansInAbsEntry, cntMutLoansInVal_borrowShr],
           fun ℓ => by simp [mutBorrowsInAbsEntry, cntMutBorrowsInVal_borrowShr],
           fun ℓ => by simp [shrLoansInAbsEntry, cntShrLoansInVal_borrowShr],
           fun ℓ => by simp [shrBorrowsInAbsEntry, cntShrBorrowsInVal_borrowShr],
           fun ℓ => by simp [resBorrowsInAbsEntry, cntResBorrowsInVal_borrowShr],
           fun _ _ => rfl, fun _ _ => by simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion], trivial⟩

private theorem cntReplaceWithVal?_counts {Ω Ω' : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hmwf : ProjMaskWF Ω)
    (hmaskHole : ∀ aid idx, t = .absHole aid idx .hole → ∀ es, valToAbsEntries? w = some es →
      ∀ e ∈ es, AbsEntryMaskWF e) :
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
    simp only [SymLoanTarget.read?] at hread
    simp only [SymLoanTarget.replaceWithVal?] at hrep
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
    simp only [SymLoanTarget.read?] at hread
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hread
    | some A =>
      simp only [hfa] at hread
      cases he : A.entries[idx]? with
      | none => simp [he] at hread
      | some e =>
        simp only [he, Option.bind_eq_some_iff] at hread
        rcases hread with ⟨v_root, hv, hex⟩
        have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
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
          obtain ⟨hA_eq, _⟩ := cntList_set_eq_take_append_drop A.entries idx e e he
          have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
          have hpermΩ' := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es ++ A.entries.drop (idx + 1)) hfa hu
          have hsplit_count : ∀ (g : AbsProjEntry → List LLBC.Loan) (ℓ : LLBC.Loan),
              (A.entries.flatMap g).count ℓ + (es.flatMap g).count ℓ =
              ((A.entries.take idx ++ es ++ A.entries.drop (idx + 1)).flatMap g).count ℓ + (g e).count ℓ := by
            intro g ℓ
            conv => lhs; rw [hA_eq]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
            omega
          have hsplit_sum : ∀ (g : AbsProjEntry → Nat),
              (A.entries.map g).sum + (es.map g).sum =
              ((A.entries.take idx ++ es ++ A.entries.drop (idx + 1)).map g).sum + g e := by
            intro g
            conv => lhs; rw [hA_eq]
            simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
            omega
          refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ ρ => ?_, fun σ ρ hne => ?_, ?_⟩
          · rw [count_allMutLoans_eq, count_allMutLoans_eq]
            have hp1 := (cntPerm_flatMap hpermΩ mutLoansInAbs).count_eq ℓ
            have hp2 := (cntPerm_flatMap hpermΩ' mutLoansInAbs).count_eq ℓ
            simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
            dsimp only [mutLoansInAbs] at hp1 hp2
            have hs := hsplit_count mutLoansInAbsEntry ℓ
            have hc := c1 ℓ
            omega
          · rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
            have hp1 := (cntPerm_flatMap hpermΩ mutBorrowsInAbs).count_eq ℓ
            have hp2 := (cntPerm_flatMap hpermΩ' mutBorrowsInAbs).count_eq ℓ
            simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
            dsimp only [mutBorrowsInAbs] at hp1 hp2
            have hs := hsplit_count mutBorrowsInAbsEntry ℓ
            have hc := c2 ℓ
            omega
          · rw [count_allShrLoans_eq, count_allShrLoans_eq]
            have hp1 := (cntPerm_flatMap hpermΩ shrLoansInAbs).count_eq ℓ
            have hp2 := (cntPerm_flatMap hpermΩ' shrLoansInAbs).count_eq ℓ
            simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans] at hp1 hp2 ⊢
            dsimp only [shrLoansInAbs] at hp1 hp2
            have hs := hsplit_count shrLoansInAbsEntry ℓ
            have hc := c3 ℓ
            omega
          · rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
            have hp1 := (cntPerm_flatMap hpermΩ (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ
            have hp2 := (cntPerm_flatMap hpermΩ' (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count_eq ℓ
            have hflat_eq : ∀ (xs : List AbsProjEntry),
                (xs.flatMap shrBorrowsInAbsEntry ++ xs.flatMap resBorrowsInAbsEntry).count ℓ =
                (xs.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ := fun xs => by
              induction xs with
              | nil => simp
              | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
            have hflatB : ∀ B : RegionAbs,
                (shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ =
                (B.entries.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ :=
              fun B => hflat_eq B.entries
            simp only [List.flatMap_cons, List.count_append, hflatB, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
            have hs := hsplit_count (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x) ℓ
            have hc := c4 ℓ
            simp only [List.count_append] at hs hc
            omega
          · dsimp only [projLoanRegionCount]
            have hp1 := cntPerm_sum_map hpermΩ (RegionAbs.countProjLoanRegion σ ρ)
            have hp2 := cntPerm_sum_map hpermΩ' (RegionAbs.countProjLoanRegion σ ρ)
            simp only [List.map_cons, List.sum_cons] at hp1 hp2
            dsimp only [RegionAbs.countProjLoanRegion] at hp1 hp2
            have hs := hsplit_sum (AbsProjEntry.countProjLoanRegion σ ρ)
            have hc := c5 σ ρ
            omega
          · dsimp only [projBorrowRegionCount]
            have hp1 := cntPerm_sum_map hpermΩ (RegionAbs.countProjBorrowRegion σ ρ)
            have hp2 := cntPerm_sum_map hpermΩ' (RegionAbs.countProjBorrowRegion σ ρ)
            simp only [List.map_cons, List.sum_cons, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
            dsimp only [RegionAbs.countProjBorrowRegion] at hp1 hp2
            have hs := hsplit_sum (AbsProjEntry.countProjBorrowRegion σ ρ)
            have hc := c6 σ ρ hne
            omega
          · intro B hB x hx
            have hB' : B ∈ { A with entries := A.entries.take idx ++ es ++ A.entries.drop (idx + 1) } :: (Ω.removeAbs aid).abs :=
              hpermΩ'.subset hB
            rcases List.mem_cons.mp hB' with rfl | hBrem
            · simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · exact hmwf A hA_mem x (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hx))
              · exact cmask x hx
              · exact hmwf A hA_mem x (hA_eq ▸ List.mem_append_right _ hx)
            · exact hmwf B (hpermΩ.symm.subset (.tail _ hBrem)) x hx
        by_cases hCh : C = .hole
        · subst hCh
          simp only [SymValCtx.plug] at hex; subst hex
          simp only [Option.map_eq_some_iff] at hrep
          rcases hrep with ⟨es, hes, rfl⟩
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := valToAbsEntries?_counts w es hes
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := cntAbsEntry_loanVal?_counts hv
          refine step_slice es (fun ℓ => by rw [c1 ℓ, e1 ℓ]; omega) (fun ℓ => by rw [c2 ℓ, e2 ℓ]; omega)
            (fun ℓ => by rw [c3 ℓ, e3 ℓ]; omega) (fun ℓ => by
              have hrb : (es.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ =
                  (es.flatMap shrBorrowsInAbsEntry).count ℓ + (es.flatMap resBorrowsInAbsEntry).count ℓ := by
                clear c1 c2 c3 c4 c5 c6 c7 hes
                induction es with
                | nil => simp
                | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
              rw [hrb, c4 ℓ, c5 ℓ, List.count_append, List.count_append, e4 ℓ, e5 ℓ]; simp only [List.count_append]; omega)
            (fun σ ρ => by rw [c6 σ ρ, e6 σ ρ])
            (fun σ ρ hne => by rw [c7 σ ρ hne, e7 σ ρ]; omega)
            (hmaskHole aid idx rfl es hes)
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
          obtain ⟨_, hset_eq⟩ := cntList_set_eq_take_append_drop A.entries idx e e' he
          have hupd_eq : Ω.updateAbsEntries aid (A.entries.set idx e') =
              Ω.updateAbsEntries aid (A.entries.take idx ++ [e'] ++ A.entries.drop (idx + 1)) := by
            rw [hset_eq]
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, _⟩ := cntAbsEntry_loanVal?_counts hv
          obtain ⟨e1', e2', e3', e4', e5', e6', e7', hm'⟩ := cntAbsEntry_loanVal?_counts hv'
          rw [hupd_eq]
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

private theorem cntReplaceWithVal?_extPreserved {ext : ExtSigEnv} {Ω Ω' : SymState}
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
    simp only [SymLoanTarget.read?] at hread
    simp only [SymLoanTarget.replaceWithVal?] at hrep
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
    refine ⟨fun ℓ hl => by simpa [habs] using hExtShrIn0 ℓ hl,
      fun ℓ hl => ?_,
      fun p hp => by simpa [habs] using hExtProjIn0 p hp⟩
    have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hExtShrOut0 ℓ hl).1
    have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hExtShrOut0 ℓ hl).2.1
    have hbal := hsrb_bal ℓ hl
    have heq := hw_extShr ℓ hl
    exact ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
           (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
           by simpa [habs] using (hExtShrOut0 ℓ hl).2.2⟩
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hread
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hread
    | some A =>
      simp only [hfa] at hread
      cases he : A.entries[idx]? with
      | none => simp [he] at hread
      | some e =>
        simp only [he, Option.bind_eq_some_iff] at hread
        rcases hread with ⟨v_root, hv, hex⟩
        have hu := huniq aid rfl
        rw [SymValCtx.extract?_eq_some_iff] at hex
        simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, SymValCtx.extract?_eq_some_iff.mpr hex,
          Option.isSome_some, ↓reduceIte] at hrep
        have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hfa hu
        obtain ⟨hA_eq, _⟩ := cntList_set_eq_take_append_drop A.entries idx e e he
        have he_ne_proj : ∀ σ τ R, e ≠ .projBorrows σ τ R := by
          intro σ τ R heq; subst heq; simp [AbsProjEntry.loanVal?] at hv
        have hex_slice : ∃ es' : List AbsProjEntry,
            Ω' = Ω.updateAbsEntries aid (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) ∧
            (∀ ℓ ∈ ext.shrLoans,
              (es'.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ =
              (shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).count ℓ) := by
          have hsplit_list : ∀ (ℓ : LLBC.Loan) (xs : List AbsProjEntry),
              (xs.flatMap fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x).count ℓ =
              (xs.flatMap shrBorrowsInAbsEntry).count ℓ + (xs.flatMap resBorrowsInAbsEntry).count ℓ := by
            intro ℓ xs; induction xs with
            | nil => simp
            | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
          by_cases hCh : C = .hole
          · subst hCh
            simp only [SymValCtx.plug] at hex; subst hex
            simp only [Option.map_eq_some_iff] at hrep
            rcases hrep with ⟨es, hes, rfl⟩
            obtain ⟨_, _, _, c4, c5, _, _⟩ := valToAbsEntries?_counts w es hes
            obtain ⟨_, _, _, e4, e5, _, _, _⟩ := cntAbsEntry_loanVal?_counts hv
            refine ⟨es, rfl, fun ℓ hl => ?_⟩
            rw [hsplit_list ℓ es, c4 ℓ, c5 ℓ, List.count_append, e4 ℓ, e5 ℓ]
            have := hw_extShr ℓ hl
            simp only [List.count_append] at this; exact this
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
            obtain ⟨_, hset_eq⟩ := cntList_set_eq_take_append_drop A.entries idx e e' he
            obtain ⟨_, _, _, e4, e5, _, _, _⟩ := cntAbsEntry_loanVal?_counts hv
            obtain ⟨_, _, _, e4', e5', _, _, _⟩ := cntAbsEntry_loanVal?_counts hv'
            refine ⟨[e'], by rw [hset_eq], fun ℓ hl => ?_⟩
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, e4', e5', e4, e5, hex]
            have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
            have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
            have := hw_extShr ℓ hl
            simp only [List.count_append] at this; omega
        rcases hex_slice with ⟨es', rfl, hsrb_slice⟩
        have hpermΩ' := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es' ++ A.entries.drop (idx + 1)) hfa hu
        let A' : RegionAbs := { A with entries := A.entries.take idx ++ es' ++ A.entries.drop (idx + 1) }
        have hA'_srb : ∀ ℓ ∈ ext.shrLoans,
            (shrBorrowsInAbs A' ++ resBorrowsInAbs A').count ℓ =
            (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun ℓ hl => by
          have hflat_eq : ∀ (xs : List AbsProjEntry),
              (xs.flatMap shrBorrowsInAbsEntry ++ xs.flatMap resBorrowsInAbsEntry).count ℓ =
              (xs.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ := fun xs => by
            induction xs with
            | nil => simp
            | cons y ys ih => simp only [List.flatMap_cons, List.count_append] at *; omega
          rw [show (shrBorrowsInAbs A' ++ resBorrowsInAbs A').count ℓ =
                (A'.entries.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ from hflat_eq A'.entries,
              show (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ =
                (A.entries.flatMap (fun x => shrBorrowsInAbsEntry x ++ resBorrowsInAbsEntry x)).count ℓ from hflat_eq A.entries]
          dsimp only [A']
          conv => rhs; rw [hA_eq]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
          have hs := hsrb_slice ℓ hl
          simp only [List.count_append] at hs
          omega
        refine ⟨fun ℓ hl => ?_, fun ℓ hl => ?_, fun p hp => ?_⟩
        · obtain ⟨B, hB, hBcan, hBc⟩ := hExtShrIn0 ℓ hl
          rcases List.mem_cons.mp (hpermΩ.subset hB) with rfl | hBrem
          · refine ⟨A', hpermΩ'.symm.subset (.head _), hBcan, ?_⟩
            rw [cntRegionAbs_containsBorrowShrRes_iff] at hBc ⊢
            rw [hA'_srb ℓ hl]; exact hBc
          · exact ⟨B, hpermΩ'.symm.subset (.tail _ hBrem), hBcan, hBc⟩
        · refine ⟨?_, ?_, ?_⟩
          · rintro ⟨x, v, hx, hv⟩
            simp only [SymState.getLocal?, SymState.updateAbsEntries] at hx
            exact (hExtShrOut0 ℓ hl).1 ⟨x, v, hx, hv⟩
          · rintro ⟨u, v, hu', hv⟩
            simp only [SymState.getAnon?, SymState.updateAbsEntries] at hu'
            exact (hExtShrOut0 ℓ hl).2.1 ⟨u, v, hu', hv⟩
          · rintro ⟨B, hB, hBcan, hBc⟩
            rcases List.mem_cons.mp (hpermΩ'.subset hB) with rfl | hBrem
            · rw [cntRegionAbs_containsBorrowShrRes_iff, hA'_srb ℓ hl, ← cntRegionAbs_containsBorrowShrRes_iff] at hBc
              exact (hExtShrOut0 ℓ hl).2.2 ⟨A, hpermΩ.symm.subset (.head _), hBcan, hBc⟩
            · exact (hExtShrOut0 ℓ hl).2.2 ⟨B, hpermΩ.symm.subset (.tail _ hBrem), hBcan, hBc⟩
        · obtain ⟨B, hB, hBcan, τ, R, heB, hpR⟩ := hExtProjIn0 p hp
          rcases List.mem_cons.mp (hpermΩ.subset hB) with rfl | hBrem
          · refine ⟨A', hpermΩ'.symm.subset (.head _), hBcan, τ, R, ?_, hpR⟩
            rw [hA_eq] at heB
            simp only [List.mem_append, List.mem_singleton] at heB
            rcases heB with (ht | heq) | hd
            · exact List.mem_append_left _ (List.mem_append_left _ ht)
            · exact absurd heq.symm (he_ne_proj p.1 τ R)
            · exact List.mem_append_right _ hd
          · exact ⟨B, hpermΩ'.symm.subset (.tail _ hBrem), hBcan, τ, R, heB, hpR⟩

theorem CountingWF.endShrLoan {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hc : CountingWF ext Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hmaskHole : ∀ aid idx, h_loan = .absHole aid idx .hole → ∀ es, valToAbsEntries? snap = some es →
      ∀ e ∈ es, AbsEntryMaskWF e) :
    CountingWF ext Ω' := by
  obtain ⟨cML, cMB, cSL, cSRB, cPL, cPB, hmwf'⟩ :=
    cntReplaceWithVal?_counts hloan huniqLoan hupd hc.projCov.maskWF hmaskHole
  have hcB_old : ∀ ℓ', (shrBorrowsInVal (.loanShr ℓ snap) ++ resBorrowsInVal (.loanShr ℓ snap)).count ℓ' =
      (shrBorrowsInVal snap ++ resBorrowsInVal snap).count ℓ' := by
    intro ℓ'; simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_loanShr]
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    cntReplaceWithVal?_extPreserved hloan huniqLoan hupd
      hc.shrBacked.extShrInNonEndAbs hc.shrBacked.extShrNotOutside hc.projCov.extProjInNonEndAbs
      (fun ℓ' _ => (hcB_old ℓ').symm)
  have hnoS_snap : ℓ ∉ shrLoansInVal snap := by
    intro hm; rw [mem_shrLoansInVal_iff] at hm
    have := SymVal.containsLoan_of_containsLoanShr hm
    rw [hnoSelf] at this; cases this
  have hcS_snap : (shrLoansInVal snap).count ℓ = 0 := List.count_eq_zero.mpr hnoS_snap
  have hcS_old : (shrLoansInVal (.loanShr ℓ snap)).count ℓ = 1 := by
    rw [cntShrLoansInVal_loanShr, List.count_cons, hcS_snap]; simp
  have hcS_ne : ∀ ℓ', ℓ' ≠ ℓ → (shrLoansInVal (.loanShr ℓ snap)).count ℓ' = (shrLoansInVal snap).count ℓ' := by
    intro ℓ' hne; rw [cntShrLoansInVal_loanShr, List.count_cons]; simp [Ne.symm hne]
  have hcML_old : ∀ ℓ', (mutLoansInVal (.loanShr ℓ snap)).count ℓ' = (mutLoansInVal snap).count ℓ' := by
    intro ℓ'; simp [mutLoansInVal, collectInVal_loanShr]
  have hcMB_old : ∀ ℓ', (mutBorrowsInVal (.loanShr ℓ snap)).count ℓ' = (mutBorrowsInVal snap).count ℓ' := by
    intro ℓ'; simp [mutBorrowsInVal, collectInVal_loanShr]
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' = Ω.allMutLoans.count ℓ' := fun ℓ' => by
    have := cML ℓ'; rw [hcML_old] at this; omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' = Ω.allMutBorrows.count ℓ' := fun ℓ' => by
    have := cMB ℓ'; rw [hcMB_old] at this; omega
  have hSRB : ∀ ℓ', Ω'.allShrResBorrows.count ℓ' = Ω.allShrResBorrows.count ℓ' := fun ℓ' => by
    have := cSRB ℓ'; rw [hcB_old] at this; omega
  have hSL_le : ∀ ℓ', Ω'.allShrLoans.count ℓ' ≤ Ω.allShrLoans.count ℓ' := fun ℓ' => by
    have hS := cSL ℓ'
    by_cases heq : ℓ' = ℓ
    · subst heq; rw [hcS_old, hcS_snap] at hS; omega
    · rw [hcS_ne ℓ' heq] at hS; omega
  refine cntCountingWF_of_counts hc hML hMB hSL_le
    (fun ℓ' hpos => by
      rw [hSRB ℓ'] at hpos
      have hne : ℓ' ≠ ℓ := by
        intro heq; subst heq
        have hm : ℓ' ∈ Ω.allShrResBorrows := List.count_pos_iff.mp hpos
        exact hnoBor ((mem_allShrResBorrows_iff_containsBorrowShrRes Ω ℓ').mp hm)
      have hSΩ := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' hpos
      have hS := cSL ℓ'
      rw [hcS_ne ℓ' hne] at hS; omega)
    hExtShrIn hExtShrOut hmwf'
    (fun σ ρ _ => cPL σ ρ)
    (fun σ ρ hne => by
      have h2 := cPB σ ρ hne
      have hsb : (SymVal.loanShr ℓ snap).countSymBRegion σ ρ = snap.countSymBRegion σ ρ := by
        rw [SymVal.countSymBRegion.eq_def]
      rw [hsb] at h2; omega)
    hExtProjIn

private theorem cntHole_read?_extShr_zero {extShrLoans : List LLBC.Loan} {Ω : SymState}
    (hsb : ShrBorrowsBacked extShrLoans Ω) {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) :
    ∀ ℓ ∈ extShrLoans, (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0 := by
  intro ℓ hl
  apply List.count_eq_zero.mpr; intro hm
  rw [List.mem_append, mem_shrOrResBorrowsInVal_iff] at hm
  rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with
    ⟨x, v_r, _, hx, rfl, _⟩ | ⟨u, v_r, _, hu, rfl, _⟩
  · have hmem : ℓ ∈ shrBorrowsInVal (h.ctx.plug v) ++ resBorrowsInVal (h.ctx.plug v) := by
      rw [List.mem_append, mem_shrBorrowsInVal_plug, mem_resBorrowsInVal_plug]
      have h0 : ℓ ∈ shrBorrowsInVal v ∨ ℓ ∈ resBorrowsInVal v := by
        simpa [mem_shrOrResBorrowsInVal_iff] using hm
      rcases h0 with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)
    rw [List.mem_append, mem_shrOrResBorrowsInVal_iff] at hmem
    exact (hsb.extShrNotOutside ℓ hl).1 ⟨x, _, hx, hmem⟩
  · have hmem : ℓ ∈ shrBorrowsInVal (h.ctx.plug v) ++ resBorrowsInVal (h.ctx.plug v) := by
      rw [List.mem_append, mem_shrBorrowsInVal_plug, mem_resBorrowsInVal_plug]
      have h0 : ℓ ∈ shrBorrowsInVal v ∨ ℓ ∈ resBorrowsInVal v := by
        simpa [mem_shrOrResBorrowsInVal_iff] using hm
      rcases h0 with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)
    rw [List.mem_append, mem_shrOrResBorrowsInVal_iff] at hmem
    exact (hsb.extShrNotOutside ℓ hl).2.1 ⟨u, _, hu, hmem⟩

theorem CountingWF.endMutLoan {ext : ExtSigEnv} {Ω Ω₁ Ω' : SymState}
    {h_loan : SymLoanTarget} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in : SymVal}
    (hc : CountingWF ext Ω)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnoLoans : v_in.hasLoans = false) (_hnoRes : v_in.hasResBorrow = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_in = some Ω')
    (hmaskHole : ∀ aid idx, h_loan = .absHole aid idx .hole → ∀ es, valToAbsEntries? v_in = some es →
      ∀ e ∈ es, AbsEntryMaskWF e) :
    CountingWF ext Ω' := by
  have hloan₁ := SymLoanTarget.read?_loanMut_write?_borrowMut hloan hbor hnoLoans hupd₁ hupd₂
  have habs₁ := SymHole.write?_abs_eq hupd₁
  have hstat₁ := SymHole.write?_staticLoans_eq hupd₁
  have huniq₁ : ∀ aid, h_loan.absId? = some aid → Ω₁.UniqueAbsAt aid := fun aid ha => by
    simpa [SymState.UniqueAbsAt, habs₁] using huniqLoan aid ha
  obtain ⟨cML2, cMB2, cSL2, cSRB2, cPL2, cPB2, hmwf'⟩ :=
    cntReplaceWithVal?_counts hloan₁ huniq₁ hupd₂ (fun A hA => hc.projCov.maskWF A (habs₁ ▸ hA)) hmaskHole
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
    have h0 := cntHole_read?_extShr_zero hc.shrBacked hbor ℓ' hl'
    simpa [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut] using h0
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    cntReplaceWithVal?_extPreserved hloan₁ huniq₁ hupd₂
      hsb₁.extShrInNonEndAbs hsb₁.extShrNotOutside
      (fun p hp => by simpa [habs₁] using hc.projCov.extProjInNonEndAbs p hp)
      (fun ℓ' hl' => by
        rw [hvin_not_extShr ℓ' hl', cntShrBorrowsInVal_loanMut, cntResBorrowsInVal_loanMut]; rfl)
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' + (if ℓ' = ℓ then 1 else 0) = Ω.allMutLoans.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutLoans mutLoansInVal ℓ' (fun _ => rfl)
      (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ'; have h2 := count_mutLoansInVal_plug C (.borrowMut ℓ v_in) ℓ'; omega)
    have hcΩ := count_allMutLoans_eq Ω ℓ'
    have hcΩ₁ := count_allMutLoans_eq Ω₁ ℓ'
    have h1 := cML2 ℓ'
    have hl0 : (mutLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [mutLoansInVal, collectInVal_borrowMut, hl_in.1]
    have hl1 : (mutLoansInVal (.loanMut ℓ ty)).count ℓ' = if ℓ' = ℓ then 1 else 0 := by
      simp only [cntMutLoansInVal_loanMut, List.count_cons, List.count_nil]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]
    have hl2 : (mutLoansInVal v_in).count ℓ' = 0 := by simp [hl_in.1]
    rw [habs₁] at hcΩ₁
    simp only [hbot_ml, hl0, hl1, hl2] at hb1 h1
    omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' + (if ℓ' = ℓ then 1 else 0) = Ω.allMutBorrows.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutBorrows mutBorrowsInVal ℓ' (fun _ => rfl)
      (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ'; have h2 := count_mutBorrowsInVal_plug C (.borrowMut ℓ v_in) ℓ'; omega)
    have h1 := cMB2 ℓ'
    have hcΩ := SymState.count_allMutBorrows_eq Ω ℓ'
    have hcΩ₁ := SymState.count_allMutBorrows_eq Ω₁ ℓ'
    have hm0 : (mutBorrowsInVal (.loanMut ℓ ty)).count ℓ' = 0 := by simp [cntMutBorrowsInVal_loanMut]
    have hm1 : (mutBorrowsInVal (.borrowMut ℓ v_in)).count ℓ' = (if ℓ' = ℓ then 1 else 0) + (mutBorrowsInVal v_in).count ℓ' := by
      simp only [cntMutBorrowsInVal_borrowMut, List.count_cons]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]; omega
    rw [habs₁] at hcΩ₁
    simp only [hbot_mb, hm0, hm1] at hb1 h1
    omega
  have hSL : ∀ ℓ', Ω'.allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.shrLoans shrLoansInVal ℓ' (fun _ => rfl)
      (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ'; have h2 := count_shrLoansInVal_plug C (.borrowMut ℓ v_in) ℓ'; omega)
    have h1 := cSL2 ℓ'
    have hcΩ := count_allShrLoans_eq Ω ℓ'
    have hcΩ₁ := count_allShrLoans_eq Ω₁ ℓ'
    have hs0 : (shrLoansInVal (.loanMut ℓ ty)).count ℓ' = 0 := by simp [cntShrLoansInVal_loanMut]
    have hs1 : (shrLoansInVal (.borrowMut ℓ v_in)).count ℓ' = 0 := by simp [shrLoansInVal, collectInVal_borrowMut, hl_in.2]
    have hs2 : (shrLoansInVal v_in).count ℓ' = 0 := by simp [hl_in.2]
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
      simp [cntShrBorrowsInVal_loanMut, cntResBorrowsInVal_loanMut]
    have hs1 : (shrBorrowsInVal (.borrowMut ℓ v_in) ++ resBorrowsInVal (.borrowMut ℓ v_in)).count ℓ' =
        (shrBorrowsInVal v_in ++ resBorrowsInVal v_in).count ℓ' := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut]
    rw [habs₁] at hcΩ₁
    simp only [hbot_sb, hs0, hs1] at hb1 h1
    omega
  have hnotExt : ℓ ∉ ext.mutLoans := by
    intro hm
    apply hc.mutCons.extDisjMut ℓ hm
    have hc1 := List.count_pos_iff.mp (by have := hML ℓ; simp only [↓reduceIte] at this; omega : 0 < Ω.allMutLoans.count ℓ)
    exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hc1
  refine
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
            rw [hs0] at h2
            have hpl : projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ := by omega
            have hpb : projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ := by omega
            dsimp only [ProjRegionConservation] at *
            rw [hpl, hpb]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.endMutLoan_loanFresh {ext : ExtSigEnv} {Ω Ω₁ Ω' : SymState}
    {h_loan : SymLoanTarget} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in : SymVal}
    (hc : CountingWF ext Ω) (hnm : Ω.NoMixedLoans)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnoLoans : v_in.hasLoans = false) (_hnoRes : v_in.hasResBorrow = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_in = some Ω')
    (hmaskHole : ∀ aid idx, h_loan = .absHole aid idx .hole → ∀ es, valToAbsEntries? v_in = some es →
      ∀ e ∈ es, AbsEntryMaskWF e) :
    Ω'.LoanFresh ℓ := by
  have hc' := hc.endMutLoan hloan hbor hnoLoans _hnoRes huniqLoan hupd₁ hupd₂ hmaskHole
  have hloanMem : Ω.containsLoanMut ℓ := by
    cases h_loan with
    | symHole hl =>
      rcases cntWrite?_root_replace hloan (SymHole.write?_read?_self hloan) with
        ⟨x, v_r, _, hx, rfl, _⟩ | ⟨u, v_r, _, hu, rfl, _⟩
      · exact Or.inl ⟨x, _, hx, (mem_mutLoansInVal_iff ℓ _).mp (by
          rw [mem_mutLoansInVal_plug]; exact Or.inr (by rw [mem_mutLoansInVal_iff]; simp [SymVal.containsLoanMut]))⟩
      · exact Or.inr (Or.inl ⟨u, _, hu, (mem_mutLoansInVal_iff ℓ _).mp (by
          rw [mem_mutLoansInVal_plug]; exact Or.inr (by rw [mem_mutLoansInVal_iff]; simp [SymVal.containsLoanMut]))⟩)
    | absHole aid idx C =>
      simp only [SymLoanTarget.read?] at hloan
      cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hloan <;> try contradiction
      rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hloan <;> try contradiction
      rename_i e; simp only [Option.bind_eq_some_iff] at hloan
      rcases hloan with ⟨v_r, hv, hex⟩
      rw [SymValCtx.extract?_eq_some_iff] at hex
      have hc_vr : v_r.containsLoanMut ℓ = true := by
        rw [← mem_mutLoansInVal_iff, hex, mem_mutLoansInVal_plug]
        exact Or.inr (by rw [mem_mutLoansInVal_iff]; simp [SymVal.containsLoanMut])
      have hAe : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
      have heA : e ∈ A.entries := List.mem_of_getElem? he
      refine Or.inr (Or.inr ⟨A, hAe, List.any_eq_true.mpr ⟨e, heA, ?_⟩⟩)
      cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
      all_goals injection hv with hv'; subst hv'
      · simp [SymVal.containsLoanMut] at hc_vr; simp [AbsProjEntry.containsLoanMut, hc_vr]
      · simp only [SymVal.containsLoanMut, AbsProjEntry.containsLoanMut] at hc_vr ⊢; exact hc_vr
      · simp only [SymVal.containsLoanMut, AbsProjEntry.containsLoanMut] at hc_vr ⊢; exact hc_vr
      · simp [SymVal.containsLoanMut] at hc_vr
  have hnotShr : ¬ Ω.containsLoanShr ℓ := (hnm ℓ · |>.1 hloanMem)
  have hnotMut' : ¬ Ω'.containsLoanMut ℓ := by
    intro hm
    have hle := hc.mutCons.loanCountLe ℓ
    dsimp only [mutLoanCount] at hle
    have hl_in := (SymVal.hasLoans_false_iff v_in).mp hnoLoans
    have hloan₁ := SymLoanTarget.read?_loanMut_write?_borrowMut hloan hbor hnoLoans hupd₁ hupd₂
    have huniq₁ : ∀ aid, h_loan.absId? = some aid → Ω₁.UniqueAbsAt aid := fun aid ha => by
      simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqLoan aid ha
    have habs₁ := SymHole.write?_abs_eq hupd₁
    obtain ⟨cML2, _, _, _, _, _, _⟩ := cntReplaceWithVal?_counts hloan₁ huniq₁ hupd₂
      (fun A hA => hc.projCov.maskWF A (habs₁ ▸ hA)) hmaskHole
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C (.borrowMut ℓ v_in) ℓ; omega)
    have h1 := cML2 ℓ
    have hcΩ := count_allMutLoans_eq Ω ℓ
    have hcΩ₁ := count_allMutLoans_eq Ω₁ ℓ
    rw [habs₁] at hcΩ₁
    have h_l : (mutLoansInVal (.loanMut ℓ ty)).count ℓ = 1 := by rw [cntMutLoansInVal_loanMut]; simp
    have h_b : (mutLoansInVal (.borrowMut ℓ v_in)).count ℓ = 0 := by simp [mutLoansInVal, collectInVal_borrowMut, hl_in.1]
    have h_bot : (mutLoansInVal (.bot (.ref .erased ty .Mut))).count ℓ = 0 := by simp [mutLoansInVal, collectInVal]
    have h_vin : (mutLoansInVal v_in).count ℓ = 0 := by simp [hl_in.1]
    rw [h_l, h_vin] at h1; rw [h_b, h_bot] at hb1
    have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ).mpr hm)
    omega
  have hnotBor' : ¬ Ω'.containsBorrowMut ℓ := by
    intro hb
    have hb' := List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut Ω' ℓ).mpr hb)
    have heq := hc'.mutCons.countEq ℓ
    dsimp only [mutBorrowCount, mutLoanCount] at heq
    have hcM0 : Ω'.allMutLoans.count ℓ = 0 :=
      List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω' ℓ).mp hnotMut')
    have hnotExt : ℓ ∉ ext.mutLoans := fun he => hc.mutCons.extDisjMut ℓ he hloanMem
    have hcE0 : ext.mutLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExt
    omega
  have hnotShr' : ¬ Ω'.containsLoanShr ℓ := by
    intro hs
    have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hs)
    have hloan₁ := SymLoanTarget.read?_loanMut_write?_borrowMut hloan hbor hnoLoans hupd₁ hupd₂
    have huniq₁ : ∀ aid, h_loan.absId? = some aid → Ω₁.UniqueAbsAt aid := fun aid ha => by
      simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqLoan aid ha
    have habs₁ := SymHole.write?_abs_eq hupd₁
    have hstat₁ := SymHole.write?_staticLoans_eq hupd₁
    obtain ⟨_, _, cSL2, _, _, _, _⟩ := cntReplaceWithVal?_counts hloan₁ huniq₁ hupd₂
      (fun A hA => hc.projCov.maskWF A (habs₁ ▸ hA)) hmaskHole
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C (.borrowMut ℓ v_in) ℓ; omega)
    have h1 := cSL2 ℓ
    have hcΩ := count_allShrLoans_eq Ω ℓ
    have hcΩ₁ := count_allShrLoans_eq Ω₁ ℓ
    have hl_in := (SymVal.hasLoans_false_iff v_in).mp hnoLoans
    rw [habs₁, hstat₁] at hcΩ₁
    have h_l : (shrLoansInVal (.loanMut ℓ ty)).count ℓ = 0 := by rw [cntShrLoansInVal_loanMut]; simp
    have h_b : (shrLoansInVal (.borrowMut ℓ v_in)).count ℓ = 0 := by simp [shrLoansInVal, collectInVal_borrowMut, hl_in.2]
    have h_bot : (shrLoansInVal (.bot (.ref .erased ty .Mut))).count ℓ = 0 := by simp [shrLoansInVal, collectInVal]
    have h_vin : (shrLoansInVal v_in).count ℓ = 0 := by simp [hl_in.2]
    rw [h_l, h_vin] at h1; rw [h_b, h_bot] at hb1
    apply hnotShr
    exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega))
  have hnotShrRes' : ¬ Ω'.containsBorrowShrRes ℓ := by
    intro hb
    rcases hc'.shrBacked.backed ℓ hb with hs | hse
    · exact hnotShr' hs
    · exact hc.shrBacked.extShrDisjMut ℓ hse hloanMem
  rw [SymState.LoanFresh, SymState.containsLoan_iff_five]
  rintro (h | h | h | h)
  · exact hnotMut' h
  · exact hnotShr' h
  · exact hnotBor' h
  · exact hnotShrRes' h

theorem CountingWF.activateResBor {ext : ExtSigEnv} {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState}
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hc : CountingWF ext Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hcompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      ∃ elemTy elemTy' elemTy₀ es,
        ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧
        elemTy'.eqUpToRegions elemTy = true)
    (hnoLoans : v.hasLoans = false) (hnoRes : v.hasResBorrow = false)
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂)
    (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    CountingWF ext Ω' := by
  have hv_bor_cnt :
      (∀ ℓ', (mutLoansInVal v_bor).count ℓ' = (mutLoansInVal v).count ℓ') ∧
      (∀ ℓ', (mutBorrowsInVal v_bor).count ℓ' = (mutBorrowsInVal v).count ℓ') ∧
      (∀ ℓ', (shrLoansInVal v_bor).count ℓ' = (shrLoansInVal v).count ℓ') ∧
      (∀ ℓ', (shrBorrowsInVal v_bor).count ℓ' = (shrBorrowsInVal v).count ℓ') ∧
      (∀ ℓ', (resBorrowsInVal v_bor).count ℓ' = (resBorrowsInVal v).count ℓ') ∧
      (∀ σ ρ, v_bor.countSymBRegion σ ρ = v.countSymBRegion σ ρ) := by
    rcases hcompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    · refine ⟨fun _ => by simp [mutLoansInVal], fun _ => by simp [mutBorrowsInVal],
        fun _ => by simp [shrLoansInVal], fun _ => by simp [shrBorrowsInVal],
        fun _ => by simp [resBorrowsInVal], fun σ ρ => ?_⟩
      rw [SymVal.countSymBRegion.eq_def, SymVal.countSymBRegion.eq_def]
  obtain ⟨hc_ml, hc_mb, hc_sl, hc_sb, hc_rb, hc_csb⟩ := hv_bor_cnt
  have hloan₁ := SymHole.read?_loanShr_write?_borrowRes hloan hbor hnoRes hclear₁ hclear₂
  have hloan₃ := SymHole.read?_loanShr_write?_borrowRes hloan hbor hnoRes hupd₁ hupd₂
  have habs₁ := SymHole.write?_abs_eq hclear₁
  have habs₂ := SymHole.write?_abs_eq hclear₂
  have habs₃ := SymHole.write?_abs_eq hupd₁
  have habs' := SymHole.write?_abs_eq hupd₂
  have hstat₁ := SymHole.write?_staticLoans_eq hclear₁
  have hstat₂ := SymHole.write?_staticLoans_eq hclear₂
  have hstat₃ := SymHole.write?_staticLoans_eq hupd₁
  have hstat' := SymHole.write?_staticLoans_eq hupd₂
  have hl_v := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hres_v := SymVal.hasResBorrow_false_imp v hnoRes
  have hc2_ML : Ω₂.allMutLoans.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω₂ ℓ).mp hfresh.not_containsLoanMut)
  have hc2_MB : Ω₂.allMutBorrows.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω₂ ℓ).mp hfresh.not_containsBorrowMut)
  have hc2_SL : Ω₂.allShrLoans.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω₂ ℓ).mp hfresh.not_containsLoanShr)
  have hc2_SRB : Ω₂.allShrResBorrows.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allShrResBorrows_iff_containsBorrowShrRes Ω₂ ℓ).mp hfresh.not_containsBorrowShrRes)
  have hnotExtShr : ℓ ∉ ext.shrLoans := by
    intro hm
    obtain ⟨A, hA, _, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hm
    rw [← habs₁, ← habs₂] at hA
    exact hfresh (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hcA⟩)))
  have hnotExt : ℓ ∉ ext.mutLoans := by
    intro hm
    have hcB := hc.mutCons.extLoan_unique_borrow hm
    have hb_c1 := cntWrite?_hole_count_bal hbor hclear₁ LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ; omega)
    have hb_c2 := cntWrite?_hole_count_bal hloan₁ hclear₂ LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C (.loanShr ℓ v) ℓ; omega)
    have hcΩ := SymState.count_allMutBorrows_eq Ω ℓ
    have hcΩ₁ := SymState.count_allMutBorrows_eq Ω₁ ℓ
    have hcΩ₂ := SymState.count_allMutBorrows_eq Ω₂ ℓ
    rw [habs₁] at hcΩ₁; rw [habs₂, habs₁] at hcΩ₂
    have h1 : (mutBorrowsInVal (.borrowRes ℓ ty_bor)).count ℓ = 0 := by rw [cntMutBorrowsInVal_borrowRes]; simp
    have h2 : (mutBorrowsInVal (.bot (.ref .erased ty_bor .Mut))).count ℓ = 0 := by simp [mutBorrowsInVal, collectInVal]
    have h3 : (mutBorrowsInVal (.loanShr ℓ v)).count ℓ = (mutBorrowsInVal v).count ℓ := by simp [mutBorrowsInVal, collectInVal_loanShr]
    rw [h1, h2] at hb_c1; rw [h3] at hb_c2
    omega
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' = Ω.allMutLoans.count ℓ' + (if ℓ' = ℓ then 1 else 0) := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutLoans mutLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ'; have h2 := count_mutLoansInVal_plug C (.borrowRes ℓ ty_bor) ℓ'; omega)
    have hb2 := cntWrite?_hole_count_bal hloan₃ hupd₂ LocalSlot.mutLoans mutLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ'; have h2 := count_mutLoansInVal_plug C (.loanShr ℓ v) ℓ'; omega)
    have hcΩ := count_allMutLoans_eq Ω ℓ'
    have hcΩ₃ := count_allMutLoans_eq Ω₃ ℓ'
    have hcΩ' := count_allMutLoans_eq Ω' ℓ'
    rw [habs₃] at hcΩ₃; rw [habs', habs₃] at hcΩ'
    have h1 : (mutLoansInVal (.borrowRes ℓ ty_bor)).count ℓ' = 0 := by rw [cntMutLoansInVal_borrowRes]; simp
    have h2 : (mutLoansInVal (.borrowMut ℓ v_bor)).count ℓ' = 0 := by
      simp [mutLoansInVal, collectInVal_borrowMut, hc_ml ℓ', hl_v.1]
    have h3 : (mutLoansInVal (.loanShr ℓ v)).count ℓ' = 0 := by simp [mutLoansInVal, collectInVal_loanShr, hl_v.1]
    have h4 : (mutLoansInVal (.loanMut ℓ ty_loan)).count ℓ' = if ℓ' = ℓ then 1 else 0 := by
      rw [cntMutLoansInVal_loanMut, List.count_cons, List.count_nil]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]
    rw [h1, h2] at hb1; rw [h3, h4] at hb2
    omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' = Ω.allMutBorrows.count ℓ' + (if ℓ' = ℓ then 1 else 0) := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.mutBorrows mutBorrowsInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ'; have h2 := count_mutBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ'; omega)
    have hb2 := cntWrite?_hole_count_bal hloan₃ hupd₂ LocalSlot.mutBorrows mutBorrowsInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ'; have h2 := count_mutBorrowsInVal_plug C (.loanShr ℓ v) ℓ'; omega)
    have hcΩ := SymState.count_allMutBorrows_eq Ω ℓ'
    have hcΩ₃ := SymState.count_allMutBorrows_eq Ω₃ ℓ'
    have hcΩ' := SymState.count_allMutBorrows_eq Ω' ℓ'
    rw [habs₃] at hcΩ₃; rw [habs', habs₃] at hcΩ'
    have h1 : (mutBorrowsInVal (.borrowRes ℓ ty_bor)).count ℓ' = 0 := by rw [cntMutBorrowsInVal_borrowRes]; simp
    have h2 : (mutBorrowsInVal (.borrowMut ℓ v_bor)).count ℓ' = (if ℓ' = ℓ then 1 else 0) + (mutBorrowsInVal v).count ℓ' := by
      rw [cntMutBorrowsInVal_borrowMut, List.count_cons, hc_mb ℓ']
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]; omega
    have h3 : (mutBorrowsInVal (.loanShr ℓ v)).count ℓ' = (mutBorrowsInVal v).count ℓ' := by
      simp [mutBorrowsInVal, collectInVal_loanShr]
    have h4 : (mutBorrowsInVal (.loanMut ℓ ty_loan)).count ℓ' = 0 := by rw [cntMutBorrowsInVal_loanMut]; simp
    rw [h1, h2] at hb1; rw [h3, h4] at hb2
    omega
  have hSL : ∀ ℓ', Ω'.allShrLoans.count ℓ' + (if ℓ' = ℓ then 1 else 0) = Ω.allShrLoans.count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.shrLoans shrLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ'; have h2 := count_shrLoansInVal_plug C (.borrowRes ℓ ty_bor) ℓ'; omega)
    have hb2 := cntWrite?_hole_count_bal hloan₃ hupd₂ LocalSlot.shrLoans shrLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ'; have h2 := count_shrLoansInVal_plug C (.loanShr ℓ v) ℓ'; omega)
    have hcΩ := count_allShrLoans_eq Ω ℓ'
    have hcΩ₃ := count_allShrLoans_eq Ω₃ ℓ'
    have hcΩ' := count_allShrLoans_eq Ω' ℓ'
    rw [habs₃, hstat₃] at hcΩ₃; rw [habs', habs₃, hstat', hstat₃] at hcΩ'
    have h1 : (shrLoansInVal (.borrowRes ℓ ty_bor)).count ℓ' = 0 := by rw [cntShrLoansInVal_borrowRes]; simp
    have h2 : (shrLoansInVal (.borrowMut ℓ v_bor)).count ℓ' = 0 := by
      simp [shrLoansInVal, collectInVal_borrowMut, hc_sl ℓ', hl_v.2]
    have h3 : (shrLoansInVal (.loanShr ℓ v)).count ℓ' = if ℓ' = ℓ then 1 else 0 := by
      rw [cntShrLoansInVal_loanShr, List.count_cons, hl_v.2]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]
    have h4 : (shrLoansInVal (.loanMut ℓ ty_loan)).count ℓ' = 0 := by rw [cntShrLoansInVal_loanMut]; simp
    rw [h1, h2] at hb1; rw [h3, h4] at hb2
    omega
  have hSRB_bal : ∀ ℓ',
      ((Ω'.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ' +
       (Ω'.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ') +
      (if ℓ' = ℓ then 1 else 0) =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ' +
      (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' := fun ℓ' => by
    have hb1 := cntWrite?_hole_count_bal hbor hupd₁
      (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ' (fun _ => rfl)
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ'; have h2 := count_resBorrowsInVal_plug C w ℓ'
        have h3 := count_shrBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ'; have h4 := count_resBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ'
        simp only [List.count_append] at *; omega)
    have hb2 := cntWrite?_hole_count_bal hloan₃ hupd₂
      (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ' (fun _ => rfl)
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ'; have h2 := count_resBorrowsInVal_plug C w ℓ'
        have h3 := count_shrBorrowsInVal_plug C (.loanShr ℓ v) ℓ'; have h4 := count_resBorrowsInVal_plug C (.loanShr ℓ v) ℓ'
        simp only [List.count_append] at *; omega)
    have h1 : (shrBorrowsInVal (.borrowRes ℓ ty_bor) ++ resBorrowsInVal (.borrowRes ℓ ty_bor)).count ℓ' = if ℓ' = ℓ then 1 else 0 := by
      rw [cntShrBorrowsInVal_borrowRes, cntResBorrowsInVal_borrowRes]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm]
    have h2 : (shrBorrowsInVal (.borrowMut ℓ v_bor) ++ resBorrowsInVal (.borrowMut ℓ v_bor)).count ℓ' =
        (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ' := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut, hc_sb ℓ', hc_rb ℓ']
    have h3 : (shrBorrowsInVal (.loanShr ℓ v) ++ resBorrowsInVal (.loanShr ℓ v)).count ℓ' =
        (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ' := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_loanShr]
    have h4 : (shrBorrowsInVal (.loanMut ℓ ty_loan) ++ resBorrowsInVal (.loanMut ℓ ty_loan)).count ℓ' = 0 := by
      rw [cntShrBorrowsInVal_loanMut, cntResBorrowsInVal_loanMut]; rfl
    rw [h1, h2] at hb1; rw [h3, h4] at hb2
    omega
  have hSRB : ∀ ℓ', Ω'.allShrResBorrows.count ℓ' + (if ℓ' = ℓ then 1 else 0) = Ω.allShrResBorrows.count ℓ' := fun ℓ' => by
    have hcΩ := count_allShrResBorrows_eq Ω ℓ'
    have hcΩ' := count_allShrResBorrows_eq Ω' ℓ'
    have hb := hSRB_bal ℓ'
    rw [habs', habs₃] at hcΩ'; omega
  have hΩ_ML0 : Ω.allMutLoans.count ℓ = 0 := by
    have hb1 := cntWrite?_hole_count_bal hbor hclear₁ LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C (.borrowRes ℓ ty_bor) ℓ; omega)
    have hb2 := cntWrite?_hole_count_bal hloan₁ hclear₂ LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C (.loanShr ℓ v) ℓ; omega)
    have hcΩ := count_allMutLoans_eq Ω ℓ
    have hcΩ₁ := count_allMutLoans_eq Ω₁ ℓ
    have hcΩ₂ := count_allMutLoans_eq Ω₂ ℓ
    rw [habs₁] at hcΩ₁; rw [habs₂, habs₁] at hcΩ₂
    have h1 : (mutLoansInVal (.borrowRes ℓ ty_bor)).count ℓ = 0 := by rw [cntMutLoansInVal_borrowRes]; rfl
    have h2 : (mutLoansInVal (.bot (.ref .erased ty_bor .Mut))).count ℓ = 0 := by simp [mutLoansInVal, collectInVal]
    have h3 : (mutLoansInVal (.loanShr ℓ v)).count ℓ = 0 := by simp [mutLoansInVal, collectInVal_loanShr, hl_v.1]
    have h4 : (mutLoansInVal v).count ℓ = 0 := by simp [hl_v.1]
    rw [h1, h2] at hb1; rw [h3, h4] at hb2
    omega
  have hΩ2_SRB_eq : Ω₂.allShrResBorrows.count ℓ = Ω'.allShrResBorrows.count ℓ := by
    have hb_c1 := cntWrite?_hole_count_bal hbor hclear₁
      (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ (fun _ => rfl)
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ; have h4 := count_resBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ
        simp only [List.count_append] at *; omega)
    have hb_c2 := cntWrite?_hole_count_bal hloan₁ hclear₂
      (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ (fun _ => rfl)
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C (.loanShr ℓ v) ℓ; have h4 := count_resBorrowsInVal_plug C (.loanShr ℓ v) ℓ
        simp only [List.count_append] at *; omega)
    have hcΩ := count_allShrResBorrows_eq Ω ℓ
    have hcΩ₁ := count_allShrResBorrows_eq Ω₁ ℓ
    have hcΩ₂ := count_allShrResBorrows_eq Ω₂ ℓ
    rw [habs₁] at hcΩ₁; rw [habs₂, habs₁] at hcΩ₂
    have h1 : (shrBorrowsInVal (.borrowRes ℓ ty_bor) ++ resBorrowsInVal (.borrowRes ℓ ty_bor)).count ℓ = 1 := by
      rw [cntShrBorrowsInVal_borrowRes, cntResBorrowsInVal_borrowRes]; simp
    have h2 : (shrBorrowsInVal (.bot (.ref .erased ty_bor .Mut)) ++ resBorrowsInVal (.bot (.ref .erased ty_bor .Mut))).count ℓ = 0 := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
    have h3 : (shrBorrowsInVal (.loanShr ℓ v) ++ resBorrowsInVal (.loanShr ℓ v)).count ℓ =
        (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_loanShr]
    rw [h1, h2] at hb_c1; rw [h3] at hb_c2
    have := hSRB ℓ
    simp only [↓reduceIte] at this
    omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl' hm => by
            have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl')
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have h1 := hML ℓ'
            simp only [hne, ↓reduceIte] at h1
            apply hc.shrBacked.extShrDisjMut ℓ' hl'
            exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp (by omega))
          extShrDisjShr := fun ℓ' hl' hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            have h1 := hSL ℓ'
            apply hc.shrBacked.extShrDisjShr ℓ' hl'
            exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp (by omega))
          extShrInNonEndAbs := fun ℓ' hl' => by simpa [habs', habs₃] using hc.shrBacked.extShrInNonEndAbs ℓ' hl'
          extShrNotOutside := fun ℓ' hl' => by
            have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl').1
            have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ').mpr (hc.shrBacked.extShrNotOutside ℓ' hl').2.1
            have hb := hSRB_bal ℓ'
            refine ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ').mp (by omega),
                    (cntAnonShrResCount_eq_zero_iff Ω' ℓ').mp (by omega),
                    by simpa [habs', habs₃] using (hc.shrBacked.extShrNotOutside ℓ' hl').2.2⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω').mpr fun ℓ' hpos => by
            by_cases he : ℓ' = ℓ
            · subst he; rw [← hΩ2_SRB_eq, hc2_SRB] at hpos; omega
            · have h1 := hSRB ℓ'; have h2 := hSL ℓ'
              simp only [he, ↓reduceIte] at h1 h2
              have hSΩ := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' (by omega)
              omega }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hne : ℓ' ≠ ℓ := fun he => hnotExt (he ▸ hl)
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have h1 := hML ℓ'
            simp only [hne, ↓reduceIte] at h1
            apply hc.mutCons.extDisjMut ℓ' hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp (by omega))
          extDisjShr := fun ℓ' hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            have h1 := hSL ℓ'
            apply hc.mutCons.extDisjShr ℓ' hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp (by omega))
          countEq := fun ℓ' => by
            dsimp only [mutBorrowCount, mutLoanCount]
            have hce := hc.mutCons.countEq ℓ'
            dsimp only [mutBorrowCount, mutLoanCount] at hce
            rw [hMB ℓ', hML ℓ']; omega
          loanCountLe := fun ℓ' => by
            dsimp only [mutLoanCount]
            rw [hML ℓ']
            by_cases he : ℓ' = ℓ
            · subst he
              have hcE0 : ext.mutLoans.count ℓ' = 0 := List.count_eq_zero.mpr hnotExt
              rw [hΩ_ML0, hcE0]; simp
            · have hle := hc.mutCons.loanCountLe ℓ'
              dsimp only [mutLoanCount] at hle
              simp only [he, ↓reduceIte]; omega }
      projCov :=
        { maskWF := fun A hA => hc.projCov.maskWF A (by rw [habs', habs₃] at hA; exact hA)
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            simpa [projLoanRegionCount, habs', habs₃] using hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            simpa [habs', habs₃] using hc.projCov.extProjInNonEndAbs p hp
          conservation := fun σ ρ hne => by
            have hb1 := cntWrite?_hole_sum_bal hbor hupd₁ (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
              (fun _ => rfl) (fun C w => by
                have h1 := SymVal.countSymBRegion_plug σ ρ C w
                have h2 := SymVal.countSymBRegion_plug σ ρ C (.borrowRes ℓ ty_bor); omega)
            have hb2 := cntWrite?_hole_sum_bal hloan₃ hupd₂ (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
              (fun _ => rfl) (fun C w => by
                have h1 := SymVal.countSymBRegion_plug σ ρ C w
                have h2 := SymVal.countSymBRegion_plug σ ρ C (.loanShr ℓ v); omega)
            have hpl : projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ := by
              simp [projLoanRegionCount, habs', habs₃]
            have hpb : projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ := by
              dsimp only [projBorrowRegionCount]; rw [habs', habs₃]
              have hbr0 : (SymVal.borrowRes ℓ ty_bor).countSymBRegion σ ρ = 0 := by simp [SymVal.countSymBRegion]
              have hlm0 : (SymVal.loanMut ℓ ty_loan).countSymBRegion σ ρ = 0 := by simp [SymVal.countSymBRegion]
              have hbm_v : (SymVal.borrowMut ℓ v_bor).countSymBRegion σ ρ = v.countSymBRegion σ ρ := by
                rw [SymVal.countSymBRegion.eq_def]; dsimp only; exact hc_csb σ ρ
              have hls_v : (SymVal.loanShr ℓ v).countSymBRegion σ ρ = v.countSymBRegion σ ρ := by
                rw [SymVal.countSymBRegion.eq_def]
              rw [hbr0, hbm_v] at hb1; rw [hls_v, hlm0] at hb2; omega
            dsimp only [ProjRegionConservation] at *
            rw [hpl, hpb]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

private theorem cntCountingWF_write?_and_pushAbs {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {h : SymHole} {v_old w : SymVal} {A : RegionAbs}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω₁)
    (hML : ∀ ℓ, (mutLoansInVal w).count ℓ + (mutLoansInAbs A).count ℓ ≤
        (mutLoansInVal v_old).count ℓ + (if Ω.LoanFresh ℓ then 1 else 0) ∧
      (Ω.LoanFresh ℓ → (mutLoansInVal w).count ℓ + (mutLoansInAbs A).count ℓ ≤ 1))
    (hdelta : ∀ ℓ, (mutBorrowsInVal w).count ℓ + (mutBorrowsInAbs A).count ℓ + (mutLoansInVal v_old).count ℓ =
      (mutBorrowsInVal v_old).count ℓ + (mutLoansInVal w).count ℓ + (mutLoansInAbs A).count ℓ)
    (hSL : ∀ ℓ, (shrLoansInVal v_old).count ℓ ≤ (shrLoansInVal w).count ℓ + (shrLoansInAbs A).count ℓ)
    (hSRB : ∀ ℓ, (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ + (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ ≤
      (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ)
    (hSL_extMut : ∀ ℓ ∈ ext.mutLoans, (shrLoansInVal w).count ℓ + (shrLoansInAbs A).count ℓ ≤ (shrLoansInVal v_old).count ℓ)
    (hSL_extShr : ∀ ℓ ∈ ext.shrLoans, (shrLoansInVal w).count ℓ + (shrLoansInAbs A).count ℓ ≤ (shrLoansInVal v_old).count ℓ)
    (hnoExtBorW : ∀ ℓ ∈ ext.shrLoans,
      (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ ≤ (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ)
    (hnoExtBorA : ∀ ℓ ∈ ext.shrLoans, (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ = 0)
    (hmaskA : ∀ e ∈ A.entries, AbsEntryMaskWF e)
    (hprojL : ∀ σ ρ, A.countProjLoanRegion σ ρ = 0)
    (hprojB : ∀ σ ρ, ρ ≠ .erased → w.countSymBRegion σ ρ + A.countProjBorrowRegion σ ρ = v_old.countSymBRegion σ ρ) :
    CountingWF ext (Ω₁.pushAbs A) := by
  have habs₁ := SymHole.write?_abs_eq hwrite
  have hstat₁ := SymHole.write?_staticLoans_eq hwrite
  have hML_bal : ∀ ℓ, (Ω₁.pushAbs A).allMutLoans.count ℓ + (mutLoansInVal v_old).count ℓ =
      Ω.allMutLoans.count ℓ + (mutLoansInVal w).count ℓ + (mutLoansInAbs A).count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
    rw [count_allMutLoans_eq, count_allMutLoans_eq]
    simp only [SymState.pushAbs, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, habs₁]
    omega
  have hMB_bal : ∀ ℓ, (Ω₁.pushAbs A).allMutBorrows.count ℓ + (mutBorrowsInVal v_old).count ℓ =
      Ω.allMutBorrows.count ℓ + (mutBorrowsInVal w).count ℓ + (mutBorrowsInAbs A).count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
    simp only [SymState.pushAbs, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, habs₁]
    omega
  have hSL_bal : ∀ ℓ, (Ω₁.pushAbs A).allShrLoans.count ℓ + (shrLoansInVal v_old).count ℓ =
      Ω.allShrLoans.count ℓ + (shrLoansInVal w).count ℓ + (shrLoansInAbs A).count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, habs₁, hstat₁]
    omega
  have hSRB_bal : ∀ ℓ, (Ω₁.pushAbs A).allShrResBorrows.count ℓ + (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ =
      Ω.allShrResBorrows.count ℓ + (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ + (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun ℓ => by
    have hb := cntWrite?_hole_count_bal hread hwrite
      (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ (fun _ => rfl)
      (fun C v => by
        have h1 := count_shrBorrowsInVal_plug C v ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ
        have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
        simp only [List.count_append] at *; omega)
    have h_abs : ((Ω₁.pushAbs A).abs.flatMap (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count ℓ =
        (Ω.abs.flatMap (fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B)).count ℓ + (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := by
      simp only [SymState.pushAbs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_append, habs₁]
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, h_abs]
    have hloc1 : (Ω₁.pushAbs A).locals = Ω₁.locals := rfl
    have han1 : (Ω₁.pushAbs A).anons = Ω₁.anons := rfl
    rw [hloc1, han1]; omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            have hnotFr : ¬ Ω.LoanFresh ℓ := fun hf => cntLoanFresh_not_mem_extShr hc hf hl
            have h1 := (hML ℓ).1
            simp only [hnotFr, ↓reduceIte] at h1
            have h2 := hML_bal ℓ
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            apply hc.shrBacked.extShrDisjMut ℓ hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (by omega))
          extShrDisjShr := fun ℓ hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            have h1 := hSL_bal ℓ; have h2 := hSL_extShr ℓ hl
            apply hc.shrBacked.extShrDisjShr ℓ hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega))
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨B, hB, hBcan, hBc⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hl
            exact ⟨B, by simp [SymState.pushAbs, habs₁, hB], hBcan, hBc⟩
          extShrNotOutside := fun ℓ hl => by
            have hb := cntWrite?_hole_count_bal hread hwrite
              (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ (fun _ => rfl)
              (fun C v => by
                have h1 := count_shrBorrowsInVal_plug C v ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ
                have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
                simp only [List.count_append] at *; omega)
            have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
            have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
            have hle := hnoExtBorW ℓ hl
            have hloc1 : (Ω₁.pushAbs A).locals = Ω₁.locals := rfl
            have han1 : (Ω₁.pushAbs A).anons = Ω₁.anons := rfl
            refine ⟨(cntLocalShrResCount_eq_zero_iff (Ω₁.pushAbs A) ℓ).mp (by rw [hloc1]; omega),
                    (cntAnonShrResCount_eq_zero_iff (Ω₁.pushAbs A) ℓ).mp (by rw [han1]; omega), ?_⟩
            rintro ⟨B, hB, hBcan, hBc⟩
            simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hB | rfl
            · exact (hc.shrBacked.extShrNotOutside ℓ hl).2.2 ⟨B, habs₁ ▸ hB, hBcan, hBc⟩
            · rw [cntRegionAbs_containsBorrowShrRes_iff, hnoExtBorA ℓ hl] at hBc; omega
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
            have h1 := hSRB_bal ℓ; have h2 := hSRB ℓ
            have hposΩ : 1 ≤ Ω.allShrResBorrows.count ℓ := by omega
            have hSΩ := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hposΩ
            have h3 := hSL_bal ℓ; have h4 := hSL ℓ
            omega }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            have hnotFr : ¬ Ω.LoanFresh ℓ := fun hf => hc.mutCons.loanFresh_not_mem_extLoans hf hl
            have h1 := (hML ℓ).1
            simp only [hnotFr, ↓reduceIte] at h1
            have h2 := hML_bal ℓ
            have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            apply hc.mutCons.extDisjMut ℓ hl
            exact (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (by omega))
          extDisjShr := fun ℓ hl hs => by
            have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            have h1 := hSL_bal ℓ; have h2 := hSL_extMut ℓ hl
            apply hc.mutCons.extDisjShr ℓ hl
            exact (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega))
          countEq := fun ℓ => by
            dsimp only [mutBorrowCount, mutLoanCount]
            have hce := hc.mutCons.countEq ℓ
            dsimp only [mutBorrowCount, mutLoanCount] at hce
            have h1 := hML_bal ℓ; have h2 := hMB_bal ℓ; have h3 := hdelta ℓ
            omega
          loanCountLe := fun ℓ => by
            dsimp only [mutLoanCount]
            have hle := hc.mutCons.loanCountLe ℓ
            dsimp only [mutLoanCount] at hle
            have h1 := hML_bal ℓ
            by_cases hf : Ω.LoanFresh ℓ
            · have h2 := (hML ℓ).2 hf
              have hnotExt := hc.mutCons.loanFresh_not_mem_extLoans hf
              have hcE0 : ext.mutLoans.count ℓ = 0 := List.count_eq_zero.mpr hnotExt
              have hcM0 : Ω.allMutLoans.count ℓ = 0 :=
                List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hf.not_containsLoanMut)
              omega
            · have h2 := (hML ℓ).1
              simp only [hf, ↓reduceIte] at h2
              omega }
      projCov :=
        { maskWF := fun B hB => by
            simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hB | rfl
            · exact hc.projCov.maskWF B (habs₁ ▸ hB)
            · exact hmaskA
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            simp only [projLoanRegionCount, SymState.pushAbs, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, habs₁, hprojL p.1 p.2]
            exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hBcan, τ, R, heB, hpR⟩ := hc.projCov.extProjInNonEndAbs p hp
            exact ⟨B, by simp [SymState.pushAbs, habs₁, hB], hBcan, τ, R, heB, hpR⟩
          conservation := fun σ ρ hne => by
            have hbal := cntWrite?_hole_sum_bal hread hwrite (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
              (fun _ => rfl) (fun C v => by
                have h1 := SymVal.countSymBRegion_plug σ ρ C v
                have h2 := SymVal.countSymBRegion_plug σ ρ C v_old; omega)
            have hpl : projLoanRegionCount (Ω₁.pushAbs A) σ ρ = projLoanRegionCount Ω σ ρ := by
              simp only [projLoanRegionCount, SymState.pushAbs, List.map_append, List.map_cons, List.map_nil,
                List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, habs₁, hprojL σ ρ]
            have hpb : projBorrowRegionCount (Ω₁.pushAbs A) σ ρ = projBorrowRegionCount Ω σ ρ := by
              dsimp only [projBorrowRegionCount]
              simp only [SymState.pushAbs, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                List.sum_cons, List.sum_nil, Nat.add_zero, habs₁]
              have := hprojB σ ρ hne
              omega
            dsimp only [ProjRegionConservation] at *
            rw [hpl, hpb]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.freshMutLoanAbs {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan} {aid : AbsId} {regions : List RegionVar} {ty : SymTy}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v)
    (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false)
    (hfreshLoan : Ω.LoanFresh ℓ_new)
    (hwrite : h.write? Ω (.loanMut ℓ_new ty) = some Ω₁) :
    CountingWF ext (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty)] }) := by
  have hl := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hb := SymVal.hasBorrows_false_imp v hnoBor
  refine cntCountingWF_write?_and_pushAbs hc hread hwrite ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ℓ
    simp only [cntMutLoansInVal_loanMut, mutLoansInAbs, mutLoansInAbsEntry, cntMutLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons, List.count_nil, hl.1]
    constructor
    · by_cases he : ℓ = ℓ_new
      · subst he; simp [hfreshLoan]
      · simp [Ne.symm he]
    · intro _; by_cases he : ℓ = ℓ_new <;> simp [he, Ne.symm]
  · intro ℓ
    simp only [cntMutBorrowsInVal_loanMut, cntMutLoansInVal_loanMut, mutBorrowsInAbs, mutBorrowsInAbsEntry,
      cntMutBorrowsInVal_ignored, mutLoansInAbs, mutLoansInAbsEntry, cntMutLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons, List.count_nil, hl.1, hb.1]
  · intro ℓ; simp [hl.2]
  · intro ℓ
    simp only [shrBorrowsInVal, resBorrowsInVal, collectInVal, shrBorrowsInAbs, resBorrowsInAbs,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry, cntShrBorrowsInVal_ignored, cntResBorrowsInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_nil, hb.2.1, hb.2.2.1]; simp
  · intro ℓ _
    simp only [shrLoansInVal, collectInVal, shrLoansInAbs, shrLoansInAbsEntry, cntShrLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_nil, hl.2]; simp
  · intro ℓ _
    simp only [shrLoansInVal, collectInVal, shrLoansInAbs, shrLoansInAbsEntry, cntShrLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_nil, hl.2]; simp
  · intro ℓ _
    simp [shrBorrowsInVal, resBorrowsInVal, collectInVal, hb.2.1, hb.2.2.1]
  · intro ℓ _
    simp [shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry,
      cntShrBorrowsInVal_ignored, cntResBorrowsInVal_ignored]
  · intro e he; simp at he; subst he; simp
  · intro σ ρ; simp [RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
  · intro σ ρ _
    simp only [RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoBor]; simp [SymVal.countSymBRegion]

theorem CountingWF.reborrowMutBorAbs {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal} {aid : AbsId} {regions : List RegionVar} {ty : SymTy}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω.LoanFresh ℓ_new)
    (hwrite : h.write? Ω (.borrowMut ℓ_new v) = some Ω₁) :
    CountingWF ext (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }) := by
  refine cntCountingWF_write?_and_pushAbs hc hread hwrite ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ℓ
    simp only [mutLoansInVal, collectInVal_borrowMut, mutLoansInAbs, mutLoansInAbsEntry, cntMutLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.count_cons, List.count_nil]
    constructor
    · by_cases he : ℓ = ℓ_new
      · subst he; simp [hfreshLoan]
      · simp [Ne.symm he]
    · intro hf
      have hnot : (mutLoansInVal v).count ℓ = 0 := by
        apply List.count_eq_zero.mpr; intro hm; rw [mem_mutLoansInVal_iff] at hm
        have hcM : Ω.containsLoanMut ℓ := by
          rcases cntWrite?_root_replace hread hwrite with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
          · exact Or.inl ⟨x, _, hx, (mem_mutLoansInVal_iff ℓ _).mp (by
              rw [mem_mutLoansInVal_plug]; exact Or.inr (by simp [mutLoansInVal, collectInVal_borrowMut, (mem_mutLoansInVal_iff ℓ v).mpr hm]))⟩
          · exact Or.inr (Or.inl ⟨u, _, hu, (mem_mutLoansInVal_iff ℓ _).mp (by
              rw [mem_mutLoansInVal_plug]; exact Or.inr (by simp [mutLoansInVal, collectInVal_borrowMut, (mem_mutLoansInVal_iff ℓ v).mpr hm]))⟩)
        exact hf.not_containsLoanMut hcM
      rw [hnot]; by_cases he : ℓ = ℓ_new <;> simp [Ne.symm, he]
  · intro ℓ
    rw [cntMutBorrowsInVal_borrowMut, cntMutBorrowsInVal_borrowMut]
    simp only [mutBorrowsInAbs, mutBorrowsInAbsEntry, cntMutBorrowsInVal_ignored,
      mutLoansInVal, collectInVal_borrowMut, mutLoansInAbs, mutLoansInAbsEntry, cntMutLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.count_cons, List.count_nil]
    by_cases h1 : ℓ = ℓ_new <;> by_cases h2 : ℓ = ℓ₀ <;> simp [h1, h2, Ne.symm] <;> omega
  · intro ℓ; simp [shrLoansInVal, collectInVal_borrowMut]
  · intro ℓ
    simp only [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut, shrBorrowsInAbs, resBorrowsInAbs,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry, cntShrBorrowsInVal_ignored, cntResBorrowsInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.count_append, List.count_nil]; simp
  · intro ℓ _
    simp only [shrLoansInVal, collectInVal_borrowMut, shrLoansInAbs, shrLoansInAbsEntry, cntShrLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.count_nil]; simp
  · intro ℓ _
    simp only [shrLoansInVal, collectInVal_borrowMut, shrLoansInAbs, shrLoansInAbsEntry, cntShrLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.count_nil]; simp
  · intro ℓ _
    simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut]
  · intro ℓ _
    simp [shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry,
      cntShrBorrowsInVal_ignored, cntResBorrowsInVal_ignored]
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  · intro σ ρ; simp [RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
  · intro σ ρ _
    simp only [RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [SymVal.countSymBRegion.eq_def]; simp [SymVal.countSymBRegion]

theorem CountingWF.reborrowMutLoanAbs {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {ty : SymTy} {aid : AbsId} {regions : List RegionVar}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some (.loanMut ℓ₀ ty))
    (hfreshLoan : Ω.LoanFresh ℓ_new)
    (hwrite : h.write? Ω (.loanMut ℓ_new ty) = some Ω₁) :
    CountingWF ext (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }) := by
  have hne_nl : ℓ_new ≠ ℓ₀ := by
    intro he; subst he; apply hfreshLoan
    rcases cntWrite?_root_replace hread hwrite with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact SymState.containsLoan_of_containsLoanMut (Or.inl ⟨x, _, hx, (mem_mutLoansInVal_iff ℓ_new _).mp (by
        rw [mem_mutLoansInVal_plug]; exact Or.inr (by rw [mem_mutLoansInVal_iff]; simp [SymVal.containsLoanMut]))⟩)
    · exact SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inl ⟨u, _, hu, (mem_mutLoansInVal_iff ℓ_new _).mp (by
        rw [mem_mutLoansInVal_plug]; exact Or.inr (by rw [mem_mutLoansInVal_iff]; simp [SymVal.containsLoanMut]))⟩))
  refine cntCountingWF_write?_and_pushAbs hc hread hwrite ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ℓ
    simp only [cntMutLoansInVal_loanMut, mutLoansInAbs, mutLoansInAbsEntry, cntMutLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons, List.count_nil]
    constructor
    · by_cases h1 : ℓ = ℓ_new
      · subst h1; simp [Ne.symm hne_nl, hfreshLoan]
      · by_cases h2 : ℓ = ℓ₀
        · subst h2; simp [hne_nl]
        · simp [h1, h2, Ne.symm]
    · intro _
      by_cases h1 : ℓ = ℓ_new
      · subst h1; simp [Ne.symm hne_nl]
      · by_cases h2 : ℓ = ℓ₀
        · subst h2; simp [hne_nl]
        · simp [h1, h2, Ne.symm]
  · intro ℓ
    rw [cntMutLoansInVal_loanMut, cntMutLoansInVal_loanMut, cntMutBorrowsInVal_loanMut, cntMutBorrowsInVal_loanMut]
    simp only [mutBorrowsInAbs, mutBorrowsInAbsEntry, cntMutBorrowsInVal_ignored,
      mutLoansInAbs, mutLoansInAbsEntry, cntMutLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons, List.count_nil]
    by_cases h1 : ℓ = ℓ_new
    · subst h1; simp [Ne.symm hne_nl]
    · by_cases h2 : ℓ = ℓ₀
      · subst h2; simp [hne_nl]
      · simp [h1, h2, Ne.symm]
  · intro ℓ; simp [cntShrLoansInVal_loanMut]
  · intro ℓ
    simp only [cntShrBorrowsInVal_loanMut, cntResBorrowsInVal_loanMut, shrBorrowsInAbs, resBorrowsInAbs,
      shrBorrowsInAbsEntry, resBorrowsInAbsEntry, cntShrBorrowsInVal_ignored, cntResBorrowsInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_nil]; simp
  · intro ℓ _
    simp only [cntShrLoansInVal_loanMut, shrLoansInAbs, shrLoansInAbsEntry, cntShrLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_nil]; simp
  · intro ℓ _
    simp only [cntShrLoansInVal_loanMut, shrLoansInAbs, shrLoansInAbsEntry, cntShrLoansInVal_ignored,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_nil]; simp
  · intro ℓ _
    simp [cntShrBorrowsInVal_loanMut, cntResBorrowsInVal_loanMut]
  · intro ℓ _
    simp [shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry,
      cntShrBorrowsInVal_ignored, cntResBorrowsInVal_ignored]
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  · intro σ ρ; simp [RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
  · intro σ ρ _
    simp [RegionAbs.countProjBorrowRegion, AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]

end Aeneas.Sym
