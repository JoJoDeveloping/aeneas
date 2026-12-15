/-
  Wave-3A Shared-Loan Ledger & Static Reserve `substLoan` Preservation
  (`Aeneas.IrisWP.OwnStateInterpSubst`, Milestone `M47a3` companion to `OwnStateInterpBase`).
-/
import Proofs.Aeneas.IrisWP.OwnStateInterpSubstCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section LedgerAndReserveSubstLoan

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem osis_rat_sum_nonneg {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))

private theorem osis_rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy), Rat.add_zero]

private theorem osis_rat_perm_sum_eq : ∀ {xs ys : List Rat}, xs.Perm ys → xs.sum = ys.sum
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [osis_rat_perm_sum_eq h]
  | _, _, .swap _ _ _ => by simp only [List.sum_cons]; grind
  | _, _, .trans h1 h2 => (osis_rat_perm_sum_eq h1).trans (osis_rat_perm_sum_eq h2)

private theorem osis_mem_le_rat_sum {α : Type _} (xs : List α) (f : α → Rat) (x : α)
    (hnn : ∀ y ∈ xs, 0 ≤ f y) (hx : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · have h2 := osis_rat_sum_nonneg ys f (fun z hz => hnn z (.tail _ hz)); grind
    · have h1 := hnn y (.head _); have h2 := ih (fun z hz => hnn z (.tail _ hz)) htl; grind

private theorem osis_absProjBorrowsShrFracSum_nonneg (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (es : List AbsProjEntry) :
    0 ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
  unfold absProjBorrowsShrFracSum; refine osis_rat_sum_nonneg _ _ fun e _ => ?_
  cases e with
  | projBorrows σ _ R =>
    dsimp only; cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_phys _ _ _) (symBInnerFracSum_nonneg krate L R ℓ_phys _)
  | _ => exact Rat.le_refl

private theorem osis_renameLoan_self (ℓ_new : LLBC.Loan) (F : BorShrFracMap) :
    F.renameLoan ℓ_new ℓ_new = F := by
  cases F; simp only [BorShrFracMap.renameLoan]; congr; funext p ℓ; by_cases h : ℓ = ℓ_new <;> simp [h]

private theorem osis_substLoan_val_self (ℓ_new : LLBC.Loan) :
    ∀ v : SymVal, v.substLoan ℓ_new ℓ_new = v := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    by_cases h : ℓ = ℓ_new <;> simp [SymVal.substLoan, h]
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    by_cases h : ℓ = ℓ_new <;> simp [SymVal.substLoan, h, ih]
  | box _ ih => simp [SymVal.substLoan, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan]
    congr 1; induction fs with
    | nil => rfl
    | cons f gs ih_g =>
      simp only [List.map_cons, ih f (.head _), ih_g (fun g hg => ih g (.tail _ hg))]
  | _ => simp [SymVal.substLoan]

private theorem osis_symBValEntry_substLoan_self (ℓ_new : LLBC.Loan) (e : SymBValEntry) :
    e.substLoan ℓ_new ℓ_new = e := by
  cases e with
  | mk valSym origTy fracMap noSymB noLoans canMove innerSnap? =>
    simp only [SymBValEntry.substLoan, osis_substLoan_val_self, osis_renameLoan_self]
    cases innerSnap? with
    | none => rfl
    | some p => rcases p with ⟨v_in, F_in⟩; simp only [Option.map_some]

private theorem osis_absEntryFrac_substLoan_self (ℓ_new : LLBC.Loan) :
    ∀ fs : List AbsEntryFrac, fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_new) = fs
  | [] => rfl
  | f :: fs => by cases f <;> simp [AbsEntryFrac.substLoan, osis_renameLoan_self, osis_absEntryFrac_substLoan_self ℓ_new fs]

private theorem osis_absEntries_substLoan_self (ℓ_new : LLBC.Loan) :
    ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      es.map (AbsProjEntry.substLoan ℓ_new ℓ_new) = es
  | [], _ => rfl
  | e :: es, hes_fr => by
    have he_fr := hes_fr e (.head _)
    rw [List.map_cons, osis_absEntries_substLoan_self ℓ_new es (fun z hz => hes_fr z (.tail _ hz))]; congr 1
    cases e with
    | borrowShr ℓ _ | loanMut ℓ _ => simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he_fr; simp [AbsProjEntry.substLoan, he_fr.symm]
    | borrowMut ℓ v | loanShr ℓ v => simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_fr; simp [AbsProjEntry.substLoan, he_fr.1.symm, osib_substLoan_eq_self ℓ_new ℓ_new v he_fr.2 he_fr.2]
    | _ => rfl

private theorem osis_valShrFracSum_le_list {krate : Crate} {ownsSnap : LLBC.Loan → Bool}
    {Ω : SymState} {Γ_symB : SymBValEnv}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId} (ℓ : LLBC.Loan) :
    (∀ x v, Ω.getLocal? x = some (.live v) →
      valShrFracSum ownsSnap id (F_loc x) ℓ v ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) ∧
    (∀ u v, Ω.getAnon? u = some v →
      valShrFracSum ownsSnap id (F_anon u) ℓ v ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) ∧
    (∀ A ∈ Ω.abs,
      absEntriesShrFracSum ownsSnap id A.entries (F_abs A.id) ℓ ≤
        stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ complSyms) := by
  have hsymB := valSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ
  have hpb_nn := osis_absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ
  have hloc_f_nn : ∀ p ∈ Ω.locals.toList, 0 ≤ match p.2 with
      | .dead _ => (0 : Rat) | .live v => valShrFracSum ownsSnap id (F_loc p.1) ℓ v + valSymBShrFracSum ownsSnap Γ_symB id ℓ v :=
    fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live v => exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ v) (hsymB v)
  have han_f_nn : ∀ p ∈ Ω.anons.toList, 0 ≤ valShrFracSum ownsSnap id (F_anon p.1) ℓ p.2 + valSymBShrFracSum ownsSnap Γ_symB id ℓ p.2 :=
    fun ⟨_, v⟩ _ => Rat.add_nonneg (valShrFracSum_nonneg ownsSnap id ℓ _ v) (hsymB v)
  have habs_f_nn : ∀ A ∈ Ω.abs, 0 ≤ absEntriesShrFracSum ownsSnap id A.entries (F_abs A.id) ℓ +
      absProjBorrowsShrFracSum krate Γ_symB id ℓ A.entries + absEntriesSymBShrFracSum ownsSnap Γ_symB id A.entries (F_abs A.id) ℓ :=
    fun A _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ownsSnap id ℓ _ _) (hpb_nn A.entries)) (absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ _ _)
  have hloc_nn := osis_rat_sum_nonneg _ _ hloc_f_nn
  have han_nn := osis_rat_sum_nonneg _ _ han_f_nn
  have habs_nn := osis_rat_sum_nonneg _ _ habs_f_nn
  have hcomp_nn : 0 ≤ complSymsShrFracSum krate Γ_symB id ℓ complSyms := by
    unfold complSymsShrFracSum; refine osis_rat_sum_nonneg _ _ fun σ _ => ?_
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id [.erased] ℓ _ _ _) (symBInnerFracSum_nonneg krate id [.erased] ℓ _)
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    have hle1 := osis_mem_le_rat_sum Ω.locals.toList _ (x, .live v) hloc_f_nn ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    dsimp only at hle1; have := hsymB v; unfold stateShrFracSumSym stateShrFracSumPhys; grind
  · intro u v hu
    have hle1 := osis_mem_le_rat_sum Ω.anons.toList _ (u, v) han_f_nn ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    dsimp only at hle1; have := hsymB v; unfold stateShrFracSumSym stateShrFracSumPhys; grind
  · intro A hA
    have hle1 := osis_mem_le_rat_sum Ω.abs _ A habs_f_nn hA
    have := hpb_nn A.entries; have := absEntriesSymBShrFracSum_nonneg ownsSnap Γ_symB id ℓ A.entries (F_abs A.id)
    unfold stateShrFracSumSym stateShrFracSumPhys; grind

private theorem osis_valResFracSum_le_state {ownsSnap : LLBC.Loan → Bool} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} (ℓ : LLBC.Loan) :
    (∀ x v, Ω.getLocal? x = some (.live v) →
      valResFracSum ownsSnap id (F_loc x) ℓ v ≤ stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) ∧
    (∀ u v, Ω.getAnon? u = some v →
      valResFracSum ownsSnap id (F_anon u) ℓ v ≤ stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) ∧
    (∀ A ∈ Ω.abs,
      absEntriesResFracSum ownsSnap id A.entries (F_abs A.id) ℓ ≤
        stateResOnlyFracSum ownsSnap Ω id F_loc F_anon F_abs ℓ) := by
  have hloc_f_nn : ∀ p ∈ Ω.locals.toList, 0 ≤ match p.2 with
      | .dead _ => (0 : Rat) | .live v => valResFracSum ownsSnap id (F_loc p.1) ℓ v :=
    fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live v => exact valResFracSum_nonneg ownsSnap id ℓ _ _
  have han_f_nn : ∀ p ∈ Ω.anons.toList, 0 ≤ valResFracSum ownsSnap id (F_anon p.1) ℓ p.2 :=
    fun ⟨_, _⟩ _ => valResFracSum_nonneg ownsSnap id ℓ _ _
  have habs_f_nn : ∀ A ∈ Ω.abs, 0 ≤ absEntriesResFracSum ownsSnap id A.entries (F_abs A.id) ℓ :=
    fun A _ => absEntriesResFracSum_nonneg ownsSnap id ℓ A.entries (F_abs A.id)
  have hloc_nn := osis_rat_sum_nonneg _ _ hloc_f_nn
  have han_nn := osis_rat_sum_nonneg _ _ han_f_nn
  have habs_nn := osis_rat_sum_nonneg _ _ habs_f_nn
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    have hle1 := osis_mem_le_rat_sum Ω.locals.toList _ (x, .live v) hloc_f_nn ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    dsimp only at hle1; unfold stateResOnlyFracSum; grind
  · intro u v hu
    have hle1 := osis_mem_le_rat_sum Ω.anons.toList _ (u, v) han_f_nn ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    dsimp only at hle1; unfold stateResOnlyFracSum; grind
  · intro A hA
    have hle1 := osis_mem_le_rat_sum Ω.abs _ A habs_f_nn hA
    unfold stateResOnlyFracSum; grind

private theorem osis_loan_shrRes_of_fresh {ℓ : LLBC.Loan} {v : SymVal} (h : v.containsLoan ℓ = false) :
    v.containsLoanShr ℓ = false ∧ v.containsBorrowShrRes ℓ = false :=
  ⟨Bool.eq_false_iff.mpr (fun hc => by have := SymVal.containsLoan_of_containsLoanShr hc; rw [h] at this; cases this),
   Bool.eq_false_iff.mpr (fun hc => by have := SymVal.containsLoan_of_containsBorrowShrRes hc; rw [h] at this; cases this)⟩

private theorem osib_valShrFracSum_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
      valShrFracSum ownsSnap L' (F.renameLoan ℓ_new ℓ_old) ℓ_phys (v.substLoan ℓ_new ℓ_old) =
        valShrFracSum ownsSnap L F ℓ_phys v := by
  intro F v hfr
  induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [osib_substLoan_loan_eq hL_new hL_ne hb.symm]
    by_cases h0 : ℓ = ℓ_old <;> simp [h0, BorShrFracMap.renameLoan, hb.symm]
  | loanShr ℓ snap ih =>
    have h1 := hfr.1; have h2 := hfr.2
    simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
    simp only [SymVal.containsBorrowShrRes] at h2
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [osib_substLoan_loan_eq hL_new hL_ne h1.1.symm]
    split
    · rfl
    · exact ih F.atInner ⟨h1.2, h2⟩
  | box inner ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩
  | borrowMut _ inner ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have h1 := hfr.1; have h2 := hfr.2
    rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
    have hm1 := osib_containsLoanShr_list_false h1
    have hm2 := osib_containsBorrowShrRes_list_false h2
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoanShr ℓ_new = false ∧ g.containsBorrowShrRes ℓ_new = false →
          valShrFracSum ownsSnap L' (F'.renameLoan ℓ_new ℓ_old) ℓ_phys (g.substLoan ℓ_new ℓ_old) = valShrFracSum ownsSnap L F' ℓ_phys g) →
        (∀ g ∈ gs, g.containsLoanShr ℓ_new = false ∧ g.containsBorrowShrRes ℓ_new = false) →
        valShrFracSumList ownsSnap L' (F.renameLoan ℓ_new ℓ_old) ℓ_phys k (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
          valShrFracSumList ownsSnap L F ℓ_phys k gs from this 0 fs ih fun f hf => ⟨hm1 f hf, hm2 f hf⟩
    intro k gs hih hgm; induction gs generalizing k with
    | nil => simp [valShrFracSumList.eq_def]
    | cons g gs ih_g =>
      rw [List.map_cons, valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atIdx k = (F.atIdx k).renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, hih g (.head _) (F.atIdx k) (hgm g (.head _)),
          ih_g (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz))]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp [SymVal.substLoan]

private def osib_symSubstPred (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (f : LLBC.Loan → Rat) : Rat :=
  if ℓ_v == ℓ_new then f ℓ_old else if ℓ_v == ℓ_old then 0 else f ℓ_v

private theorem osib_symSubstPred_zero (ℓ_new ℓ_old ℓ_v : LLBC.Loan) :
    osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun _ => 0) = 0 := by
  by_cases h1 : ℓ_v = ℓ_new <;> by_cases h2 : ℓ_v = ℓ_old <;> simp [osib_symSubstPred, h1, h2]

private theorem osib_symSubstPred_add (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (f g : LLBC.Loan → Rat) :
    osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => f ℓ + g ℓ) =
      osib_symSubstPred ℓ_new ℓ_old ℓ_v f + osib_symSubstPred ℓ_new ℓ_old ℓ_v g := by
  by_cases h1 : ℓ_v = ℓ_new
  · simp [osib_symSubstPred, h1]
  · by_cases h2 : ℓ_v = ℓ_old
    · subst ℓ_v; simp [osib_symSubstPred, h1, Rat.add_zero]
    · simp [osib_symSubstPred, h1, h2]

private theorem osib_symSubstPred_leaf {ℓ_new ℓ_old ℓ_v ℓ : LLBC.Loan} {q : Rat}
    (hne_no : ℓ_new ≠ ℓ_old) (hfr : ℓ ≠ ℓ_new) :
    (if (if ℓ == ℓ_old then ℓ_new else ℓ) == ℓ_v then q else 0) =
      osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ' => if ℓ == ℓ' then q else 0) := by
  unfold osib_symSubstPred
  by_cases hv_new : ℓ_v = ℓ_new
  · subst ℓ_v; by_cases h0 : ℓ = ℓ_old <;> simp [h0, hfr]
  · by_cases hv_old : ℓ_v = ℓ_old
    · subst ℓ_v
      by_cases h0 : ℓ = ℓ_old
      · simp [h0, hne_no, hne_no.symm]
      · simp [h0, hne_no.symm]
    · by_cases h0 : ℓ = ℓ_old <;> simp [h0, hv_new, hv_old, Ne.symm hv_new, Ne.symm hv_old]

private theorem osib_renameLoan_get? {F : BorShrFracMap} {ℓ_new ℓ_old ℓ : LLBC.Loan}
    (hfr : ℓ ≠ ℓ_new) :
    (F.renameLoan ℓ_new ℓ_old).get? [] (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? [] ℓ := by
  by_cases h0 : ℓ = ℓ_old <;> simp [h0, BorShrFracMap.renameLoan, hfr]

private theorem osib_valShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.containsLoanShr ℓ_new = false ∧ v.containsBorrowShrRes ℓ_new = false →
      valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_new ℓ_old) ℓ_v (v.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v) := by
  intro F v hfr; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    have hb := hfr.2; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hb
    rw [valShrFracSum.eq_def]; simp only [SymVal.substLoan, id, osib_renameLoan_get? hb.symm]
    rw [osib_symSubstPred_leaf hne_no hb.symm]; congr 1; funext ℓ'
    rw [valShrFracSum.eq_def]; rfl
  | loanShr ℓ snap ih =>
    have h1 := hfr.1; have h2 := hfr.2
    simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
    simp only [SymVal.containsBorrowShrRes] at h2
    rw [valShrFracSum.eq_def]; simp only [SymVal.substLoan, id, osib_substLoan_loan_eq hL_new hL_ne h1.1.symm]
    split
    · rename_i hos
      rw [show (fun ℓ₁ => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ₁ (.loanShr ℓ snap)) = fun _ => 0 from
        funext fun _ => by rw [valShrFracSum.eq_def]; simp [hos], osib_symSubstPred_zero]
    · rename_i hos
      have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, ih F.atInner ⟨h1.2, h2⟩]; congr 1; funext ℓ'; symm; rw [valShrFracSum.eq_def]; simp [hos]
  | box inner ih =>
    rw [valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
    rw [hrn, ih F.atInner ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩]
    congr 1; funext ℓ'; symm; rw [valShrFracSum.eq_def]
  | borrowMut _ inner ih =>
    rw [valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
    rw [hrn, ih F.atInner ⟨by simpa [SymVal.containsLoanShr] using hfr.1, by simpa [SymVal.containsBorrowShrRes] using hfr.2⟩]
    congr 1; funext ℓ'; symm; rw [valShrFracSum.eq_def]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have h1 := hfr.1; have h2 := hfr.2
    rw [SymVal.containsLoanShr] at h1; rw [SymVal.containsBorrowShrRes] at h2
    have hm1 := osib_containsLoanShr_list_false h1
    have hm2 := osib_containsBorrowShrRes_list_false h2
    rw [valShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoanShr ℓ_new = false ∧ g.containsBorrowShrRes ℓ_new = false →
          valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F'.renameLoan ℓ_new ℓ_old) ℓ_v (g.substLoan ℓ_new ℓ_old) =
            osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F' ℓ g)) →
        (∀ g ∈ gs, g.containsLoanShr ℓ_new = false ∧ g.containsBorrowShrRes ℓ_new = false) →
        valShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_new ℓ_old) ℓ_v k (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k gs) by
      rw [this 0 fs ih fun f hf => ⟨hm1 f hf, hm2 f hf⟩]; congr 1; funext ℓ'; rw [valShrFracSum.eq_def]
    intro k gs hih hgm; induction gs generalizing k with
    | nil => simp only [List.map_nil, valShrFracSumList.eq_def, osib_symSubstPred_zero]
    | cons g gs ih_g =>
      rw [List.map_cons, valShrFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atIdx k = (F.atIdx k).renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, hih g (.head _) (F.atIdx k) (hgm g (.head _)),
          ih_g (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz)),
          ← osib_symSubstPred_add]
      congr 1; funext ℓ'; symm; rw [valShrFracSumList.eq_def]
  | _ =>
    rw [valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [show (fun ℓ => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ _) = fun _ => 0 from
      funext fun ℓ => by rw [valShrFracSum.eq_def]]
    exact (osib_symSubstPred_zero _ _ _).symm

private theorem osib_valResFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_new = false →
      valResFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_new ℓ_old) ℓ_v (v.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ v) := by
  intro F v hfr; induction v using SymVal.ind generalizing F with
  | borrowRes ℓ _ =>
    simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
    rw [valResFracSum.eq_def]; simp only [SymVal.substLoan, id, osib_renameLoan_get? hfr.symm]
    rw [osib_symSubstPred_leaf hne_no hfr.symm]; congr 1; funext ℓ'; rw [valResFracSum.eq_def]; rfl
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [valResFracSum.eq_def]; simp only [SymVal.substLoan, id, osib_substLoan_loan_eq hL_new hL_ne hfr.1.symm]
    split
    · rename_i hos
      rw [show (fun ℓ₁ => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ₁ (.loanShr ℓ snap)) = fun _ => 0 from
        funext fun _ => by rw [valResFracSum.eq_def]; simp [hos], osib_symSubstPred_zero]
    · rename_i hos
      have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, ih F.atInner hfr.2]; congr 1; funext ℓ'; symm; rw [valResFracSum.eq_def]; simp [hos]
  | box inner ih =>
    rw [valResFracSum.eq_def]; simp only [SymVal.substLoan]
    have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
    rw [hrn, ih F.atInner (by simpa [SymVal.containsLoan] using hfr)]
    congr 1; funext ℓ'; symm; rw [valResFracSum.eq_def]
  | borrowMut _ inner ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
    rw [valResFracSum.eq_def]; simp only [SymVal.substLoan]
    have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
    rw [hrn, ih F.atInner hfr.2]; congr 1; funext ℓ'; symm; rw [valResFracSum.eq_def]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr; have hm := osib_containsLoan_list_false hfr
    rw [valResFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoan ℓ_new = false →
          valResFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F'.renameLoan ℓ_new ℓ_old) ℓ_v (g.substLoan ℓ_new ℓ_old) =
            osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F' ℓ g)) →
        (∀ g ∈ gs, g.containsLoan ℓ_new = false) →
        valResFracSumList (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_new ℓ_old) ℓ_v k (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSumList (fun ℓ' => ownsSnap (L ℓ')) id F ℓ k gs) by
      rw [this 0 fs ih hm]; congr 1; funext ℓ'; rw [valResFracSum.eq_def]
    intro k gs hih hgm; induction gs generalizing k with
    | nil => simp only [List.map_nil, valResFracSumList.eq_def, osib_symSubstPred_zero]
    | cons g gs ih_g =>
      rw [List.map_cons, valResFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atIdx k = (F.atIdx k).renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, hih g (.head _) (F.atIdx k) (hgm g (.head _)),
          ih_g (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz)),
          ← osib_symSubstPred_add]
      congr 1; funext ℓ'; symm; rw [valResFracSumList.eq_def]
  | _ =>
    rw [valResFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [show (fun ℓ => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id F ℓ _) = fun _ => 0 from
      funext fun ℓ => by rw [valResFracSum.eq_def]]
    exact (osib_symSubstPred_zero _ _ _).symm

private theorem osib_substLoan_ne_ignored {v : SymVal} {ℓ_new ℓ_old : LLBC.Loan} {t : SymTy}
    (hne : ∀ t₀, v ≠ .ignored t₀) : v.substLoan ℓ_new ℓ_old ≠ .ignored t := by
  cases v <;> simp [SymVal.substLoan]; exact fun h => hne t (congrArg SymVal.ignored h)

private theorem osib_absEntriesShrFracSum_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      absEntriesShrFracSum ownsSnap L' (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
          (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_phys =
        absEntriesShrFracSum ownsSnap L es fs ℓ_phys
  | [], _, _ | _, [], _ => by simp [absEntriesShrFracSum]
  | e :: es, f :: fs, hfr => by
    simp only [List.map_cons, absEntriesShrFracSum_cons]
    rw [osib_absEntriesShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne es fs (fun g hg => hfr g (.tail _ hg))]
    congr 1; have he := hfr e (.head _)
    have hrw : ∀ (v₀ : SymVal) (hne₀ : ∀ t, v₀ ≠ .ignored t) (L₀ : LLBC.Loan → LLBC.Loan) ℓ₀ F_in,
        absEntryFracVal ownsSnap L₀ ℓ_phys (.borrowMut ℓ₀ v₀) (.sub F_in) = valShrFracSum ownsSnap L₀ F_in ℓ_phys v₀ := by
      intro v₀ hne₀ L₀ ℓ₀ F_in; cases v₀ <;> try rfl
      exact absurd rfl (hne₀ _)
    cases e with
    | borrowShr ℓ _ =>
      simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he
      have hlo : L' (if ℓ = ℓ_old then ℓ_new else ℓ) = L ℓ := by
        by_cases h : ℓ = ℓ_old <;> simp [h, hL_new, hL_ne ℓ he.symm]
      cases f with
      | none | sub _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]
      | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, hlo]
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, SymVal.substLoan]
      | sub F_in =>
        by_cases hig : ∃ t, v = .ignored t
        · obtain ⟨t, rfl⟩ := hig; simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, SymVal.substLoan]
        · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
          dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan]
          rw [hrw (v.substLoan ℓ_new ℓ_old) (fun _ => osib_substLoan_ne_ignored hne), hrw v hne]
          exact osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne F_in v (osis_loan_shrRes_of_fresh he.2)
    | loanShr ℓ snap =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      cases f with
      | none | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]
      | sub F_in =>
        dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]
        rw [osib_substLoan_loan_eq hL_new hL_ne he.1.symm]
        split
        · rfl
        · exact osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne F_in snap (osis_loan_shrRes_of_fresh he.2)
    | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]

private theorem osib_absEntriesShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
          (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_v =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ)
  | [], _, _ | _, [], _ => by simp [absEntriesShrFracSum, osib_symSubstPred_zero]
  | e :: es, f :: fs, hfr => by
    simp only [List.map_cons, absEntriesShrFracSum_cons]
    rw [osib_absEntriesShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne es fs (fun g hg => hfr g (.tail _ hg))]
    suffices h : absEntryFracVal (fun ℓ => ownsSnap (L' ℓ)) id ℓ_v (e.substLoan ℓ_new ℓ_old) (f.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntryFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f) by
      rw [h, ← osib_symSubstPred_add]
    have hrw : ∀ (v₀ : SymVal) (hne₀ : ∀ t, v₀ ≠ .ignored t) (o₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) ℓ₀ ℓp F_in,
        absEntryFracVal o₀ L₀ ℓp (.borrowMut ℓ₀ v₀) (.sub F_in) = valShrFracSum o₀ L₀ F_in ℓp v₀ := by
      intro v₀ hne₀ o₀ L₀ ℓ₀ ℓp F_in; cases v₀ <;> try rfl
      exact absurd rfl (hne₀ _)
    have he := hfr e (.head _)
    cases e with
    | borrowShr ℓ _ =>
      simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he
      cases f with
      | none | sub _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, osib_symSubstPred_zero]
      | shr q =>
        dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, id]
        rw [osib_symSubstPred_leaf hne_no he.symm]
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, SymVal.substLoan, osib_symSubstPred_zero]
      | sub F_in =>
        by_cases hig : ∃ t, v = .ignored t
        · obtain ⟨t, rfl⟩ := hig; simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, SymVal.substLoan, osib_symSubstPred_zero]
        · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
          dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan]
          rw [hrw (v.substLoan ℓ_new ℓ_old) (fun _ => osib_substLoan_ne_ignored hne)]
          have hsub := osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne F_in v (osis_loan_shrRes_of_fresh he.2)
          rw [hsub]; congr 1; funext ℓ'; exact (hrw v hne _ _ _ _ _).symm
    | loanShr ℓ snap =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      cases f with
      | none | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, osib_symSubstPred_zero]
      | sub F_in =>
        dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]
        simp only [id, osib_substLoan_loan_eq hL_new hL_ne he.1.symm]
        split
        · exact (osib_symSubstPred_zero ..).symm
        · exact osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne F_in snap (osis_loan_shrRes_of_fresh he.2)
    | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, osib_symSubstPred_zero]

private theorem osib_absEntriesResFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      absEntriesResFracSum (fun ℓ => ownsSnap (L' ℓ)) id (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
          (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_v =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id es fs ℓ)
  | [], _, _ | _, [], _ => by simp [absEntriesResFracSum, osib_symSubstPred_zero]
  | e :: es, f :: fs, hfr => by
    simp only [List.map_cons, absEntriesResFracSum_cons]
    rw [osib_absEntriesResFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne es fs (fun g hg => hfr g (.tail _ hg))]
    suffices h : absEntryResFracVal (fun ℓ => ownsSnap (L' ℓ)) id ℓ_v (e.substLoan ℓ_new ℓ_old) (f.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntryResFracVal (fun ℓ' => ownsSnap (L ℓ')) id ℓ e f) by
      rw [h, ← osib_symSubstPred_add]
    have hrw : ∀ (v₀ : SymVal) (hne₀ : ∀ t, v₀ ≠ .ignored t) (o₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) ℓ₀ ℓp F_in,
        absEntryResFracVal o₀ L₀ ℓp (.borrowMut ℓ₀ v₀) (.sub F_in) = valResFracSum o₀ L₀ F_in ℓp v₀ := by
      intro v₀ hne₀ o₀ L₀ ℓ₀ ℓp F_in; cases v₀ <;> try rfl
      exact absurd rfl (hne₀ _)
    have he := hfr e (.head _)
    cases e with
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal, SymVal.substLoan, osib_symSubstPred_zero]
      | sub F_in =>
        by_cases hig : ∃ t, v = .ignored t
        · obtain ⟨t, rfl⟩ := hig; simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal, SymVal.substLoan, osib_symSubstPred_zero]
        · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
          dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan]
          rw [hrw (v.substLoan ℓ_new ℓ_old) (fun _ => osib_substLoan_ne_ignored hne)]
          have hsub := osib_valResFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne F_in v he.2
          rw [hsub]; congr 1; funext ℓ'; exact (hrw v hne _ _ _ _ _).symm
    | loanShr ℓ snap =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      cases f with
      | none | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal, osib_symSubstPred_zero]
      | sub F_in =>
        dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal]
        simp only [id, osib_substLoan_loan_eq hL_new hL_ne he.1.symm]
        split
        · exact (osib_symSubstPred_zero ..).symm
        · exact osib_valResFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne F_in snap he.2
    | borrowShr _ _ | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal, osib_symSubstPred_zero]

private theorem osib_valShrFracSum_congr (o₁ o₂ : LLBC.Loan → Bool) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {v : SymVal} (ho : ∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ))
    (hl : ∀ ℓ, v.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) :
    ∀ (F : BorShrFracMap) (ℓ_phys : LLBC.Loan),
      valShrFracSum o₁ L₁ F ℓ_phys v = valShrFracSum o₂ L₂ F ℓ_phys v := by
  intro F ℓ_phys; induction v using SymVal.ind generalizing F ℓ_phys with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only; rw [hl ℓ (by simp [SymVal.containsBorrowShrRes])]
  | loanShr ℓ snap ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    simp only [ho ℓ (by simp [SymVal.containsLoanShr])]
    split
    · rfl
    · exact ih (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h])) (fun ℓ' h => hl ℓ' (by simp [SymVal.containsBorrowShrRes, h])) F.atInner ℓ_phys
  | box inner ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    exact ih (fun ℓ h => ho ℓ (by simpa [SymVal.containsLoanShr] using h)) (fun ℓ h => hl ℓ (by simpa [SymVal.containsBorrowShrRes] using h)) F.atInner ℓ_phys
  | borrowMut _ inner ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    exact ih (fun ℓ h => ho ℓ (by simpa [SymVal.containsLoanShr] using h)) (fun ℓ h => hl ℓ (by simpa [SymVal.containsBorrowShrRes] using h)) F.atInner ℓ_phys
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hm1 : ∀ f ∈ fs, ∀ ℓ, f.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ) := fun f hf ℓ h =>
      ho ℓ (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h⟩)
    have hm2 : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ := fun f hf ℓ h =>
      hl ℓ (by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h⟩)
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    suffices ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F' ℓp, valShrFracSum o₁ L₁ F' ℓp g = valShrFracSum o₂ L₂ F' ℓp g) →
        valShrFracSumList o₁ L₁ F ℓ_phys k gs = valShrFracSumList o₂ L₂ F ℓ_phys k gs from
      this 0 fs fun g hg F' ℓp => ih g hg (hm1 g hg) (hm2 g hg) F' ℓp
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ih_g => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k) ℓ_phys, ih_g (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def]

private theorem osib_valSymBShrFracSum_gen (o₁ o₂ : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ : LLBC.Loan)
    (hO : ∀ ℓ, ℓ ≠ ℓ_new → o₁ (L₁ (if ℓ == ℓ_old then ℓ_new else ℓ)) = o₂ (L₂ ℓ))
    (hSB : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      valShrFracSum o₁ L₁ (e.fracMap.renameLoan ℓ_new ℓ_old) ℓ_phys₁ (e.valSym.substLoan ℓ_new ℓ_old) =
        valShrFracSum o₂ L₂ e.fracMap ℓ_phys₂ e.valSym) :
    ∀ v : SymVal, v.containsLoan ℓ_new = false →
      (∀ σ, v.containsSymB σ = true → P_sym σ) →
      valSymBShrFracSum o₁ (Γ_symB.substLoan ℓ_new ℓ_old) L₁ ℓ_phys₁ (v.substLoan ℓ_new ℓ_old) =
        valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys₂ v := by
  intro v hfr hP; induction v using SymVal.ind with
  | symB σ _ =>
    simp only [SymVal.substLoan]; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [SymBValEnv.get?_substLoan]
    cases hget : Γ_symB.get? σ with
    | none => rfl
    | some e => exact hSB σ e (hP σ (by simp [SymVal.containsSymB])) hget
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [hO ℓ hfr.1.symm]
    split
    · rfl
    · exact ih hfr.2 (fun σ hs => hP σ (by simp [SymVal.containsSymB, hs]))
  | box inner ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih (by simpa [SymVal.containsLoan] using hfr) (fun σ hs => hP σ (by simpa [SymVal.containsSymB] using hs))
  | borrowMut _ inner ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih hfr.2 (fun σ hs => hP σ (by simpa [SymVal.containsSymB] using hs))
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr; have hm := osib_containsLoan_list_false hfr
    have hPm : ∀ f ∈ fs, ∀ σ, f.containsSymB σ = true → P_sym σ := fun f hf σ hs =>
      hP σ (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    suffices ∀ gs : List SymVal,
        (∀ g ∈ gs, valSymBShrFracSum o₁ (Γ_symB.substLoan ℓ_new ℓ_old) L₁ ℓ_phys₁ (g.substLoan ℓ_new ℓ_old) =
          valSymBShrFracSum o₂ Γ_symB L₂ ℓ_phys₂ g) →
        valSymBShrFracSumList o₁ (Γ_symB.substLoan ℓ_new ℓ_old) L₁ ℓ_phys₁ (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
          valSymBShrFracSumList o₂ Γ_symB L₂ ℓ_phys₂ gs from
      this fs fun g hg => ih g hg (hm g hg) (hPm g hg)
    intro gs hih; induction gs with
    | nil => simp [valSymBShrFracSumList.eq_def]
    | cons g gs ih_g =>
      rw [List.map_cons, valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [hih g (.head _), ih_g fun z hz => hih z (.tail _ hz)]
  | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp [SymVal.substLoan]

private theorem osib_typedValShrFracSum_id_le_phys (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) (R : List RegionVar) :
    ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy),
      typedValShrFracSum krate id R F ℓ₀ v τ ≤ typedValShrFracSum krate L R F ℓ_phys v τ := by
  have aux : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (F₀ : BorShrFracMap),
      (∀ g ∈ gs, ∀ F' τ', typedValShrFracSum krate id R F' ℓ₀ g τ' ≤ typedValShrFracSum krate L R F' ℓ_phys g τ') →
      typedValShrFracSumList krate id R F₀ ℓ₀ k gs τs ≤ typedValShrFracSumList krate L R F₀ ℓ_phys k gs τs := by
    intro k gs; induction gs generalizing k with
    | nil => intro τs _ _; cases τs <;> rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def] <;> exact Rat.le_refl
    | cons g gs' ihg =>
      intro τs F₀ hg; cases τs with
      | nil => rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; exact Rat.le_refl
      | cons t ts =>
        rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
        have h1 := hg g (.head _) (F₀.atIdx k) t; have h2 := ihg (k + 1) ts F₀ (fun z hz => hg z (.tail _ hz)); grind
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ _ =>
    intro F τ; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | ref ρ _ k =>
      cases k with
      | Mut => exact Rat.le_refl
      | Shared =>
        dsimp only [id]; by_cases hr : R.contains ρ = true <;> simp only [hr, Bool.true_and, Bool.false_and]
        · by_cases h1 : ℓ = ℓ₀
          · subst h1; simp [hL]
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]; split; exact optQpVal_nonneg _; exact Rat.le_refl
        · exact Rat.le_refl
    | _ => exact Rat.le_refl
  | box inner ih =>
    intro F τ; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with | box _ => exact ih _ _ | _ => exact Rat.le_refl
  | tuple fs ih =>
    intro F τ; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | tuple τs => exact aux 0 fs τs F ih
    | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? krate id rs ts cs trs with | none => exact Rat.le_refl | some fTys => exact aux 0 fs fTys F ih
    | _ => exact Rat.le_refl
  | variant tyId vid disc fs ih =>
    intro F τ; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with | none => exact Rat.le_refl | some vTys => exact aux 0 fs vTys F ih
      · exact Rat.le_refl
    | _ => exact Rat.le_refl
  | array _ es ih =>
    intro F τ; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with | array elemTy' _ => exact aux 0 es (List.replicate es.length elemTy') F ih | _ => exact Rat.le_refl
  | slice _ es ih =>
    intro F τ; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | slice elemTy' => exact aux 0 es (List.replicate es.length elemTy') F ih
    | array elemTy' _ => exact aux 0 es (List.replicate es.length elemTy') F ih
    | _ => exact Rat.le_refl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _ _; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; exact Rat.le_refl

private theorem osib_typedValShrFracSum_sym_substLoan (krate : Crate) (R : List RegionVar)
    (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old) :
    ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy),
      v.containsBorrowShrRes ℓ_new = false →
      typedValShrFracSum krate id R (F.renameLoan ℓ_new ℓ_old) ℓ_v (v.substLoan ℓ_new ℓ_old) τ =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => typedValShrFracSum krate id R F ℓ v τ) := by
  have aux : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (F₀ : BorShrFracMap),
      (∀ g ∈ gs, ∀ F' τ', g.containsBorrowShrRes ℓ_new = false →
        typedValShrFracSum krate id R (F'.renameLoan ℓ_new ℓ_old) ℓ_v (g.substLoan ℓ_new ℓ_old) τ' =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => typedValShrFracSum krate id R F' ℓ g τ')) →
      (∀ g ∈ gs, g.containsBorrowShrRes ℓ_new = false) →
      typedValShrFracSumList krate id R (F₀.renameLoan ℓ_new ℓ_old) ℓ_v k (gs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => typedValShrFracSumList krate id R F₀ ℓ k gs τs) := by
    intro k gs; induction gs generalizing k with
    | nil =>
      intro τs F₀ _ _; cases τs <;> simp only [List.map_nil]
      · rw [typedValShrFracSumList.eq_def, show (fun ℓ => typedValShrFracSumList krate id R F₀ ℓ k [] []) = fun _ => 0 from
          funext fun _ => by rw [typedValShrFracSumList.eq_def], osib_symSubstPred_zero]
      · rw [typedValShrFracSumList.eq_def, show (fun ℓ => typedValShrFracSumList krate id R F₀ ℓ k [] (_ :: _)) = fun _ => 0 from
          funext fun _ => by rw [typedValShrFracSumList.eq_def], osib_symSubstPred_zero]
    | cons g gs' ihg =>
      intro τs F₀ hg hgm; cases τs with
      | nil =>
        simp only [List.map_cons]
        rw [typedValShrFracSumList.eq_def, show (fun ℓ => typedValShrFracSumList krate id R F₀ ℓ k (g :: gs') []) = fun _ => 0 from
          funext fun _ => by rw [typedValShrFracSumList.eq_def], osib_symSubstPred_zero]
      | cons t ts =>
        simp only [List.map_cons]
        rw [typedValShrFracSumList.eq_def]; dsimp only
        have hrn : (F₀.renameLoan ℓ_new ℓ_old).atIdx k = (F₀.atIdx k).renameLoan ℓ_new ℓ_old := rfl
        rw [hrn, hg g (.head _) (F₀.atIdx k) t (hgm g (.head _)),
            ihg (k + 1) ts F₀ (fun z hz => hg z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz)),
            ← osib_symSubstPred_add]
        congr 1; funext ℓ; symm; rw [typedValShrFracSumList.eq_def]
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ _ =>
    intro F τ hfr; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hfr
    rw [typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
    cases hst : ovsStripPatterns τ with
    | ref ρ _ k =>
      cases k with
      | Mut =>
        rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.borrowShr ℓ _) τ) = fun _ => 0 from
          funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
      | Shared =>
        dsimp only [id]; by_cases hr : R.contains ρ = true
        · simp only [hr, Bool.true_and, osib_renameLoan_get? hfr.symm, osib_symSubstPred_leaf hne_no hfr.symm]
          congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp only [hst, hr, Bool.true_and, id]
        · simp only [hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.borrowShr ℓ _) τ) = fun _ => 0 from
            funext fun _ => by rw [typedValShrFracSum.eq_def]; simp only [hst, hr, Bool.false_and, Bool.false_eq_true, ↓reduceIte],
            osib_symSubstPred_zero]
    | _ =>
      rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.borrowShr ℓ _) τ) = fun _ => 0 from
        funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
  | box inner ih =>
    intro F τ hfr; rw [typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
    cases hst : ovsStripPatterns τ with
    | box innerTy =>
      dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, ih F.atInner innerTy (by simpa [SymVal.containsBorrowShrRes] using hfr)]
      congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst]
    | _ =>
      rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.box inner) τ) = fun _ => 0 from
        funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
  | tuple fs ih =>
    intro F τ hfr; rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
    rw [typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    cases hst : ovsStripPatterns τ with
    | tuple τs =>
      dsimp only
      rw [aux 0 fs τs F ih hm]; congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst]
    | adt tyId rs ts cs trs =>
      dsimp only
      cases hsf : structFieldSymTys? krate tyId rs ts cs trs with
      | none =>
        rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.tuple fs) τ) = fun _ => 0 from
          funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst, hsf], osib_symSubstPred_zero]
      | some fTys =>
        dsimp only
        rw [aux 0 fs fTys F ih hm]; congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst, hsf]
    | _ =>
      rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.tuple fs) τ) = fun _ => 0 from
        funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
  | variant tyId vid disc fs ih =>
    intro F τ hfr; rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
    rw [typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; by_cases hty : tyId == tyId'
      · simp only [hty, ↓reduceIte]
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none =>
          rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.variant tyId vid disc fs) τ) = fun _ => 0 from
            funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst, hty, hen], osib_symSubstPred_zero]
        | some vTys =>
          dsimp only
          rw [aux 0 fs vTys F ih hm]; congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst, hty, hen]
      · simp only [hty, Bool.false_eq_true, ↓reduceIte]
        rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.variant tyId vid disc fs) τ) = fun _ => 0 from
          funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst, hty], osib_symSubstPred_zero]
    | _ =>
      rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.variant tyId vid disc fs) τ) = fun _ => 0 from
        funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
  | array _ fs ih =>
    intro F τ hfr; rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
    rw [typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan, List.length_map]
    cases hst : ovsStripPatterns τ with
    | array elemTy' _ =>
      dsimp only
      rw [aux 0 fs (List.replicate fs.length elemTy') F ih hm]
      congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst]
    | _ =>
      rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.array _ fs) τ) = fun _ => 0 from
        funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
  | slice _ fs ih =>
    intro F τ hfr; rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
    rw [typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan, List.length_map]
    cases hst : ovsStripPatterns τ with
    | slice elemTy' =>
      dsimp only
      rw [aux 0 fs (List.replicate fs.length elemTy') F ih hm]
      congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst]
    | array elemTy' _ =>
      dsimp only
      rw [aux 0 fs (List.replicate fs.length elemTy') F ih hm]
      congr 1; funext ℓ₁; symm; rw [typedValShrFracSum.eq_def]; simp [hst]
    | _ =>
      rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ (.slice _ fs) τ) = fun _ => 0 from
        funext fun _ => by rw [typedValShrFracSum.eq_def]; simp [hst], osib_symSubstPred_zero]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | symB _ _ | ignored _ =>
    intro F τ _; simp only [SymVal.substLoan]; rw [typedValShrFracSum.eq_def]
    rw [show (fun ℓ₁ => typedValShrFracSum krate id R F ℓ₁ _ τ) = fun _ => 0 from
      funext fun _ => by rw [typedValShrFracSum.eq_def], osib_symSubstPred_zero]

private theorem osib_symBInnerFracSum_sym_substLoan (krate : Crate) (R : List RegionVar)
    (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old) (e : SymBValEntry)
    (h : ∀ v F, e.innerSnap? = some (v, F) → v.containsBorrowShrRes ℓ_new = false) :
    symBInnerFracSum krate id R ℓ_v (e.substLoan ℓ_new ℓ_old) =
      osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => symBInnerFracSum krate id R ℓ e) := by
  cases hsn : e.innerSnap? with
  | none =>
    rw [show symBInnerFracSum krate id R ℓ_v (e.substLoan ℓ_new ℓ_old) = 0 from by
          unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]; simp [hsn],
        show (fun ℓ => symBInnerFracSum krate id R ℓ e) = fun _ => 0 from
          funext fun _ => by unfold symBInnerFracSum; simp [hsn],
        osib_symSubstPred_zero]
  | some p =>
    cases hst : ovsStripPatterns e.origTy with
    | ref _ innerTy rk =>
      cases rk with
      | Mut =>
        rw [show symBInnerFracSum krate id R ℓ_v (e.substLoan ℓ_new ℓ_old) = 0 from by
              unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]; simp [hsn, hst],
            show (fun ℓ => symBInnerFracSum krate id R ℓ e) = fun _ => 0 from
              funext fun _ => by unfold symBInnerFracSum; simp [hsn, hst],
            osib_symSubstPred_zero]
      | Shared =>
        unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
        simp only [hsn, Option.map_some, hst]
        rw [osib_typedValShrFracSum_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no p.1 p.2 innerTy (h p.1 p.2 hsn)]
    | _ =>
      rw [show symBInnerFracSum krate id R ℓ_v (e.substLoan ℓ_new ℓ_old) = 0 from by
            unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]; simp [hsn, hst],
          show (fun ℓ => symBInnerFracSum krate id R ℓ e) = fun _ => 0 from
            funext fun _ => by unfold symBInnerFracSum; simp [hsn, hst],
          osib_symSubstPred_zero]

private theorem osib_valSymBShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) :
    ∀ v : SymVal, v.containsLoan ℓ_new = false → (∀ σ, v.containsSymB σ = true → P_sym σ) →
      valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v (v.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ v) := by
  intro v hfr hP; induction v using SymVal.ind with
  | symB σ _ =>
    simp only [SymVal.substLoan]; rw [valSymBShrFracSum.eq_def]; dsimp only
    rw [SymBValEnv.get?_substLoan]
    cases hget : Γ_symB.get? σ with
    | none =>
      simp only [Option.map_none]
      rw [show (fun ℓ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ (.symB σ _)) = fun _ => 0 from
        funext fun _ => by rw [valSymBShrFracSum.eq_def]; simp [hget], osib_symSubstPred_zero]
    | some e =>
      dsimp only [Option.map_some, SymBValEntry.substLoan]
      rw [osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne e.fracMap e.valSym
        (hfr_sb σ e (hP σ (by simp [SymVal.containsSymB])) hget)]
      congr 1; funext ℓ; symm; rw [valSymBShrFracSum.eq_def]; simp [hget]
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan, id, osib_substLoan_loan_eq hL_new hL_ne hfr.1.symm]
    split
    · rename_i hos
      rw [show (fun ℓ₁ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ₁ (.loanShr ℓ snap)) = fun _ => 0 from
        funext fun _ => by rw [valSymBShrFracSum.eq_def]; simp [hos], osib_symSubstPred_zero]
    · rename_i hos
      rw [ih hfr.2 (fun σ hs => hP σ (by simp [SymVal.containsSymB, hs]))]
      congr 1; funext ℓ'; symm; rw [valSymBShrFracSum.eq_def]; simp [hos]
  | box inner ih =>
    rw [valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [ih (by simpa [SymVal.containsLoan] using hfr) (fun σ hs => hP σ (by simpa [SymVal.containsSymB] using hs))]
    congr 1; funext ℓ'; symm; rw [valSymBShrFracSum.eq_def]
  | borrowMut _ inner ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
    rw [valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [ih hfr.2 (fun σ hs => hP σ (by simpa [SymVal.containsSymB] using hs))]
    congr 1; funext ℓ'; symm; rw [valSymBShrFracSum.eq_def]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr; have hm := osib_containsLoan_list_false hfr
    have hPm : ∀ f ∈ fs, ∀ σ, f.containsSymB σ = true → P_sym σ := fun f hf σ hs =>
      hP σ (by simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
    rw [valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
    suffices ∀ gs : List SymVal,
        (∀ g ∈ gs, valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v (g.substLoan ℓ_new ℓ_old) =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ g)) →
        valSymBShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v (gs.map (SymVal.substLoan ℓ_new ℓ_old)) =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSumList (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ gs) by
      rw [this fs fun g hg => ih g hg (hm g hg) (hPm g hg)]; congr 1; funext ℓ'; rw [valSymBShrFracSum.eq_def]
    intro gs hih; induction gs with
    | nil => simp only [List.map_nil, valSymBShrFracSumList.eq_def, osib_symSubstPred_zero]
    | cons g gs ih_g =>
      rw [List.map_cons, valSymBShrFracSumList.eq_def]; dsimp only
      rw [hih g (.head _), ih_g (fun z hz => hih z (.tail _ hz)), ← osib_symSubstPred_add]
      congr 1; funext ℓ'; symm; rw [valSymBShrFracSumList.eq_def]
  | _ =>
    rw [valSymBShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [show (fun ℓ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ _) = fun _ => 0 from
      funext fun _ => by rw [valSymBShrFracSum.eq_def], osib_symSubstPred_zero]

private theorem osib_absEntriesSymBShrFracSum_gen (o₁ o₂ : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ : LLBC.Loan)
    (hO : ∀ ℓ, ℓ ≠ ℓ_new → o₁ (L₁ (if ℓ == ℓ_old then ℓ_new else ℓ)) = o₂ (L₂ ℓ))
    (hSB : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      valShrFracSum o₁ L₁ (e.fracMap.renameLoan ℓ_new ℓ_old) ℓ_phys₁ (e.valSym.substLoan ℓ_new ℓ_old) =
        valShrFracSum o₂ L₂ e.fracMap ℓ_phys₂ e.valSym) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      (∀ e ∈ es, ∀ σ, e.containsSymB σ = true → P_sym σ) →
      absEntriesSymBShrFracSum o₁ (Γ_symB.substLoan ℓ_new ℓ_old) L₁ (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
          (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_phys₁ =
        absEntriesSymBShrFracSum o₂ Γ_symB L₂ es fs ℓ_phys₂
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs, hfr, hP => by
    simp only [List.map_cons, absEntriesSymBShrFracSum_cons]
    rw [osib_absEntriesSymBShrFracSum_gen o₁ o₂ Γ_symB P_sym ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ hO hSB es fs
      (fun g hg => hfr g (.tail _ hg)) (fun g hg => hP g (.tail _ hg))]
    congr 1; have he := hfr e (.head _); have hPe := hP e (.head _)
    have hrw : ∀ (v₀ : SymVal) (hne₀ : ∀ t, v₀ ≠ .ignored t) (o₀ : LLBC.Loan → Bool) (ΓB₀ : SymBValEnv)
        (L₀ : LLBC.Loan → LLBC.Loan) ℓ₀ ℓp F_in,
        absEntrySymBShrFracVal o₀ ΓB₀ L₀ ℓp (.borrowMut ℓ₀ v₀) (.sub F_in) = valSymBShrFracSum o₀ ΓB₀ L₀ ℓp v₀ := by
      intro v₀ hne₀ o₀ ΓB₀ L₀ ℓ₀ ℓp F_in; cases v₀ <;> try rfl
      exact absurd rfl (hne₀ _)
    cases e with
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan]
      | sub F_in =>
        by_cases hig : ∃ t, v = .ignored t
        · obtain ⟨t, rfl⟩ := hig; simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan]
        · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
          dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan]
          rw [hrw (v.substLoan ℓ_new ℓ_old) (fun _ => osib_substLoan_ne_ignored hne), hrw v hne]
          exact osib_valSymBShrFracSum_gen o₁ o₂ Γ_symB P_sym ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ hO hSB v he.2
            (fun σ hs => hPe σ (by simp [AbsProjEntry.containsSymB, hs]))
    | loanShr ℓ snap =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal]
      have hoo : o₁ (L₁ (if ℓ = ℓ_old then ℓ_new else ℓ)) = o₂ (L₂ ℓ) := by
        by_cases h : ℓ = ℓ_old <;> simpa [h] using hO ℓ he.1.symm
      simp only [hoo]
      split
      · rfl
      · exact osib_valSymBShrFracSum_gen o₁ o₂ Γ_symB P_sym ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ hO hSB snap he.2
          (fun σ hs => hPe σ (by simp [AbsProjEntry.containsSymB, hs]))
    | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal]

private theorem osib_absEntriesSymBShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      (∀ e ∈ es, ∀ σ, e.containsSymB σ = true → P_sym σ) →
      absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id
          (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
          (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_v =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v
          (fun ℓ => absEntriesSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id es fs ℓ)
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesSymBShrFracSum, osib_symSubstPred_zero]
  | e :: es, f :: fs, hfr, hP => by
    simp only [List.map_cons, absEntriesSymBShrFracSum_cons]
    rw [osib_absEntriesSymBShrFracSum_sym_substLoan ownsSnap Γ_symB P_sym ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne hfr_sb es fs
      (fun g hg => hfr g (.tail _ hg)) (fun g hg => hP g (.tail _ hg))]
    suffices h : absEntrySymBShrFracVal (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v
          (e.substLoan ℓ_new ℓ_old) (f.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v
          (fun ℓ => absEntrySymBShrFracVal (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ e f) by
      rw [h, ← osib_symSubstPred_add]
    have hrw : ∀ (v₀ : SymVal) (hne₀ : ∀ t, v₀ ≠ .ignored t) (o₀ : LLBC.Loan → Bool) (ΓB₀ : SymBValEnv)
        (L₀ : LLBC.Loan → LLBC.Loan) ℓ₀ ℓp F_in,
        absEntrySymBShrFracVal o₀ ΓB₀ L₀ ℓp (.borrowMut ℓ₀ v₀) (.sub F_in) = valSymBShrFracSum o₀ ΓB₀ L₀ ℓp v₀ := by
      intro v₀ hne₀ o₀ ΓB₀ L₀ ℓ₀ ℓp F_in; cases v₀ <;> try rfl
      exact absurd rfl (hne₀ _)
    have he := hfr e (.head _); have hPe := hP e (.head _)
    cases e with
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan, osib_symSubstPred_zero]
      | sub F_in =>
        by_cases hig : ∃ t, v = .ignored t
        · obtain ⟨t, rfl⟩ := hig; simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan, osib_symSubstPred_zero]
        · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
          dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan]
          rw [hrw (v.substLoan ℓ_new ℓ_old) (fun _ => osib_substLoan_ne_ignored hne)]
          rw [osib_valSymBShrFracSum_sym_substLoan ownsSnap Γ_symB P_sym ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne hfr_sb v he.2
            (fun σ hs => hPe σ (by simp [AbsProjEntry.containsSymB, hs]))]
          congr 1; funext ℓ'; exact (hrw v hne _ _ _ _ _ _).symm
    | loanShr ℓ snap =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      cases f with
      | none | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, osib_symSubstPred_zero]
      | sub F_in =>
        dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, id]
        simp only [osib_substLoan_loan_eq hL_new hL_ne he.1.symm]
        split
        · exact (osib_symSubstPred_zero ..).symm
        · rw [osib_valSymBShrFracSum_sym_substLoan ownsSnap Γ_symB P_sym ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne hfr_sb snap he.2
            (fun σ hs => hPe σ (by simp [AbsProjEntry.containsSymB, hs]))]
    | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, osib_symSubstPred_zero]

private theorem osib_absProjBorrowsShrFracSum_substLoan (krate : Crate) (Γ_symB : SymBValEnv)
    (P_sym : SymId → Prop) {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e → e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e v_in F_in, P_sym σ → Γ_symB.get? σ = some e → e.innerSnap? = some (v_in, F_in) →
      v_in.containsBorrowShrRes ℓ_new = false)
    (es : List AbsProjEntry) (hP : ∀ σ τ R, AbsProjEntry.projBorrows σ τ R ∈ es → P_sym σ) :
    absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) L' ℓ_phys (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih (fun σ τ R hm => hP σ τ R (.tail _ hm))]; congr 1
    cases e with
    | projBorrows σ τ R =>
      dsimp only [AbsProjEntry.substLoan]; rw [SymBValEnv.get?_substLoan]
      cases hget : Γ_symB.get? σ with
      | none => rfl
      | some entry =>
        have hPs := hP σ τ R (.head _)
        dsimp only [Option.map_some]
        rw [symBInnerFracSum_substLoan krate R ℓ_new ℓ_old ℓ_phys entry hL_new hL_ne
              (fun v_in F_in hsn => hfr_in σ entry v_in F_in hPs hget hsn)]
        dsimp only [SymBValEntry.substLoan]
        rw [typedValShrFracSum_substLoan krate R entry.fracMap ℓ_new ℓ_old ℓ_phys hL_new hL_ne
              entry.valSym entry.origTy (hfr_sb σ entry hPs hget)]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ | symProj _ _ _ _ => rfl

private def osis_projBorrowsEntryVal (krate : Crate) (Γ_symB : SymBValEnv) (ℓ_v : LLBC.Loan) :
    AbsProjEntry → Rat
  | .projBorrows σ _ R =>
    match Γ_symB.get? σ with
    | some entry => typedValShrFracSum krate id R entry.fracMap ℓ_v entry.valSym entry.origTy + symBInnerFracSum krate id R ℓ_v entry
    | none => 0
  | _ => 0

private theorem osib_absProjBorrowsShrFracSum_sym_substLoan (krate : Crate) (Γ_symB : SymBValEnv)
    (P_sym : SymId → Prop) (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e → e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e v_in F_in, P_sym σ → Γ_symB.get? σ = some e → e.innerSnap? = some (v_in, F_in) →
      v_in.containsBorrowShrRes ℓ_new = false)
    (es : List AbsProjEntry) (hP : ∀ σ τ R, AbsProjEntry.projBorrows σ τ R ∈ es → P_sym σ) :
    absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)) =
      osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absProjBorrowsShrFracSum krate Γ_symB id ℓ es) := by
  change ((es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).map (osis_projBorrowsEntryVal krate (Γ_symB.substLoan ℓ_new ℓ_old) ℓ_v)).sum =
    osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => (es.map (osis_projBorrowsEntryVal krate Γ_symB ℓ)).sum)
  induction es with
  | nil => simp [osib_symSubstPred_zero]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hhd : osis_projBorrowsEntryVal krate (Γ_symB.substLoan ℓ_new ℓ_old) ℓ_v (e.substLoan ℓ_new ℓ_old) =
        osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => osis_projBorrowsEntryVal krate Γ_symB ℓ e) := by
      cases e with
      | projBorrows σ τ R =>
        dsimp only [AbsProjEntry.substLoan, osis_projBorrowsEntryVal]; rw [SymBValEnv.get?_substLoan]
        cases hget : Γ_symB.get? σ with
        | none => simp [osib_symSubstPred_zero]
        | some entry =>
          have hPs := hP σ τ R (.head _)
          dsimp only [Option.map_some]
          rw [osib_symBInnerFracSum_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no entry
                (fun v_in F_in hsn => hfr_in σ entry v_in F_in hPs hget hsn)]
          dsimp only [SymBValEntry.substLoan]
          rw [osib_typedValShrFracSum_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no entry.valSym entry.fracMap entry.origTy
                (hfr_sb σ entry hPs hget),
              ← osib_symSubstPred_add]
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
        simp [AbsProjEntry.substLoan, osis_projBorrowsEntryVal, osib_symSubstPred_zero]
    rw [hhd, ih (fun σ τ R hm => hP σ τ R (.tail _ hm)), ← osib_symSubstPred_add]

private theorem osib_valSymBShrFracSum_id_le_phys (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) :
    ∀ v : SymVal, valSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id ℓ₀ v ≤ valSymBShrFracSum o Γ_symB L ℓ_phys v := by
  intro v; induction v using SymVal.ind with
  | symB σ _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    cases Γ_symB.get? σ with | none => exact Rat.le_refl | some e => exact valShrFracSum_id_le_phys o L hL e.fracMap e.valSym
  | loanShr ℓ snap ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only [id]
    split
    · exact Rat.le_refl
    · exact ih
  | box _ ih | borrowMut _ _ ih => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    induction fs with
    | nil => rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; exact Rat.le_refl
    | cons g gs ih_g =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      have h1 := ih g (.head _); have h2 := ih_g (fun z hz => ih z (.tail _ hz)); grind
  | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact Rat.le_refl

private theorem osib_symBInnerFracSum_id_le_phys (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) (R : List RegionVar) (e : SymBValEntry) :
    symBInnerFracSum krate id R ℓ₀ e ≤ symBInnerFracSum krate L R ℓ_phys e := by
  unfold symBInnerFracSum; cases e.innerSnap? <;> try exact Rat.le_refl
  cases ovsStripPatterns e.origTy <;> try exact Rat.le_refl
  rename_i rk; cases rk; exact Rat.le_refl; exact osib_typedValShrFracSum_id_le_phys krate L hL R _ _ _

private theorem osib_absProjBorrows_id_le_phys (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) (es : List AbsProjEntry) :
    absProjBorrowsShrFracSum krate Γ_symB id ℓ₀ es ≤ absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at ih ⊢
    cases e with
    | projBorrows σ _ R =>
      dsimp only; cases Γ_symB.get? σ with
      | none => simp only [Rat.zero_add]; exact ih
      | some entry =>
        have h1 := osib_typedValShrFracSum_id_le_phys krate L hL R entry.valSym entry.fracMap entry.origTy
        have h2 := osib_symBInnerFracSum_id_le_phys krate L hL R entry; grind
    | _ => simp only [Rat.zero_add]; exact ih

private theorem osib_absEntriesSymB_id_le_phys (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) :
    ∀ es fs, absEntriesSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id es fs ℓ₀ ≤ absEntriesSymBShrFracSum o Γ_symB L es fs ℓ_phys
  | [], _ | _, [] => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs => by
    rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons]
    have htl := osib_absEntriesSymB_id_le_phys o Γ_symB L hL es fs
    have hhd : absEntrySymBShrFracVal (fun ℓ => o (L ℓ)) Γ_symB id ℓ₀ e f ≤ absEntrySymBShrFracVal o Γ_symB L ℓ_phys e f := by
      cases e with
      | borrowMut _ v =>
        cases f with
        | none | shr _ => cases v <;> exact Rat.le_refl
        | sub F_in =>
          by_cases hig : ∃ t, v = .ignored t
          · obtain ⟨t, rfl⟩ := hig; exact Rat.le_refl
          · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
            have hrw : ∀ (o₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) ℓ₀' ℓp,
                absEntrySymBShrFracVal o₀ Γ_symB L₀ ℓp (.borrowMut ℓ₀' v) (.sub F_in) = valSymBShrFracSum o₀ Γ_symB L₀ ℓp v := by
              intro o₀ L₀ ℓ₀' ℓp; cases v <;> try rfl
              exact absurd rfl (hne _)
            rw [hrw, hrw]; exact osib_valSymBShrFracSum_id_le_phys o Γ_symB L hL v
      | loanShr _ snap =>
        cases f <;> try exact Rat.le_refl
        dsimp only [absEntrySymBShrFracVal, id]
        split
        · exact Rat.le_refl
        · exact osib_valSymBShrFracSum_id_le_phys o Γ_symB L hL snap
      | _ => cases f <;> exact Rat.le_refl
    grind

/-- `LocalShrLoanLedger` preservation across `Ω.substLoan ℓ_new ℓ_old`, `Γ_symB.substLoan ℓ_new ℓ_old`,
    and `L'`, also tracking the substituted entry snapshot list. -/
theorem LocalShrLoanLedger_substLoan_with_snaps {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e v_in F_in, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.innerSnap? = some (v_in, F_in) →
      v_in.containsLoanShr ℓ_new = false ∧ v_in.containsBorrowShrRes ℓ_new = false)
    (hfr_ledger : ∀ e ∈ ledger.entries, e.snap.containsLoan ℓ_new = false)
    (hfr_ledger_sb : ∀ e ∈ ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false) :
    ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms,
      ledger'.entries.map (·.snap) = ledger.entries.map (fun e => e.snap.substLoan ℓ_new ℓ_old) ∧
      (ledger.inv ⊢@{IProp GF} ledger'.inv) := by
  have hfr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → v.containsLoan ℓ_new = false := fun x v hx =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hfr_an : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  have hP_loc : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ, v.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun x v hx σ hs => Or.inl (Or.inl ⟨x, v, hx, hs⟩)
  have hP_an : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ, v.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun u v hu σ hs => Or.inl (Or.inr (Or.inl ⟨u, v, hu, hs⟩))
  have hP_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries,
      ∀ σ, e.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun A hA e he σ hs => Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩))
  have hP_pb : ∀ A ∈ Ω.abs, ∀ σ τ R,
      AbsProjEntry.projBorrows σ τ R ∈ A.entries → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun A hA σ τ R he => hP_abs A hA _ he σ (by simp [AbsProjEntry.containsSymB])
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  have hO_phys : ∀ ℓ, ℓ ≠ ℓ_new → S.ownsSnapFn (L' (if ℓ == ℓ_old then ℓ_new else ℓ)) = S.ownsSnapFn (L ℓ) :=
    fun ℓ h => congrArg S.ownsSnapFn (osib_substLoan_loan_eq hL_new hL_ne h)
  have hSB_phys : ∀ ℓ_phys σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      valShrFracSum S.ownsSnapFn L' (e.fracMap.renameLoan ℓ_new ℓ_old) ℓ_phys (e.valSym.substLoan ℓ_new ℓ_old) =
        valShrFracSum S.ownsSnapFn L e.fracMap ℓ_phys e.valSym :=
    fun ℓ_phys σ e hP hget =>
      osib_valShrFracSum_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_phys hL_new hL_ne e.fracMap e.valSym (hfr_sb σ e hP hget)
  have hphys_eq : ∀ ℓ_phys,
      stateShrFracSumPhys S.ownsSnapFn env.krate (Ω.substLoan ℓ_new ℓ_old) (Γ_symB.substLoan ℓ_new ℓ_old) L'
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_phys complSyms =
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
    intro ℓ_phys; unfold stateShrFracSumPhys
    simp only [SymState.substLoan]
    rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
    congr 1
    · congr 1
      · congr 1
        · congr 1; refine List.map_congr_left fun ⟨x, s⟩ hm => ?_
          cases s with | dead _ => rfl | live v =>
            have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
            have hv_fr := hfr_loc x v hx
            dsimp only [Function.comp_def, LocalSlot.substLoan]
            rw [osib_valShrFracSum_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_phys hL_new hL_ne (F_loc x) v (osis_loan_shrRes_of_fresh hv_fr),
                osib_valSymBShrFracSum_gen S.ownsSnapFn S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys (hSB_phys ℓ_phys) v hv_fr (hP_loc x v hx)]
        · congr 1; refine List.map_congr_left fun ⟨u, v⟩ hm => ?_
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
          have hv_fr := hfr_an u v hu
          dsimp only [Function.comp_def]
          rw [osib_valShrFracSum_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_phys hL_new hL_ne (F_anon u) v (osis_loan_shrRes_of_fresh hv_fr),
              osib_valSymBShrFracSum_gen S.ownsSnapFn S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys (hSB_phys ℓ_phys) v hv_fr (hP_an u v hu)]
      · congr 1; refine List.map_congr_left fun A hA => ?_
        dsimp only [Function.comp_def, RegionAbs.substLoan]
        rw [osib_absEntriesShrFracSum_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_phys hL_new hL_ne A.entries (F_abs A.id) (hfr_abs A hA),
            osib_absProjBorrowsShrFracSum_substLoan env.krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
              ℓ_new ℓ_old ℓ_phys hL_new hL_ne (fun σ e hP hg => (hfr_sb σ e hP hg).2)
              (fun σ e v_in F_in hP hg hsn => (hfr_in σ e v_in F_in hP hg hsn).2) A.entries (hP_pb A hA),
            osib_absEntriesSymBShrFracSum_gen S.ownsSnapFn S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
              ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys (hSB_phys ℓ_phys) A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA)]
    · exact complSymsShrFracSum_substLoan env.krate Γ_symB ℓ_phys complSyms ℓ_new ℓ_old hL_new hL_ne
        (fun σ hσ e => hfr_sb σ e (Or.inr hσ)) (fun σ hσ e v_in F_in => hfr_in σ e v_in F_in (Or.inr hσ))
  have hshadow_tr : ∀ ℓ_root ℓ_phys, ℓ_root ≠ ℓ_new → L ℓ_root = ℓ_phys →
      RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms →
      RootShrShadowed env.krate S.ownsSnapFn (Ω.substLoan ℓ_new ℓ_old) (Γ_symB.substLoan ℓ_new ℓ_old) L'
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
        (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) ℓ_phys complSyms := by
    intro ℓ_root ℓ_phys hne_root hL_root ⟨⟨hs_loc, hs_an, hs_abs, hs_comp⟩, ⟨hal_shr, hal_res⟩⟩
    let ℓ_root' := if ℓ_root == ℓ_old then ℓ_new else ℓ_root
    have hleaf_to_loan : ∀ {ℓ₀} {v : SymVal}, symValContainsBorrowShrLeaf ℓ₀ v → v.containsLoan ℓ₀ = true := by
      intro ℓ₀ v h; induction h with
      | borrowShr => simp [SymVal.containsLoan]
      | box _ ih => simpa [SymVal.containsLoan] using ih
      | borrowMut _ ih | loanShr _ ih => simp [SymVal.containsLoan, ih]
      | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
        simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
    have hshr_iff : SymStateContainsBorrowShr (Ω.substLoan ℓ_new ℓ_old) ℓ_root' ↔ SymStateContainsBorrowShr Ω ℓ_root := by
      have hinj : ∀ ℓ₀, ℓ₀ ≠ ℓ_new → (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = ℓ_root' → ℓ₀ = ℓ_root := fun ℓ₀ hne₀ heq => by
        by_cases h1 : ℓ₀ = ℓ_old <;> by_cases h2 : ℓ_root = ℓ_old
        · exact h1.trans h2.symm
        · simp [h1, h2, ℓ_root'] at heq; exact absurd heq.symm hne_root
        · simp [h1, h2, ℓ_root'] at heq; exact absurd heq hne₀
        · simpa [h1, h2, ℓ_root'] using heq
      constructor
      · rintro (⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A', hA', e', he', hm'⟩)
        · simp only [SymState.substLoan_getLocal?] at hx
          cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
          rename_i s₀
          cases s₀ with
          | dead _ => cases hx
          | live v₀ =>
            simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx
            subst hx
            obtain ⟨ℓ₀, h0, heq⟩ := osib_substLoan_containsBorrowShrLeaf ℓ_new ℓ_old ℓ_root' v₀ hv'
            have hne0 : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inl ⟨x, v₀, hx₀, hleaf_to_loan h0⟩)
            exact Or.inl ⟨x, v₀, hx₀, (hinj ℓ₀ hne0 heq.symm) ▸ h0⟩
        · simp only [SymState.substLoan_getAnon?] at hu
          cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
          rename_i v₀; injection hu with hEq; subst hEq
          obtain ⟨ℓ₀, h0, heq⟩ := osib_substLoan_containsBorrowShrLeaf ℓ_new ℓ_old ℓ_root' v₀ hv'
          have hne0 : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inl ⟨u, v₀, hu₀, hleaf_to_loan h0⟩))
          exact Or.inr (Or.inl ⟨u, v₀, hu₀, (hinj ℓ₀ hne0 heq.symm) ▸ h0⟩)
        · simp only [SymState.substLoan] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
          simp only [RegionAbs.substLoan, List.mem_map] at he'; obtain ⟨e, he, rfl⟩ := he'
          cases e with
          | borrowShr ℓ₀ ty₀ =>
            dsimp only [AbsProjEntry.substLoan] at hm'
            have hne0 : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
            exact Or.inr (Or.inr ⟨A, hA, .borrowShr ℓ₀ ty₀, he, (hinj ℓ₀ hne0 hm'.symm).symm⟩)
          | borrowMut ℓ₀ v₀ =>
            dsimp only [AbsProjEntry.substLoan] at hm'
            obtain ⟨ℓ₁, h0, heq⟩ := osib_substLoan_containsBorrowShrLeaf ℓ_new ℓ_old ℓ_root' v₀ hm'
            have hne1 : ℓ₁ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan, hleaf_to_loan h0]⟩⟩)))
            exact Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ₀ v₀, he, (hinj ℓ₁ hne1 heq.symm) ▸ h0⟩)
          | loanShr ℓ₀ v₀ =>
            dsimp only [AbsProjEntry.substLoan] at hm'
            obtain ⟨ℓ₁, h0, heq⟩ := osib_substLoan_containsBorrowShrLeaf ℓ_new ℓ_old ℓ_root' v₀ hm'
            have hne1 : ℓ₁ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan, hleaf_to_loan h0]⟩⟩)))
            exact Or.inr (Or.inr ⟨A, hA, .loanShr ℓ₀ v₀, he, (hinj ℓ₁ hne1 heq.symm) ▸ h0⟩)
          | _ => cases hm'
      · intro hs
        rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hm⟩
        · exact Or.inl ⟨x, v.substLoan ℓ_new ℓ_old, by simp [SymState.substLoan_getLocal?, hx, LocalSlot.substLoan],
            osib_containsBorrowShrLeaf_substLoan ℓ_new ℓ_old ℓ_root hv⟩
        · exact Or.inr (Or.inl ⟨u, v.substLoan ℓ_new ℓ_old, by simp [SymState.substLoan_getAnon?, hu],
            osib_containsBorrowShrLeaf_substLoan ℓ_new ℓ_old ℓ_root hv⟩)
        · refine Or.inr (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, e.substLoan ℓ_new ℓ_old, List.mem_map_of_mem he, ?_⟩)
          cases e with
          | borrowShr ℓ' _ => dsimp only at hm; subst hm; rfl
          | borrowMut _ v | loanShr _ v => exact osib_containsBorrowShrLeaf_substLoan ℓ_new ℓ_old ℓ_root hm
          | _ => exact False.elim hm
    have hsb_tr : SymBShrReachableShadowed env.krate S.ownsSnapFn (Ω.substLoan ℓ_new ℓ_old)
        (Γ_symB.substLoan ℓ_new ℓ_old) L' (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
        ℓ_root' ℓ_phys complSyms := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x v' hx; simp only [SymState.substLoan_getLocal?] at hx
        cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
        rename_i s₀
        cases s₀ with
        | dead _ => cases hx
        | live v₀ =>
          simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx
          subst hx
          rw [osib_valSymBShrFracSum_gen S.ownsSnapFn S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
            ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys (hSB_phys ℓ_phys) v₀ (hfr_loc x v₀ hx₀) (hP_loc x v₀ hx₀)]
          exact (hs_loc x v₀ hx₀).imp id hshr_iff.mpr
      · intro u v' hu; simp only [SymState.substLoan_getAnon?] at hu
        cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
        rename_i v₀; injection hu with hEq; subst hEq
        rw [osib_valSymBShrFracSum_gen S.ownsSnapFn S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
          ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys (hSB_phys ℓ_phys) v₀ (hfr_an u v₀ hu₀) (hP_an u v₀ hu₀)]
        exact (hs_an u v₀ hu₀).imp id hshr_iff.mpr
      · intro A' hA'; simp only [SymState.substLoan] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        dsimp only [RegionAbs.substLoan]
        rw [osib_absProjBorrowsShrFracSum_substLoan env.krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
              ℓ_new ℓ_old ℓ_phys hL_new hL_ne (fun σ e hP hg => (hfr_sb σ e hP hg).2)
              (fun σ e v_in F_in hP hg hsn => (hfr_in σ e v_in F_in hP hg hsn).2) A.entries (hP_pb A hA),
            osib_absEntriesSymBShrFracSum_gen S.ownsSnapFn S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
              ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys (hSB_phys ℓ_phys) A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA)]
        exact (hs_abs A hA).imp id hshr_iff.mpr
      · rw [complSymsShrFracSum_substLoan env.krate Γ_symB ℓ_phys complSyms ℓ_new ℓ_old hL_new hL_ne
          (fun σ hσ e => hfr_sb σ e (Or.inr hσ)) (fun σ hσ e v_in F_in => hfr_in σ e v_in F_in (Or.inr hσ))]
        exact hs_comp.imp id hshr_iff.mpr
    refine ⟨hsb_tr, ⟨?_, ?_⟩⟩
    · intro ℓ_v hne_v hL_v
      by_cases hshr : SymStateContainsBorrowShr (Ω.substLoan ℓ_new ℓ_old) ℓ_root'
      · exact Or.inr hshr
      · left; have hns : ¬ SymStateContainsBorrowShr Ω ℓ_root := fun h => hshr (hshr_iff.mpr h)
        by_cases hno : ℓ_new = ℓ_old
        · subst hno
          have hL_eq : L' = L := funext fun ℓ => by by_cases h : ℓ = ℓ_new; subst h; exact hL_new; exact hL_ne ℓ h
          have hne_v' : ℓ_v ≠ ℓ_root := fun h => hne_v (by simp [h])
          have h0 := (hal_shr ℓ_v hne_v' (hL_eq ▸ hL_v)).resolve_right hns
          have hSB_self : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
              valShrFracSum (fun ℓ => S.ownsSnapFn (L' ℓ)) id (e.fracMap.renameLoan ℓ_new ℓ_new) ℓ_v
                  (e.valSym.substLoan ℓ_new ℓ_new) =
                valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id e.fracMap ℓ_v e.valSym := by
            intro _ _ _ _; rw [osis_renameLoan_self, osis_substLoan_val_self, hL_eq]
          unfold stateShrFracSumSym stateShrFracSumPhys at h0 ⊢
          simp only [SymState.substLoan]
          rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
          refine Eq.trans ?_ h0
          congr 1
          · congr 1
            · congr 1
              · congr 1; refine List.map_congr_left fun ⟨x, s⟩ hm => ?_
                cases s with | dead _ => rfl | live v =>
                  have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
                  dsimp only [Function.comp_def, LocalSlot.substLoan]
                  rw [osib_valSymBShrFracSum_gen (fun ℓ => S.ownsSnapFn (L' ℓ)) (fun ℓ => S.ownsSnapFn (L ℓ))
                        Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms) ℓ_new ℓ_new ℓ_v ℓ_v
                        (fun ℓ h => congrArg S.ownsSnapFn (osib_substLoan_loan_eq hL_new hL_ne h))
                        hSB_self v (hfr_loc x v hx) (hP_loc x v hx),
                      osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_loc x v hx) (hfr_loc x v hx), hL_eq]
              · congr 1; refine List.map_congr_left fun ⟨u, v⟩ hm => ?_
                have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
                dsimp only [Function.comp_def]
                rw [osib_valSymBShrFracSum_gen (fun ℓ => S.ownsSnapFn (L' ℓ)) (fun ℓ => S.ownsSnapFn (L ℓ))
                      Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms) ℓ_new ℓ_new ℓ_v ℓ_v
                      (fun ℓ h => congrArg S.ownsSnapFn (osib_substLoan_loan_eq hL_new hL_ne h))
                      hSB_self v (hfr_an u v hu) (hP_an u v hu),
                    osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_an u v hu) (hfr_an u v hu), hL_eq]
            · congr 1; refine List.map_congr_left fun A hA => ?_
              dsimp only [Function.comp_def, RegionAbs.substLoan]
              rw [osib_absProjBorrowsShrFracSum_substLoan env.krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                    ℓ_new ℓ_new ℓ_v rfl (fun _ _ => rfl) (fun σ e hP hg => (hfr_sb σ e hP hg).2)
                    (fun σ e v_in F_in hP hg hsn => (hfr_in σ e v_in F_in hP hg hsn).2) A.entries (hP_pb A hA),
                  osib_absEntriesSymBShrFracSum_gen (fun ℓ => S.ownsSnapFn (L' ℓ)) (fun ℓ => S.ownsSnapFn (L ℓ))
                    Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms) ℓ_new ℓ_new ℓ_v ℓ_v
                    (fun ℓ h => congrArg S.ownsSnapFn (osib_substLoan_loan_eq hL_new hL_ne h))
                    hSB_self A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA),
                  osis_absEntryFrac_substLoan_self, osis_absEntries_substLoan_self ℓ_new A.entries (hfr_abs A hA), hL_eq]
          · exact complSymsShrFracSum_substLoan env.krate Γ_symB ℓ_v complSyms ℓ_new ℓ_new rfl (fun _ _ => rfl)
              (fun σ hσ e => hfr_sb σ e (Or.inr hσ)) (fun σ hσ e v_in F_in => hfr_in σ e v_in F_in (Or.inr hσ))
        · have hzero_sym_at : ∀ ℓ₀, L ℓ₀ = ℓ_phys →
              (∀ x v, Ω.getLocal? x = some (.live v) → valSymBShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) Γ_symB id ℓ₀ v = 0) ∧
              (∀ u v, Ω.getAnon? u = some v → valSymBShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) Γ_symB id ℓ₀ v = 0) ∧
              (∀ A ∈ Ω.abs, absProjBorrowsShrFracSum env.krate Γ_symB id ℓ₀ A.entries = 0 ∧
                absEntriesSymBShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ₀ = 0) ∧
              complSymsShrFracSum env.krate Γ_symB id ℓ₀ complSyms = 0 := by
            intro ℓ₀ hL0
            refine ⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ⟨?_, ?_⟩, ?_⟩
            · have hz := (hs_loc x v hx).resolve_right hns
              have hle := osib_valSymBShrFracSum_id_le_phys S.ownsSnapFn Γ_symB L hL0 v
              have hnn := valSymBShrFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) Γ_symB id ℓ₀ v; grind
            · have hz := (hs_an u v hu).resolve_right hns
              have hle := osib_valSymBShrFracSum_id_le_phys S.ownsSnapFn Γ_symB L hL0 v
              have hnn := valSymBShrFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) Γ_symB id ℓ₀ v; grind
            · have hz := (hs_abs A hA).resolve_right hns
              have hle := osib_absProjBorrows_id_le_phys env.krate Γ_symB L hL0 A.entries
              have hnn1 := osis_absProjBorrowsShrFracSum_nonneg env.krate Γ_symB id ℓ₀ A.entries
              have hnn2 := absEntriesSymBShrFracSum_nonneg S.ownsSnapFn Γ_symB L ℓ_phys A.entries (F_abs A.id); grind
            · have hz := (hs_abs A hA).resolve_right hns
              have hle := osib_absEntriesSymB_id_le_phys S.ownsSnapFn Γ_symB L hL0 A.entries (F_abs A.id)
              have hnn1 := absEntriesSymBShrFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) Γ_symB id ℓ₀ A.entries (F_abs A.id)
              have hnn2 := osis_absProjBorrowsShrFracSum_nonneg env.krate Γ_symB L ℓ_phys A.entries; grind
            · have hz := hs_comp.resolve_right hns; unfold complSymsShrFracSum
              refine osis_rat_sum_eq_zero complSyms _ fun σ hσ => ?_
              cases hget : Γ_symB.get? σ with
              | none => rfl
              | some entry =>
                have hle1 := osib_typedValShrFracSum_id_le_phys env.krate L hL0 [.erased] entry.valSym entry.fracMap entry.origTy
                have hle2 := osib_symBInnerFracSum_id_le_phys env.krate L hL0 [.erased] entry
                have hnn1 := typedValShrFracSum_nonneg env.krate id [.erased] ℓ₀ entry.valSym entry.fracMap entry.origTy
                have hnn2 := symBInnerFracSum_nonneg env.krate id [.erased] ℓ₀ entry
                have hm_le : typedValShrFracSum env.krate L [.erased] entry.fracMap ℓ_phys entry.valSym entry.origTy +
                    symBInnerFracSum env.krate L [.erased] ℓ_phys entry ≤ 0 := by
                  have hsum_nn : ∀ s ∈ complSyms, 0 ≤ match Γ_symB.get? s with
                      | some e => typedValShrFracSum env.krate L [.erased] e.fracMap ℓ_phys e.valSym e.origTy + symBInnerFracSum env.krate L [.erased] ℓ_phys e
                      | none => 0 := fun s _ => by
                    cases Γ_symB.get? s with | none => exact Rat.le_refl | some e => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
                  have hle_sum := osis_mem_le_rat_sum complSyms _ σ hsum_nn hσ
                  rw [hget] at hle_sum
                  change _ ≤ complSymsShrFracSum env.krate Γ_symB L ℓ_phys complSyms at hle_sum
                  rw [hz] at hle_sum; exact hle_sum
                grind
          have hphys0_at : ∀ ℓ₀, ℓ₀ ≠ ℓ_root → L ℓ₀ = ℓ_phys →
              (∀ x v, Ω.getLocal? x = some (.live v) → valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id (F_loc x) ℓ₀ v = 0) ∧
              (∀ u v, Ω.getAnon? u = some v → valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id (F_anon u) ℓ₀ v = 0) ∧
              (∀ A ∈ Ω.abs, absEntriesShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id A.entries (F_abs A.id) ℓ₀ = 0) := by
            intro ℓ₀ hne₀ hL0
            have hz := (hal_shr ℓ₀ hne₀ hL0).resolve_right hns
            have hle := osis_valShrFracSum_le_list (krate := env.krate) (ownsSnap := fun ℓ => S.ownsSnapFn (L ℓ))
              (Ω := Ω) (Γ_symB := Γ_symB) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) (complSyms := complSyms) ℓ₀
            refine ⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_⟩
            · have h1 := hle.1 x v hx; have hnn := valShrFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) id ℓ₀ (F_loc x) v; rw [hz] at h1; grind
            · have h1 := hle.2.1 u v hu; have hnn := valShrFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) id ℓ₀ (F_anon u) v; rw [hz] at h1; grind
            · have h1 := hle.2.2 A hA; have hnn := absEntriesShrFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) id ℓ₀ A.entries (F_abs A.id); rw [hz] at h1; grind
          have hsym_all0 :
              (∀ x v, Ω.getLocal? x = some (.live v) →
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F_loc x) ℓ v) = 0 ∧
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) Γ_symB id ℓ v) = 0) ∧
              (∀ u v, Ω.getAnon? u = some v →
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F_anon u) ℓ v) = 0 ∧
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) Γ_symB id ℓ v) = 0) ∧
              (∀ A ∈ Ω.abs,
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id A.entries (F_abs A.id) ℓ) = 0 ∧
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absProjBorrowsShrFracSum env.krate Γ_symB id ℓ A.entries) = 0 ∧
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesSymBShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) Γ_symB id A.entries (F_abs A.id) ℓ) = 0) ∧
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => complSymsShrFracSum env.krate Γ_symB id ℓ complSyms) = 0 := by
            unfold osib_symSubstPred
            by_cases hv1 : ℓ_v = ℓ_new
            · have hne_o : ℓ_old ≠ ℓ_root := fun h => by subst h; apply hne_v; simp [hv1]
              have hLo : L ℓ_old = ℓ_phys := hL_new.symm.trans (hv1 ▸ hL_v)
              obtain ⟨a1, a2, a3⟩ := hphys0_at ℓ_old hne_o hLo
              obtain ⟨b1, b2, b3, b4⟩ := hzero_sym_at ℓ_old hLo
              simp only [hv1, beq_self_eq_true, ↓reduceIte]
              exact ⟨fun x v hx => ⟨a1 x v hx, b1 x v hx⟩, fun u v hu => ⟨a2 u v hu, b2 u v hu⟩,
                fun A hA => ⟨a3 A hA, (b3 A hA).1, (b3 A hA).2⟩, b4⟩
            · by_cases hv2 : ℓ_v = ℓ_old
              · simp [hv2, Ne.symm hno]
              · have hne_v' : ℓ_v ≠ ℓ_root := fun h => by subst h; apply hne_v; simp [hv2]
                have hLv0 : L ℓ_v = ℓ_phys := (hL_ne ℓ_v hv1).symm.trans hL_v
                obtain ⟨a1, a2, a3⟩ := hphys0_at ℓ_v hne_v' hLv0
                obtain ⟨b1, b2, b3, b4⟩ := hzero_sym_at ℓ_v hLv0
                simp only [beq_false_of_ne hv1, beq_false_of_ne hv2, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun x v hx => ⟨a1 x v hx, b1 x v hx⟩, fun u v hu => ⟨a2 u v hu, b2 u v hu⟩,
                  fun A hA => ⟨a3 A hA, (b3 A hA).1, (b3 A hA).2⟩, b4⟩
          obtain ⟨q1, q2, q3, q4⟩ := hsym_all0
          unfold stateShrFracSumSym stateShrFracSumPhys
          simp only [SymState.substLoan]
          rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
          rw [osis_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by
            cases s with | dead _ => rfl | live v =>
              have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
              have hv_fr := hfr_loc x v hx
              dsimp only [Function.comp_def, LocalSlot.substLoan]
              rw [osib_valShrFracSum_sym_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_loc x) v (osis_loan_shrRes_of_fresh hv_fr),
                  osib_valSymBShrFracSum_sym_substLoan S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                    ℓ_new ℓ_old ℓ_v hno hL_new hL_ne hfr_sb v hv_fr (hP_loc x v hx),
                  (q1 x v hx).1, (q1 x v hx).2, Rat.add_zero])]
          rw [osis_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
            have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
            have hv_fr := hfr_an u v hu
            dsimp only [Function.comp_def]
            rw [osib_valShrFracSum_sym_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_anon u) v (osis_loan_shrRes_of_fresh hv_fr),
                osib_valSymBShrFracSum_sym_substLoan S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_old ℓ_v hno hL_new hL_ne hfr_sb v hv_fr (hP_an u v hu),
                (q2 u v hu).1, (q2 u v hu).2, Rat.add_zero])]
          rw [osis_rat_sum_eq_zero Ω.abs _ (fun A hA => by
            dsimp only [Function.comp_def, RegionAbs.substLoan]
            rw [osib_absEntriesShrFracSum_sym_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_v hno hL_new hL_ne A.entries (F_abs A.id) (hfr_abs A hA),
                osib_absProjBorrowsShrFracSum_sym_substLoan env.krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_old ℓ_v hno (fun σ e hP hg => (hfr_sb σ e hP hg).2)
                  (fun σ e v_in F_in hP hg hsn => (hfr_in σ e v_in F_in hP hg hsn).2) A.entries (hP_pb A hA),
                osib_absEntriesSymBShrFracSum_sym_substLoan S.ownsSnapFn Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_old ℓ_v hno hL_new hL_ne hfr_sb A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA),
                (q3 A hA).1, (q3 A hA).2.1, (q3 A hA).2.2, Rat.add_zero, Rat.add_zero])]
          have hcomp_eq : complSymsShrFracSum env.krate (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v complSyms =
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => complSymsShrFracSum env.krate Γ_symB id ℓ complSyms) := by
            unfold complSymsShrFracSum
            suffices haux : ∀ cs : List SymId, (∀ σ ∈ cs, Ω.containsSymB σ ∨ σ ∈ complSyms) →
                (cs.map fun σ => match (Γ_symB.substLoan ℓ_new ℓ_old).get? σ with
                  | some e => typedValShrFracSum env.krate id [.erased] e.fracMap ℓ_v e.valSym e.origTy + symBInnerFracSum env.krate id [.erased] ℓ_v e
                  | none => 0).sum =
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => (cs.map fun σ => match Γ_symB.get? σ with
                  | some e => typedValShrFracSum env.krate id [.erased] e.fracMap ℓ e.valSym e.origTy + symBInnerFracSum env.krate id [.erased] ℓ e
                  | none => 0).sum) from haux complSyms (fun _ hσ => Or.inr hσ)
            intro cs hcs; induction cs with
            | nil => simp [osib_symSubstPred_zero]
            | cons σ rest ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [ih (fun s hs => hcs s (.tail _ hs)), SymBValEnv.get?_substLoan]
              have hhd :
                  (match (Γ_symB.get? σ).map (SymBValEntry.substLoan ℓ_new ℓ_old) with
                   | some e => typedValShrFracSum env.krate id [.erased] e.fracMap ℓ_v e.valSym e.origTy + symBInnerFracSum env.krate id [.erased] ℓ_v e
                   | none => 0) =
                  osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => match Γ_symB.get? σ with
                   | some e => typedValShrFracSum env.krate id [.erased] e.fracMap ℓ e.valSym e.origTy + symBInnerFracSum env.krate id [.erased] ℓ e
                   | none => 0) := by
                cases hget : Γ_symB.get? σ with
                | none => simp [osib_symSubstPred_zero]
                | some entry =>
                  have hPs := hcs σ (.head _)
                  dsimp only [Option.map_some]
                  rw [osib_symBInnerFracSum_sym_substLoan env.krate [.erased] ℓ_new ℓ_old ℓ_v hno entry
                        (fun v_in F_in hsn => (hfr_in σ entry v_in F_in hPs hget hsn).2)]
                  dsimp only [SymBValEntry.substLoan]
                  rw [osib_typedValShrFracSum_sym_substLoan env.krate [.erased] ℓ_new ℓ_old ℓ_v hno entry.valSym entry.fracMap entry.origTy
                        (hfr_sb σ entry hPs hget).2,
                      ← osib_symSubstPred_add]
              rw [hhd, ← osib_symSubstPred_add]
          rw [hcomp_eq, q4, Rat.add_zero, Rat.add_zero, Rat.add_zero]
    · intro ℓ_v hne_v hL_v
      by_cases hno : ℓ_new = ℓ_old
      · subst hno
        have hL_eq : L' = L := funext fun ℓ => by by_cases h : ℓ = ℓ_new; subst h; exact hL_new; exact hL_ne ℓ h
        have hne_v' : ℓ_v ≠ ℓ_root := fun h => hne_v (by simp [h])
        have h0 := hal_res ℓ_v hne_v' (hL_eq ▸ hL_v)
        unfold stateResOnlyFracSum at h0 ⊢
        simp only [SymState.substLoan]
        rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
        refine Eq.trans ?_ h0
        congr 1
        · congr 1
          · congr 1; refine List.map_congr_left fun ⟨x, s⟩ hm => ?_
            cases s with | dead _ => rfl | live v =>
              have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
              dsimp only [Function.comp_def, LocalSlot.substLoan]
              rw [osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_loc x v hx) (hfr_loc x v hx), hL_eq]
          · congr 1; refine List.map_congr_left fun ⟨u, v⟩ hm => ?_
            have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
            dsimp only [Function.comp_def]
            rw [osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_an u v hu) (hfr_an u v hu), hL_eq]
        · congr 1; refine List.map_congr_left fun A hA => ?_
          dsimp only [Function.comp_def, RegionAbs.substLoan]
          rw [osis_absEntryFrac_substLoan_self, osis_absEntries_substLoan_self ℓ_new A.entries (hfr_abs A hA), hL_eq]
      · unfold stateResOnlyFracSum
        have hres0 : ∀ ℓ₀, ℓ₀ ≠ ℓ_root → L ℓ₀ = ℓ_phys →
            (∀ x v, Ω.getLocal? x = some (.live v) → valResFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id (F_loc x) ℓ₀ v = 0) ∧
            (∀ u v, Ω.getAnon? u = some v → valResFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id (F_anon u) ℓ₀ v = 0) ∧
            (∀ A ∈ Ω.abs, absEntriesResFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id A.entries (F_abs A.id) ℓ₀ = 0) := by
          intro ℓ₀ hne₀ hL0
          have hz := hal_res ℓ₀ hne₀ hL0
          have hle := osis_valResFracSum_le_state (ownsSnap := fun ℓ => S.ownsSnapFn (L ℓ)) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ₀
          refine ⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_⟩
          · have h1 := hle.1 x v hx; have hnn := valResFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) id ℓ₀ (F_loc x) v; rw [hz] at h1; grind
          · have h1 := hle.2.1 u v hu; have hnn := valResFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) id ℓ₀ (F_anon u) v; rw [hz] at h1; grind
          · have h1 := hle.2.2 A hA; have hnn := absEntriesResFracSum_nonneg (fun ℓ => S.ownsSnapFn (L ℓ)) id ℓ₀ A.entries (F_abs A.id); rw [hz] at h1; grind
        have hp : (∀ x v, Ω.getLocal? x = some (.live v) → osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F_loc x) ℓ v) = 0) ∧
            (∀ u v, Ω.getAnon? u = some v → osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F_anon u) ℓ v) = 0) ∧
            (∀ A ∈ Ω.abs, osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesResFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id A.entries (F_abs A.id) ℓ) = 0) := by
          unfold osib_symSubstPred
          by_cases hv1 : ℓ_v = ℓ_new
          · have hne_o : ℓ_old ≠ ℓ_root := fun h => by subst h; apply hne_v; simp [hv1]
            obtain ⟨a1, a2, a3⟩ := hres0 ℓ_old hne_o (hL_new.symm.trans (hv1 ▸ hL_v))
            simp only [hv1, beq_self_eq_true, ↓reduceIte]; exact ⟨a1, a2, a3⟩
          · by_cases hv2 : ℓ_v = ℓ_old
            · simp [hv2, Ne.symm hno]
            · have hne_v' : ℓ_v ≠ ℓ_root := fun h => by subst h; apply hne_v; simp [hv2]
              obtain ⟨a1, a2, a3⟩ := hres0 ℓ_v hne_v' ((hL_ne ℓ_v hv1).symm.trans hL_v)
              simp only [beq_false_of_ne hv1, beq_false_of_ne hv2, Bool.false_eq_true, ↓reduceIte]; exact ⟨a1, a2, a3⟩
        obtain ⟨q1, q2, q3⟩ := hp
        simp only [SymState.substLoan]
        rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
        rw [osis_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by
          cases s with | dead _ => rfl | live v =>
            have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
            dsimp only [Function.comp_def, LocalSlot.substLoan]
            rw [osib_valResFracSum_sym_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_loc x) v (hfr_loc x v hx), q1 x v hx])]
        rw [osis_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
          dsimp only [Function.comp_def]
          rw [osib_valResFracSum_sym_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_anon u) v (hfr_an u v hu), q2 u v hu])]
        rw [osis_rat_sum_eq_zero Ω.abs _ (fun A hA => by
          dsimp only [Function.comp_def, RegionAbs.substLoan]
          rw [osib_absEntriesResFracSum_sym_substLoan S.ownsSnapFn ℓ_new ℓ_old ℓ_v hno hL_new hL_ne A.entries (F_abs A.id) (hfr_abs A hA), q3 A hA])]
        simp [Rat.add_zero]
  let tr : ∀ e ∈ ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
      (Ω.substLoan ℓ_new ℓ_old)
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms := fun e he =>
    have hne_root : e.ℓ_root ≠ ℓ_new := fun h0 => by subst h0; obtain ⟨h, snap₀, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at hfr
    have hL' : L' (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) = e.ℓ_phys := (osib_substLoan_loan_eq hL_new hL_ne hne_root).trans e.hL
    { ℓ_root := if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root, snap := e.snap.substLoan ℓ_new ℓ_old
      τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys
      pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap.renameLoan ℓ_new ℓ_old, ownSnapRel := e.ownSnapRel
      hosted := by obtain ⟨h, snap₀, hr⟩ := e.hosted; exact ⟨osib_holeSubstLoan ℓ_new ℓ_old h, snap₀.substLoan ℓ_new ℓ_old, by simpa [SymVal.substLoan] using osib_hole_read?_substLoan Ω ℓ_new ℓ_old h (.loanShr e.ℓ_root snap₀) hr⟩
      hL := hL', hS := e.hS, hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
      hshadow := hshadow_tr e.ℓ_root e.ℓ_phys hne_root e.hL e.hshadow, unshareWand := e.unshareWand
      ownSnapToFrac := fun L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hS1 v' => by
        let L_mid : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_old then L₁' ℓ_new else L₁' ℓ
        let L_rhs : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then L_mid ℓ_old else L_mid ℓ
        have hsn_fr := hfr_ledger e he
        have hcl_sub : ∀ (w : SymVal) ℓ, w.containsLoan ℓ_new = false → w.containsLoan ℓ = true →
            (w.substLoan ℓ_new ℓ_old).containsLoan (if ℓ == ℓ_old then ℓ_new else ℓ) = true := by
          intro w ℓ hwf hl; induction w using SymVal.ind with
          | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => simp only [SymVal.containsLoan, beq_iff_eq] at hl; subst hl; simp [SymVal.substLoan, SymVal.containsLoan]
          | borrowMut _ _ ih | loanShr _ _ ih =>
            simp only [SymVal.containsLoan, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq] at hwf hl
            exact hl.elim (fun h => by subst h; simp [SymVal.substLoan, SymVal.containsLoan])
              (fun hin => by simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true]; exact Or.inr (ih hwf.2 hin))
          | box _ ih => simpa [SymVal.substLoan, SymVal.containsLoan] using ih (by simpa [SymVal.containsLoan] using hwf) (by simpa [SymVal.containsLoan] using hl)
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            rw [SymVal.containsLoan] at hwf; have hm := osib_containsLoan_list_false hwf
            simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hl; rcases hl with ⟨f, hf, hcf⟩
            simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
            exact ⟨_, ⟨f, hf, rfl⟩, ih f hf (hm f hf) hcf⟩
          | _ => simp [SymVal.containsLoan] at hl
        have hno_old_fn : ℓ_new ≠ ℓ_old → ∀ w : SymVal, (w.substLoan ℓ_new ℓ_old).containsLoan ℓ_old = false := by
          intro hno w; induction w using SymVal.ind with
          | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
            simp only [SymVal.substLoan, SymVal.containsLoan]
            exact if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h]
          | borrowMut ℓ' _ ih | loanShr ℓ' _ ih =>
            simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff]
            exact ⟨if h : ℓ' = ℓ_old then by simp [h, Ne.symm hno] else by simp [h, Ne.symm h], ih⟩
          | box _ ih => simpa [SymVal.substLoan, SymVal.containsLoan] using ih
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan, List.any_eq_false, List.mem_attach]
            intro ⟨g, hg⟩ _; simp only [List.mem_map] at hg; rcases hg with ⟨f, hf, rfl⟩; simp [ih f hf]
          | _ => simp [SymVal.substLoan, SymVal.containsLoan]
        have hown_mid : e.ownSnapRel v' ⊢@{IProp GF} OwnValLoanFrac env L_mid Γ₁' Γ_symB S₁' γt e.F_snap e.snap e.τ_snap v' := by
          refine e.ownSnapToFrac L_mid Γ₁' Γ_symB S₁' ?_ ?_ (fun _ _ => rfl) ?_ v'
          · intro ℓ hl; have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hsn_fr] at hl; cases hl
            have h1 := hL1 (if ℓ == ℓ_old then ℓ_new else ℓ) (hcl_sub e.snap ℓ hsn_fr hl); dsimp only [L_mid]
            exact if h0 : ℓ = ℓ_old then by subst h0; simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans hL_new
              else by simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.trans (hL_ne ℓ hne)
          · intro σ hs; exact hΓ1 σ (by rwa [osib_substLoan_containsSym_iff])
          · intro ℓ ho; have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
            have hne : ℓ ≠ ℓ_new := fun h => by subst h; rw [hsn_fr] at hl; cases hl
            have hs1 := hS1 (if ℓ == ℓ_old then ℓ_new else ℓ) (ho.elim
              (fun h => Or.inl (osib_containsLoanShr_substLoan ℓ_new ℓ_old ℓ e.snap h))
              (fun h => Or.inr (osib_containsBorrowShrRes_substLoan ℓ_new ℓ_old ℓ e.snap h)))
            dsimp only [L_mid]
            exact if h0 : ℓ = ℓ_old then by subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg S.get? hL_new)
              else by simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢; exact hs1.trans (congrArg S.get? (hL_ne ℓ hne))
        refine hown_mid.trans ?_
        refine (OwnValLoanFrac_substLoan_rename_symB env (L := L_mid) (L' := L_rhs) Γ₁' Γ_symB S₁' γt
          e.F_snap e.snap e.τ_snap v' ℓ_new ℓ_old (by dsimp only [L_rhs]; simp)
          (fun ℓ hne => by dsimp only [L_rhs]; simp [beq_false_of_ne hne]) hsn_fr (hfr_ledger_sb e he)).2.trans ?_
        by_cases hno : ℓ_new = ℓ_old
        · subst hno
          have hLr : L_rhs = L₁' := funext fun ℓ => by by_cases h : ℓ = ℓ_new <;> simp [L_rhs, L_mid, h]
          rw [hLr]
          exact (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun σ hs => (hΓB1 σ hs).symm)
            (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).1
        · have hno_old := hno_old_fn hno e.snap
          have hLr_ne_old : ∀ ℓ, ℓ ≠ ℓ_old → L_rhs ℓ = L₁' ℓ := fun ℓ hne_o => by
            by_cases h1 : ℓ = ℓ_new <;> simp [L_rhs, L_mid, h1, hne_o]
          refine (OwnValLoanFrac_congr_ctx env γt ?_ (fun _ _ => rfl) (fun σ hs => (hΓB1 σ hs).symm) ?_ ?_ (fun _ _ => rfl)).1
          · intro ℓ hl; exact hLr_ne_old ℓ (fun h => by subst h; rw [hno_old] at hl; cases hl)
          · intro σ entry' _ hget'
            rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hget'
            rcases hget' with ⟨e₀, _, rfl⟩
            have hfr_o := hno_old_fn hno e₀.valSym
            refine ⟨(fun ℓ hl => hLr_ne_old ℓ (fun h => by
                subst h; dsimp only [SymBValEntry.substLoan] at hl; rw [hfr_o] at hl; cases hl)),
              fun _ _ => rfl,
              fun ℓ ho => by
                have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
                rw [hLr_ne_old ℓ (fun h => by subst h; dsimp only [SymBValEntry.substLoan] at hl; rw [hfr_o] at hl; cases hl)]⟩
          · intro ℓ ho
            have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
            rw [hLr_ne_old ℓ (fun h => by subst h; rw [hno_old] at hl; cases hl)] }
  let entries' := ledger.entries.attach.map fun p => tr p.1 p.2
  have hnodup' : (entries'.map (·.ℓ_root)).Nodup := by
    have hmap : entries'.map (·.ℓ_root) = (ledger.entries.map (·.ℓ_root)).map fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ := by
      dsimp only [entries']; rw [List.map_map, List.map_map]
      have haux : ∀ (l : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
          (hl : ∀ e ∈ l, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
            (Ω.substLoan ℓ_new ℓ_old)
            (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
            (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms)
          (hrt : ∀ e (he : e ∈ l), (hl e he).ℓ_root = if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root),
          (l.attach.map fun p => (hl p.1 p.2).ℓ_root) = l.map fun x => if x.ℓ_root == ℓ_old then ℓ_new else x.ℓ_root := by
        intro l; induction l with | nil => intro _ _; rfl | cons e es ih =>
          intro hl hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hrt e (.head _)]
          exact congrArg _ (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx)))
      exact haux ledger.entries tr (fun _ _ => rfl)
    have hnodup_map : ∀ {α β : Type _} {f : α → β} {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
      intro α β f l hl hinj; induction l with | nil => simp | cons x xs ih =>
        rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; exact hl.1 ((hinj y (.tail _ hy) x (.head _) heq) ▸ hy)
    rw [hmap]; refine hnodup_map ledger.nodupRoot fun a ha b hb heq => ?_
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha; obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    have hnea : ea.ℓ_root ≠ ℓ_new := fun h => by subst h; obtain ⟨_, _, hr⟩ := ea.hosted; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
    have hneb : eb.ℓ_root ≠ ℓ_new := fun h => by subst h; obtain ⟨_, _, hr⟩ := eb.hosted; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
    by_cases h1 : ea.ℓ_root = ℓ_old <;> by_cases h2 : eb.ℓ_root = ℓ_old
    · exact h1.trans h2.symm
    · simp [h1, h2] at heq; exact absurd heq.symm hneb
    · simp [h1, h2] at heq; exact absurd heq hnea
    · simpa [h1, h2] using heq
  let ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
      (Ω.substLoan ℓ_new ℓ_old)
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms :=
    { entries := entries', nodupRoot := hnodup'
      covers := fun ℓ' ⟨h', snap', hr'⟩ => by
        obtain ⟨h, v, hr, _, hw⟩ := osib_hole_read?_substLoan_rev hr'; cases v <;> simp only [SymVal.substLoan] at hw <;> try contradiction
        rename_i ℓ₀ snap₀; have hfr := osib_hole_read?_fresh hfresh hr
        simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
        obtain ⟨e, he, hroot⟩ := ledger.covers ℓ₀ ⟨h, snap₀, hr⟩
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, by dsimp only [tr]; rw [hroot]; exact (SymVal.loanShr.inj hw).1.symm⟩ }
  have hsnaps' : ledger'.entries.map (·.snap) = ledger.entries.map (fun e => e.snap.substLoan ℓ_new ℓ_old) := by
    dsimp only [ledger', entries']
    rw [List.map_map]
    have haux_sn : ∀ (l : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
        (hl : ∀ e ∈ l, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
          (Ω.substLoan ℓ_new ℓ_old)
          (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
          (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms)
        (hsn : ∀ e (he : e ∈ l), (hl e he).snap = e.snap.substLoan ℓ_new ℓ_old),
        (l.attach.map fun p => (hl p.1 p.2).snap) = l.map fun x => x.snap.substLoan ℓ_new ℓ_old := by
      intro l; induction l with | nil => intro _ _; rfl | cons e es ih =>
        intro hl hsn; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hsn e (.head _)]
        exact congrArg _ (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hsn x (.tail _ hx)))
    exact haux_sn ledger.entries tr (fun _ _ => rfl)
  refine ⟨ledger', hsnaps', ?_⟩; unfold LocalShrLoanLedger.inv; dsimp only [ledger', entries']
  have aux_inv : ∀ (l : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
      (hl : ∀ e ∈ l, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms)
      (hrt : ∀ e (he : e ∈ l), (hl e he).retTok = e.retTok),
      ([∗list] e ∈ l, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ l.attach.map fun p => hl p.1 p.2, e.retTok) := by
    intro l hl hrt; induction l with | nil => exact .rfl | cons e es ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]
      · rw [hrt e (.head _)]; iexact He
      · iapply (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx))); iexact Hes
  exact aux_inv ledger.entries tr (fun e he => rfl)

/-- `LocalShrLoanLedger` preservation across `Ω.substLoan ℓ_new ℓ_old`, `Γ_symB.substLoan ℓ_new ℓ_old`,
    and `L'`. -/
theorem LocalShrLoanLedger_substLoan {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e v_in F_in, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.innerSnap? = some (v_in, F_in) →
      v_in.containsLoanShr ℓ_new = false ∧ v_in.containsBorrowShrRes ℓ_new = false)
    (hfr_ledger : ∀ e ∈ ledger.entries, e.snap.containsLoan ℓ_new = false)
    (hfr_ledger_sb : ∀ e ∈ ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false) :
    ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms,
      ledger.inv ⊢@{IProp GF} ledger'.inv :=
  let ⟨ledger', _, hinv⟩ := LocalShrLoanLedger_substLoan_with_snaps ledger ℓ_new ℓ_old hfresh
    hL_new hL_ne hfr_sb hfr_in hfr_ledger hfr_ledger_sb
  ⟨ledger', hinv⟩

/-- `StaticShrLoanReserve` preservation across `Ω.substLoan ℓ_new ℓ_old` and `L'`. -/
theorem StaticShrLoanReserve_substLoan {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) (hno_new : ∀ x ∈ res.entries, x.1.1 ≠ ℓ_new) :
    ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L' γt (Ω.substLoan ℓ_new ℓ_old), res.inv ⊢@{IProp GF} res'.inv :=
  ⟨{ entries := res.entries, nodupLoans := res.nodupLoans
     staticL := fun x hx => (hL_ne x.1.1 (hno_new x hx)).trans (res.staticL x hx)
     covers := fun ℓ symTy hs => res.covers ℓ symTy (by simpa [SymState.substLoan_getStaticLoan?] using hs) }, .rfl⟩

end LedgerAndReserveSubstLoan

/-! ## Section 3: Silent Kernel Sanity Canaries -/
section SubstCanaries
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) (hno_new : ∀ x ∈ res.entries, x.1.1 ≠ ℓ_new) :
    ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L' γt (Ω.substLoan ℓ_new ℓ_old), res.inv ⊢@{IProp GF} res'.inv :=
  StaticShrLoanReserve_substLoan res ℓ_new ℓ_old hL_ne hno_new
end SubstCanaries

end Aeneas.IrisWP
