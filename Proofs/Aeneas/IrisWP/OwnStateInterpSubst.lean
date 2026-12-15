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
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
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
    · have h1 := hnn y (.head _)
      have h2 := ih (fun z hz => hnn z (.tail _ hz)) htl; grind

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
  | mk valSym origTy fracMap noSymB noLoans canMove inner =>
    simp only [SymBValEntry.substLoan, osis_substLoan_val_self, osis_renameLoan_self,
      SymBInnerSnap.substLoan_self ℓ_new inner (osis_substLoan_val_self ℓ_new) (osis_renameLoan_self ℓ_new)]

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
      | none | parked | sub _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]
      | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, hlo]
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | parked | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, SymVal.substLoan]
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
      | none | parked | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal]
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
      | none | parked | sub _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, osib_symSubstPred_zero]
      | shr q =>
        dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, id]
        rw [osib_symSubstPred_leaf hne_no he.symm]
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
      cases f with
      | none | parked | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, SymVal.substLoan, osib_symSubstPred_zero]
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
      | none | parked | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryFracVal, osib_symSubstPred_zero]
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
      | none | parked | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal, SymVal.substLoan, osib_symSubstPred_zero]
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
      | none | parked | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntryResFracVal, osib_symSubstPred_zero]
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

private theorem osis_containsLoanShr_imp_hasLoans {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsLoanShr ℓ = true) : v.hasLoans = true := by
  induction v using SymVal.ind with
  | loanShr _ _ _ => simp [SymVal.hasLoans]
  | borrowMut _ _ ih | box _ ih => simp only [SymVal.containsLoanShr] at h; simpa [SymVal.hasLoans] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hc⟩
    simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hc⟩
  | _ => simp [SymVal.containsLoanShr] at h

private theorem osib_symBInner_shrFracSum_substLoan (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∀ s : SymBInnerSnap, s.containsBorrowShrRes ℓ_new = false →
      (s.substLoan ℓ_new ℓ_old).shrFracSum ownsSnap L' ℓ_phys = s.shrFracSum ownsSnap L ℓ_phys
  | .none, _ => by simp [SymBInnerSnap.substLoan_none, SymBInnerSnap.shrFracSum.eq_def]
  | .shr v_in F_in sub _ hnl _, hfr => by
    rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    have hls : v_in.containsLoanShr ℓ_new = false := Bool.eq_false_iff.mpr fun h => by
      have := osis_containsLoanShr_imp_hasLoans h; rw [hnl] at this; cases this
    rw [osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne F_in v_in ⟨hls, hfr.1⟩,
        osib_symBInner_shrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne sub hfr.2]
  | .fields ss, hfr => by
    have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
    rw [hmap, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    have hrec : ∀ g ∈ ss, g.containsBorrowShrRes ℓ_new = false →
        (g.substLoan ℓ_new ℓ_old).shrFracSum ownsSnap L' ℓ_phys = g.shrFracSum ownsSnap L ℓ_phys :=
      fun g hg =>
        have _hsz : sizeOf g < sizeOf ss := list_mem_sizeOf_lt hg
        osib_symBInner_shrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne g
    suffices ∀ gs : List SymBInnerSnap, (∀ g ∈ gs, g.containsBorrowShrRes ℓ_new = false) →
        (∀ g ∈ gs, g.containsBorrowShrRes ℓ_new = false →
          (g.substLoan ℓ_new ℓ_old).shrFracSum ownsSnap L' ℓ_phys = g.shrFracSum ownsSnap L ℓ_phys) →
        SymBInnerSnap.shrFracSumList ownsSnap L' ℓ_phys (gs.map (SymBInnerSnap.substLoan ℓ_new ℓ_old)) =
          SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys gs from
      this ss hfr_ss hrec
    intro gs hgm hih; induction gs with
    | nil => simp [SymBInnerSnap.shrFracSumList.eq_def]
    | cons g gs ih =>
      rw [List.map_cons, SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [hih g (.head _) (hgm g (.head _)), ih (fun z hz => hgm z (.tail _ hz)) (fun z hz => hih z (.tail _ hz))]
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

private theorem osib_valSymBShrFracSum_gen (o₁ o₂ : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ : LLBC.Loan)
    (hO : ∀ ℓ, ℓ ≠ ℓ_new → o₁ (L₁ (if ℓ == ℓ_old then ℓ_new else ℓ)) = o₂ (L₂ ℓ))
    (hSB : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      valShrFracSum o₁ L₁ (e.fracMap.renameLoan ℓ_new ℓ_old) ℓ_phys₁ (e.valSym.substLoan ℓ_new ℓ_old) =
        valShrFracSum o₂ L₂ e.fracMap ℓ_phys₂ e.valSym)
    (hSB_in : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      (e.inner.substLoan ℓ_new ℓ_old).shrFracSum o₁ L₁ ℓ_phys₁ = e.inner.shrFracSum o₂ L₂ ℓ_phys₂) :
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
    | some e =>
      dsimp only [Option.map_some, SymBValEntry.substLoan]
      rw [hSB σ e (hP σ (by simp [SymVal.containsSymB])) hget,
          hSB_in σ e (hP σ (by simp [SymVal.containsSymB])) hget]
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

mutual
  private theorem osib_symBInnerFracSumCore_sym_substLoan (krate : Crate) (R : List RegionVar)
      (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        snap.containsBorrowShrRes ℓ_new = false →
        symBInnerFracSumCore krate id R ℓ_v (snap.substLoan ℓ_new ℓ_old)
            (v_sym.substLoan ℓ_new ℓ_old) τ =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => symBInnerFracSumCore krate id R ℓ snap v_sym τ)
    | .none, v_sym, τ, _ => by
      simp only [SymBInnerSnap.substLoan_none]
      rw [show symBInnerFracSumCore krate id R ℓ_v .none (v_sym.substLoan ℓ_new ℓ_old) τ = 0 from by
            rw [symBInnerFracSumCore.eq_def],
          show (fun ℓ => symBInnerFracSumCore krate id R ℓ .none v_sym τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def],
          osib_symSubstPred_zero]
    | .shr v_in F_in sub _ _ _, v_sym, τ, hfr => by
      rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hfr
      rw [SymBInnerSnap.substLoan.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases hst : ovsStripPatterns τ with
      | ref _ innerTy rk =>
        cases rk with
        | Mut =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.shr v_in F_in sub _ _ _) v_sym τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
        | Shared =>
          dsimp only
          rw [osib_typedValShrFracSum_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no v_in F_in innerTy hfr.1,
              osib_symBInnerFracSumCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no sub v_in innerTy hfr.2,
              ← osib_symSubstPred_add]
          congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst]
      | _ =>
        rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.shr v_in F_in sub _ _ _) v_sym τ) = fun _ => 0 from
          funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
    | .fields ss, v_sym, τ, hfr => by
      have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
      rw [hmap]
      cases v_sym with
      | box inner =>
        simp only [SymVal.substLoan]; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases hst : ovsStripPatterns τ with
        | box innerTy =>
          dsimp only; cases h1 : ss with
          | nil =>
            simp only [List.map_nil]
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields []) (.box inner) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              simp only [List.map_cons, List.map_nil]
              rw [osib_symBInnerFracSumCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no s inner innerTy
                (hfr_ss s (by subst h2 h1; exact .head _))]
              congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst]
            | cons _ _ =>
              simp only [List.map_cons]
              rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields (s :: _ :: _)) (.box inner) τ) = fun _ => 0 from
                funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
        | _ =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.box inner) τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
      | borrowMut ℓ_m inner =>
        simp only [SymVal.substLoan]; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases hst : ovsStripPatterns τ with
        | ref ρ innerTy rk =>
          cases rk with
          | Shared =>
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.borrowMut ℓ_m inner) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
          | Mut =>
            dsimp only; cases h1 : ss with
            | nil =>
              simp only [List.map_nil]
              rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields []) (.borrowMut ℓ_m inner) τ) = fun _ => 0 from
                funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                simp only [List.map_cons, List.map_nil]
                rw [osib_symBInnerFracSumCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no s inner innerTy
                  (hfr_ss s (by subst h2 h1; exact .head _))]
                congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst]
              | cons _ _ =>
                simp only [List.map_cons]
                rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields (s :: _ :: _)) (.borrowMut ℓ_m inner) τ) = fun _ => 0 from
                  funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
        | _ =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.borrowMut ℓ_m inner) τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
      | tuple fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases hst : ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; simp only [List.length_map]
          cases hlen : (ss.length == fs.length && fs.length == τs.length) with
          | true =>
            simp only [↓reduceIte]
            rw [osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss fs τs hfr_ss]
            congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.tuple fs) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen], osib_symSubstPred_zero]
        | adt tid rs ts cs trs =>
          dsimp only; cases hsf : structFieldSymTys? krate tid rs ts cs trs with
          | none =>
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.tuple fs) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hsf], osib_symSubstPred_zero]
          | some fTys =>
            dsimp only; simp only [List.length_map]
            cases hlen : (ss.length == fs.length && fs.length == fTys.length) with
            | true =>
              simp only [↓reduceIte]
              rw [osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss fs fTys hfr_ss]
              congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst, hsf, hlen]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.tuple fs) τ) = fun _ => 0 from
                funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hsf, hlen], osib_symSubstPred_zero]
        | _ =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.tuple fs) τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
      | variant tyId vid disc fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases hst : ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; simp only [List.length_map]
          cases hty : (tyId == tyId') with
          | true =>
            simp only [↓reduceIte]
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none =>
              rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.variant tyId vid disc fs) τ) = fun _ => 0 from
                funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hty, hen], osib_symSubstPred_zero]
            | some vTys =>
              dsimp only; cases hlen : (ss.length == fs.length && fs.length == vTys.length) with
              | true =>
                simp only [↓reduceIte]
                rw [osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss fs vTys hfr_ss]
                congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst, hty, hen, hlen]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.variant tyId vid disc fs) τ) = fun _ => 0 from
                  funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hty, hen, hlen], osib_symSubstPred_zero]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.variant tyId vid disc fs) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hty], osib_symSubstPred_zero]
        | _ =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.variant tyId vid disc fs) τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
      | array elemTy es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases hst : ovsStripPatterns τ with
        | array elemTy' len =>
          dsimp only; simp only [List.length_map]
          cases hlen : (ss.length == es.length) with
          | true =>
            simp only [↓reduceIte]
            rw [osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss es
              (List.replicate es.length elemTy') hfr_ss]
            congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.array elemTy es) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen], osib_symSubstPred_zero]
        | _ =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.array elemTy es) τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
      | slice elemTy es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]; rw [symBInnerFracSumCore.eq_def]; dsimp only
        cases hst : ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; simp only [List.length_map]
          cases hlen : (ss.length == es.length) with
          | true =>
            simp only [↓reduceIte]
            rw [osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss es
              (List.replicate es.length elemTy') hfr_ss]
            congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.slice elemTy es) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen], osib_symSubstPred_zero]
        | array elemTy' len =>
          dsimp only; simp only [List.length_map]
          cases hlen : (ss.length == es.length) with
          | true =>
            simp only [↓reduceIte]
            rw [osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss es
              (List.replicate es.length elemTy') hfr_ss]
            congr 1; funext ℓ; symm; rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.slice elemTy es) τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst, hlen], osib_symSubstPred_zero]
        | _ =>
          rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) (.slice elemTy es) τ) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumCore.eq_def]; simp [hst], osib_symSubstPred_zero]
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
      | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _
      | sym _ _ | symB _ _ | ignored _ =>
        simp only [SymVal.substLoan]; rw [symBInnerFracSumCore.eq_def]
        rw [show (fun ℓ => symBInnerFracSumCore krate id R ℓ (.fields ss) _ τ) = fun _ => 0 from
              funext fun _ => by rw [symBInnerFracSumCore.eq_def],
            osib_symSubstPred_zero]
  termination_by snap _ _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osib_symBInnerFracSumListCore_sym_substLoan (krate : Crate) (R : List RegionVar)
      (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, s.containsBorrowShrRes ℓ_new = false) →
        symBInnerFracSumListCore krate id R ℓ_v (ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old))
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => symBInnerFracSumListCore krate id R ℓ ss fs τs)
    | [], fs, τs, _ => by
      cases fs <;> cases τs <;> simp only [List.map_nil, List.map_cons] <;>
        (rw [symBInnerFracSumListCore.eq_def,
             show (fun ℓ => symBInnerFracSumListCore krate id R ℓ [] _ _) = fun _ => 0 from
               funext fun _ => by rw [symBInnerFracSumListCore.eq_def],
             osib_symSubstPred_zero])
    | s :: ss, [], τs, _ => by
      simp only [List.map_nil, List.map_cons]
      rw [symBInnerFracSumListCore.eq_def,
          show (fun ℓ => symBInnerFracSumListCore krate id R ℓ (s :: ss) [] τs) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumListCore.eq_def],
          osib_symSubstPred_zero]
    | s :: ss, f :: fs, [], _ => by
      simp only [List.map_cons]
      rw [symBInnerFracSumListCore.eq_def,
          show (fun ℓ => symBInnerFracSumListCore krate id R ℓ (s :: ss) (f :: fs) []) = fun _ => 0 from
            funext fun _ => by rw [symBInnerFracSumListCore.eq_def],
          osib_symSubstPred_zero]
    | s :: ss, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      rw [symBInnerFracSumListCore.eq_def]; dsimp only
      rw [osib_symBInnerFracSumCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no s f t (hfr s (.head _)),
          osib_symBInnerFracSumListCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no ss fs ts
            (fun g hg => hfr g (.tail _ hg)),
          ← osib_symSubstPred_add]
      congr 1; funext ℓ; symm; rw [symBInnerFracSumListCore.eq_def]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem osib_symBInnerFracSum_sym_substLoan (krate : Crate) (R : List RegionVar)
    (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old) (e : SymBValEntry)
    (h : e.inner.containsBorrowShrRes ℓ_new = false) :
    symBInnerFracSum krate id R ℓ_v (e.substLoan ℓ_new ℓ_old) =
      osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => symBInnerFracSum krate id R ℓ e) :=
  osib_symBInnerFracSumCore_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no e.inner e.valSym e.origTy h

mutual
  private theorem osib_symBInner_shrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
      {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ s : SymBInnerSnap, s.containsBorrowShrRes ℓ_new = false →
        (s.substLoan ℓ_new ℓ_old).shrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ℓ_v =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => s.shrFracSum (fun ℓ' => ownsSnap (L ℓ')) id ℓ)
    | .none, _ => by
      simp only [SymBInnerSnap.substLoan_none]
      rw [SymBInnerSnap.shrFracSum.eq_def,
          show (fun ℓ => SymBInnerSnap.none.shrFracSum (fun ℓ' => ownsSnap (L ℓ')) id ℓ) = fun _ => 0 from
            funext fun _ => by rw [SymBInnerSnap.shrFracSum.eq_def],
          osib_symSubstPred_zero]
    | .shr v_in F_in sub _ hnl _, hfr => by
      rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hfr
      have hls : v_in.containsLoanShr ℓ_new = false := Bool.eq_false_iff.mpr fun h => by
        have := osis_containsLoanShr_imp_hasLoans h; rw [hnl] at this; cases this
      rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      rw [osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne F_in v_in ⟨hls, hfr.1⟩,
          osib_symBInner_shrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne sub hfr.2,
          ← osib_symSubstPred_add]
      congr 1; funext ℓ; symm; rw [SymBInnerSnap.shrFracSum.eq_def]
    | .fields ss, hfr => by
      have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
      rw [hmap, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      rw [osib_symBInner_shrFracSumList_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne ss hfr_ss]
      congr 1; funext ℓ; symm; rw [SymBInnerSnap.shrFracSum.eq_def]
  termination_by s => (sizeOf s, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osib_symBInner_shrFracSumList_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
      {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ ss : List SymBInnerSnap, (∀ s ∈ ss, s.containsBorrowShrRes ℓ_new = false) →
        SymBInnerSnap.shrFracSumList (fun ℓ => ownsSnap (L' ℓ)) id ℓ_v (ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old)) =
          osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => SymBInnerSnap.shrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id ℓ ss)
    | [], _ => by
      simp only [List.map_nil]
      rw [SymBInnerSnap.shrFracSumList.eq_def,
          show (fun ℓ => SymBInnerSnap.shrFracSumList (fun ℓ' => ownsSnap (L ℓ')) id ℓ []) = fun _ => 0 from
            funext fun _ => by rw [SymBInnerSnap.shrFracSumList.eq_def],
          osib_symSubstPred_zero]
    | s :: ss, hfr => by
      simp only [List.map_cons]
      rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [osib_symBInner_shrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne s (hfr s (.head _)),
          osib_symBInner_shrFracSumList_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne ss (fun g hg => hfr g (.tail _ hg)),
          ← osib_symSubstPred_add]
      congr 1; funext ℓ; symm; rw [SymBInnerSnap.shrFracSumList.eq_def]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem osib_valSymBShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      (e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) ∧
      e.inner.containsBorrowShrRes ℓ_new = false) :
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
      have hsb_e := hfr_sb σ e (hP σ (by simp [SymVal.containsSymB])) hget
      rw [osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne e.fracMap e.valSym hsb_e.1,
          osib_symBInner_shrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hne_no hL_new hL_ne e.inner hsb_e.2,
          ← osib_symSubstPred_add]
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
        valShrFracSum o₂ L₂ e.fracMap ℓ_phys₂ e.valSym)
    (hSB_in : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      (e.inner.substLoan ℓ_new ℓ_old).shrFracSum o₁ L₁ ℓ_phys₁ = e.inner.shrFracSum o₂ L₂ ℓ_phys₂) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      (∀ e ∈ es, ∀ σ, e.containsSymB σ = true → P_sym σ) →
      absEntriesSymBShrFracSum o₁ (Γ_symB.substLoan ℓ_new ℓ_old) L₁ (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
          (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_phys₁ =
        absEntriesSymBShrFracSum o₂ Γ_symB L₂ es fs ℓ_phys₂
  | [], _, _, _ | _, [], _, _ => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs, hfr, hP => by
    simp only [List.map_cons, absEntriesSymBShrFracSum_cons]
    rw [osib_absEntriesSymBShrFracSum_gen o₁ o₂ Γ_symB P_sym ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ hO hSB hSB_in es fs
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
      | none | parked | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan]
      | sub F_in =>
        by_cases hig : ∃ t, v = .ignored t
        · obtain ⟨t, rfl⟩ := hig; simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan]
        · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
          dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan]
          rw [hrw (v.substLoan ℓ_new ℓ_old) (fun _ => osib_substLoan_ne_ignored hne), hrw v hne]
          exact osib_valSymBShrFracSum_gen o₁ o₂ Γ_symB P_sym ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ hO hSB hSB_in v he.2
            (fun σ hs => hPe σ (by simp [AbsProjEntry.containsSymB, hs]))
    | loanShr ℓ snap =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal]
      have hoo : o₁ (L₁ (if ℓ = ℓ_old then ℓ_new else ℓ)) = o₂ (L₂ ℓ) := by
        by_cases h : ℓ = ℓ_old <;> simpa [h] using hO ℓ he.1.symm
      simp only [hoo]
      split
      · rfl
      · exact osib_valSymBShrFracSum_gen o₁ o₂ Γ_symB P_sym ℓ_new ℓ_old ℓ_phys₁ ℓ_phys₂ hO hSB hSB_in snap he.2
          (fun σ hs => hPe σ (by simp [AbsProjEntry.containsSymB, hs]))
    | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      cases f <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal]

private theorem osib_absEntriesSymBShrFracSum_sym_substLoan (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (P_sym : SymId → Prop)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_old ℓ_v : LLBC.Loan) (hne_no : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      (e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) ∧
      e.inner.containsBorrowShrRes ℓ_new = false) :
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
      | none | parked | shr _ => cases v <;> simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, SymVal.substLoan, osib_symSubstPred_zero]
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
      | none | parked | shr _ => simp [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, absEntrySymBShrFracVal, osib_symSubstPred_zero]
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
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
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
        have hfr_e := hfr_sb σ entry hPs hget
        dsimp only [Option.map_some]
        rw [symBInnerFracSum_substLoan krate R ℓ_new ℓ_old ℓ_phys entry hL_new hL_ne hfr_e.2]
        dsimp only [SymBValEntry.substLoan]
        rw [typedValShrFracSum_substLoan krate R entry.fracMap ℓ_new ℓ_old ℓ_phys hL_new hL_ne
              entry.valSym entry.origTy hfr_e.1]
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
    (hfr_sb : ∀ σ e, P_sym σ → Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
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
          have hfr_e := hfr_sb σ entry hPs hget
          dsimp only [Option.map_some]
          rw [osib_symBInnerFracSum_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no entry hfr_e.2]
          dsimp only [SymBValEntry.substLoan]
          rw [osib_typedValShrFracSum_sym_substLoan krate R ℓ_new ℓ_old ℓ_v hne_no entry.valSym entry.fracMap entry.origTy
                hfr_e.1,
              ← osib_symSubstPred_add]
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
        simp [AbsProjEntry.substLoan, osis_projBorrowsEntryVal, osib_symSubstPred_zero]
    rw [hhd, ih (fun σ τ R hm => hP σ τ R (.tail _ hm)), ← osib_symSubstPred_add]

mutual
  private theorem osib_symBInner_shrFracSum_id_le_phys (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) :
      ∀ s : SymBInnerSnap,
        s.shrFracSum (fun ℓ => ownsSnap (L ℓ)) id ℓ₀ ≤ s.shrFracSum ownsSnap L ℓ_phys
    | .none => by rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; exact Rat.le_refl
    | .shr v_in F_in sub _ _ _ => by
      rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      have h1 := valShrFracSum_id_le_phys ownsSnap L hL F_in v_in
      have h2 := osib_symBInner_shrFracSum_id_le_phys ownsSnap L hL sub
      grind
    | .fields ss => by
      rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      exact osib_symBInner_shrFracSumList_id_le_phys ownsSnap L hL ss
  termination_by s => (sizeOf s, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osib_symBInner_shrFracSumList_id_le_phys (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) :
      ∀ ss : List SymBInnerSnap,
        SymBInnerSnap.shrFracSumList (fun ℓ => ownsSnap (L ℓ)) id ℓ₀ ss ≤
          SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss
    | [] => by rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; exact Rat.le_refl
    | s :: ss => by
      rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      have h1 := osib_symBInner_shrFracSum_id_le_phys ownsSnap L hL s
      have h2 := osib_symBInner_shrFracSumList_id_le_phys ownsSnap L hL ss
      grind
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem osib_valSymBShrFracSum_id_le_phys (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) :
    ∀ v : SymVal, valSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id ℓ₀ v ≤ valSymBShrFracSum o Γ_symB L ℓ_phys v := by
  intro v; induction v using SymVal.ind with
  | symB σ _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    cases Γ_symB.get? σ with
    | none => exact Rat.le_refl
    | some e =>
      have h1 := valShrFracSum_id_le_phys o L hL e.fracMap e.valSym
      have h2 := osib_symBInner_shrFracSum_id_le_phys o L hL e.inner
      grind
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

mutual
  private theorem osib_symBInnerFracSumCore_id_le_phys (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) (R : List RegionVar) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        symBInnerFracSumCore krate id R ℓ₀ snap v_sym τ ≤
          symBInnerFracSumCore krate L R ℓ_phys snap v_sym τ
    | .none, _, _ => by rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; exact Rat.le_refl
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy rk =>
        cases rk with
        | Mut => exact Rat.le_refl
        | Shared =>
          dsimp only
          have h1 := osib_typedValShrFracSum_id_le_phys krate L hL R v_in F_in innerTy
          have h2 := osib_symBInnerFracSumCore_id_le_phys krate L hL R sub v_in innerTy
          grind
      | _ => exact Rat.le_refl
    | .fields ss, v_sym, τ => by
      rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases v_sym with
      | box inner =>
        cases ovsStripPatterns τ with
        | box innerTy =>
          dsimp only
          cases h1 : ss with
          | nil => exact Rat.le_refl
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              exact osib_symBInnerFracSumCore_id_le_phys krate L hL R s inner innerTy
            | cons _ _ => exact Rat.le_refl
        | _ => exact Rat.le_refl
      | borrowMut _ inner =>
        cases ovsStripPatterns τ with
        | ref _ innerTy rk =>
          cases rk with
          | Shared => exact Rat.le_refl
          | Mut =>
            dsimp only
            cases h1 : ss with
            | nil => exact Rat.le_refl
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                exact osib_symBInnerFracSumCore_id_le_phys krate L hL R s inner innerTy
              | cons _ _ => exact Rat.le_refl
        | _ => exact Rat.le_refl
      | tuple fs =>
        cases ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; split
          · exact osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss fs τs
          · exact Rat.le_refl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
          | none => exact Rat.le_refl
          | some fTys =>
            dsimp only; split
            · exact osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss fs fTys
            · exact Rat.le_refl
        | _ => exact Rat.le_refl
      | variant tyId vid disc fs =>
        cases ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => exact Rat.le_refl
            | some vTys =>
              dsimp only; split
              · exact osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss fs vTys
              · exact Rat.le_refl
          · exact Rat.le_refl
        | _ => exact Rat.le_refl
      | array _ es =>
        cases ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; split
          · exact osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss es _
          · exact Rat.le_refl
        | _ => exact Rat.le_refl
      | slice _ es =>
        cases ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; split
          · exact osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss es _
          · exact Rat.le_refl
        | array elemTy' _ =>
          dsimp only; split
          · exact osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss es _
          · exact Rat.le_refl
        | _ => exact Rat.le_refl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
      | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _
      | sym _ _ | symB _ _ | ignored _ =>
        try (cases ovsStripPatterns τ <;> (try dsimp only) <;> exact Rat.le_refl)
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osib_symBInnerFracSumListCore_id_le_phys (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) (R : List RegionVar) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        symBInnerFracSumListCore krate id R ℓ₀ ss fs τs ≤
          symBInnerFracSumListCore krate L R ℓ_phys ss fs τs
    | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; exact Rat.le_refl
    | s :: ss, f :: fs, t :: ts => by
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
      have h1 := osib_symBInnerFracSumCore_id_le_phys krate L hL R s f t
      have h2 := osib_symBInnerFracSumListCore_id_le_phys krate L hL R ss fs ts
      grind
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem osib_symBInnerFracSum_id_le_phys (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    {ℓ₀ ℓ_phys : LLBC.Loan} (hL : L ℓ₀ = ℓ_phys) (R : List RegionVar) (e : SymBValEntry) :
    symBInnerFracSum krate id R ℓ₀ e ≤ symBInnerFracSum krate L R ℓ_phys e :=
  osib_symBInnerFracSumCore_id_le_phys krate L hL R e.inner e.valSym e.origTy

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
        | none | parked | shr _ => cases v <;> exact Rat.le_refl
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

/-- Exported `stateShrFracSumPhys` conservation across `substLoan ℓ_new ℓ_old` (`[P1-Subst-2.6]`). -/
theorem os_stateShrFracSumPhys_substLoan (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false) (ℓ_phys : LLBC.Loan) :
    stateShrFracSumPhys ownsSnap krate (Ω.substLoan ℓ_new ℓ_old) (Γ_symB.substLoan ℓ_new ℓ_old) L'
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ℓ_phys complSyms =
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  have hfr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → v.containsLoan ℓ_new = false := fun x v hx =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hfr_an : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  have hP_loc : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ σ, v.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun x v hx σ hs => Or.inl (Or.inl ⟨x, v, hx, hs⟩)
  have hP_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun u v hu σ hs => Or.inl (Or.inr (Or.inl ⟨u, v, hu, hs⟩))
  have hP_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun A hA e he σ hs => Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩))
  have hP_pb : ∀ A ∈ Ω.abs, ∀ σ τ R, AbsProjEntry.projBorrows σ τ R ∈ A.entries → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun A hA σ τ R he => hP_abs A hA _ he σ (by simp [AbsProjEntry.containsSymB])
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  have hO_phys : ∀ ℓ, ℓ ≠ ℓ_new → ownsSnap (L' (if ℓ == ℓ_old then ℓ_new else ℓ)) = ownsSnap (L ℓ) :=
    fun ℓ h => congrArg ownsSnap (osib_substLoan_loan_eq hL_new hL_ne h)
  have hSB_phys : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      valShrFracSum ownsSnap L' (e.fracMap.renameLoan ℓ_new ℓ_old) ℓ_phys (e.valSym.substLoan ℓ_new ℓ_old) =
        valShrFracSum ownsSnap L e.fracMap ℓ_phys e.valSym :=
    fun σ e hP hget =>
      osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne e.fracMap e.valSym (hfr_sb σ e hP hget)
  have hSB_in_phys : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      (e.inner.substLoan ℓ_new ℓ_old).shrFracSum ownsSnap L' ℓ_phys = e.inner.shrFracSum ownsSnap L ℓ_phys :=
    fun σ e hP hget =>
      osib_symBInner_shrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne e.inner (hfr_in σ e hP hget).2
  unfold stateShrFracSumPhys; simp only [SymState.substLoan]
  rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
  congr 1
  · congr 1
    · congr 1
      · congr 1; refine List.map_congr_left fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
          dsimp only [Function.comp_def, LocalSlot.substLoan]
          rw [osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne (F_loc x) v (osis_loan_shrRes_of_fresh (hfr_loc x v hx)),
              osib_valSymBShrFracSum_gen ownsSnap ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys hSB_phys hSB_in_phys v (hfr_loc x v hx) (hP_loc x v hx)]
      · congr 1; refine List.map_congr_left fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        dsimp only [Function.comp_def]
        rw [osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne (F_anon u) v (osis_loan_shrRes_of_fresh (hfr_an u v hu)),
            osib_valSymBShrFracSum_gen ownsSnap ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
              ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys hSB_phys hSB_in_phys v (hfr_an u v hu) (hP_an u v hu)]
    · congr 1; refine List.map_congr_left fun A hA => ?_
      dsimp only [Function.comp_def, RegionAbs.substLoan]
      rw [osib_absEntriesShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne A.entries (F_abs A.id) (hfr_abs A hA),
          osib_absProjBorrowsShrFracSum_substLoan krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
            ℓ_new ℓ_old ℓ_phys hL_new hL_ne (fun σ e hP hg => ⟨(hfr_sb σ e hP hg).2, (hfr_in σ e hP hg).2⟩)
            A.entries (hP_pb A hA),
          osib_absEntriesSymBShrFracSum_gen ownsSnap ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
            ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys hSB_phys hSB_in_phys A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA)]
  · exact complSymsShrFracSum_substLoan krate Γ_symB ℓ_phys complSyms ℓ_new ℓ_old hL_new hL_ne
      (fun σ hσ e hg => ⟨(hfr_sb σ e (Or.inr hσ) hg).2, (hfr_in σ e (Or.inr hσ) hg).2⟩)

/-- Exported `RootShrShadowed` transport across `substLoan ℓ_new ℓ_old` (`[P1-Subst-2.6]`). -/
theorem os_rootShrShadowed_substLoan (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv} {Ω : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (ℓ_root ℓ_phys : LLBC.Loan) (hne_root : ℓ_root ≠ ℓ_new) (hL_root : L ℓ_root = ℓ_phys)
    (hsh : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap (Ω.substLoan ℓ_new ℓ_old) (Γ_symB.substLoan ℓ_new ℓ_old) L'
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
      (if ℓ_root == ℓ_old then ℓ_new else ℓ_root) ℓ_phys complSyms := by
  have hfr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → v.containsLoan ℓ_new = false := fun x v hx =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hfr_an : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  have hP_loc : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ σ, v.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun x v hx σ hs => Or.inl (Or.inl ⟨x, v, hx, hs⟩)
  have hP_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun u v hu σ hs => Or.inl (Or.inr (Or.inl ⟨u, v, hu, hs⟩))
  have hP_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSymB σ = true → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun A hA e he σ hs => Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩))
  have hP_pb : ∀ A ∈ Ω.abs, ∀ σ τ R, AbsProjEntry.projBorrows σ τ R ∈ A.entries → Ω.containsSymB σ ∨ σ ∈ complSyms :=
    fun A hA σ τ R he => hP_abs A hA _ he σ (by simp [AbsProjEntry.containsSymB])
  have hperm_loc := cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)
  have hperm_an := cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)
  have hO_phys : ∀ ℓ, ℓ ≠ ℓ_new → ownsSnap (L' (if ℓ == ℓ_old then ℓ_new else ℓ)) = ownsSnap (L ℓ) :=
    fun ℓ h => congrArg ownsSnap (osib_substLoan_loan_eq hL_new hL_ne h)
  have hSB_phys : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      valShrFracSum ownsSnap L' (e.fracMap.renameLoan ℓ_new ℓ_old) ℓ_phys (e.valSym.substLoan ℓ_new ℓ_old) =
        valShrFracSum ownsSnap L e.fracMap ℓ_phys e.valSym :=
    fun σ e hP hget =>
      osib_valShrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne e.fracMap e.valSym (hfr_sb σ e hP hget)
  have hSB_in_phys : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      (e.inner.substLoan ℓ_new ℓ_old).shrFracSum ownsSnap L' ℓ_phys = e.inner.shrFracSum ownsSnap L ℓ_phys :=
    fun σ e hP hget =>
      osib_symBInner_shrFracSum_substLoan ownsSnap ℓ_new ℓ_old ℓ_phys hL_new hL_ne e.inner (hfr_in σ e hP hget).2
  rcases hsh with ⟨⟨hs_loc, hs_an, hs_abs, hs_comp⟩, ⟨hal_shr, hal_res⟩⟩
  let ℓ_root' := if ℓ_root == ℓ_old then ℓ_new else ℓ_root
  have hleaf_to_loan : ∀ {ℓ₀} {v : SymVal}, symValContainsBorrowShrLeaf ℓ₀ v → v.containsLoan ℓ₀ = true := by
    intro ℓ₀ v h; induction h with
    | borrowShr => simp [SymVal.containsLoan] | box _ ih => simpa [SymVal.containsLoan] using ih
    | borrowMut _ ih | loanShr _ ih => simp [SymVal.containsLoan, ih]
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
  have habs_tr : ∀ {head head' : AbsProjEntry → Prop} {ℓ₀ : LLBC.Loan},
      (∀ e : AbsProjEntry, head e → head' (e.substLoan ℓ_new ℓ_old)) →
      AbsHeadShadowsBorrowShr Ω head ℓ₀ →
        AbsHeadShadowsBorrowShr (Ω.substLoan ℓ_new ℓ_old) head' (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
    intro head head' ℓ₀ hhd h; induction h with
    | @direct B e_act e_bor ℓ_d hB he_act hact he_bor hm =>
      refine .direct (List.mem_map_of_mem hB) (List.mem_map_of_mem he_act) (hhd _ hact) (List.mem_map_of_mem he_bor) ?_
      cases e_bor with
      | borrowShr _ _ => dsimp only [AbsEntryContainsBorrowShr] at hm; subst hm; rfl
      | borrowMut _ _ | loanShr _ _ => exact osib_containsBorrowShrLeaf_substLoan ℓ_new ℓ_old _ hm
      | _ => exact False.elim hm
    | @step B ℓ_mid snap e_bor ℓ_d hB hls he_bor hm _ ih =>
      have hls' : .loanShr (if ℓ_mid == ℓ_old then ℓ_new else ℓ_mid) (snap.substLoan ℓ_new ℓ_old) ∈
          (B.substLoan ℓ_new ℓ_old).entries := by
        change AbsProjEntry.substLoan ℓ_new ℓ_old (.loanShr ℓ_mid snap) ∈ B.entries.map (AbsProjEntry.substLoan ℓ_new ℓ_old)
        exact List.mem_map_of_mem hls
      refine .step (List.mem_map_of_mem hB) hls' (List.mem_map_of_mem he_bor) ?_ ih
      cases e_bor with
      | borrowShr _ _ => dsimp only [AbsEntryContainsBorrowShr] at hm; subst hm; rfl
      | borrowMut _ _ | loanShr _ _ => exact osib_containsBorrowShrLeaf_substLoan ℓ_new ℓ_old _ hm
      | _ => exact False.elim hm
  have hproj_tr : AbsProjShadowsBorrowShr Ω ℓ_root → AbsProjShadowsBorrowShr (Ω.substLoan ℓ_new ℓ_old) ℓ_root' :=
    habs_tr fun e he => by cases e <;> dsimp only [AbsProjEntry.substLoan] at he ⊢ <;> try contradiction; exact trivial
  have hloan_tr : ∀ ℓ₀, AbsLoanShrShadowsBorrowShr Ω ℓ₀ ℓ_root →
      AbsLoanShrShadowsBorrowShr (Ω.substLoan ℓ_new ℓ_old) (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) ℓ_root' :=
    fun ℓ₀ => habs_tr fun e he => by
      cases e <;> dsimp only [AbsProjEntry.substLoan] at he ⊢ <;> try contradiction
      rw [he]
  have hsb_tr : SymBShrReachableShadowed krate ownsSnap (Ω.substLoan ℓ_new ℓ_old)
      (Γ_symB.substLoan ℓ_new ℓ_old) L' (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
      ℓ_root' ℓ_phys complSyms := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x v' hx; simp only [SymState.substLoan_getLocal?] at hx
      cases hx₀ : Ω.getLocal? x <;> simp only [hx₀] at hx <;> try contradiction
      rename_i s₀; cases s₀ with | dead _ => cases hx | live v₀ =>
        simp only [Option.map_some, LocalSlot.substLoan, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
        rw [osib_valSymBShrFracSum_gen ownsSnap ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
          ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys hSB_phys hSB_in_phys v₀ (hfr_loc x v₀ hx₀) (hP_loc x v₀ hx₀)]
        exact (hs_loc x v₀ hx₀).imp id hproj_tr
    · intro u v' hu; simp only [SymState.substLoan_getAnon?] at hu
      cases hu₀ : Ω.getAnon? u <;> simp only [hu₀] at hu <;> try contradiction
      rename_i v₀; injection hu with hEq; subst hEq
      rw [osib_valSymBShrFracSum_gen ownsSnap ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
        ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys hSB_phys hSB_in_phys v₀ (hfr_an u v₀ hu₀) (hP_an u v₀ hu₀)]
      exact (hs_an u v₀ hu₀).imp id hproj_tr
    · intro A' hA'; simp only [SymState.substLoan] at hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      dsimp only [RegionAbs.substLoan]
      rw [osib_absProjBorrowsShrFracSum_substLoan krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
            ℓ_new ℓ_old ℓ_phys hL_new hL_ne (fun σ e hP hg => ⟨(hfr_sb σ e hP hg).2, (hfr_in σ e hP hg).2⟩)
            A.entries (hP_pb A hA),
          osib_absEntriesSymBShrFracSum_gen ownsSnap ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
            ℓ_new ℓ_old ℓ_phys ℓ_phys hO_phys hSB_phys hSB_in_phys A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA)]
      exact (hs_abs A hA).imp id hproj_tr
    · rw [complSymsShrFracSum_substLoan krate Γ_symB ℓ_phys complSyms ℓ_new ℓ_old hL_new hL_ne
        (fun σ hσ e hg => ⟨(hfr_sb σ e (Or.inr hσ) hg).2, (hfr_in σ e (Or.inr hσ) hg).2⟩)]
      exact hs_comp.imp id hproj_tr
  refine ⟨hsb_tr, ⟨?_, ?_⟩⟩
  · intro ℓ_v hne_v hL_v
    by_cases hshr : AbsLoanShrShadowsBorrowShr (Ω.substLoan ℓ_new ℓ_old) ℓ_v ℓ_root'
    · exact Or.inr hshr
    · left
      by_cases hno : ℓ_new = ℓ_old
      · subst hno
        have hL_eq : L' = L := funext fun ℓ => by by_cases h : ℓ = ℓ_new; subst h; exact hL_new; exact hL_ne ℓ h
        have hne_v' : ℓ_v ≠ ℓ_root := fun h => hne_v (by subst h; show ℓ_v = if ℓ_v == ℓ_new then ℓ_new else ℓ_v; split <;> simp_all)
        have hns : ¬ AbsLoanShrShadowsBorrowShr Ω ℓ_v ℓ_root := fun h =>
          hshr (by have ht := hloan_tr ℓ_v h; by_cases hv : ℓ_v = ℓ_new <;> simp_all)
        have h0 := (hal_shr ℓ_v hne_v' (hL_eq ▸ hL_v)).resolve_right hns
        have hSB_self : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
            valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (e.fracMap.renameLoan ℓ_new ℓ_new) ℓ_v (e.valSym.substLoan ℓ_new ℓ_new) =
              valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id e.fracMap ℓ_v e.valSym := by
          intro _ _ _ _; rw [osis_renameLoan_self, osis_substLoan_val_self, hL_eq]
        have hSB_in_self : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
            (e.inner.substLoan ℓ_new ℓ_new).shrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ℓ_v =
              e.inner.shrFracSum (fun ℓ => ownsSnap (L ℓ)) id ℓ_v := by
          intro _ _ _ _
          rw [SymBInnerSnap.substLoan_self ℓ_new _ (osis_substLoan_val_self ℓ_new) (osis_renameLoan_self ℓ_new), hL_eq]
        unfold stateShrFracSumSym stateShrFracSumPhys at h0 ⊢; simp only [SymState.substLoan]
        rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
        refine Eq.trans ?_ h0; congr 1
        · congr 1
          · congr 1
            · congr 1; refine List.map_congr_left fun ⟨x, s⟩ hm => ?_
              cases s with | dead _ => rfl | live v =>
                have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
                dsimp only [Function.comp_def, LocalSlot.substLoan]
                rw [osib_valSymBShrFracSum_gen (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                      ℓ_new ℓ_new ℓ_v ℓ_v (fun ℓ h => congrArg ownsSnap (osib_substLoan_loan_eq hL_new hL_ne h)) hSB_self hSB_in_self v (hfr_loc x v hx) (hP_loc x v hx),
                    osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_loc x v hx) (hfr_loc x v hx), hL_eq]
            · congr 1; refine List.map_congr_left fun ⟨u, v⟩ hm => ?_
              have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm; dsimp only [Function.comp_def]
              rw [osib_valSymBShrFracSum_gen (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                    ℓ_new ℓ_new ℓ_v ℓ_v (fun ℓ h => congrArg ownsSnap (osib_substLoan_loan_eq hL_new hL_ne h)) hSB_self hSB_in_self v (hfr_an u v hu) (hP_an u v hu),
                  osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_an u v hu) (hfr_an u v hu), hL_eq]
          · congr 1; refine List.map_congr_left fun A hA => ?_
            dsimp only [Function.comp_def, RegionAbs.substLoan]
            rw [osib_absProjBorrowsShrFracSum_substLoan krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_new ℓ_v rfl (fun _ _ => rfl) (fun σ e hP hg => ⟨(hfr_sb σ e hP hg).2, (hfr_in σ e hP hg).2⟩)
                  A.entries (hP_pb A hA),
                osib_absEntriesSymBShrFracSum_gen (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_new ℓ_v ℓ_v (fun ℓ h => congrArg ownsSnap (osib_substLoan_loan_eq hL_new hL_ne h)) hSB_self hSB_in_self A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA),
                osis_absEntryFrac_substLoan_self, osis_absEntries_substLoan_self ℓ_new A.entries (hfr_abs A hA), hL_eq]
        · exact complSymsShrFracSum_substLoan krate Γ_symB ℓ_v complSyms ℓ_new ℓ_new rfl (fun _ _ => rfl)
            (fun σ hσ e hg => ⟨(hfr_sb σ e (Or.inr hσ) hg).2, (hfr_in σ e (Or.inr hσ) hg).2⟩)
      · have hall0_at : ∀ ℓ₀, ℓ₀ ≠ ℓ_root → L ℓ₀ = ℓ_phys → ¬ AbsLoanShrShadowsBorrowShr Ω ℓ₀ ℓ_root →
            ((∀ x v, Ω.getLocal? x = some (.live v) → valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_loc x) ℓ₀ v = 0) ∧
             (∀ u v, Ω.getAnon? u = some v → valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_anon u) ℓ₀ v = 0) ∧
             (∀ A ∈ Ω.abs, absEntriesShrFracSum (fun ℓ => ownsSnap (L ℓ)) id A.entries (F_abs A.id) ℓ₀ = 0)) ∧
            ((∀ x v, Ω.getLocal? x = some (.live v) → valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ₀ v = 0) ∧
             (∀ u v, Ω.getAnon? u = some v → valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ₀ v = 0) ∧
             (∀ A ∈ Ω.abs, absProjBorrowsShrFracSum krate Γ_symB id ℓ₀ A.entries = 0 ∧
               absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ₀ = 0) ∧
             complSymsShrFracSum krate Γ_symB id ℓ₀ complSyms = 0) := by
          intro ℓ₀ hne₀ hL0 hns₀
          have hz := (hal_shr ℓ₀ hne₀ hL0).resolve_right hns₀
          let oS : LLBC.Loan → Bool := fun ℓ => ownsSnap (L ℓ)
          have hloc_nn : ∀ p : LocalId × LocalSlot, p ∈ Ω.locals.toList → 0 ≤
              match p.2 with | .dead _ => 0 | .live w => valShrFracSum oS id (F_loc p.1) ℓ₀ w + valSymBShrFracSum oS Γ_symB id ℓ₀ w :=
            fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live w => exact Rat.add_nonneg (valShrFracSum_nonneg oS id ℓ₀ _ w) (valSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ w)
          have han_nn : ∀ p : LLBC.Unnamed × SymVal, p ∈ Ω.anons.toList → 0 ≤
              valShrFracSum oS id (F_anon p.1) ℓ₀ p.2 + valSymBShrFracSum oS Γ_symB id ℓ₀ p.2 :=
            fun ⟨_, w⟩ _ => Rat.add_nonneg (valShrFracSum_nonneg oS id ℓ₀ _ w) (valSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ w)
          have habs_nn : ∀ B ∈ Ω.abs, 0 ≤
              absEntriesShrFracSum oS id B.entries (F_abs B.id) ℓ₀ + absProjBorrowsShrFracSum krate Γ_symB id ℓ₀ B.entries +
                absEntriesSymBShrFracSum oS Γ_symB id B.entries (F_abs B.id) ℓ₀ :=
            fun B _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg oS id ℓ₀ _ _)
              (osis_absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ₀ B.entries))
              (absEntriesSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ _ _)
          have hcomp_nn : 0 ≤ complSymsShrFracSum krate Γ_symB id ℓ₀ complSyms := by
            unfold complSymsShrFracSum; refine osis_rat_sum_nonneg _ _ fun σ _ => ?_
            cases Γ_symB.get? σ with
            | none => exact Rat.le_refl
            | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id [.erased] ℓ₀ _ _ _) (symBInnerFracSum_nonneg krate id [.erased] ℓ₀ _)
          have hS1 := osis_rat_sum_nonneg _ _ hloc_nn
          have hS2 := osis_rat_sum_nonneg _ _ han_nn
          have hS3 := osis_rat_sum_nonneg _ _ habs_nn
          unfold stateShrFracSumSym stateShrFracSumPhys at hz
          refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_⟩,
            ⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ⟨?_, ?_⟩, ?_⟩⟩
          · have hm := osis_mem_le_rat_sum _ _ (x, .live v) hloc_nn ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
            have h1 := valShrFracSum_nonneg oS id ℓ₀ (F_loc x) v; have h2 := valSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ v; grind
          · have hm := osis_mem_le_rat_sum _ _ (u, v) han_nn ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
            have h1 := valShrFracSum_nonneg oS id ℓ₀ (F_anon u) v; have h2 := valSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ v; grind
          · have hm := osis_mem_le_rat_sum _ _ A habs_nn hA
            have h1 := absEntriesShrFracSum_nonneg oS id ℓ₀ A.entries (F_abs A.id)
            have h2 := osis_absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ₀ A.entries
            have h3 := absEntriesSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ A.entries (F_abs A.id); grind
          · have hm := osis_mem_le_rat_sum _ _ (x, .live v) hloc_nn ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
            have h1 := valShrFracSum_nonneg oS id ℓ₀ (F_loc x) v; have h2 := valSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ v; grind
          · have hm := osis_mem_le_rat_sum _ _ (u, v) han_nn ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
            have h1 := valShrFracSum_nonneg oS id ℓ₀ (F_anon u) v; have h2 := valSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ v; grind
          · have hm := osis_mem_le_rat_sum _ _ A habs_nn hA
            have h1 := absEntriesShrFracSum_nonneg oS id ℓ₀ A.entries (F_abs A.id)
            have h2 := osis_absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ₀ A.entries
            have h3 := absEntriesSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ A.entries (F_abs A.id); grind
          · have hm := osis_mem_le_rat_sum _ _ A habs_nn hA
            have h1 := absEntriesShrFracSum_nonneg oS id ℓ₀ A.entries (F_abs A.id)
            have h2 := osis_absProjBorrowsShrFracSum_nonneg krate Γ_symB id ℓ₀ A.entries
            have h3 := absEntriesSymBShrFracSum_nonneg oS Γ_symB id ℓ₀ A.entries (F_abs A.id); grind
          · grind
        have hsym_all0 :
            (∀ x v, Ω.getLocal? x = some (.live v) →
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc x) ℓ v) = 0 ∧
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ v) = 0) ∧
            (∀ u v, Ω.getAnon? u = some v →
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon u) ℓ v) = 0 ∧
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id ℓ v) = 0) ∧
            (∀ A ∈ Ω.abs,
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesShrFracSum (fun ℓ' => ownsSnap (L ℓ')) id A.entries (F_abs A.id) ℓ) = 0 ∧
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absProjBorrowsShrFracSum krate Γ_symB id ℓ A.entries) = 0 ∧
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesSymBShrFracSum (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id A.entries (F_abs A.id) ℓ) = 0) ∧
            osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => complSymsShrFracSum krate Γ_symB id ℓ complSyms) = 0 := by
          unfold osib_symSubstPred
          by_cases hv1 : ℓ_v = ℓ_new
          · have hne_o : ℓ_old ≠ ℓ_root := fun h => hne_v (by subst h; subst hv1; simp)
            have hLo : L ℓ_old = ℓ_phys := hL_new.symm.trans (hv1 ▸ hL_v)
            have hns_o : ¬ AbsLoanShrShadowsBorrowShr Ω ℓ_old ℓ_root := fun h =>
              hshr (by simpa [hv1] using hloan_tr ℓ_old h)
            obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3, b4⟩⟩ := hall0_at ℓ_old hne_o hLo hns_o
            simp only [hv1, beq_self_eq_true, ↓reduceIte]
            exact ⟨fun x v hx => ⟨a1 x v hx, b1 x v hx⟩, fun u v hu => ⟨a2 u v hu, b2 u v hu⟩, fun A hA => ⟨a3 A hA, (b3 A hA).1, (b3 A hA).2⟩, b4⟩
          · by_cases hv2 : ℓ_v = ℓ_old
            · simp [hv2, Ne.symm hno]
            · have hne_v' : ℓ_v ≠ ℓ_root := fun h => hne_v (by subst h; simp [beq_false_of_ne hv2])
              have hLv0 : L ℓ_v = ℓ_phys := (hL_ne ℓ_v hv1).symm.trans hL_v
              have hns_v : ¬ AbsLoanShrShadowsBorrowShr Ω ℓ_v ℓ_root := fun h =>
                hshr (by simpa [beq_false_of_ne hv2] using hloan_tr ℓ_v h)
              obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3, b4⟩⟩ := hall0_at ℓ_v hne_v' hLv0 hns_v
              simp only [beq_false_of_ne hv1, beq_false_of_ne hv2, Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun x v hx => ⟨a1 x v hx, b1 x v hx⟩, fun u v hu => ⟨a2 u v hu, b2 u v hu⟩, fun A hA => ⟨a3 A hA, (b3 A hA).1, (b3 A hA).2⟩, b4⟩
        obtain ⟨q1, q2, q3, q4⟩ := hsym_all0
        have hfr_sb_u : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
            (e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false) ∧
            e.inner.containsBorrowShrRes ℓ_new = false :=
          fun σ e hP hg => ⟨hfr_sb σ e hP hg, (hfr_in σ e hP hg).2⟩
        unfold stateShrFracSumSym stateShrFracSumPhys; simp only [SymState.substLoan]
        rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
        rw [osis_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by
          cases s with | dead _ => rfl | live v =>
            have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm; have hv_fr := hfr_loc x v hx; dsimp only [Function.comp_def, LocalSlot.substLoan]
            rw [osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_loc x) v (osis_loan_shrRes_of_fresh hv_fr),
                osib_valSymBShrFracSum_sym_substLoan ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                  ℓ_new ℓ_old ℓ_v hno hL_new hL_ne hfr_sb_u v hv_fr (hP_loc x v hx), (q1 x v hx).1, (q1 x v hx).2, Rat.add_zero])]
        rw [osis_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm; have hv_fr := hfr_an u v hu; dsimp only [Function.comp_def]
          rw [osib_valShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_anon u) v (osis_loan_shrRes_of_fresh hv_fr),
              osib_valSymBShrFracSum_sym_substLoan ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                ℓ_new ℓ_old ℓ_v hno hL_new hL_ne hfr_sb_u v hv_fr (hP_an u v hu), (q2 u v hu).1, (q2 u v hu).2, Rat.add_zero])]
        rw [osis_rat_sum_eq_zero Ω.abs _ (fun A hA => by
          dsimp only [Function.comp_def, RegionAbs.substLoan]
          rw [osib_absEntriesShrFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hno hL_new hL_ne A.entries (F_abs A.id) (hfr_abs A hA),
              osib_absProjBorrowsShrFracSum_sym_substLoan krate Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                ℓ_new ℓ_old ℓ_v hno (fun σ e hP hg => ⟨(hfr_sb σ e hP hg).2, (hfr_in σ e hP hg).2⟩)
                A.entries (hP_pb A hA),
              osib_absEntriesSymBShrFracSum_sym_substLoan ownsSnap Γ_symB (fun σ => Ω.containsSymB σ ∨ σ ∈ complSyms)
                ℓ_new ℓ_old ℓ_v hno hL_new hL_ne hfr_sb_u A.entries (F_abs A.id) (hfr_abs A hA) (hP_abs A hA),
              (q3 A hA).1, (q3 A hA).2.1, (q3 A hA).2.2, Rat.add_zero, Rat.add_zero])]
        have hcomp_eq : complSymsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) id ℓ_v complSyms =
            osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => complSymsShrFracSum krate Γ_symB id ℓ complSyms) := by
          unfold complSymsShrFracSum
          suffices haux : ∀ cs : List SymId, (∀ σ ∈ cs, Ω.containsSymB σ ∨ σ ∈ complSyms) →
              (cs.map fun σ => match (Γ_symB.substLoan ℓ_new ℓ_old).get? σ with
                | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ_v e.valSym e.origTy + symBInnerFracSum krate id [.erased] ℓ_v e
                | none => 0).sum =
              osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => (cs.map fun σ => match Γ_symB.get? σ with
                | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ e.valSym e.origTy + symBInnerFracSum krate id [.erased] ℓ e
                | none => 0).sum) from haux complSyms (fun _ hσ => Or.inr hσ)
          intro cs hcs; induction cs with
          | nil => simp [osib_symSubstPred_zero]
          | cons σ rest ih =>
            simp only [List.map_cons, List.sum_cons]; rw [ih (fun s hs => hcs s (.tail _ hs)), SymBValEnv.get?_substLoan]
            have hhd :
                (match (Γ_symB.get? σ).map (SymBValEntry.substLoan ℓ_new ℓ_old) with
                 | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ_v e.valSym e.origTy + symBInnerFracSum krate id [.erased] ℓ_v e
                 | none => 0) =
                osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => match Γ_symB.get? σ with
                 | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ e.valSym e.origTy + symBInnerFracSum krate id [.erased] ℓ e
                 | none => 0) := by
              cases hget : Γ_symB.get? σ with
              | none => simp [osib_symSubstPred_zero]
              | some entry =>
                have hPs := hcs σ (.head _); dsimp only [Option.map_some]
                rw [osib_symBInnerFracSum_sym_substLoan krate [.erased] ℓ_new ℓ_old ℓ_v hno entry (hfr_in σ entry hPs hget).2]
                dsimp only [SymBValEntry.substLoan]
                rw [osib_typedValShrFracSum_sym_substLoan krate [.erased] ℓ_new ℓ_old ℓ_v hno entry.valSym entry.fracMap entry.origTy (hfr_sb σ entry hPs hget).2, ← osib_symSubstPred_add]
            rw [hhd, ← osib_symSubstPred_add]
        rw [hcomp_eq, q4, Rat.add_zero, Rat.add_zero, Rat.add_zero]
  · intro ℓ_v hne_v hL_v
    by_cases hno : ℓ_new = ℓ_old
    · subst hno
      have hL_eq : L' = L := funext fun ℓ => by by_cases h : ℓ = ℓ_new; subst h; exact hL_new; exact hL_ne ℓ h
      have hne_v' : ℓ_v ≠ ℓ_root := fun h => hne_v (by simp [h])
      have h0 := hal_res ℓ_v hne_v' (hL_eq ▸ hL_v)
      unfold stateResOnlyFracSum at h0 ⊢; simp only [SymState.substLoan]
      rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
      refine Eq.trans ?_ h0; congr 1
      · congr 1
        · congr 1; refine List.map_congr_left fun ⟨x, s⟩ hm => ?_
          cases s with | dead _ => rfl | live v =>
            have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm; dsimp only [Function.comp_def, LocalSlot.substLoan]
            rw [osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_loc x v hx) (hfr_loc x v hx), hL_eq]
        · congr 1; refine List.map_congr_left fun ⟨u, v⟩ hm => ?_
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm; dsimp only [Function.comp_def]
          rw [osis_renameLoan_self, osib_substLoan_eq_self ℓ_new ℓ_new v (hfr_an u v hu) (hfr_an u v hu), hL_eq]
      · congr 1; refine List.map_congr_left fun A hA => ?_
        dsimp only [Function.comp_def, RegionAbs.substLoan]
        rw [osis_absEntryFrac_substLoan_self, osis_absEntries_substLoan_self ℓ_new A.entries (hfr_abs A hA), hL_eq]
    · unfold stateResOnlyFracSum
      have hres0 : ∀ ℓ₀, ℓ₀ ≠ ℓ_root → L ℓ₀ = ℓ_phys →
          (∀ x v, Ω.getLocal? x = some (.live v) → valResFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_loc x) ℓ₀ v = 0) ∧
          (∀ u v, Ω.getAnon? u = some v → valResFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_anon u) ℓ₀ v = 0) ∧
          (∀ A ∈ Ω.abs, absEntriesResFracSum (fun ℓ => ownsSnap (L ℓ)) id A.entries (F_abs A.id) ℓ₀ = 0) := by
        intro ℓ₀ hne₀ hL0; have hz := hal_res ℓ₀ hne₀ hL0
        have hle := osis_valResFracSum_le_state (ownsSnap := fun ℓ => ownsSnap (L ℓ)) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) ℓ₀
        refine ⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_⟩
        · have h1 := hle.1 x v hx; have hnn := valResFracSum_nonneg (fun ℓ => ownsSnap (L ℓ)) id ℓ₀ (F_loc x) v; rw [hz] at h1; grind
        · have h1 := hle.2.1 u v hu; have hnn := valResFracSum_nonneg (fun ℓ => ownsSnap (L ℓ)) id ℓ₀ (F_anon u) v; rw [hz] at h1; grind
        · have h1 := hle.2.2 A hA; have hnn := absEntriesResFracSum_nonneg (fun ℓ => ownsSnap (L ℓ)) id ℓ₀ A.entries (F_abs A.id); rw [hz] at h1; grind
      have hp : (∀ x v, Ω.getLocal? x = some (.live v) → osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_loc x) ℓ v) = 0) ∧
          (∀ u v, Ω.getAnon? u = some v → osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => valResFracSum (fun ℓ' => ownsSnap (L ℓ')) id (F_anon u) ℓ v) = 0) ∧
          (∀ A ∈ Ω.abs, osib_symSubstPred ℓ_new ℓ_old ℓ_v (fun ℓ => absEntriesResFracSum (fun ℓ' => ownsSnap (L ℓ')) id A.entries (F_abs A.id) ℓ) = 0) := by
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
      obtain ⟨q1, q2, q3⟩ := hp; simp only [SymState.substLoan]
      rw [osis_rat_perm_sum_eq (hperm_loc.map _), osis_rat_perm_sum_eq (hperm_an.map _)]; simp only [List.map_map]
      rw [osis_rat_sum_eq_zero Ω.locals.toList _ (fun ⟨x, s⟩ hm => by
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm; dsimp only [Function.comp_def, LocalSlot.substLoan]
          rw [osib_valResFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_loc x) v (hfr_loc x v hx), q1 x v hx])]
      rw [osis_rat_sum_eq_zero Ω.anons.toList _ (fun ⟨u, v⟩ hm => by
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm; dsimp only [Function.comp_def]
        rw [osib_valResFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hno hL_new hL_ne (F_anon u) v (hfr_an u v hu), q2 u v hu])]
      rw [osis_rat_sum_eq_zero Ω.abs _ (fun A hA => by
        dsimp only [Function.comp_def, RegionAbs.substLoan]
        rw [osib_absEntriesResFracSum_sym_substLoan ownsSnap ℓ_new ℓ_old ℓ_v hno hL_new hL_ne A.entries (F_abs A.id) (hfr_abs A hA), q3 A hA])]
      simp [Rat.add_zero]

/-- `LocalShrLoanLedger` preservation across `Ω.substLoan ℓ_new ℓ_old`, `Γ_symB.substLoan ℓ_new ℓ_old`,
    and `L'`, also tracking the substituted entry snapshot list (with `hfr_ledger` derived
    automatically from tightened `e.hosted` `[P1-Subst-2.4]`). -/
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
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (hfr_ledger_sb : ∀ e ∈ ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms,
      ledger'.entries.map (·.snap) = ledger.entries.map (fun e => e.snap.substLoan ℓ_new ℓ_old) ∧
      (ledger.inv ⊢@{IProp GF} ledger'.inv) := by
  have hfr_ledger : ∀ e ∈ ledger.entries, e.snap.containsLoan ℓ_new = false := fun e _ => by
    obtain ⟨h, hr⟩ := e.hosted
    have hfr := osib_hole_read?_fresh hfresh hr
    rw [SymVal.containsLoan.eq_def, Bool.or_eq_false_iff] at hfr
    exact hfr.2
  have hphys_eq := os_stateShrFracSumPhys_substLoan env.krate S.ownsSnapFn
    (L := L) (L' := L') (Γ_symB := Γ_symB) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon)
    (F_abs := F_abs) (complSyms := complSyms) ℓ_new ℓ_old hfresh hL_new hL_ne hfr_sb hfr_in
  have hshadow_tr := os_rootShrShadowed_substLoan env.krate S.ownsSnapFn
    (L := L) (L' := L') (Γ_symB := Γ_symB) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon)
    (F_abs := F_abs) (complSyms := complSyms) ℓ_new ℓ_old hfresh hL_new hL_ne hfr_sb hfr_in
  let tr : ∀ e ∈ ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
      (Ω.substLoan ℓ_new ℓ_old)
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms := fun e he =>
    have hne_root : e.ℓ_root ≠ ℓ_new := fun h0 => by subst h0; obtain ⟨h, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at hfr
    have hL' : L' (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) = e.ℓ_phys := (osib_substLoan_loan_eq hL_new hL_ne hne_root).trans e.hL
    { ℓ_root := if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root, snap := e.snap.substLoan ℓ_new ℓ_old
      τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys
      pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap.renameLoan ℓ_new ℓ_old, ownSnapRel := e.ownSnapRel
      hosted := by obtain ⟨h, hr⟩ := e.hosted; exact ⟨osib_holeSubstLoan ℓ_new ℓ_old h, by simpa [SymVal.substLoan] using osib_hole_read?_substLoan Ω ℓ_new ℓ_old h (.loanShr e.ℓ_root e.snap) hr⟩
      hL := hL', hS := e.hS, hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
      hshadow := hshadow_tr e.ℓ_root e.ℓ_phys hne_root e.hL e.hshadow
      hsnap_noLoans := by rw [osib_substLoan_hasLoans]; exact e.hsnap_noLoans
      hsnap_noBdp := by rw [osib_boxDerefPtrPlacesInVal_substLoan]; exact e.hsnap_noBdp
      howns_noBor := fun ho => by rw [osib_substLoan_hasBorrows]; exact e.howns_noBor ho
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' =>
        (e.ownSnapToFrac v').trans
          (OwnValLoanFrac_substLoan_rename_symB env (L := L) (L' := L') Γ Γ_symB S γt
            e.F_snap e.snap e.τ_snap v' ℓ_new ℓ_old hL_new hL_ne (hfr_ledger e he) (hfr_ledger_sb e he)).2 }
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
    have hnea : ea.ℓ_root ≠ ℓ_new := fun h => by subst h; obtain ⟨_, hr⟩ := ea.hosted; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
    have hneb : eb.ℓ_root ≠ ℓ_new := fun h => by subst h; obtain ⟨_, hr⟩ := eb.hosted; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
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
    dsimp only [ledger', entries']; rw [List.map_map]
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
      isplitl [He]; · rw [hrt e (.head _)]; iexact He
      · iapply (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx))); iexact Hes
  exact aux_inv ledger.entries tr (fun e he => rfl)

/-- `LocalShrLoanLedger` preservation across `Ω.substLoan ℓ_new ℓ_old`, `Γ_symB.substLoan ℓ_new ℓ_old`,
    and `L'` (`[P1-Subst-2.4]`: `hfr_ledger` derived automatically). -/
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
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (hfr_ledger_sb : ∀ e ∈ ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms,
      ledger.inv ⊢@{IProp GF} ledger'.inv :=
  let ⟨ledger', _, hinv⟩ := LocalShrLoanLedger_substLoan_with_snaps ledger ℓ_new ℓ_old hfresh
    hL_new hL_ne hfr_sb hfr_in hfr_ledger_sb
  ⟨ledger', hinv⟩

/-- `StaticShrLoanReserve` preservation across `Ω.substLoan ℓ_new ℓ_old` and `L'`, discharging
    `∀ x ∈ res.entries, x.1.1 ≠ ℓ_new` automatically from `res.inView` + `hfresh : Ω.LoanFresh ℓ_new` (`[P1-Subst-2.5]`). -/
theorem StaticShrLoanReserve_substLoan {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L' γt (Ω.substLoan ℓ_new ℓ_old), res.inv ⊢@{IProp GF} res'.inv :=
  have hno_new : ∀ x ∈ res.entries, x.1.1 ≠ ℓ_new := fun x hx heq => by
    have := res.inView x hx
    rw [heq, hfresh.getStaticLoan?_eq_none] at this
    cases this
  ⟨{ entries := res.entries, nodupLoans := res.nodupLoans
     staticL := fun x hx => (hL_ne x.1.1 (hno_new x hx)).trans (res.staticL x hx)
     inView := fun x hx => by simpa [SymState.substLoan_getStaticLoan?] using res.inView x hx
     covers := fun ℓ symTy hs => res.covers ℓ symTy (by simpa [SymState.substLoan_getStaticLoan?] using hs) }, .rfl⟩

private def SymBInnerSnap.loansInInner : SymBInnerSnap → List LLBC.Loan
  | .none => []
  | .shr v_in _ sub _ _ _ => loansInVal v_in ++ sub.loansInInner
  | .fields fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.loansInInner
termination_by s => sizeOf s

private theorem osis_loansInInner_map_attach (fs : List SymBInnerSnap) :
    (fs.attach.flatMap fun x => x.val.loansInInner) = fs.flatMap SymBInnerSnap.loansInInner := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]

private theorem SymBInnerSnap.mem_loansInInner_of_containsLoan {ℓ : LLBC.Loan} :
    ∀ {s : SymBInnerSnap}, s.containsLoan ℓ = true → ℓ ∈ s.loansInInner := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true] at h
    rw [SymBInnerSnap.loansInInner.eq_def]
    exact h.elim (fun h1 => List.mem_append_left _ ((mem_loansInVal_iff ℓ v_in).mpr h1))
      (fun h2 => List.mem_append_right _ (ih h2))
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.containsLoan.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    rw [SymBInnerSnap.loansInInner.eq_def]; dsimp only
    rw [osis_loansInInner_map_attach, List.mem_flatMap]
    exact ⟨f, hf, ih f hf hcf⟩

/-- Fresh `LLBC.Loan` strictly above `Ω.allLoans`, `extra`, and all loans occurring in `Γ_symB`
    (`valSym` and `inner`), used for 0-step retired `Γ_symB` loan evacuation before `substLoan` (`[P1-Subst-2.6]`). -/
def freshLoanAboveSymB (Ω : SymState) (Γ_symB : SymBValEnv) (extra : List LLBC.Loan := []) : LLBC.Loan :=
  1 + (Ω.allLoans ++ extra ++ Γ_symB.map.toList.flatMap fun (_, e) =>
    loansInVal e.valSym ++ e.inner.loansInInner).foldl max 0

private theorem osis_le_foldl_max : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init
  | [], _ => Nat.le_refl _
  | x :: xs, init => Nat.le_trans (Nat.le_max_left init x) (osis_le_foldl_max xs (max init x))

private theorem osis_mem_le_foldl_max : ∀ {xs : List Nat} {x init : Nat}, x ∈ xs → x ≤ xs.foldl max init
  | [], _, _ => fun h => by cases h
  | y :: ys, x, init => fun h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init x) (osis_le_foldl_max ys (max init x))
    · exact osis_mem_le_foldl_max (init := max init y) htl

theorem freshLoanAboveSymB_spec (Ω : SymState) (Γ_symB : SymBValEnv) (extra : List LLBC.Loan := []) :
    let ℓ_g := freshLoanAboveSymB Ω Γ_symB extra
    Ω.LoanFresh ℓ_g ∧
    (∀ ℓ ∈ extra, ℓ_g ≠ ℓ) ∧
    (∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_g = false ∧ e.inner.containsLoan ℓ_g = false) := by
  let xs := Ω.allLoans ++ extra ++ Γ_symB.map.toList.flatMap fun (_, e) =>
    loansInVal e.valSym ++ e.inner.loansInInner
  have hfg : freshLoanAboveSymB Ω Γ_symB extra = 1 + xs.foldl max 0 := rfl
  dsimp only; rw [hfg]
  have hnin : ∀ ℓ ∈ xs, 1 + xs.foldl max 0 ≠ ℓ := fun ℓ hℓ =>
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (osis_mem_le_foldl_max (init := 0) hℓ)
      (Nat.lt_add_of_pos_left Nat.zero_lt_one))
  refine ⟨fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _
      ((mem_allLoans_iff_containsLoan Ω _).mpr hc))) rfl,
    fun ℓ hℓ heq => hnin ℓ (List.mem_append_left _ (List.mem_append_right _ hℓ)) heq,
    fun σ e hget => ?_⟩
  have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hget
  refine ⟨Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(σ, e), hm, List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)⟩)) rfl,
    Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(σ, e), hm, List.mem_append_right _ (SymBInnerSnap.mem_loansInInner_of_containsLoan hc)⟩)) rfl⟩

theorem osis_substLoan_val_ne_of_ne {ℓ_g ℓ_old : LLBC.Loan} (hne : ℓ_g ≠ ℓ_old) :
    ∀ v : SymVal, (v.substLoan ℓ_g ℓ_old).containsLoan ℓ_old = false := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    rw [SymVal.substLoan.eq_def]; dsimp only
    rw [SymVal.containsLoan.eq_def]; dsimp only
    by_cases h : ℓ = ℓ_old
    · subst h; simp [hne.symm]
    · simp [h, Ne.symm h]
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    rw [SymVal.substLoan.eq_def]; dsimp only
    rw [SymVal.containsLoan.eq_def]; dsimp only
    rw [Bool.or_eq_false_iff]; refine ⟨?_, ih⟩
    by_cases h : ℓ = ℓ_old
    · subst h; simp [hne.symm]
    · simp [h, Ne.symm h]
  | box _ ih =>
    rw [SymVal.substLoan.eq_def]; dsimp only
    rw [SymVal.containsLoan.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]
    rw [SymVal.containsLoan.eq_def]; dsimp only
    rw [List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; simp [ih f hf]
  | _ =>
    rw [SymVal.substLoan.eq_def]; dsimp only
    rw [SymVal.containsLoan.eq_def]

private theorem osis_substLoan_val_eq_self (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ (v : SymVal), v.containsLoan ℓ_old = false → v.substLoan ℓ_new ℓ_old = v := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    intro hfr; rw [SymVal.containsLoan.eq_def, beq_eq_false_iff_ne] at hfr
    rw [SymVal.substLoan.eq_def]; simp [beq_false_of_ne hfr.symm]
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    intro hfr; rw [SymVal.containsLoan.eq_def, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [SymVal.substLoan.eq_def]; simp [beq_false_of_ne hfr.1.symm, ih hfr.2]
  | box _ ih =>
    intro hfr; rw [SymVal.containsLoan.eq_def] at hfr
    rw [SymVal.substLoan.eq_def]; simp [ih hfr]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hfr; rw [SymVal.containsLoan.eq_def, List.any_eq_false] at hfr
    rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]; congr 1
    have hrec : ∀ f ∈ fs, f.substLoan ℓ_new ℓ_old = f := fun f hf =>
      ih f hf (Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach _ _)))
    clear ih hfr; induction fs with
    | nil => rfl
    | cons f fs ih_l => rw [List.map_cons, hrec f (.head _), ih_l (fun g hg => hrec g (.tail _ hg))]
  | _ => intro _; rw [SymVal.substLoan.eq_def]

private theorem osis_map_eq_self {α : Type _} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by rw [List.map_cons, h x (.head _), osis_map_eq_self (fun y hy => h y (.tail _ hy))]

theorem osis_substLoan_absEntry_eq_self (ℓ_new ℓ_old : LLBC.Loan) (e : AbsProjEntry)
    (hfr : e.containsLoan ℓ_old = false) : e.substLoan ℓ_new ℓ_old = e := by
  cases e with
  | loanMut ℓ _ | borrowShr ℓ _ =>
    simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at hfr
    simp [AbsProjEntry.substLoan, beq_false_of_ne hfr.symm]
  | borrowMut ℓ v | loanShr ℓ snap =>
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    simp [AbsProjEntry.substLoan, beq_false_of_ne hfr.1.symm, osis_substLoan_val_eq_self ℓ_new ℓ_old _ hfr.2]
  | _ => rfl

theorem osis_substLoan_state_eq_self {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    (hfresh : Ω.LoanFresh ℓ_old) : Ω.substLoan ℓ_new ℓ_old = Ω := by
  refine SymState.ext ?_ ?_ rfl ?_
  · apply Std.ExtTreeMap.ext_getElem?; intro x; simp only [SymState.substLoan, Std.ExtTreeMap.getElem?_map]
    cases hx : Ω.locals[x]? with
    | none => rfl
    | some s =>
      cases s with
      | dead _ => rfl
      | live v =>
        have hv : v.containsLoan ℓ_old = false := Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
        simp [LocalSlot.substLoan, osis_substLoan_val_eq_self ℓ_new ℓ_old v hv]
  · apply Std.ExtTreeMap.ext_getElem?; intro u; simp only [SymState.substLoan, Std.ExtTreeMap.getElem?_map]
    cases hu : Ω.anons[u]? with
    | none => rfl
    | some v =>
      have hv : v.containsLoan ℓ_old = false := Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
      simp [osis_substLoan_val_eq_self ℓ_new ℓ_old v hv]
  · simp only [SymState.substLoan]
    refine osis_map_eq_self fun A hA => ?_
    have hfrA : ∀ e ∈ A.entries, e.containsLoan ℓ_old = false := fun e he =>
      Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
    cases A; simp only [RegionAbs.substLoan]; congr 1
    exact osis_map_eq_self fun e he => osis_substLoan_absEntry_eq_self ℓ_new ℓ_old e (hfrA e he)

end LedgerAndReserveSubstLoan

section PlainSymGhostEvacuation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def osibRenOpt (doRen : Bool) (σ_new σ_old : SymId) (v : SymVal) : SymVal :=
  if doRen then v.renamePlainSym σ_new σ_old else v

mutual
  private theorem osib_evalSymVal_evac_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals_symB : SymValEnv ctx} (doRen : Bool) (σ_new σ_old : SymId)
      (hΩ_fresh : ¬ Ω.containsSym σ_new) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob Ω vals_symB v τ a →
        v.containsSym σ_new = false →
        EvalSymVal krate opaqueAdts ctx sglob Ω (vals_symB.aliasSym σ_old σ_new)
          (osibRenOpt doRen σ_new σ_old v) τ a
    | _, _, _, .bool b, _ => by cases doRen <;> simp [osibRenOpt, SymVal.renamePlainSym]; all_goals exact .bool b
    | _, _, _, .uint uty n u hu, _ => by cases doRen <;> simp [osibRenOpt, SymVal.renamePlainSym]; all_goals exact .uint uty n u hu
    | _, _, _, .sint ity n i hi, _ => by cases doRen <;> simp [osibRenOpt, SymVal.renamePlainSym]; all_goals exact .sint ity n i hi
    | _, _, _, .char c, _ => by cases doRen <;> simp [osibRenOpt, SymVal.renamePlainSym]; all_goals exact .char c
    | _, _, _, .fnDef hfp heq, _ => by cases doRen <;> simp [osibRenOpt, SymVal.renamePlainSym]; all_goals exact .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _ => by cases doRen <;> simp [osibRenOpt, SymVal.renamePlainSym]; all_goals exact .boxDerefPtr heqTy heq
    | _, _, _, .sym (σ := σ₀) hget heqTy heq, hfr => by
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfr
      cases doRen <;> simp only [osibRenOpt, Bool.false_eq_true, ↓reduceIte, SymVal.renamePlainSym]
      · exact .sym (by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hfr.symm, hget]) heqTy heq
      · by_cases h : σ₀ = σ_old
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact .sym (by simp [SymValEnv.aliasSym_sym, hget]) heqTy heq
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
          exact .sym (by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hfr.symm, hget]) heqTy heq
    | _, _, _, .symB (σ := σ₀) hget heqTy heq, hfr => by
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfr
      cases doRen <;> simp only [osibRenOpt, Bool.false_eq_true, ↓reduceIte, SymVal.renamePlainSym] <;>
        exact .symB (by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hfr.symm, hget]) heqTy heq
    | _, _, _, .symSliceAsArray (σ := σ₀) hget heqTy heq, hfr => by
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfr
      cases doRen <;> simp only [osibRenOpt, Bool.false_eq_true, ↓reduceIte, SymVal.renamePlainSym]
      · exact .symSliceAsArray (by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hfr.symm, hget]) heqTy heq
      · by_cases h : σ₀ = σ_old
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact .symSliceAsArray (by simp [SymValEnv.aliasSym_sym, hget]) heqTy heq
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
          exact .symSliceAsArray (by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hfr.symm, hget]) heqTy heq
    | _, _, _, .symBSliceAsArray (σ := σ₀) hget heqTy heq, hfr => by
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfr
      cases doRen <;> simp only [osibRenOpt, Bool.false_eq_true, ↓reduceIte, SymVal.renamePlainSym] <;>
        exact .symBSliceAsArray (by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hfr.symm, hget]) heqTy heq
    | _, _, _, .box hinner, hfr => by
      have ih := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh hinner (by simpa [SymVal.containsSym] using hfr)
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.box ih
    | _, _, _, .borrowMut hinner, hfr => by
      have ih := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh hinner (by simpa [SymVal.containsSym] using hfr)
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.borrowMut ih
    | _, _, _, .borrowShrLocal hfind ht hread hsnap, _ => by
      have ih := osib_evalSymVal_evac_gen false σ_new σ_old hΩ_fresh hsnap (osib_not_containsSym_of_readTarget? hΩ_fresh ht hread)
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.borrowShrLocal hfind ht hread (by simpa [osibRenOpt] using ih)
    | _, _, _, .borrowRes hfind ht hread hsnap, _ => by
      have ih := osib_evalSymVal_evac_gen false σ_new σ_old hΩ_fresh hsnap (osib_not_containsSym_of_readTarget? hΩ_fresh ht hread)
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.borrowRes hfind ht hread (by simpa [osibRenOpt] using ih)
    | _, _, _, .borrowShrStatic hsg hloan heqTy heq, _ => by
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.borrowShrStatic hsg hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hst hng hget heqTy heq, _ => by
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.borrowShrDynStatic hst hng (by simpa [SymValEnv.aliasSym_stat] using hget) heqTy heq
    | _, _, _, .loanShr hsnap, hfr => by
      have ih := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh hsnap (by simpa [SymVal.containsSym] using hfr)
      cases doRen <;> simpa [osibRenOpt, SymVal.renamePlainSym] using EvalSymVal.loanShr ih
    | _, _, _, .array heq hlen helems, hfr => by
      have ih := osib_evalSymValList_evac_gen doRen σ_new σ_old hΩ_fresh helems (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢
      · exact .array heq hlen ih
      · exact .array heq (by simp [hlen]) ih
    | _, _, _, .slice heq helems, hfr => by
      have ih := osib_evalSymValList_evac_gen doRen σ_new σ_old hΩ_fresh helems (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢ <;> exact .slice heq ih
    | _, _, _, .arrayAsSlice heq helems, hfr => by
      have ih := osib_evalSymValList_evac_gen doRen σ_new σ_old hΩ_fresh helems (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢ <;> exact .arrayAsSlice heq ih
    | _, _, _, .sliceAsArray heq hlen helems, hfr => by
      have ih := osib_evalSymValList_evac_gen doRen σ_new σ_old hΩ_fresh helems (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢
      · exact .sliceAsArray heq hlen ih
      · exact .sliceAsArray heq (by simp [hlen]) ih
    | _, _, _, .tuple htup heq ha, hfr => by
      have ih := osib_evalSymValTuple_evac_gen doRen σ_new σ_old hΩ_fresh htup (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢ <;> exact .tuple ih heq ha
    | _, _, _, .pattern hbase heq, hfr =>
      have ih := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh hbase hfr
      by cases doRen <;> simpa [osibRenOpt] using EvalSymVal.pattern ih heq
    | _, _, _, .structAdt hfields htup hpack, hfr => by
      have ih := osib_evalSymValTuple_evac_gen doRen σ_new σ_old hΩ_fresh htup (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢ <;> exact .structAdt hfields ih hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr => by
      have ih := osib_evalSymValTuple_evac_gen doRen σ_new σ_old hΩ_fresh htup (osib_containsSym_list_false (by rwa [SymVal.containsSym] at hfr))
      cases doRen <;> simp only [osibRenOpt, SymVal.renamePlainSym, osib_map_attach_renamePlainSym, ↓reduceIte] at ih ⊢ <;> exact .enumAdt hfields ih hpack

  private theorem osib_evalSymValList_evac_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals_symB : SymValEnv ctx} (doRen : Bool) (σ_new σ_old : SymId)
      (hΩ_fresh : ¬ Ω.containsSym σ_new) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω vals_symB es elemTy as' →
        (∀ e ∈ es, e.containsSym σ_new = false) →
        EvalSymValList krate opaqueAdts ctx sglob Ω (vals_symB.aliasSym σ_old σ_new)
          (if doRen then es.map (SymVal.renamePlainSym σ_new σ_old) else es) elemTy as'
    | _, _, _, .nil elemTy, _ => by cases doRen <;> simp <;> exact .nil elemTy
    | _, _, _, .cons hhd htl, hfr => by
      have hh := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh hhd (hfr _ (.head _))
      have ht := osib_evalSymValList_evac_gen doRen σ_new σ_old hΩ_fresh htl fun g hg => hfr g (.tail _ hg)
      cases doRen <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons] at hh ht ⊢ <;> exact .cons hh ht

  private theorem osib_evalSymValTuple_evac_gen {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {vals_symB : SymValEnv ctx} (doRen : Bool) (σ_new σ_old : SymId)
      (hΩ_fresh : ¬ Ω.containsSym σ_new) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω vals_symB vs τs tup →
        (∀ v ∈ vs, v.containsSym σ_new = false) →
        EvalSymValTuple krate opaqueAdts ctx sglob Ω (vals_symB.aliasSym σ_old σ_new)
          (if doRen then vs.map (SymVal.renamePlainSym σ_new σ_old) else vs) τs tup
    | _, _, _, .nil, _ => by cases doRen <;> simp <;> exact .nil
    | _, _, _, .single ha, hfr => by
      have hh := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh ha (hfr _ (.head _))
      cases doRen <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at hh ⊢ <;> exact .single hh
    | _, _, _, .cons hhd htl, hfr => by
      have hh := osib_evalSymVal_evac_gen doRen σ_new σ_old hΩ_fresh hhd (hfr _ (.head _))
      have ht := osib_evalSymValTuple_evac_gen doRen σ_new σ_old hΩ_fresh htl fun g hg => hfr g (.tail _ hg)
      cases doRen <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons] at hh ht ⊢ <;> exact .cons hh ht
end

theorem EvalSymVal_evacuatePlainSym {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals_symB : SymValEnv ctx} (σ_new σ_old : SymId)
    (hΩ_fresh : ¬ Ω.containsSym σ_new)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglob Ω vals_symB v τ a)
    (hfr : v.containsSym σ_new = false) :
    EvalSymVal krate opaqueAdts ctx sglob Ω (vals_symB.aliasSym σ_old σ_new)
      (v.renamePlainSym σ_new σ_old) τ a :=
  osib_evalSymVal_evac_gen true σ_new σ_old hΩ_fresh hev hfr

private theorem osis_inner_renamePlainSym_containsSymTy_rev {σ_new σ_old σ : SymId}
    {τ₀ : SymTy} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ_new = false →
      SymBInnerContainsSymTy σ τ₀ (s.renamePlainSym σ_new σ_old) →
      SymBInnerContainsSymTy (if σ == σ_new then σ_old else σ) τ₀ s
  | .none, _, h => by simp [SymBInnerSnap.renamePlainSym_none, SymBInnerContainsSymTy] at h
  | .shr v_in F_in sub _ _ _, hfr, h => by
    rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerContainsSymTy] at h
    rw [SymBInnerContainsSymTy]
    rcases h with hv | hs
    · exact Or.inl (osib_renamePlainSym_containsSymTy_rev v_in hfr.1 hv)
    · exact Or.inr (osis_inner_renamePlainSym_containsSymTy_rev hfr.2 hs)
  | .fields ss, hfr, h => by
    have hfr_ss := SymBInnerSnap.containsPlainSym_fields_false hfr
    rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h
    have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old ss
    rw [hmap, SymBInnerContainsSymTy] at h
    rw [SymBInnerContainsSymTy]
    rcases h with ⟨s', hs', hcs'⟩; rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
    have _hsz : sizeOf s < sizeOf ss := list_mem_sizeOf_lt hs
    exact ⟨s, hs, osis_inner_renamePlainSym_containsSymTy_rev (hfr_ss s hs) hcs'⟩
termination_by s => sizeOf s
decreasing_by all_goals simp_wf; all_goals omega

mutual
  private theorem osis_symBInnerCoherent_evacuatePlainSym {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals_symB : SymValEnv ctx}
      (σ_new σ_old : SymId) (hΩ_fresh : ¬ Ω.containsSym σ_new) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglob Ω vals_symB snap v_sym τ →
        snap.containsPlainSym σ_new = false →
        SymBInnerCoherent opaqueAdts ctx sglob Ω (vals_symB.aliasSym σ_old σ_new)
          (snap.renamePlainSym σ_new σ_old) (v_sym.renamePlainSym σ_new σ_old) τ
    | .none, _, _, _, _ => by simp [SymBInnerSnap.renamePlainSym_none, SymBInnerCoherent.eq_def]
    | .shr v_in _ sub _ _ _, _, τ, hcoh, hfr => by
      rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff] at hfr
      rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerCoherent.eq_def]
      rw [SymBInnerCoherent.eq_def] at hcoh; dsimp only at hcoh ⊢
      cases hs : ovsStripPatternsCore τ with
      | ref _ innerTy k =>
        rw [hs] at hcoh
        cases k with
        | Mut => trivial
        | Shared =>
          dsimp only at hcoh ⊢
          obtain ⟨⟨a_in, hev_in⟩, hsub⟩ := hcoh
          exact ⟨⟨a_in, EvalSymVal_evacuatePlainSym σ_new σ_old hΩ_fresh hev_in hfr.1⟩,
            osis_symBInnerCoherent_evacuatePlainSym σ_new σ_old hΩ_fresh sub v_in innerTy hsub hfr.2⟩
      | _ => trivial
    | .fields ss, v_sym, τ, hcoh, hfr => by
      have hfr_ss := SymBInnerSnap.containsPlainSym_fields_false hfr
      rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old ss
      rw [hmap, SymBInnerCoherent.eq_def]
      rw [SymBInnerCoherent.eq_def] at hcoh; dsimp only at hcoh ⊢
      cases v_sym with
      | tuple fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases hs : ovsStripPatternsCore τ with
        | tuple τs =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == fs.length && fs.length == τs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss fs τs hcoh hfr_ss
        | adt id rs ts cs trs =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢
          cases hst : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            rw [hst] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
            cases hc : (ss.length == fs.length && fs.length == fTys.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [hc, ↓reduceIte] at hcoh ⊢
              exact osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss fs fTys hcoh hfr_ss
        | _ => trivial
      | variant tyId vid disc fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases hs : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢
          by_cases hty : tyId == tyId'
          · simp only [hty, ↓reduceIte] at hcoh ⊢
            cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              rw [hen] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
              cases hc : (ss.length == fs.length && fs.length == vTys.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [hc, ↓reduceIte] at hcoh ⊢
                exact osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss fs vTys hcoh hfr_ss
          · simp only [hty, Bool.false_eq_true, ↓reduceIte]
        | _ => trivial
      | array _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases hs : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss es _ hcoh hfr_ss
        | _ => trivial
      | slice _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases hs : ovsStripPatternsCore τ with
        | slice elemTy' =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss es _ hcoh hfr_ss
        | array elemTy' _ =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢; simp only [List.length_map]
          cases hc : (ss.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte] at hcoh ⊢
            exact osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss es _ hcoh hfr_ss
        | _ => trivial
      | box inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases hs : ovsStripPatternsCore τ with
        | box innerTy =>
          rw [hs] at hcoh; dsimp only at hcoh ⊢
          cases h1 : ss with
          | nil => trivial
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              rw [h1, h2] at hcoh; dsimp only [List.map] at hcoh ⊢
              exact osis_symBInnerCoherent_evacuatePlainSym σ_new σ_old hΩ_fresh s inner innerTy hcoh
                (hfr_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => trivial
        | _ => trivial
      | borrowMut _ inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases hs : ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          rw [hs] at hcoh
          cases k with
          | Shared => trivial
          | Mut =>
            dsimp only at hcoh ⊢
            cases h1 : ss with
            | nil => trivial
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                rw [h1, h2] at hcoh; dsimp only [List.map] at hcoh ⊢
                exact osis_symBInnerCoherent_evacuatePlainSym σ_new σ_old hΩ_fresh s inner innerTy hcoh
                  (hfr_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => trivial
        | _ => trivial
      | _ => rw [SymVal.renamePlainSym.eq_def]; cases ovsStripPatternsCore τ <;> exact True.intro
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem osis_symBInnerCoherentList_evacuatePlainSym {krate : Crate} {fd : FunDecl}
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals_symB : SymValEnv ctx}
      (σ_new σ_old : SymId) (hΩ_fresh : ¬ Ω.containsSym σ_new) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglob Ω vals_symB ss fs τs →
        (∀ s ∈ ss, s.containsPlainSym σ_new = false) →
        SymBInnerCoherentList opaqueAdts ctx sglob Ω (vals_symB.aliasSym σ_old σ_new)
          (ss.map (SymBInnerSnap.renamePlainSym σ_new σ_old)) (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs
    | [], [], [], _, _ => by simp [SymBInnerCoherentList.eq_def]
    | s :: ss, f :: fs, t :: ts, hcoh, hfr => by
      simp only [List.map_cons]
      rw [SymBInnerCoherentList.eq_def]; rw [SymBInnerCoherentList.eq_def] at hcoh
      exact ⟨osis_symBInnerCoherent_evacuatePlainSym σ_new σ_old hΩ_fresh s f t hcoh.1 (hfr s (.head _)),
        osis_symBInnerCoherentList_evacuatePlainSym σ_new σ_old hΩ_fresh ss fs ts hcoh.2 (fun z hz => hfr z (.tail _ hz))⟩
    | [], _ :: _, _, _, _ | [], [], _ :: _, _, _
    | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by
      simp only [List.map_nil, List.map_cons]; rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss _ _ => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem SymEnvCoherence_evacuatePlainSym {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (σ_new σ_old : SymId) (hΩ_fresh : ¬ Ω.containsSym σ_new)
    (hΓ_symB_fresh : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω
      (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S L env_exec
      (vals_symB.aliasSym σ_old σ_new) extShrLoans where
  staticSigValid := coh.staticSigValid
  staticLoansWf := coh.staticLoansWf
  symCoherent := fun σ τ' hc => by
    have hne : σ ≠ σ_new := fun heq => by
      subst heq; apply hΩ_fresh
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hs⟩ | ⟨ℓ, snap, hsn, hs⟩⟩
      · exact Or.inl ⟨x, v, hx, by clear hΩ_fresh hx; induction hs with
          | sym => simp [SymVal.containsSym]
          | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
          | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hm, ih⟩⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, by clear hΩ_fresh hu; induction hs with
          | sym => simp [SymVal.containsSym]
          | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
          | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hm, ih⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hbm, by
          simp only [AbsProjEntry.containsSym]
          clear hΩ_fresh hbm; induction hs with
          | sym => simp [SymVal.containsSym]
          | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
          | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hm, ih⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hsn, by
          simp only [AbsProjEntry.containsSym]
          clear hΩ_fresh hsn; induction hs with
          | sym => simp [SymVal.containsSym]
          | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
          | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
            simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hm, ih⟩⟩⟩)
    rcases coh.symCoherent σ τ' hc with ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ |
        ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_ne Γ σ_new σ_old hne).mpr hb, hg, hrel⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl,
        (SymValTypedEnv.binds_copyKey_ne Γ σ_new σ_old hne).mpr hb, h1, h2, hlen, hca, hrel⟩
  symBCoherent := fun σ τ' hc => by
    have hΩ_ghost : ¬ (Ω.withGhostStaticLoans extShrLoans).containsSym σ_new := by
      simpa [SymState.withGhostStaticLoans_containsSym] using hΩ_fresh
    rcases coh.symBCoherent σ τ' hc with
      ⟨e, a_l1, heq, hget, heq_orig, hvis, heval⟩ |
      ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, heval⟩
    · refine Or.inl ⟨e.renamePlainSym σ_new σ_old, a_l1, heq, by simp [hget], heq_orig, hvis, ?_⟩
      exact EvalSymVal_evacuatePlainSym σ_new σ_old hΩ_ghost heval (hΓ_symB_fresh σ e hget).1
    · refine Or.inr ⟨elemTy', len, e.renamePlainSym σ_new σ_old, a_sl, a_arr, heq, rfl, heq_orig,
        by simp [hget], hsl, harr, hlen, hca, ?_⟩
      exact EvalSymVal_evacuatePlainSym σ_new σ_old hΩ_ghost heval (hΓ_symB_fresh σ e hget).1
  symBPlainSymCoherent := fun σ_b e' σ τ₀ hΩ hget' hcs' => by
    rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hget'
    rcases hget' with ⟨e, hget, rfl⟩
    have hfr := hΓ_symB_fresh σ_b e hget
    have hcs : SymValContainsSymTy (if σ == σ_new then σ_old else σ) τ₀ e.valSym ∨
        SymBInnerContainsSymTy (if σ == σ_new then σ_old else σ) τ₀ e.inner :=
      hcs'.imp (osib_renamePlainSym_containsSymTy_rev e.valSym hfr.1)
        (osis_inner_renamePlainSym_containsSymTy_rev hfr.2)
    by_cases hσ : σ = σ_new
    · subst hσ; simp only [beq_self_eq_true, ↓reduceIte] at hcs
      rcases coh.symBPlainSymCoherent σ_b e σ_old τ₀ hΩ hget hcs with
        ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_self Γ σ σ_old).mpr hb,
          by simp [SymValEnv.aliasSym_sym, hg], hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl,
          (SymValTypedEnv.binds_copyKey_self Γ σ σ_old).mpr hb,
          by simp [SymValEnv.aliasSym_sym, h1], by simp [SymValEnv.aliasSym_sym, h2], hlen, hca, hrel⟩
    · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hcs
      rcases coh.symBPlainSymCoherent σ_b e σ τ₀ hΩ hget hcs with
        ⟨H, hres, a_hi, a_l1, hb, hg, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_ne Γ σ_new σ_old hσ).mpr hb,
          by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hσ, hg], hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl,
          (SymValTypedEnv.binds_copyKey_ne Γ σ_new σ_old hσ).mpr hb,
          by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hσ, h1],
          by simp [SymValEnv.aliasSym_sym, beq_false_of_ne hσ, h2], hlen, hca, hrel⟩
  symBInnerCoherent := fun σ_b e' hΩ hget' => by
    rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hget'
    rcases hget' with ⟨e, hget, rfl⟩
    exact osis_symBInnerCoherent_evacuatePlainSym σ_new σ_old
      (by simpa [SymState.withGhostStaticLoans_containsSym] using hΩ_fresh)
      e.inner e.valSym e.origTy (coh.symBInnerCoherent σ_b e hΩ hget) (hΓ_symB_fresh σ_b e hget).2
  pinCoherent := coh.pinCoherent
  sglobCoherent := coh.sglobCoherent
  shrLoanSnapEval := coh.shrLoanSnapEval
  resLoanSnapEval := coh.resLoanSnapEval

/-- One ghost alpha-evacuation step `σ_old ↦ freshSymAbove ...` updating `(Γ, Γ_symB, vals_symB)`. -/
def evacuatePlainSymStep {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (complSyms : List SymId) (snaps : List SymVal)
    (allAvoid : List SymId) (σ_old : SymId)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (vals_symB : SymValEnv ctx) :
    SymValTypedEnv T GF Eff pc × SymBValEnv × SymValEnv ctx :=
  let σ_ghost := freshSymAbove Ω Γ_symB complSyms snaps allAvoid
  (Γ.copyKey σ_ghost σ_old, Γ_symB.renamePlainSym σ_ghost σ_old, vals_symB.aliasSym σ_old σ_ghost)

/-- List-indexed ghost alpha-evacuation threading `allAvoid` so later fresh IDs never collide
    with already-retired plain symbols. -/
def evacuatePlainSymsEnvAux {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (complSyms : List SymId) (snaps : List SymVal)
    (allAvoid : List SymId) :
    List SymId → SymValTypedEnv T GF Eff pc → SymBValEnv → SymValEnv ctx →
    SymValTypedEnv T GF Eff pc × SymBValEnv × SymValEnv ctx
  | [], Γ, Γ_symB, vals_symB => (Γ, Γ_symB, vals_symB)
  | σ_old :: rest, Γ, Γ_symB, vals_symB =>
    let st := evacuatePlainSymStep ctx Ω complSyms snaps allAvoid σ_old Γ Γ_symB vals_symB
    evacuatePlainSymsEnvAux ctx Ω complSyms snaps allAvoid rest st.1 st.2.1 st.2.2

/-- Top-level `List SymId` ghost alpha-evacuation of all `retired` plain symbols out of `Γ_symB`. -/
def evacuatePlainSymsEnv {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (complSyms : List SymId) (snaps : List SymVal)
    (retired : List SymId) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (vals_symB : SymValEnv ctx) :
    SymValTypedEnv T GF Eff pc × SymBValEnv × SymValEnv ctx :=
  evacuatePlainSymsEnvAux ctx Ω complSyms snaps retired retired Γ Γ_symB vals_symB

private theorem osis_inner_renamePlainSym_containsSym_old_false {σ_new σ_old : SymId}
    (hne : σ_new ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_new σ_old).containsPlainSym σ_old = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => simp [SymBInnerSnap.renamePlainSym_none]
  | shr v_in _ sub hns _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def]
    simp [osib_renamePlainSym_containsSym_old_false hne v_in hns, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
    have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old fs
    rw [hmap, SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false]
    rintro ⟨_, hm⟩ _; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; simp [ih f hf]

private theorem osis_inner_renamePlainSym_containsPlainSym_ne {σ_new σ_old t : SymId}
    (hne1 : t ≠ σ_new) (hne2 : t ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_new σ_old).containsPlainSym t = s.containsPlainSym t := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => simp [SymBInnerSnap.renamePlainSym_none]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def,
      SymBInnerSnap.containsPlainSym.eq_def]
    simp [osib_renamePlainSym_containsSym_ne hne1 hne2, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
    have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old fs
    rw [hmap, SymBInnerSnap.containsPlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
      fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩

/-- Complete multi-symbol ghost alpha-evacuation bundle over `evacuatePlainSymsEnvAux`, preserving
    `OwnLocalSlots`, `OwnAnonSlots`, `ComplSymsTokBag`, `LocalShrLoanLedger`, `stateShrFracSumPhys`,
    `RootShrShadowed`, `SymEnvCoherence`, and guaranteeing `e'.valSym.containsSym r = false ∧
    e'.inner.containsPlainSym r = false` for every `r ∈ todo`. -/
theorem evacuatePlainSymsEnvAux_sound {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {γf : GName} {fr : StackFrame (BasicMem T)}
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId} {argCount : Nat}
    {F_loc : LocalId → BorShrFracMap} {dropRoot? : Option (DropGlueRootSlotCfg env)}
    {llbcLoc : LocalId → LLBCVal} {anonTy? : LLBC.Unnamed → Option SymTy}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {F_abs : AbsId → List AbsEntryFrac} {env_exec : SymExecEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (Ω : SymState) (complSyms : List SymId) (allAvoid : List SymId) :
    ∀ (todo : List SymId) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (vals_symB : SymValEnv ctx)
      (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
      (_coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans),
      (∀ r ∈ todo, r ∈ allAvoid) →
      let res := evacuatePlainSymsEnvAux ctx Ω complSyms (ledger.entries.map (·.snap)) allAvoid todo Γ Γ_symB vals_symB
      (∀ r ∈ todo, ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym r = false ∧
        e'.inner.containsPlainSym r = false) ∧
      (∀ s ∈ allAvoid, (∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym s = false ∧
          e.inner.containsPlainSym s = false) →
        ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym s = false ∧
          e'.inner.containsPlainSym s = false) ∧
      (∀ σ e', res.2.1.get? σ = some e' → ∃ e, Γ_symB.get? σ = some e ∧
        e'.origTy = e.origTy ∧ e'.fracMap = e.fracMap ∧
        (∀ ℓ, e'.valSym.containsLoanShr ℓ = e.valSym.containsLoanShr ℓ) ∧
        (∀ ℓ, e'.valSym.containsBorrowShrRes ℓ = e.valSym.containsBorrowShrRes ℓ)) ∧
      (∀ σ, Ω.containsSym σ → res.1.get? σ = Γ.get? σ) ∧
      (∀ s ∈ complSyms, res.1.get? s = Γ.get? s) ∧
      (∀ e ∈ ledger.entries, ∀ σ, e.snap.containsSym σ = true → res.1.get? σ = Γ.get? σ) ∧
      (∀ owns ℓ_p, stateShrFracSumPhys owns env.krate Ω res.2.1 L F_loc F_anon F_abs ℓ_p complSyms =
        stateShrFracSumPhys owns env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms) ∧
      (∀ ℓ_r ℓ_p, RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
        RootShrShadowed env.krate S.ownsSnapFn Ω res.2.1 L F_loc F_anon F_abs ℓ_r ℓ_p complSyms) ∧
      (ComplSymsTokBag env.krate L res.2.1 S γt complSyms = ComplSymsTokBag env.krate L Γ_symB S γt complSyms) ∧
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω res.1 res.2.1 S L env_exec res.2.2 extShrLoans ∧
      (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
        OwnLocalSlots env L res.1 res.2.1 S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω) ∧
      (OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
        OwnAnonSlots env L res.1 res.2.1 S γt anonTy? F_anon llbcAnon Ω) ∧
      ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L res.1 res.2.1 S γt Ω F_loc F_anon F_abs complSyms,
        (ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
        ledger'.entries.map (·.snap) = ledger.entries.map (·.snap)
  | [], Γ, Γ_symB, vals_symB, ledger, coh, _ => by
    dsimp only [evacuatePlainSymsEnvAux]
    exact ⟨(fun _ h => by cases h), fun _ _ h σ e' hg => h σ e' hg,
      fun σ e' hg => ⟨e', hg, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ h => h, rfl, coh, .rfl, .rfl, ledger, .rfl, rfl⟩
  | σ_old :: rest, Γ, Γ_symB, vals_symB, ledger, coh, hsub => by
    dsimp only [evacuatePlainSymsEnvAux, evacuatePlainSymStep]
    let snaps := ledger.entries.map (·.snap)
    let σ_g := freshSymAbove Ω Γ_symB complSyms snaps allAvoid
    obtain ⟨hΩ, hcp, hav, hsn, hgb⟩ := freshSymAbove_spec Ω Γ_symB complSyms snaps allAvoid
    have hsn' : ∀ e ∈ ledger.entries, e.snap.containsSym σ_g = false :=
      fun e he => hsn e.snap (List.mem_map_of_mem he)
    have hgb_all : ∀ σ e, Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false :=
      fun σ e hg => (hgb σ e hg).2
    have hgb_val : ∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym σ_g = false :=
      fun σ e hg => (hgb_all σ e hg).1
    have hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsSym σ_g = false := fun x s hx => by
      cases s with
      | dead _ => simp [LocalSlot.containsSym]
      | live v => exact Bool.eq_false_iff.mpr fun hc => hΩ (Or.inl ⟨x, v, hx, by simpa [LocalSlot.containsSym] using hc⟩)
    have han_fr : ∀ u v, Ω.getAnon? u = some v → v.containsSym σ_g = false := fun u v hu =>
      Bool.eq_false_iff.mpr fun hc => hΩ (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
    let Γ₁ := Γ.copyKey σ_g σ_old
    let Γ_symB₁ := Γ_symB.renamePlainSym σ_g σ_old
    let vals_symB₁ := vals_symB.aliasSym σ_old σ_g
    obtain ⟨ledger₁, hLed₁, hsn_eq₁⟩ :=
      LocalShrLoanLedger_evacuatePlainSym ledger σ_g σ_old hsn' hgb_all
    have hcoh₁ := SymEnvCoherence_evacuatePlainSym coh σ_g σ_old hΩ hgb_all
    have hsn_arg : ledger₁.entries.map (·.snap) = snaps := hsn_eq₁
    have ih := evacuatePlainSymsEnvAux_sound (γf := γf) (fr := fr) (localTy? := localTy?)
      (localPty? := localPty?) (argCount := argCount) (dropRoot? := dropRoot?) (llbcLoc := llbcLoc)
      (anonTy? := anonTy?) (llbcAnon := llbcAnon)
      Ω complSyms allAvoid rest Γ₁ Γ_symB₁ vals_symB₁ ledger₁ hcoh₁
      (fun r hr => hsub r (.tail _ hr))
    dsimp only at ih
    rw [hsn_arg] at ih
    rcases ih with ⟨h_rest, h_keep, h_rel, h_Γ_Ω, h_Γ_cp, h_Γ_sn, h_sum, h_sh, h_comp, h_coh, h_loc, h_an, ledger', h_led, h_snf⟩
    have h_step_old : ∀ σ e₁, Γ_symB₁.get? σ = some e₁ → e₁.valSym.containsSym σ_old = false ∧
        e₁.inner.containsPlainSym σ_old = false := by
      intro σ e₁ hg₁; rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, _, rfl⟩
      have hne : σ_g ≠ σ_old := hav σ_old (hsub σ_old (.head _))
      exact ⟨osib_renamePlainSym_containsSym_old_false hne e.valSym e.noSymB,
        osis_inner_renamePlainSym_containsSym_old_false hne e.inner⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_coh, ?_, ?_, ledger', hLed₁.trans h_led, h_snf⟩
    · intro r hr σ e' hg'
      rcases List.mem_cons.mp hr with rfl | htl
      · exact h_keep r (hsub r (.head _)) h_step_old σ e' hg'
      · exact h_rest r htl σ e' hg'
    · intro s hs h_orig σ e' hg'
      refine h_keep s hs (fun σ₀ e₁ hg₁ => ?_) σ e' hg'
      rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, hge, rfl⟩
      by_cases hso : s = σ_old
      · subst hso; exact h_step_old σ₀ _ (by simp [Γ_symB₁, hge])
      · refine ⟨?_, ?_⟩
        · rw [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsSym_ne (hav s hs).symm hso]
          exact (h_orig σ₀ e hge).1
        · dsimp only [SymBValEntry.renamePlainSym]
          rw [osis_inner_renamePlainSym_containsPlainSym_ne (hav s hs).symm hso]
          exact (h_orig σ₀ e hge).2
    · intro σ e' hg'
      obtain ⟨e₁, hg₁, ho₁, hf₁, hl₁, hb₁⟩ := h_rel σ e' hg'
      rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, hge, rfl⟩
      refine ⟨e, hge, ho₁, hf₁, fun ℓ => (hl₁ ℓ).trans ?_, fun ℓ => (hb₁ ℓ).trans ?_⟩
      · exact osib_renamePlainSym_containsLoanShr_iff σ_g σ_old ℓ e.valSym
      · exact osib_renamePlainSym_containsBorrowShrRes_iff σ_g σ_old ℓ e.valSym
    · intro σ hσ
      have hne : σ ≠ σ_g := fun heq => by subst heq; exact hΩ hσ
      exact (h_Γ_Ω σ hσ).trans (SymValTypedEnv.get?_copyKey_ne Γ σ_g σ_old hne)
    · intro s hs
      have hne : s ≠ σ_g := fun heq => by subst heq; exact hcp hs
      exact (h_Γ_cp s hs).trans (SymValTypedEnv.get?_copyKey_ne Γ σ_g σ_old hne)
    · intro e he σ hcs
      have he₁ : e.snap ∈ ledger₁.entries.map (·.snap) := hsn_eq₁ ▸ List.mem_map_of_mem he
      obtain ⟨e₁, he₁_m, he₁_sn⟩ := List.mem_map.mp he₁
      have hne : σ ≠ σ_g := fun heq => by subst heq; rw [hsn' e he] at hcs; cases hcs
      exact (h_Γ_sn e₁ he₁_m σ (he₁_sn ▸ hcs)).trans (SymValTypedEnv.get?_copyKey_ne Γ σ_g σ_old hne)
    · intro owns ℓ_p
      exact (h_sum owns ℓ_p).trans (stateShrFracSumPhys_evacuatePlainSym owns env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms σ_g σ_old)
    · intro ℓ_r ℓ_p hr
      exact h_sh ℓ_r ℓ_p ((RootShrShadowed_evacuatePlainSym env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms σ_g σ_old).mpr hr)
    · rw [h_comp, ComplSymsTokBag_evacuatePlainSym]
    · exact (OwnLocalSlots_evacuatePlainSym env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
        F_loc dropRoot? llbcLoc Ω σ_g σ_old hloc_fr (fun _ _ _ σ e _ hg => hgb_all σ e hg)).2.trans h_loc
    · exact (OwnAnonSlots_evacuatePlainSym env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω σ_g σ_old
        han_fr (fun _ _ _ σ e _ hg => hgb_all σ e hg)).2.trans h_an

theorem evacuatePlainSymsEnv_sound {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {γf : GName} {fr : StackFrame (BasicMem T)}
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId} {argCount : Nat}
    {F_loc : LocalId → BorShrFracMap} {dropRoot? : Option (DropGlueRootSlotCfg env)}
    {llbcLoc : LocalId → LLBCVal} {anonTy? : LLBC.Unnamed → Option SymTy}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {F_abs : AbsId → List AbsEntryFrac} {env_exec : SymExecEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (Ω : SymState) (complSyms : List SymId) (retired : List SymId)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (vals_symB : SymValEnv ctx)
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans) :
    let res := evacuatePlainSymsEnv ctx Ω complSyms (ledger.entries.map (·.snap)) retired Γ Γ_symB vals_symB
    (∀ r ∈ retired, ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym r = false ∧
      e'.inner.containsPlainSym r = false) ∧
    (∀ s ∈ retired, (∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym s = false ∧
        e.inner.containsPlainSym s = false) →
      ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym s = false ∧
        e'.inner.containsPlainSym s = false) ∧
    (∀ σ e', res.2.1.get? σ = some e' → ∃ e, Γ_symB.get? σ = some e ∧
      e'.origTy = e.origTy ∧ e'.fracMap = e.fracMap ∧
      (∀ ℓ, e'.valSym.containsLoanShr ℓ = e.valSym.containsLoanShr ℓ) ∧
      (∀ ℓ, e'.valSym.containsBorrowShrRes ℓ = e.valSym.containsBorrowShrRes ℓ)) ∧
    (∀ σ, Ω.containsSym σ → res.1.get? σ = Γ.get? σ) ∧
    (∀ s ∈ complSyms, res.1.get? s = Γ.get? s) ∧
    (∀ e ∈ ledger.entries, ∀ σ, e.snap.containsSym σ = true → res.1.get? σ = Γ.get? σ) ∧
    (∀ owns ℓ_p, stateShrFracSumPhys owns env.krate Ω res.2.1 L F_loc F_anon F_abs ℓ_p complSyms =
      stateShrFracSumPhys owns env.krate Ω Γ_symB L F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ ℓ_r ℓ_p, RootShrShadowed env.krate S.ownsSnapFn Ω Γ_symB L F_loc F_anon F_abs ℓ_r ℓ_p complSyms →
      RootShrShadowed env.krate S.ownsSnapFn Ω res.2.1 L F_loc F_anon F_abs ℓ_r ℓ_p complSyms) ∧
    (ComplSymsTokBag env.krate L res.2.1 S γt complSyms = ComplSymsTokBag env.krate L Γ_symB S γt complSyms) ∧
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω res.1 res.2.1 S L env_exec res.2.2 extShrLoans ∧
    (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots env L res.1 res.2.1 S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω) ∧
    (OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
      OwnAnonSlots env L res.1 res.2.1 S γt anonTy? F_anon llbcAnon Ω) ∧
    ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L res.1 res.2.1 S γt Ω F_loc F_anon F_abs complSyms,
      (ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
      ledger'.entries.map (·.snap) = ledger.entries.map (·.snap) :=
  evacuatePlainSymsEnvAux_sound (γf := γf) (fr := fr) (localTy? := localTy?)
    (localPty? := localPty?) (argCount := argCount) (dropRoot? := dropRoot?) (llbcLoc := llbcLoc)
    (anonTy? := anonTy?) (llbcAnon := llbcAnon)
    Ω complSyms retired retired Γ Γ_symB vals_symB ledger coh (fun _ h => h)

end PlainSymGhostEvacuation

/-! ## Section 3: Silent Kernel Sanity Canaries -/
section SubstCanaries
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
    ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L' γt (Ω.substLoan ℓ_new ℓ_old), res.inv ⊢@{IProp GF} res'.inv :=
  StaticShrLoanReserve_substLoan res ℓ_new ℓ_old hfresh hL_ne
end SubstCanaries

end Aeneas.IrisWP
