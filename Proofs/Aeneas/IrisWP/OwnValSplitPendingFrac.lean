/-
  Wave-3A Explicit-Fraction Pending Mutable-Borrow Splitting (`OwnValLoanFrac_splitPendingByTy_absF`,
  `OwnValLoanFrac_splitPendingByTyDag_multiF`) (`Aeneas.IrisWP.OwnValSplitPendingFrac`).
-/
import Proofs.Aeneas.IrisWP.OwnValSplitPending

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section PendingSplitFracLaws

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem symValErasedComplBag_tuple_cons (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (v : SymVal) (vs : List SymVal) :
    symValErasedComplBag krate L S γt Γ_symB (.tuple (v :: vs)) =
      iprop(symValErasedComplBag krate L S γt Γ_symB v ∗
        symValErasedComplBag krate L S γt Γ_symB (.tuple vs)) := by
  conv => lhs; rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]
  conv => rhs; rhs; rw [symValErasedComplBag.eq_def]

private theorem symValErasedComplBag_array_cons (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (elemTy : SymTy) (v : SymVal) (vs : List SymVal) :
    symValErasedComplBag krate L S γt Γ_symB (.array elemTy (v :: vs)) =
      iprop(symValErasedComplBag krate L S γt Γ_symB v ∗
        symValErasedComplBag krate L S γt Γ_symB (.array elemTy vs)) := by
  conv => lhs; rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]
  conv => rhs; rhs; rw [symValErasedComplBag.eq_def]

private theorem symValErasedComplBag_slice_cons (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (elemTy : SymTy) (v : SymVal) (vs : List SymVal) :
    symValErasedComplBag krate L S γt Γ_symB (.slice elemTy (v :: vs)) =
      iprop(symValErasedComplBag krate L S γt Γ_symB v ∗
        symValErasedComplBag krate L S γt Γ_symB (.slice elemTy vs)) := by
  conv => lhs; rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]
  conv => rhs; rhs; rw [symValErasedComplBag.eq_def]

/-- Explicit-fraction Stage 3b-1 linear `.borrowShr` transfer into `[.borrowShr ℓ ty_v]` with `[.shr q]`. -/
theorem OwnValLoanFrac_splitPendingByTy_linear_borrowShrF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (ℓ : LLBC.Loan) (ty_v : SymTy) (ρ' : RegionVar) (ty' : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) v_llbc ⊢@{IProp GF}
      ∃ q : Qp,
        ⌜F.get? [] ℓ = some q⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F' (.ignored (.ref ρ' ty' .Shared)) (.ref ρ' ty' .Shared) v_llbc ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt [.borrowShr ℓ ty_v] [.shr q] := by
  refine (ovs_OwnValLoanFrac_to_borrowShr_entryF env L Γ Γ_symB S γt F ℓ ty_v
    (.ref ρ' ty' .Shared) v_llbc).trans ?_
  iintro ⟨%q, %hq, H⟩
  iexists q
  isplitr; · ipureintro; exact hq
  isplitl []
  · iapply (OwnValLoanFrac_ignored_iff env L Γ Γ_symB S γt F' (.ref ρ' ty' .Shared)
      (.ref ρ' ty' .Shared) v_llbc).mpr; itrivial
  · iapply (InterpAbsEntriesF_cons ..).mpr
    isplitl [H]; · iexact H
    iapply (InterpAbsEntriesF_nil ..).mpr; itrivial

private theorem valShrFracSumList_shift (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal),
      valShrFracSumList ownsSnap L F ℓ_phys (k + 1) fs =
        valShrFracSumList ownsSnap L (ovsShiftFrac 1 F) ℓ_phys k fs
  | _, [] => by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
  | k, f :: fs => by
    rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
    have heq : (ovsShiftFrac 1 F).atIdx k = F.atIdx (k + 1) := by
      cases F; apply congrArg BorShrFracMap.mk; funext p ℓ; simp [ovsShiftFrac, Nat.add_comm]
    rw [heq, valShrFracSumList_shift ownsSnap L F ℓ_phys (k + 1) fs]

private theorem ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (R : List RegionVar)
    (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap),
      splitPendingArgOK R v ty = true →
      ty.hasBorrows = false →
      valShrFracSum ownsSnap L F ℓ_phys v = 0
  | .bool _, _, F, _, _ | .int _ _, _, F, _, _ | .char _, _, F, _, _
  | .fnDef _, _, F, _, _ | .sym _ _, _, F, _, _ | .loanMut _ _, _, F, _, _
  | .symB _ _, _, F, _, _ => by rw [valShrFracSum.eq_def]
  | .borrowMut _ _, ty, _, hok, hnb | .borrowShr _ _, ty, _, hok, hnb => by
    cases ty with
    | ref _ _ k =>
      cases k <;> (simp [splitPendingArgOK] at hok; try simp [SymTy.hasBorrows] at hnb)
    | _ => simp [splitPendingArgOK] at hok
  | .box w, ty, F, hok, hnb => by
    cases ty with
    | box ty' =>
      simp only [splitPendingArgOK] at hok
      simp only [SymTy.hasBorrows] at hnb
      rw [valShrFracSum.eq_def]; dsimp only
      exact ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys w ty' F.atInner hok hnb
    | _ => simp [splitPendingArgOK] at hok
  | .tuple vs, ty, F, hok, hnb => by
    cases ty with
    | tuple ts =>
      cases vs with
      | nil => rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]
      | cons v vs' =>
        cases ts with
        | nil => simp [splitPendingArgOK] at hok
        | cons t ts' =>
          have hok_split : splitPendingArgOK R v t = true ∧
              splitPendingArgOK R (.tuple vs') (.tuple ts') = true := by
            rw [splitPendingArgOK] at hok
            simp only [Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq, List.all_eq_true] at hok
            refine ⟨hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _), ?_⟩
            rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
            refine ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => ?_⟩
            apply hok.2 (⟨x, .tail _ hx⟩, y)
            rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]
            exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩)
          have hnb_split : t.hasBorrows = false ∧ (SymTy.tuple ts').hasBorrows = false := by
            simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb ⊢
            exact ⟨Bool.eq_false_iff.mpr (hnb ⟨t, .head _⟩),
              fun ⟨x, hx⟩ => hnb ⟨x, .tail _ hx⟩⟩
          rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
          have h1 := ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys v t (F.atIdx 0)
            hok_split.1 hnb_split.1
          have h2 := ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys (.tuple vs') (.tuple ts')
            (ovsShiftFrac 1 F) hok_split.2 hnb_split.2
          rw [valShrFracSum.eq_def] at h2; dsimp only at h2
          rw [← valShrFracSumList_shift] at h2
          rw [h1, h2, Rat.add_zero]
    | _ => simp [splitPendingArgOK] at hok
  | .array elemTy vs, ty, F, hok, hnb => by
    cases ty with
    | array ty' len =>
      cases vs with
      | nil => rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]
      | cons v vs' =>
        have hok_split : splitPendingArgOK R v ty' = true ∧
            splitPendingArgOK R (.array elemTy vs') (.array ty' vs'.length) = true := by
          rw [splitPendingArgOK] at hok
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok
          refine ⟨hok.2 ⟨v, .head _⟩, ?_⟩
          rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies]
          exact ⟨trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
        have hnb' : ty'.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
        rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
        have h1 := ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys v ty' (F.atIdx 0)
          hok_split.1 hnb'
        have h2 := ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys (.array elemTy vs') (.array ty' vs'.length)
          (ovsShiftFrac 1 F) hok_split.2 (by simpa [SymTy.hasBorrows] using hnb')
        rw [valShrFracSum.eq_def] at h2; dsimp only at h2
        rw [← valShrFracSumList_shift] at h2
        rw [h1, h2, Rat.add_zero]
    | _ => simp [splitPendingArgOK] at hok
  | .slice elemTy vs, ty, F, hok, hnb => by
    cases ty with
    | slice ty' =>
      cases vs with
      | nil => rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]
      | cons v vs' =>
        have hok_split : splitPendingArgOK R v ty' = true ∧
            splitPendingArgOK R (.slice elemTy vs') (.slice ty') = true := by
          rw [splitPendingArgOK] at hok
          simp only [List.all_eq_true, List.mem_attach, true_implies] at hok
          refine ⟨hok ⟨v, .head _⟩, ?_⟩
          rw [splitPendingArgOK]; simp only [List.all_eq_true, List.mem_attach, true_implies]
          exact fun ⟨x, hx⟩ => hok ⟨x, .tail _ hx⟩
        have hnb' : ty'.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
        rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
        have h1 := ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys v ty' (F.atIdx 0)
          hok_split.1 hnb'
        have h2 := ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows ownsSnap L R ℓ_phys (.slice elemTy vs') (.slice ty')
          (ovsShiftFrac 1 F) hok_split.2 (by simpa [SymTy.hasBorrows] using hnb')
        rw [valShrFracSum.eq_def] at h2; dsimp only at h2
        rw [← valShrFracSumList_shift] at h2
        rw [h1, h2, Rat.add_zero]
    | _ => simp [splitPendingArgOK] at hok
  | .boxDerefPtr _ _, ty, _, hok, _ | .variant _ _ _ _, ty, _, hok, _
  | .bot _, ty, _, hok, _ | .loanShr _ _, ty, _, hok, _
  | .borrowRes _ _, ty, _, hok, _ | .ignored _, ty, _, hok, _
  | .borrowFake _, ty, _, hok, _ => by
    cases ty <;> simp [splitPendingArgOK] at hok
termination_by v _ _ => sizeOf v
decreasing_by
  all_goals (try subst_vars)
  all_goals simp_wf
  all_goals omega

mutual
  private theorem valShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal), 0 ≤ valShrFracSum ownsSnap L F ℓ_phys v
    | F, .borrowShr ℓ _ | F, .borrowRes ℓ _ => by
      rw [valShrFracSum.eq_def]; dsimp only
      split
      · cases F.get? [] ℓ with
        | none => exact Rat.le_refl
        | some q => exact Rat.le_of_lt q.2
      · exact Rat.le_refl
    | F, .loanShr ℓ snap => by
      rw [valShrFracSum.eq_def]; dsimp only
      split
      · exact Rat.le_refl
      · exact valShrFracSum_nonneg ownsSnap L ℓ_phys F.atInner snap
    | F, .box inner | F, .borrowMut _ inner => by
      rw [valShrFracSum.eq_def]; dsimp only
      exact valShrFracSum_nonneg ownsSnap L ℓ_phys F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valShrFracSum.eq_def]; dsimp only
      exact valShrFracSumList_nonneg ownsSnap L ℓ_phys F 0 fs
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _ | _, .boxDerefPtr _ _ | _, .borrowFake _ => by
      rw [valShrFracSum.eq_def]; exact Rat.le_refl
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem valShrFracSumList_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal), 0 ≤ valShrFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => by rw [valShrFracSumList.eq_def]; exact Rat.le_refl
    | F, k, f :: fs => by
      rw [valShrFracSumList.eq_def]; dsimp only
      exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_phys (F.atIdx k) f)
        (valShrFracSumList_nonneg ownsSnap L ℓ_phys F (k + 1) fs)
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem absEntriesShrFracSum_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      0 ≤ absEntriesShrFracSum ownsSnap L es fs ℓ_phys
  | [], _ | _, [] => by simp [absEntriesShrFracSum]
  | e :: es, f :: fs => by
    rw [absEntriesShrFracSum_cons]
    have hhd : 0 ≤ absEntryFracVal ownsSnap L ℓ_phys e f := by
      cases e with
      | borrowShr ℓ _ =>
        cases f with
        | none | sub _ => exact Rat.le_refl
        | shr q =>
          dsimp only [absEntryFracVal]; split
          · exact Rat.le_of_lt q.2
          · exact Rat.le_refl
      | borrowMut _ v =>
        cases f with
        | none | shr _ => exact Rat.le_refl
        | sub F_in =>
          cases v with
          | ignored _ => exact Rat.le_refl
          | _ => exact valShrFracSum_nonneg ownsSnap L ℓ_phys F_in _
      | loanShr ℓ snap =>
        cases f with
        | none | shr _ => exact Rat.le_refl
        | sub F_in =>
          dsimp only [absEntryFracVal]; split
          · exact Rat.le_refl
          · exact valShrFracSum_nonneg ownsSnap L ℓ_phys F_in snap
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        cases f <;> exact Rat.le_refl
    exact Rat.add_nonneg hhd (absEntriesShrFracSum_nonneg ownsSnap L ℓ_phys es fs)

private theorem ovs_splitPendingByTy_coreF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (hR_ne : .erased ∉ R) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v.canSplitPendingMut = true →
      splitPendingArgOK R v ty = true →
      SymBOrigTyOk env.krate Γ_symB v ty →
      (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) →
      OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
        ∃ (outerEs : List AbsProjEntry) (fs_out fs_pipe : List AbsEntryFrac),
          ⌜valToAbsEntries? (splitPendingByTy R v ty).1 = some outerEs ∧
            (∀ ℓ_phys : LLBC.Loan,
              valShrFracSum S.ownsSnapFn L F ℓ_phys v =
                absEntriesShrFracSum S.ownsSnapFn L outerEs fs_out ℓ_phys +
                  absEntriesShrFracSum S.ownsSnapFn L (splitPendingByTy R v ty).2 fs_pipe ℓ_phys)⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTy R v ty).2 fs_pipe ∗
          symValErasedComplBag env.krate L S γt Γ_symB v
  | .bool b, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]; iintro _
    iexists [], [], []
    isplitr; · ipureintro; exact ⟨by rw [valToAbsEntries?], fun _ => by rw [valShrFracSum.eq_def]; dsimp only; simp [Rat.add_zero]⟩
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    rw [symValErasedComplBag.eq_def]; itrivial
  | .int it n, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]; iintro _
    iexists [], [], []
    isplitr; · ipureintro; exact ⟨by rw [valToAbsEntries?], fun _ => by rw [valShrFracSum.eq_def]; dsimp only; simp [Rat.add_zero]⟩
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    rw [symValErasedComplBag.eq_def]; itrivial
  | .char c, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]; iintro _
    iexists [], [], []
    isplitr; · ipureintro; exact ⟨by rw [valToAbsEntries?], fun _ => by rw [valShrFracSum.eq_def]; dsimp only; simp [Rat.add_zero]⟩
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    rw [symValErasedComplBag.eq_def]; itrivial
  | .fnDef fp, ty, F, v_llbc, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOK] at hok
    simp only [splitPendingByTy]; iintro _
    iexists [], [], []
    isplitr; · ipureintro; exact ⟨by rw [valToAbsEntries?], fun _ => by rw [valShrFracSum.eq_def]; dsimp only; simp [Rat.add_zero]⟩
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    rw [symValErasedComplBag.eq_def]; itrivial
  | .sym σ ty_s, ty, F, v_llbc, _, _, _, _ => by
    have hsp : splitPendingByTy R (.sym σ ty_s) ty = (.sym σ ty_s, []) := by
      cases ty <;> simp [splitPendingByTy]
    rw [hsp]; iintro _
    iexists [], [], []
    isplitr; · ipureintro; exact ⟨by rw [valToAbsEntries?], fun _ => by rw [valShrFracSum.eq_def]; dsimp only; simp [Rat.add_zero]⟩
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    rw [symValErasedComplBag.eq_def]; itrivial
  | .loanMut ℓ ty_r, ty, F, v_llbc, _, _, _, _ => by
    have hsp : splitPendingByTy R (.loanMut ℓ ty_r) ty = (.loanMut ℓ ty_r, []) := by
      cases ty <;> simp [splitPendingByTy]
    rw [hsp]; iintro _
    iexists [.loanMut ℓ ty_r], [.none], []
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only
      rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]; simp [absEntryFracVal, Rat.add_zero]
    isplitl []
    · iapply (InterpAbsEntriesF_cons ..).mpr
      isplitl []
      · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; · itrivial
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl []
    · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    · rw [symValErasedComplBag.eq_def]; itrivial
  | .borrowShr ℓ ty_v, ty, F, v_llbc, _, hok, _, _ => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOK] at hok
      | Shared =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hok
        have hr : R.contains ρ' = true := hok.1.1
        have hsp : splitPendingByTy R (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
            (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
          rw [splitPendingByTy]; simp only [hr, ↓reduceIte]
        rw [hsp]
        refine (OwnValLoanFrac_splitPendingByTy_linear_borrowShrF env L Γ Γ_symB S γt F F
          ℓ ty_v ρ' ty' v_llbc).trans ?_
        iintro ⟨%q, %hq, _, Hpipe⟩
        iexists [], [], [.shr q]
        isplitr
        · ipureintro; refine ⟨by rw [valToAbsEntries?], fun ℓ_phys => ?_⟩
          rw [valShrFracSum.eq_def]; dsimp only
          rw [hq, absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]
          simp [absEntryFracVal, optQpVal_some, Rat.zero_add, Rat.add_zero]
        isplitl []
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hpipe]
        · iexact Hpipe
        · rw [symValErasedComplBag.eq_def]; itrivial
    | _ => simp [splitPendingArgOK] at hok
  | .symB σ ty_s, ty, F, v_llbc, _, _, hOrig, hnoIn => by
    have hsp : splitPendingByTy R (.symB σ ty_s) ty =
        (if ty.containsAnyRegion R then (.ignored ty, [.projBorrows σ ty (R.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases ty <;> simp [splitPendingByTy]
    rw [hsp]
    refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty_s ty v_llbc).1.trans ?_
    iintro ⟨%e, %hget, Hval⟩
    rw [SymBOrigTyOk] at hOrig
    have horig : e.origTy = ty := hOrig e hget
    have hnone : e.innerSnap? = none := hnoIn σ e (by simp [SymVal.containsSymB]) hget
    cases hreg : ty.containsAnyRegion R
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = true
      · iexists [], [], []
        isplitr
        · ipureintro; refine ⟨?_, fun _ => by rw [valShrFracSum.eq_def]; dsimp only; simp [Rat.add_zero]⟩
          rw [valToAbsEntries?]; simp only [hem, ↓reduceIte]
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · rw [symValErasedComplBag.eq_def]; dsimp only; rw [hget]; dsimp only
          isplitl [Hval]
          · rw [horig]; iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
          · unfold symBInnerTokBag; rw [hnone]; itrivial
      · have hnem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = false :=
          Bool.eq_false_iff.mpr hem
        let R_ne := ty.allRegions.eraseDups.filter (· != .erased)
        have hdisj : [RegionVar.erased].Disjoint R_ne := by
          intro x hx1 hx2
          simp only [List.mem_singleton] at hx1; subst hx1
          simp only [R_ne, List.mem_filter, bne_iff_ne, ne_eq, not_true_eq_false] at hx2
          exact hx2.2
        icases (typedValShrTokBag_split_append env.krate L S γt hdisj e.fracMap e.valSym e.origTy).1 $$
          [Hval] with ⟨Hcomp, Hproj⟩
        · rw [horig]; iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
        iexists [.projBorrows σ ty R_ne], [.none], []
        isplitr
        · ipureintro; refine ⟨?_, fun ℓ_phys => ?_⟩
          · rw [valToAbsEntries?]; simp only [hnem, Bool.false_eq_true, ↓reduceIte]; rfl
          · rw [valShrFracSum.eq_def]; dsimp only
            rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]; simp [absEntryFracVal, Rat.add_zero]
        isplitl [Hproj]
        · iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [Hproj]
          · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
            isplitr; · ipureintro; rfl
            isplitl [Hproj]; · iexact Hproj
            unfold symBInnerTokBag; rw [hnone]; itrivial
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl []
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · rw [symValErasedComplBag.eq_def]; dsimp only; rw [hget]; dsimp only
          isplitl [Hcomp]; · iexact Hcomp
          unfold symBInnerTokBag; rw [hnone]; itrivial
    · simp only [↓reduceIte]
      have hdisj : [RegionVar.erased].Disjoint (R.filter ty.containsRegion) := by
        intro x hx1 hx2
        simp only [List.mem_singleton] at hx1; subst hx1
        simp only [List.mem_filter] at hx2
        exact hR_ne hx2.1
      icases (typedValShrTokBag_split_append env.krate L S γt hdisj e.fracMap e.valSym e.origTy).1 $$
        [Hval] with ⟨Hcomp, Hproj⟩
      · rw [horig]; iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
      iexists [], [], [.none]
      isplitr
      · ipureintro; refine ⟨by rw [valToAbsEntries?], fun ℓ_phys => ?_⟩
        rw [valShrFracSum.eq_def]; dsimp only
        rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]; simp [absEntryFracVal, Rat.add_zero]
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      isplitl [Hproj]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [Hproj]
        · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
          isplitr; · ipureintro; rfl
          isplitl [Hproj]; · iexact Hproj
          unfold symBInnerTokBag; rw [hnone]; itrivial
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag.eq_def]; dsimp only; rw [hget]; dsimp only
        isplitl [Hcomp]; · iexact Hcomp
        unfold symBInnerTokBag; rw [hnone]; itrivial
  | .box w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | box ty' =>
      cases v_llbc with
      | box p_heap inner_v =>
        simp only [SymVal.canSplitPendingMut] at hcan
        simp only [splitPendingArgOK] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        rw [splitPendingByTy]; dsimp only
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F w ty' p_heap inner_v).1.trans ?_
        refine (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne w ty' F.atInner inner_v hcan hok hOrig' hnoIn').trans ?_
        iintro ⟨%outerEs, %fs_out, %fs_pipe, %⟨hve, hsum⟩, Hout, Hpipe, Hc⟩
        iexists outerEs, fs_out, fs_pipe
        isplitr
        · ipureintro; refine ⟨by rw [valToAbsEntries?]; exact hve, fun ℓ_phys => ?_⟩
          rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
        isplitl [Hout]; · iexact Hout
        isplitl [Hpipe]; · iexact Hpipe
        conv => rhs; rw [symValErasedComplBag.eq_def]
        iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .borrowMut ℓ w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOK] at hok
      | Mut =>
        simp only [SymVal.canSplitPendingMut] at hcan
        simp only [splitPendingArgOK, Bool.and_eq_true] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        have hw0 : ∀ ℓ_phys, valShrFracSum S.ownsSnapFn L F.atInner ℓ_phys w = 0 := fun ℓ_phys =>
          ovs_valShrFracSum_zero_of_splitPendingArgOK_noBorrows S.ownsSnapFn L R ℓ_phys w ty' F.atInner
            hok.2 (by simpa using hok.1.2)
        rw [splitPendingByTy]; dsimp only; simp only [hok.1.1, ↓reduceIte]
        refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ w ρ' ty' v_llbc).trans ?_
        iintro ⟨%v_in, Hw⟩
        have hrec := ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne w ty' F.atInner v_in hcan hok.2 hOrig' hnoIn'
        icases hrec $$ Hw with ⟨%outerEs, %fs_out, %fs_pipe, %⟨hve, hsum⟩, Hout, _, Hc⟩
        iexists outerEs, fs_out, [.none]
        isplitr
        · ipureintro; refine ⟨hve, fun ℓ_phys => ?_⟩
          have h0 := hsum ℓ_phys
          rw [hw0 ℓ_phys] at h0
          have hpipe0 : absEntriesShrFracSum S.ownsSnapFn L (splitPendingByTy R w ty').2 fs_pipe ℓ_phys = 0 := by
            have h1 := absEntriesShrFracSum_nonneg S.ownsSnapFn L ℓ_phys outerEs fs_out
            have h2 := absEntriesShrFracSum_nonneg S.ownsSnapFn L ℓ_phys (splitPendingByTy R w ty').2 fs_pipe
            grind
          rw [valShrFracSum.eq_def]; dsimp only
          rw [hw0 ℓ_phys, absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]
          dsimp only [absEntryFracVal]; grind
        isplitl [Hout]; · iexact Hout
        isplitl []
        · iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl []
          · unfold InterpAbsEntryF; ipureintro; rfl
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · conv => rhs; rw [symValErasedComplBag.eq_def]
          iexact Hc
    | _ => simp [splitPendingArgOK] at hok
  | .tuple vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | tuple ts =>
      cases v_llbc with
      | tuple vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; cases ts with
          | nil =>
            rw [ovs_splitPendingByTy_tuple_unfold]; simp only [List.zip_nil_left, List.map_nil, List.flatten_nil]
            iintro _
            iexists [], [], []
            isplitr
            · ipureintro; refine ⟨by rw [ovs_valToAbsEntries_tuple_eq, valListToAbsEntries?.eq_def], fun _ => ?_⟩
              rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; simp [Rat.add_zero]
            isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
            isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
            rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]; itrivial
          | cons _ _ => simp [splitPendingArgOK] at hok
        | cons v vs' =>
          subst hvs; cases ts with
          | nil => simp [splitPendingArgOK] at hok
          | cons t ts' =>
            cases vl with
            | nil =>
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') []).1.trans ?_
              iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
            | cons v_l vl' =>
              have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.tuple vs').canSplitPendingMut = true := by
                rw [SymVal.canSplitPendingMut] at hcan
                simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
                exact ⟨hcan ⟨v, .head _⟩, by
                  rw [SymVal.canSplitPendingMut, List.all_eq_true]
                  rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
              have hok_split : splitPendingArgOK R v t = true ∧
                  splitPendingArgOK R (.tuple vs') (.tuple ts') = true := by
                rw [splitPendingArgOK] at hok
                simp only [Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq, List.all_eq_true] at hok
                have h0 := hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _)
                refine ⟨h0, ?_⟩
                rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
                refine ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => ?_⟩
                apply hok.2 (⟨x, .tail _ hx⟩, y)
                rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]
                exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩)
              have hOrig_split : SymBOrigTyOk env.krate Γ_symB v t ∧
                  SymBOrigTyOk env.krate Γ_symB (.tuple vs') (.tuple ts') := by
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (t :: ts') := by
                  simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
                rw [SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
                exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
              have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                  (∀ σ e, (SymVal.tuple vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
                ⟨fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                  fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                    obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs; exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') (v_l :: vl')).1.trans ?_
              iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
              simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
              icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' t ts' v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
              ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' ts' vl' $$ Htl
              ihave Htail_tup := (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F)
                vs' ts' vl').mpr $$ [Hsh]
              · isplitr; · { ipureintro; exact ⟨hl1, hl2⟩ }; iexact Hsh
              icases (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne v t (F.atIdx 0) v_l
                hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with
                ⟨%es0, %fso0, %fsp0, %⟨hve0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
              icases (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne (.tuple vs') (.tuple ts')
                (ovsShiftFrac 1 F) (.tuple vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail_tup with
                ⟨%es_tl, %fso_tl, %fsp_tl, %⟨hve_tl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
              ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
              ihave %hlp0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (splitPendingByTy R v t).2 fsp0 $$ Hpipe0
              rw [ovs_splitPendingByTy_tuple_unfold]
              rw [ovs_splitPendingByTy_tuple_unfold] at hve_tl
              irevert Hpipe_tl; rw [ovs_splitPendingByTy_tuple_unfold]; iintro Hpipe_tl
              simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
              iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (fsp0 ++ fsp_tl)
              isplitr
              · ipureintro
                refine ⟨?_, fun ℓ_phys => ?_⟩
                · rw [ovs_valToAbsEntries_tuple_eq]
                  rw [ovs_valToAbsEntries_tuple_eq] at hve_tl
                  rw [valListToAbsEntries?.eq_def]
                  simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                  rw [hve_tl]; rfl
                · rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
                  rw [absEntriesShrFracSum_append S.ownsSnapFn L es0 es_tl fso0 fso_tl ℓ_phys hlo0,
                      absEntriesShrFracSum_append S.ownsSnapFn L (splitPendingByTy R v t).2 _ fsp0 fsp_tl ℓ_phys hlp0]
                  have h1 := hsum0 ℓ_phys
                  have h2 := hsum_tl ℓ_phys
                  rw [valShrFracSum.eq_def] at h2; dsimp only at h2
                  rw [← valShrFracSumList_shift, ovs_splitPendingByTy_tuple_unfold] at h2
                  rw [h1, h2]; grind
              isplitl [Hout0 Hout_tl]
              · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr
                iframe Hout0 Hout_tl
              isplitl [Hpipe0 Hpipe_tl]
              · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (splitPendingByTy R v t).2 _ fsp0 fsp_tl hlp0).mpr
                iframe Hpipe0 Hpipe_tl
              · rw [symValErasedComplBag_tuple_cons]
                iframe Hc0 Hc_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .array elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | array ty' len =>
      cases v_llbc with
      | array vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; rw [ovs_splitPendingByTy_array_unfold]; simp only [List.map_nil, List.flatten_nil]
          iintro _
          iexists [], [], []
          isplitr
          · ipureintro; refine ⟨by rw [ovs_valToAbsEntries_array_eq, valListToAbsEntries?.eq_def], fun _ => ?_⟩
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; simp [Rat.add_zero]
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]; itrivial
        | cons v vs' =>
          subst hvs; cases vl with
          | nil =>
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len []).1.trans ?_
            iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.array elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOK R v ty' = true ∧
                splitPendingArgOK R (.array elemTy vs') (.array ty' vs'.length) = true := by
              rw [splitPendingArgOK] at hok; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok.2 ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOK]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies]
              exact ⟨trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.array elemTy vs') (.array ty' vs'.length) := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.array elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs; exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len (v_l :: vl')).1.trans ?_
            iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
            simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty' (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail_arr := (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) elemTy ty' vs' vs'.length vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact ⟨rfl, hl2⟩ }; iexact Hsh
            icases (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne v ty' (F.atIdx 0) v_l
              hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with
              ⟨%es0, %fso0, %fsp0, %⟨hve0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
            icases (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne (.array elemTy vs') (.array ty' vs'.length)
              (ovsShiftFrac 1 F) (.array vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail_arr with
              ⟨%es_tl, %fso_tl, %fsp_tl, %⟨hve_tl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
            ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
            ihave %hlp0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (splitPendingByTy R v ty').2 fsp0 $$ Hpipe0
            rw [ovs_splitPendingByTy_array_unfold]
            rw [ovs_splitPendingByTy_array_unfold] at hve_tl
            irevert Hpipe_tl; rw [ovs_splitPendingByTy_array_unfold]; iintro Hpipe_tl
            simp only [List.map_cons, List.flatten_cons]
            iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (fsp0 ++ fsp_tl)
            isplitr
            · ipureintro; refine ⟨?_, fun ℓ_phys => ?_⟩
              · rw [ovs_valToAbsEntries_array_eq]; rw [ovs_valToAbsEntries_array_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
                rw [absEntriesShrFracSum_append S.ownsSnapFn L es0 es_tl fso0 fso_tl ℓ_phys hlo0,
                    absEntriesShrFracSum_append S.ownsSnapFn L (splitPendingByTy R v ty').2 _ fsp0 fsp_tl ℓ_phys hlp0]
                have h1 := hsum0 ℓ_phys
                have h2 := hsum_tl ℓ_phys
                rw [valShrFracSum.eq_def] at h2; dsimp only at h2
                rw [← valShrFracSumList_shift, ovs_splitPendingByTy_array_unfold] at h2
                rw [h1, h2]; grind
            isplitl [Hout0 Hout_tl]
            · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr; iframe Hout0 Hout_tl
            isplitl [Hpipe0 Hpipe_tl]
            · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (splitPendingByTy R v ty').2 _ fsp0 fsp_tl hlp0).mpr; iframe Hpipe0 Hpipe_tl
            · rw [symValErasedComplBag_array_cons]
              iframe Hc0 Hc_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .slice elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | slice ty' =>
      cases v_llbc with
      | slice vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; rw [ovs_splitPendingByTy_slice_unfold]; simp only [List.map_nil, List.flatten_nil]
          iintro _
          iexists [], [], []
          isplitr
          · ipureintro; refine ⟨by rw [ovs_valToAbsEntries_slice_eq, valListToAbsEntries?.eq_def], fun _ => ?_⟩
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; simp [Rat.add_zero]
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]; itrivial
        | cons v vs' =>
          subst hvs; cases vl with
          | nil =>
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') []).1.trans ?_
            iintro ⟨%hl, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.slice elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOK R v ty' = true ∧
                splitPendingArgOK R (.slice elemTy vs') (.slice ty') = true := by
              rw [splitPendingArgOK] at hok; simp only [List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOK]; simp only [List.all_eq_true, List.mem_attach, true_implies]
              exact fun ⟨x, hx⟩ => hok ⟨x, .tail _ hx⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.slice elemTy vs') (.slice ty') := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.slice elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs; exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') (v_l :: vl')).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            simp only [List.length_cons, Nat.succ.injEq] at hl
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty' (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail_sl := (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) elemTy ty' vs' vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact hl }; iexact Hsh
            icases (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne v ty' (F.atIdx 0) v_l
              hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with
              ⟨%es0, %fso0, %fsp0, %⟨hve0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
            icases (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne (.slice elemTy vs') (.slice ty')
              (ovsShiftFrac 1 F) (.slice vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail_sl with
              ⟨%es_tl, %fso_tl, %fsp_tl, %⟨hve_tl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
            ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
            ihave %hlp0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (splitPendingByTy R v ty').2 fsp0 $$ Hpipe0
            rw [ovs_splitPendingByTy_slice_unfold]
            rw [ovs_splitPendingByTy_slice_unfold] at hve_tl
            irevert Hpipe_tl; rw [ovs_splitPendingByTy_slice_unfold]; iintro Hpipe_tl
            simp only [List.map_cons, List.flatten_cons]
            iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (fsp0 ++ fsp_tl)
            isplitr
            · ipureintro; refine ⟨?_, fun ℓ_phys => ?_⟩
              · rw [ovs_valToAbsEntries_slice_eq]; rw [ovs_valToAbsEntries_slice_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
                rw [absEntriesShrFracSum_append S.ownsSnapFn L es0 es_tl fso0 fso_tl ℓ_phys hlo0,
                    absEntriesShrFracSum_append S.ownsSnapFn L (splitPendingByTy R v ty').2 _ fsp0 fsp_tl ℓ_phys hlp0]
                have h1 := hsum0 ℓ_phys
                have h2 := hsum_tl ℓ_phys
                rw [valShrFracSum.eq_def] at h2; dsimp only at h2
                rw [← valShrFracSumList_shift, ovs_splitPendingByTy_slice_unfold] at h2
                rw [h1, h2]; grind
            isplitl [Hout0 Hout_tl]
            · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr; iframe Hout0 Hout_tl
            isplitl [Hpipe0 Hpipe_tl]
            · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (splitPendingByTy R v ty').2 _ fsp0 fsp_tl hlp0).mpr; iframe Hpipe0 Hpipe_tl
            · rw [symValErasedComplBag_slice_cons]
              iframe Hc0 Hc_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOK] at hok
  | .boxDerefPtr _ _, _, _, _, _, hok, _, _ | .variant _ _ _ _, _, _, _, _, hok, _, _ => by
    simp [splitPendingArgOK] at hok
  | .bot _, _, _, _, hcan, _, _, _ | .loanShr _ _, _, _, _, hcan, _, _, _
  | .borrowRes _ _, _, _, _, hcan, _, _, _ | .ignored _, _, _, _, hcan, _, _, _ => by
    simp [SymVal.canSplitPendingMut] at hcan
  | .borrowFake _, ty, _, _, _, hok, _, _ => by cases ty <;> simp [splitPendingArgOK] at hok
termination_by v _ _ _ => sizeOf v
decreasing_by
  all_goals (try subst_vars)
  all_goals simp_wf
  all_goals omega

/-- Explicit-fraction `splitPendingByTy` resource splitting (`ReorgOne.splitPendingMutBorrow`, `[P1-1]`+`[P1-2]`):
    splits `OwnValLoanFrac` into `InterpAbsEntriesF` for `outerEs` and `pipeEntries` plus
    `symValErasedComplBag` for `.symB` leaves, with exact `Rat` fraction conservation. -/
theorem OwnValLoanFrac_splitPendingByTy_absF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (R : List RegionVar) (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal)
    (outerEs : List AbsProjEntry)
    (hR_ne : .erased ∉ R)
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOK R v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hnoIn : ∀ σ e, v_inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none)
    (hve : valToAbsEntries? (splitPendingByTy R v_inner ty_in).1 = some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      ∃ (fs_out fs_pipe : List AbsEntryFrac),
        ⌜∀ ℓ_phys : LLBC.Loan,
          valShrFracSum S.ownsSnapFn L F ℓ_phys v_inner =
            absEntriesShrFracSum S.ownsSnapFn L outerEs fs_out ℓ_phys +
              absEntriesShrFracSum S.ownsSnapFn L (splitPendingByTy R v_inner ty_in).2 fs_pipe ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTy R v_inner ty_in).2 fs_pipe ∗
        symValErasedComplBag env.krate L S γt Γ_symB v_inner := by
  refine (ovs_splitPendingByTy_coreF env L Γ Γ_symB S γt R hR_ne v_inner ty_in F v_llbc hcan hok hOrig hnoIn).trans ?_
  iintro ⟨%es', %fs_out, %fs_pipe, %⟨hve', hsum⟩, Hout, Hpipe, Hc⟩
  rw [hve] at hve'; cases hve'
  iexists fs_out, fs_pipe
  isplitr; · ipureintro; exact hsum
  iframe Hout Hpipe Hc

/-- Pure `Rat` fraction sum across `(targets.zip fss)` for `splitPendingByTyDag_multi`. -/
def ovsTargetsFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (f : SplitPendingTarget → List AbsProjEntry)
    (targets : List SplitPendingTarget) (fss : List (List AbsEntryFrac))
    (ℓ_phys : LLBC.Loan) : Rat :=
  ((targets.zip fss).map fun p => absEntriesShrFracSum ownsSnap L (f p.1) p.2 ℓ_phys).sum

private def ovsEmpFracss (f : SplitPendingTarget → List AbsProjEntry)
    (targets : List SplitPendingTarget) : List (List AbsEntryFrac) :=
  targets.map fun t => List.replicate (f t).length .none

private theorem ovs_bigSepL_targetsF_emp (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (targets : List SplitPendingTarget)
    (f : SplitPendingTarget → List AbsProjEntry)
    (hemp : ∀ t ∈ targets, ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt (f t) (List.replicate (f t).length .none)) :
    ⊢@{IProp GF}
      ⌜(ovsEmpFracss f targets).length = targets.length ∧
        (∀ ℓ_phys, ovsTargetsFracSum S.ownsSnapFn L f targets (ovsEmpFracss f targets) ℓ_phys = 0)⌝ ∗
      [∗list] p ∈ targets.zip (ovsEmpFracss f targets),
        InterpAbsEntriesF env L Γ Γ_symB S γt (f p.1) p.2 := by
  isplitr
  · ipureintro
    refine ⟨by simp [ovsEmpFracss], fun ℓ_phys => ?_⟩
    clear hemp
    induction targets with
    | nil => simp [ovsTargetsFracSum, ovsEmpFracss]
    | cons t ts ih =>
      simp only [ovsEmpFracss, List.map_cons, List.zip_cons_cons, ovsTargetsFracSum, List.sum_cons] at ih ⊢
      rw [absEntriesShrFracSum_replicate_none S.ownsSnapFn L (f t) ℓ_phys, ih, Rat.add_zero]
  · induction targets with
    | nil =>
      simp only [ovsEmpFracss, List.map_nil, List.zip_nil_left]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons t ts ih =>
      simp only [ovsEmpFracss, List.map_cons, List.zip_cons_cons]
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · iapply (hemp t (.head _))
      · exact ih (fun t' ht' => hemp t' (.tail _ ht'))

private theorem ovs_bigSepL_targetsF_append (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f₁ f₂ : SplitPendingTarget → List AbsProjEntry) :
    ∀ (targets : List SplitPendingTarget) (fss₁ fss₂ : List (List AbsEntryFrac)),
      ⌜fss₁.length = targets.length ∧ fss₂.length = targets.length⌝ ∗
        ([∗list] p ∈ targets.zip fss₁, InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ p.1) p.2) ∗
        ([∗list] p ∈ targets.zip fss₂, InterpAbsEntriesF env L Γ Γ_symB S γt (f₂ p.1) p.2) ⊢@{IProp GF}
        ⌜(List.zipWith (· ++ ·) fss₁ fss₂).length = targets.length ∧
          (∀ ℓ_phys, ovsTargetsFracSum S.ownsSnapFn L (fun t => f₁ t ++ f₂ t) targets (List.zipWith (· ++ ·) fss₁ fss₂) ℓ_phys =
            ovsTargetsFracSum S.ownsSnapFn L f₁ targets fss₁ ℓ_phys +
              ovsTargetsFracSum S.ownsSnapFn L f₂ targets fss₂ ℓ_phys)⌝ ∗
        [∗list] p ∈ targets.zip (List.zipWith (· ++ ·) fss₁ fss₂),
          InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ p.1 ++ f₂ p.1) p.2
  | [], [], [] => by
    iintro ⟨_, _, _⟩; isplitr; · ipureintro; exact ⟨rfl, fun _ => by simp [ovsTargetsFracSum, Rat.add_zero]⟩
    simp only [List.zipWith_nil_left, List.zip_nil_left]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _, _ | [], _, _ :: _ | _ :: _, [], _ | _ :: _, _, [] => by
    iintro ⟨%⟨h1, h2⟩, _, _⟩; simp at h1 h2
  | t :: ts, fs1 :: fss₁, fs2 :: fss₂ => by
    iintro ⟨%⟨hl1, hl2⟩, H1, H2⟩
    simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
    irevert H1 H2; simp only [List.zip_cons_cons]; iintro H1 H2
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨H2h, H2t⟩
    ihave %hl_f1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (f₁ t) fs1 $$ H1h
    icases (ovs_bigSepL_targetsF_append env L Γ Γ_symB S γt f₁ f₂ ts fss₁ fss₂) $$
      [H1t H2t] with ⟨%⟨hlt, hsum_tl⟩, Htl⟩
    · isplitr; · ipureintro; exact ⟨hl1, hl2⟩
      iframe H1t H2t
    simp only [List.zipWith_cons_cons, List.zip_cons_cons]
    isplitr
    · ipureintro
      refine ⟨by simp [hlt], fun ℓ_phys => ?_⟩
      simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum_tl ⊢
      rw [absEntriesShrFracSum_append S.ownsSnapFn L (f₁ t) (f₂ t) fs1 fs2 ℓ_phys hl_f1, hsum_tl ℓ_phys]
      grind
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [H1h H2h]
      · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (f₁ t) (f₂ t) fs1 fs2 hl_f1).mpr
        iframe H1h H2h
      · iexact Htl

private theorem ovs_bigSepL_targetsF_mono (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (f₁ f₂ : SplitPendingTarget → List AbsProjEntry)
    (hmono : ∀ t fs, InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ t) fs ⊢@{IProp GF}
      ∃ fs', ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L (f₁ t) fs ℓ_phys =
          absEntriesShrFracSum S.ownsSnapFn L (f₂ t) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (f₂ t) fs') :
    ∀ (targets : List SplitPendingTarget) (fss : List (List AbsEntryFrac)),
      ⌜fss.length = targets.length⌝ ∗
        ([∗list] p ∈ targets.zip fss, InterpAbsEntriesF env L Γ Γ_symB S γt (f₁ p.1) p.2) ⊢@{IProp GF}
        ∃ fss' : List (List AbsEntryFrac),
          ⌜fss'.length = targets.length ∧
            ∀ ℓ_phys, ovsTargetsFracSum S.ownsSnapFn L f₁ targets fss ℓ_phys =
              ovsTargetsFracSum S.ownsSnapFn L f₂ targets fss' ℓ_phys⌝ ∗
          ([∗list] p ∈ targets.zip fss', InterpAbsEntriesF env L Γ Γ_symB S γt (f₂ p.1) p.2)
  | [], [] => by
    iintro ⟨_, _⟩; iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun _ => rfl⟩
    simp only [List.zip_nil_left]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _ | _ :: _, [] => by iintro ⟨%hl, _⟩; simp at hl
  | t :: ts, fs :: fss => by
    iintro ⟨%hl, H⟩
    simp only [List.length_cons, Nat.succ.injEq] at hl
    irevert H; simp only [List.zip_cons_cons]; iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hh, Ht⟩
    icases (hmono t fs) $$ Hh with ⟨%fs', %hsum_h, Hh'⟩
    icases (ovs_bigSepL_targetsF_mono env L Γ Γ_symB S γt f₁ f₂ hmono ts fss) $$ [Ht] with
      ⟨%fss', %⟨hl', hsum_t⟩, Ht'⟩
    · isplitr; · ipureintro; exact hl
      iexact Ht
    iexists (fs' :: fss')
    isplitr
    · ipureintro
      refine ⟨by simp [hl'], fun ℓ_phys => ?_⟩
      simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum_t ⊢
      rw [hsum_h ℓ_phys, hsum_t ℓ_phys]
    · simp only [List.zip_cons_cons]
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hh' Ht'

private theorem ovs_bigSepL_disjoint_borrowShrF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan) (ty_v ty' : SymTy)
    (ρ' : RegionVar) (q : Qp) :
    ∀ targets : List SplitPendingTarget,
      targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      (targets.flatMap SplitPendingTarget.R_reg).contains ρ' = true →
      InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty_v) (.shr q) ⊢@{IProp GF}
        ∃ fss : List (List AbsEntryFrac),
          ⌜fss.length = targets.length ∧
            ∀ ℓ_phys, ovsTargetsFracSum S.ownsSnapFn L
              (fun t => (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2)
              targets fss ℓ_phys = (if L ℓ == ℓ_phys then q.val else 0)⌝ ∗
          [∗list] p ∈ targets.zip fss,
            InterpAbsEntriesF env L Γ Γ_symB S γt
              (splitPendingByTyDag p.1.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 p.2
  | [], _, hr => by simp at hr
  | t :: ts, hp, hr => by
    rw [List.pairwise_cons] at hp
    by_cases hc : t.R_reg.contains ρ' = true
    · have hsp : splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
          (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
        rw [splitPendingByTyDag]; simp only [hc, ↓reduceIte]
      have hemp_ts : ∀ t' ∈ ts,
          ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt
            (splitPendingByTyDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2
            (List.replicate (splitPendingByTyDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2.length .none) := by
        intro t' hmem
        have hnc : t'.R_reg.contains ρ' = false := by
          cases hc' : t'.R_reg.contains ρ' with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc') (hp.1 t' hmem (List.contains_iff_mem.mp hc))
        have hsp' : (splitPendingByTyDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 = [] := by
          rw [splitPendingByTyDag]; simp only [hnc, Bool.false_eq_true, ↓reduceIte]
        rw [hsp']; simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      iintro H
      have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt ts
        (fun t' => (splitPendingByTyDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2) hemp_ts
      ihave Htmp_p := hemp_p
      icases Htmp_p with ⟨%⟨hl_ts, hsum_ts⟩, Hts⟩
      let fss_ts : List (List AbsEntryFrac) := ovsEmpFracss
        (fun t' => (splitPendingByTyDag t'.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2) ts
      iexists ([.shr q] :: fss_ts)
      isplitr
      · ipureintro
        refine ⟨by simp [fss_ts, ovsEmpFracss], fun ℓ_phys => ?_⟩
        simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at hsum_ts ⊢
        rw [hsp]; dsimp only
        rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, hsum_ts ℓ_phys]
        simp [absEntryFracVal, Rat.add_zero]
      · simp only [List.zip_cons_cons]
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H]
        · rw [hsp]; dsimp only; iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [H]; · iexact H
          iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts
    · have hnc : t.R_reg.contains ρ' = false := Bool.eq_false_iff.mpr hc
      have hsp : (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2 = [] := by
        rw [splitPendingByTyDag]; simp only [hnc, Bool.false_eq_true, ↓reduceIte]
      have hr_ts : (ts.flatMap SplitPendingTarget.R_reg).contains ρ' = true := by
        simp only [List.flatMap_cons, List.contains_eq_mem, List.mem_append, decide_eq_true_eq] at hr ⊢
        rcases hr with hm | hm
        · exact absurd (List.contains_iff_mem.mpr hm) hc
        · exact hm
      iintro H
      icases (ovs_bigSepL_disjoint_borrowShrF env L Γ Γ_symB S γt ℓ ty_v ty' ρ' q ts hp.2 hr_ts) $$ H with
        ⟨%fss_ts, %⟨hl_ts, hsum_ts⟩, Hts⟩
      iexists ([] :: fss_ts)
      isplitr
      · ipureintro
        refine ⟨by simp [hl_ts], fun ℓ_phys => ?_⟩
        simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons, hsp,
          absEntriesShrFracSum_nil, Rat.zero_add] at hsum_ts ⊢
        exact hsum_ts ℓ_phys
      · simp only [List.zip_cons_cons]
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl []
        · rw [hsp]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts

private theorem ovs_bigSepL_symB_targetsF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId) (ty_s ty : SymTy)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) (hnone : e.innerSnap? = none) :
    ∀ targets : List SplitPendingTarget,
      ([∗list] t ∈ targets,
        typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion) e.fracMap e.valSym e.origTy) ⊢@{IProp GF}
        ∃ fss : List (List AbsEntryFrac),
          ⌜fss.length = targets.length ∧
            ∀ ℓ_phys, ovsTargetsFracSum S.ownsSnapFn L
              (fun t => (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2) targets fss ℓ_phys = 0⌝ ∗
          [∗list] p ∈ targets.zip fss,
            InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg (.symB σ ty_s) ty).2 p.2
  | [] => by
    iintro _; iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun _ => by simp [ovsTargetsFracSum]⟩
    simp only [List.zip_nil_left]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | t :: ts => by
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hh, Ht⟩
    icases (ovs_bigSepL_symB_targetsF env L Γ Γ_symB S γt σ ty_s ty hget hnone ts) $$ Ht with
      ⟨%fss_ts, %⟨hl_ts, hsum_ts⟩, Hts⟩
    have hsp : splitPendingByTyDag t.R_reg (.symB σ ty_s) ty =
        (if ty.containsAnyRegion t.R_reg then (.ignored ty, [.projBorrows σ ty (t.R_reg.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases ty <;> simp [splitPendingByTyDag]
    by_cases hreg : ty.containsAnyRegion t.R_reg = true
    · iexists ([.none] :: fss_ts)
      isplitr
      · ipureintro
        refine ⟨by simp [hl_ts], fun ℓ_phys => ?_⟩
        simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons, hsp,
          hreg, ↓reduceIte, absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, absEntryFracVal,
          Rat.zero_add] at hsum_ts ⊢
        exact hsum_ts ℓ_phys
      · simp only [List.zip_cons_cons]
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hh]
        · rw [hsp]; simp only [hreg, ↓reduceIte]
          iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [Hh]
          · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
            isplitr; · ipureintro; rfl
            isplitl [Hh]; · iexact Hh
            unfold symBInnerTokBag; rw [hnone]; itrivial
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts
    · iexists ([] :: fss_ts)
      isplitr
      · ipureintro
        refine ⟨by simp [hl_ts], fun ℓ_phys => ?_⟩
        simp only [ovsTargetsFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons, hsp,
          Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte, absEntriesShrFracSum_nil, Rat.zero_add] at hsum_ts ⊢
        exact hsum_ts ℓ_phys
      · simp only [List.zip_cons_cons]
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl []
        · rw [hsp]; simp only [Bool.eq_false_iff.mpr hreg, Bool.false_eq_true, ↓reduceIte]
          iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · iexact Hts

private theorem ovs_splitPendingByTyDag_multi_coreF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (targets : List SplitPendingTarget)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ targets, .erased ∉ t.R_reg) :
    ∀ (v : SymVal) (ty : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v.canSplitPendingMut = true →
      splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty = true →
      SymBOrigTyOk env.krate Γ_symB v ty →
      (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) →
      OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
        ∃ (outerEs : List AbsProjEntry) (fs_out : List AbsEntryFrac) (fss_pipes : List (List AbsEntryFrac)),
          ⌜valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v ty).1 =
              some outerEs ∧
            fss_pipes.length = targets.length ∧
            (∀ ℓ_phys : LLBC.Loan,
              valShrFracSum S.ownsSnapFn L F ℓ_phys v =
                absEntriesShrFracSum S.ownsSnapFn L outerEs fs_out ℓ_phys +
                  ovsTargetsFracSum S.ownsSnapFn L (fun t => (splitPendingByTyDag t.R_reg v ty).2) targets fss_pipes ℓ_phys)⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
          ([∗list] p ∈ targets.zip fss_pipes,
            InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg v ty).2 p.2) ∗
          symValErasedComplBag env.krate L S γt Γ_symB v
  | .bool b, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _
    have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun _ => [])
      (fun _ _ => by simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    ihave Htmp_p := hemp_p
    icases Htmp_p with ⟨%⟨hl, hsum⟩, Hts⟩
    iexists [], [], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag.eq_def]; itrivial
  | .int it n, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _
    have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun _ => [])
      (fun _ _ => by simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    ihave Htmp_p := hemp_p
    icases Htmp_p with ⟨%⟨hl, hsum⟩, Hts⟩
    iexists [], [], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag.eq_def]; itrivial
  | .char c, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _
    have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun _ => [])
      (fun _ _ => by simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    ihave Htmp_p := hemp_p
    icases Htmp_p with ⟨%⟨hl, hsum⟩, Hts⟩
    iexists [], [], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag.eq_def]; itrivial
  | .fnDef fp, ty, _, _, _, hok, _, _ => by
    cases ty <;> try simp [splitPendingArgOKDag] at hok
    simp only [splitPendingByTyDag]; iintro _
    have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets (fun _ => [])
      (fun _ _ => by simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    ihave Htmp_p := hemp_p
    icases Htmp_p with ⟨%⟨hl, hsum⟩, Hts⟩
    iexists [], [], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag.eq_def]; itrivial
  | .sym σ ty_s, ty, _, _, _, _, _, _ => by
    have hsp (R' : List RegionVar) : splitPendingByTyDag R' (.sym σ ty_s) ty = (.sym σ ty_s, []) := by
      cases ty <;> simp [splitPendingByTyDag]
    rw [hsp]; iintro _
    have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
      (fun t => (splitPendingByTyDag t.R_reg (.sym σ ty_s) ty).2)
      (fun t _ => by rw [hsp t.R_reg]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    ihave Htmp_p := hemp_p
    icases Htmp_p with ⟨%⟨hl, hsum⟩, Hts⟩
    iexists [], [], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only; simpa [absEntriesShrFracSum_nil, Rat.zero_add] using (hsum ℓ_phys).symm
    isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag.eq_def]; itrivial
  | .loanMut ℓ ty_r, ty, _, _, _, _, _, _ => by
    have hsp (R' : List RegionVar) : splitPendingByTyDag R' (.loanMut ℓ ty_r) ty = (.loanMut ℓ ty_r, []) := by
      cases ty <;> simp [splitPendingByTyDag]
    rw [hsp]; iintro _
    have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
      (fun t => (splitPendingByTyDag t.R_reg (.loanMut ℓ ty_r) ty).2)
      (fun t _ => by rw [hsp t.R_reg]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
    ihave Htmp_p := hemp_p
    icases Htmp_p with ⟨%⟨hl, hsum⟩, Hts⟩
    iexists [.loanMut ℓ ty_r], [.none], _
    isplitr
    · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
      rw [valShrFracSum.eq_def]; dsimp only
      rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]
      simpa [absEntryFracVal, Rat.zero_add] using (hsum ℓ_phys).symm
    isplitl []
    · iapply (InterpAbsEntriesF_cons ..).mpr
      isplitl []
      · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; · itrivial
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    isplitl [Hts]; · iexact Hts
    rw [symValErasedComplBag.eq_def]; itrivial
  | .borrowShr ℓ ty_v, ty, F, v_llbc, _, hok, _, _ => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at hok
      | Shared =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok
        have hr : (targets.flatMap SplitPendingTarget.R_reg).contains ρ' = true := hok.1.1
        have hsp : splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg)
            (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared) =
            (.ignored (.ref ρ' ty' .Shared), [.borrowShr ℓ ty_v]) := by
          rw [splitPendingByTyDag]; simp only [hr, ↓reduceIte]
        rw [hsp]
        refine (ovs_OwnValLoanFrac_to_borrowShr_entryF env L Γ Γ_symB S γt F ℓ ty_v
          (.ref ρ' ty' .Shared) v_llbc).trans ?_
        iintro ⟨%q, %hq, H⟩
        icases (ovs_bigSepL_disjoint_borrowShrF env L Γ Γ_symB S γt ℓ ty_v ty' ρ' q targets hdisj hr) $$ H with
          ⟨%fss, %⟨hl, hsum⟩, Hts⟩
        iexists [], [], fss
        isplitr
        · ipureintro; refine ⟨by rw [valToAbsEntries?], hl, fun ℓ_phys => ?_⟩
          rw [valShrFracSum.eq_def]; dsimp only
          rw [hq, absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.zero_add]; rfl
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hts]; · iexact Hts
        rw [symValErasedComplBag.eq_def]; itrivial
    | _ => simp [splitPendingArgOKDag] at hok
  | .symB σ ty_s, ty, F, v_llbc, _, _, hOrig, hnoIn => by
    have hsp (R' : List RegionVar) : splitPendingByTyDag R' (.symB σ ty_s) ty =
        (if ty.containsAnyRegion R' then (.ignored ty, [.projBorrows σ ty (R'.filter ty.containsRegion)])
         else (.symB σ ty, [])) := by
      cases ty <;> simp [splitPendingByTyDag]
    rw [hsp]
    refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty_s ty v_llbc).1.trans ?_
    iintro ⟨%e, %hget, Hval⟩
    rw [SymBOrigTyOk] at hOrig
    have horig : e.origTy = ty := hOrig e hget
    have hnone : e.innerSnap? = none := hnoIn σ e (by simp [SymVal.containsSymB]) hget
    cases hreg : ty.containsAnyRegion (targets.flatMap SplitPendingTarget.R_reg)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp_pipe : ∀ t ∈ targets,
          ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2
            (List.replicate (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2.length .none) := by
        intro t ht
        have htreg : ty.containsAnyRegion t.R_reg = false := Bool.eq_false_iff.mpr fun hm => by
          simp only [SymTy.containsAnyRegion, List.any_eq_true] at hm
          rcases hm with ⟨r, hr, hcr⟩
          have hall : ty.containsAnyRegion (targets.flatMap SplitPendingTarget.R_reg) = true := by
            simp only [SymTy.containsAnyRegion, List.any_eq_true, List.mem_flatMap]
            exact ⟨r, ⟨t, ht, hr⟩, hcr⟩
          rw [hall] at hreg; cases hreg
        rw [hsp t.R_reg]; simp only [htreg, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.replicate_zero]
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
        (fun t => (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2) hemp_pipe
      ihave Htmp_p := hemp_p
      icases Htmp_p with ⟨%⟨hl_p, hsum_p⟩, Hts⟩
      by_cases hem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = true
      · iexists [], [], _
        isplitr
        · ipureintro; refine ⟨?_, hl_p, fun ℓ_phys => ?_⟩
          · rw [valToAbsEntries?]; simp only [hem, ↓reduceIte]
          · rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum_p ℓ_phys, Rat.add_zero]
        isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hts]; · iexact Hts
        · rw [symValErasedComplBag.eq_def]; dsimp only; rw [hget]; dsimp only
          isplitl [Hval]
          · rw [horig]; iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
          · unfold symBInnerTokBag; rw [hnone]; itrivial
      · have hnem : (ty.allRegions.eraseDups.filter (· != .erased)).isEmpty = false :=
          Bool.eq_false_iff.mpr hem
        let R_ne := ty.allRegions.eraseDups.filter (· != .erased)
        have hdisj_er : [RegionVar.erased].Disjoint R_ne := by
          intro x hx1 hx2; simp only [List.mem_singleton] at hx1; subst hx1
          simp only [R_ne, List.mem_filter, bne_iff_ne, ne_eq, not_true_eq_false] at hx2
          exact hx2.2
        icases (typedValShrTokBag_split_append env.krate L S γt hdisj_er e.fracMap e.valSym e.origTy).1 $$
          [Hval] with ⟨Hcomp, Hproj⟩
        · rw [horig]; iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
        iexists [.projBorrows σ ty R_ne], [.none], _
        isplitr
        · ipureintro; refine ⟨?_, hl_p, fun ℓ_phys => ?_⟩
          · rw [valToAbsEntries?]; simp only [hnem, Bool.false_eq_true, ↓reduceIte]; rfl
          · rw [valShrFracSum.eq_def]; dsimp only
            rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, hsum_p ℓ_phys]
            simp [absEntryFracVal, Rat.add_zero]
        isplitl [Hproj]
        · iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [Hproj]
          · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
            isplitr; · ipureintro; rfl
            isplitl [Hproj]; · iexact Hproj
            unfold symBInnerTokBag; rw [hnone]; itrivial
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        isplitl [Hts]; · iexact Hts
        · rw [symValErasedComplBag.eq_def]; dsimp only; rw [hget]; dsimp only
          isplitl [Hcomp]; · iexact Hcomp
          unfold symBInnerTokBag; rw [hnone]; itrivial
    · simp only [↓reduceIte]
      have hdisj_regs : (targets.map fun t => t.R_reg.filter ty.containsRegion).Pairwise List.Disjoint :=
        List.pairwise_map.mpr (hdisj.imp fun h r hr1 hr2 =>
          h (List.mem_filter.mp hr1).1 (List.mem_filter.mp hr2).1)
      have hdisj_er : [RegionVar.erased].Disjoint
          (targets.map fun t => t.R_reg.filter ty.containsRegion).flatten := by
        intro x hx1 hx2
        simp only [List.mem_singleton] at hx1; subst hx1
        simp only [List.mem_flatten, List.mem_map] at hx2
        rcases hx2 with ⟨l, ⟨t, ht, rfl⟩, hm⟩
        exact hR_ne t ht (List.mem_filter.mp hm).1
      icases (typedValShrTokBag_split_append env.krate L S γt hdisj_er e.fracMap e.valSym e.origTy).1 $$
        [Hval] with ⟨Hcomp, Hproj_all⟩
      · rw [horig]; iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
      have hbag_all : typedValShrTokBag env.krate L S γt
          (targets.map fun t => t.R_reg.filter ty.containsRegion).flatten e.fracMap e.valSym e.origTy ⊢@{IProp GF}
          [∗list] t ∈ targets,
            typedValShrTokBag env.krate L S γt (t.R_reg.filter ty.containsRegion)
              e.fracMap e.valSym e.origTy := by
        refine (typedValShrTokBag_split_pairwise env.krate L S γt e.fracMap e.valSym e.origTy
          (targets.map fun t => t.R_reg.filter ty.containsRegion) hdisj_regs).1.trans ?_
        rw [BigSepL.bigSepL_map]
      icases (hbag_all.trans (ovs_bigSepL_symB_targetsF env L Γ Γ_symB S γt σ ty_s ty hget hnone targets)) $$ Hproj_all with
        ⟨%fss, %⟨hl_p, hsum_p⟩, Hts⟩
      iexists [], [], fss
      isplitr
      · ipureintro; refine ⟨by rw [valToAbsEntries?], hl_p, fun ℓ_phys => ?_⟩
        rw [valShrFracSum.eq_def]; dsimp only; rw [absEntriesShrFracSum_nil, hsum_p ℓ_phys, Rat.add_zero]
      isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      isplitl [Hts]; · iexact Hts
      · rw [symValErasedComplBag.eq_def]; dsimp only; rw [hget]; dsimp only
        isplitl [Hcomp]; · iexact Hcomp
        unfold symBInnerTokBag; rw [hnone]; itrivial
  | .box w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | box ty' =>
      cases v_llbc with
      | box p_heap inner_v =>
        simp only [SymVal.canSplitPendingMut] at hcan; simp only [splitPendingArgOKDag] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        have hbox (R' : List RegionVar) : splitPendingByTyDag R' (.box w) (.box ty') =
            ((splitPendingByTyDag R' w ty').1.box, (splitPendingByTyDag R' w ty').2) := by
          rw [splitPendingByTyDag]
        rw [hbox]
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F w ty' p_heap inner_v).1.trans ?_
        refine (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne w ty'
          F.atInner inner_v hcan hok hOrig' hnoIn').trans ?_
        iintro ⟨%outerEs, %fs_out, %fss_pipes, %⟨hve, hl_p, hsum⟩, Hout, Hpipe, Hc⟩
        iexists outerEs, fs_out, fss_pipes
        isplitr
        · ipureintro; refine ⟨by rw [valToAbsEntries?]; exact hve, hl_p, fun ℓ_phys => ?_⟩
          rw [valShrFracSum.eq_def]; dsimp only; simpa [hbox] using hsum ℓ_phys
        isplitl [Hout]; · iexact Hout
        isplitl [Hpipe]; · irevert Hpipe; simp only [hbox]; iintro Hpipe; iexact Hpipe
        conv => rhs; rw [symValErasedComplBag.eq_def]
        iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .borrowMut ℓ w, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at hok
      | Mut =>
        simp only [SymVal.canSplitPendingMut] at hcan; simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok
        have hOrig' : SymBOrigTyOk env.krate Γ_symB w ty' := by
          simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
        have hnoIn' : ∀ σ e, w.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        rw [splitPendingByTyDag]; dsimp only; simp only [hok.1.1, ↓reduceIte]
        refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ w ρ' ty' v_llbc).trans ?_
        iintro ⟨%v_in, Hw⟩
        icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
          w ty' F.atInner v_in hcan hok.2 hOrig' hnoIn') $$ Hw with
          ⟨%outerEs, %fs_out, %fss_pipes, %⟨hve, hl_p, hsum⟩, Hout, Hpipes, Hc⟩
        icases (ovs_bigSepL_targetsF_mono env L Γ Γ_symB S γt
          (fun t => (splitPendingByTyDag t.R_reg w ty').2)
          (fun t => (splitPendingByTyDag t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2)
          (fun t fs => by
            rw [splitPendingByTyDag]; dsimp only; split
            · iintro Hws; iexists (.none :: fs)
              isplitr
              · ipureintro; intro ℓ_phys
                rw [List.singleton_append, absEntriesShrFracSum_cons]; dsimp only [absEntryFracVal]; exact (Rat.zero_add _).symm
              · rw [List.singleton_append]
                iapply (InterpAbsEntriesF_cons ..).mpr
                isplitl []
                · unfold InterpAbsEntryF; ipureintro; rfl
                · iexact Hws
            · iintro Hws; iexists fs; isplitr; · { ipureintro; intro _; rfl }; iexact Hws)
          targets fss_pipes) $$ [Hpipes] with ⟨%fss_pipes', %⟨hl_p', hsum_p'⟩, Hpipes'⟩
        · isplitr; · ipureintro; exact hl_p
          iexact Hpipes
        iexists outerEs, fs_out, fss_pipes'
        isplitr
        · ipureintro; refine ⟨hve, hl_p', fun ℓ_phys => ?_⟩
          rw [valShrFracSum.eq_def]; dsimp only
          rw [hsum ℓ_phys, hsum_p' ℓ_phys]
        isplitl [Hout]; · iexact Hout
        isplitl [Hpipes']; · iexact Hpipes'
        conv => rhs; rw [symValErasedComplBag.eq_def]
        iexact Hc
    | _ => simp [splitPendingArgOKDag] at hok
  | .tuple vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | tuple ts =>
      cases v_llbc with
      | tuple vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; cases ts with
          | nil =>
            rw [ovs_splitPendingByTyDag_tuple_unfold]; simp only [List.zip_nil_left, List.map_nil]
            iintro _
            have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
              (fun t => (splitPendingByTyDag t.R_reg (.tuple []) (.tuple [])).2)
              (fun t _ => by rw [ovs_splitPendingByTyDag_tuple_unfold]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
            ihave Htmp_p := hemp_p
            icases Htmp_p with ⟨%⟨hl_p, hsum_p⟩, Hts⟩
            iexists [], [], _
            isplitr
            · ipureintro; refine ⟨by rw [ovs_valToAbsEntries_tuple_eq, valListToAbsEntries?.eq_def], hl_p, fun ℓ_phys => ?_⟩
              rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def, absEntriesShrFracSum_nil, hsum_p ℓ_phys]; simp [Rat.add_zero]
            isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
            isplitl [Hts]; · iexact Hts
            rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]; dsimp only; itrivial
          | cons _ _ => simp [splitPendingArgOKDag] at hok
        | cons v vs' =>
          subst hvs; cases ts with
          | nil => simp [splitPendingArgOKDag] at hok
          | cons t ts' =>
            cases vl with
            | nil =>
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') []).1.trans ?_
              iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
            | cons v_l vl' =>
              have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.tuple vs').canSplitPendingMut = true := by
                rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
                exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
              have hok_split : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v t = true ∧
                  splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) (.tuple vs') (.tuple ts') = true := by
                rw [splitPendingArgOKDag] at hok
                simp only [Bool.and_eq_true, List.length_cons, Nat.succ.injEq, beq_iff_eq, List.all_eq_true] at hok
                refine ⟨hok.2 (⟨v, .head _⟩, t) (by rw [List.attach_cons, List.zip_cons_cons]; exact .head _), ?_⟩
                rw [splitPendingArgOKDag]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
                refine ⟨hok.1, fun ⟨⟨x, hx⟩, y⟩ hxy => ?_⟩
                apply hok.2 (⟨x, .tail _ hx⟩, y)
                rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]
                exact .tail _ (List.mem_map.mpr ⟨(⟨x, hx⟩, y), hxy, rfl⟩)
              have hOrig_split : SymBOrigTyOk env.krate Γ_symB v t ∧
                  SymBOrigTyOk env.krate Γ_symB (.tuple vs') (.tuple ts') := by
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (t :: ts') := by
                  simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
                rw [SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
                exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
              have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                  (∀ σ e, (SymVal.tuple vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
                ⟨fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                  fun σ e hs => hnoIn σ e (by
                    simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                    obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs; exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
              refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (v :: vs') (t :: ts') (v_l :: vl')).1.trans ?_
              iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
              icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' t ts' v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
              ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' ts' vl' $$ Htl
              ihave Htail := (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) vs' ts' vl').mpr $$ [Hsh]
              · isplitr; · { ipureintro; exact ⟨hl1, hl2⟩ }; iexact Hsh
              icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
                v t (F.atIdx 0) v_l hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with
                ⟨%es0, %fso0, %fss0, %⟨hve0, hl0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
              icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
                (.tuple vs') (.tuple ts') (ovsShiftFrac 1 F) (.tuple vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail with
                ⟨%es_tl, %fso_tl, %fss_tl, %⟨hve_tl, hl_tl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
              ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
              icases (ovs_bigSepL_targetsF_append env L Γ Γ_symB S γt
                (fun t' => (splitPendingByTyDag t'.R_reg v t).2)
                (fun t' => (splitPendingByTyDag t'.R_reg (.tuple vs') (.tuple ts')).2)
                targets fss0 fss_tl) $$ [Hpipe0 Hpipe_tl] with ⟨%⟨hl_app, hsum_app⟩, Hcomb⟩
              · isplitr; · ipureintro; exact ⟨hl0, hl_tl⟩
                iframe Hpipe0 Hpipe_tl
              rw [ovs_splitPendingByTyDag_tuple_unfold]; rw [ovs_splitPendingByTyDag_tuple_unfold] at hve_tl
              simp only [List.zip_cons_cons, List.map_cons]
              iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (List.zipWith (· ++ ·) fss0 fss_tl)
              have htup_eq : (fun t' : SplitPendingTarget =>
                  (splitPendingByTyDag t'.R_reg v t).2 ++ (splitPendingByTyDag t'.R_reg (.tuple vs') (.tuple ts')).2) =
                  (fun t' : SplitPendingTarget =>
                  (splitPendingByTyDag t'.R_reg (.tuple (v :: vs')) (.tuple (t :: ts'))).2) := by
                funext t'
                rw [ovs_splitPendingByTyDag_tuple_unfold (vs := v :: vs')]
                dsimp only; simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
                rw [ovs_splitPendingByTyDag_tuple_unfold (vs := vs')]
              isplitr
              · ipureintro; refine ⟨?_, hl_app, fun ℓ_phys => ?_⟩
                · rw [ovs_valToAbsEntries_tuple_eq]; rw [ovs_valToAbsEntries_tuple_eq] at hve_tl
                  rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                  rw [hve_tl]; rfl
                · rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
                  rw [absEntriesShrFracSum_append S.ownsSnapFn L es0 es_tl fso0 fso_tl ℓ_phys hlo0, ← htup_eq, hsum_app ℓ_phys]
                  have h1 := hsum0 ℓ_phys
                  have h2 := hsum_tl ℓ_phys
                  rw [valShrFracSum.eq_def] at h2; dsimp only at h2
                  rw [← valShrFracSumList_shift] at h2
                  rw [h1, h2]; grind
              isplitl [Hout0 Hout_tl]
              · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr
                iframe Hout0 Hout_tl
              isplitl [Hcomb]
              · have hlist_eq := congrArg (fun (fn : SplitPendingTarget → List AbsProjEntry) =>
                    [∗list] p ∈ targets.zip (List.zipWith (· ++ ·) fss0 fss_tl),
                      InterpAbsEntriesF env L Γ Γ_symB S γt (fn p.1) p.2) htup_eq
                rw [← hlist_eq]; iexact Hcomb
              · rw [symValErasedComplBag_tuple_cons]
                iframe Hc0 Hc_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .array elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | array ty' len =>
      cases v_llbc with
      | array vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; rw [ovs_splitPendingByTyDag_array_unfold]; simp only [List.map_nil]
          iintro _
          have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
            (fun t => (splitPendingByTyDag t.R_reg (.array elemTy []) (.array ty' len)).2)
            (fun t _ => by rw [ovs_splitPendingByTyDag_array_unfold]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
          ihave Htmp_p := hemp_p
          icases Htmp_p with ⟨%⟨hl_p, hsum_p⟩, Hts⟩
          iexists [], [], _
          isplitr
          · ipureintro; refine ⟨by rw [ovs_valToAbsEntries_array_eq, valListToAbsEntries?.eq_def], hl_p, fun ℓ_phys => ?_⟩
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def, absEntriesShrFracSum_nil, hsum_p ℓ_phys]; simp [Rat.add_zero]
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl [Hts]; · iexact Hts
          rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]; dsimp only; itrivial
        | cons v vs' =>
          subst hvs; cases vl with
          | nil =>
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len []).1.trans ?_
            iintro ⟨%⟨_, hl⟩, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.array elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty' = true ∧
                splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) (.array elemTy vs') (.array ty' vs'.length) = true := by
              rw [splitPendingArgOKDag] at hok; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok.2 ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOKDag]; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_attach, true_implies]
              exact ⟨trivial, fun ⟨x, hx⟩ => hok.2 ⟨x, .tail _ hx⟩⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.array elemTy vs') (.array ty' vs'.length) := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.array elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs; exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') len (v_l :: vl')).1.trans ?_
            iintro ⟨%⟨hl1, hl2⟩, Hlist⟩; simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty' (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail := (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) elemTy ty' vs' vs'.length vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact ⟨rfl, hl2⟩ }; iexact Hsh
            icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
              v ty' (F.atIdx 0) v_l hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with
              ⟨%es0, %fso0, %fss0, %⟨hve0, hl0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
            icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
              (.array elemTy vs') (.array ty' vs'.length) (ovsShiftFrac 1 F) (.array vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail with
              ⟨%es_tl, %fso_tl, %fss_tl, %⟨hve_tl, hl_tl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
            ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
            icases (ovs_bigSepL_targetsF_append env L Γ Γ_symB S γt
              (fun t' => (splitPendingByTyDag t'.R_reg v ty').2)
              (fun t' => (splitPendingByTyDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2)
              targets fss0 fss_tl) $$ [Hpipe0 Hpipe_tl] with ⟨%⟨hl_app, hsum_app⟩, Hcomb⟩
            · isplitr; · ipureintro; exact ⟨hl0, hl_tl⟩
              iframe Hpipe0 Hpipe_tl
            rw [ovs_splitPendingByTyDag_array_unfold]; rw [ovs_splitPendingByTyDag_array_unfold] at hve_tl
            simp only [List.map_cons]
            iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (List.zipWith (· ++ ·) fss0 fss_tl)
            have harr_eq : (fun t' : SplitPendingTarget =>
                (splitPendingByTyDag t'.R_reg v ty').2 ++ (splitPendingByTyDag t'.R_reg (.array elemTy vs') (.array ty' vs'.length)).2) =
                (fun t' : SplitPendingTarget =>
                (splitPendingByTyDag t'.R_reg (.array elemTy (v :: vs')) (.array ty' len)).2) := by
              funext t'
              rw [ovs_splitPendingByTyDag_array_unfold (vs := v :: vs')]
              dsimp only; simp only [List.map_cons, List.flatten_cons]
              rw [ovs_splitPendingByTyDag_array_unfold (vs := vs')]
            isplitr
            · ipureintro; refine ⟨?_, hl_app, fun ℓ_phys => ?_⟩
              · rw [ovs_valToAbsEntries_array_eq]; rw [ovs_valToAbsEntries_array_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
                rw [absEntriesShrFracSum_append S.ownsSnapFn L es0 es_tl fso0 fso_tl ℓ_phys hlo0, ← harr_eq, hsum_app ℓ_phys]
                have h1 := hsum0 ℓ_phys
                have h2 := hsum_tl ℓ_phys
                rw [valShrFracSum.eq_def] at h2; dsimp only at h2
                rw [← valShrFracSumList_shift] at h2
                rw [h1, h2]; grind
            isplitl [Hout0 Hout_tl]
            · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr
              iframe Hout0 Hout_tl
            isplitl [Hcomb]
            · have hlist_eq := congrArg (fun (fn : SplitPendingTarget → List AbsProjEntry) =>
                  [∗list] p ∈ targets.zip (List.zipWith (· ++ ·) fss0 fss_tl),
                    InterpAbsEntriesF env L Γ Γ_symB S γt (fn p.1) p.2) harr_eq
              rw [← hlist_eq]; iexact Hcomb
            · rw [symValErasedComplBag_array_cons]
              iframe Hc0 Hc_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .slice elemTy vs, ty, F, v_llbc, hcan, hok, hOrig, hnoIn => by
    cases ty with
    | slice ty' =>
      cases v_llbc with
      | slice vl =>
        cases hvs : vs with
        | nil =>
          subst hvs; rw [ovs_splitPendingByTyDag_slice_unfold]; simp only [List.map_nil]
          iintro _
          have hemp_p := ovs_bigSepL_targetsF_emp env L Γ Γ_symB S γt targets
            (fun t => (splitPendingByTyDag t.R_reg (.slice elemTy []) (.slice ty')).2)
            (fun t _ => by rw [ovs_splitPendingByTyDag_slice_unfold]; simp; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial)
          ihave Htmp_p := hemp_p
          icases Htmp_p with ⟨%⟨hl_p, hsum_p⟩, Hts⟩
          iexists [], [], _
          isplitr
          · ipureintro; refine ⟨by rw [ovs_valToAbsEntries_slice_eq, valListToAbsEntries?.eq_def], hl_p, fun ℓ_phys => ?_⟩
            rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def, absEntriesShrFracSum_nil, hsum_p ℓ_phys]; simp [Rat.add_zero]
          isplitl []; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl [Hts]; · iexact Hts
          rw [symValErasedComplBag.eq_def]; dsimp only; rw [symValErasedComplBagList.eq_def]; dsimp only; itrivial
        | cons v vs' =>
          subst hvs; cases vl with
          | nil =>
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') []).1.trans ?_
            iintro ⟨%hl, _⟩; simp at hl
          | cons v_l vl' =>
            have hcan_split : v.canSplitPendingMut = true ∧ (SymVal.slice elemTy vs').canSplitPendingMut = true := by
              rw [SymVal.canSplitPendingMut] at hcan; simp only [List.all_eq_true, List.mem_attach, true_implies] at hcan
              exact ⟨hcan ⟨v, .head _⟩, by rw [SymVal.canSplitPendingMut, List.all_eq_true]; rintro ⟨x, hx⟩ _; exact hcan ⟨x, .tail _ hx⟩⟩
            have hok_split : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty' = true ∧
                splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) (.slice elemTy vs') (.slice ty') = true := by
              rw [splitPendingArgOKDag] at hok; simp only [List.all_eq_true, List.mem_attach, true_implies] at hok
              refine ⟨hok ⟨v, .head _⟩, ?_⟩
              rw [splitPendingArgOKDag]; simp only [List.all_eq_true, List.mem_attach, true_implies]
              exact fun ⟨x, hx⟩ => hok ⟨x, .tail _ hx⟩
            have hOrig_split : SymBOrigTyOk env.krate Γ_symB v ty' ∧
                SymBOrigTyOk env.krate Γ_symB (.slice elemTy vs') (.slice ty') := by
              have hOrig' : SymBOrigTyOkList env.krate Γ_symB (v :: vs') (List.replicate (v :: vs').length ty') := by
                simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
              rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOrig'; dsimp only at hOrig'
              exact ⟨hOrig'.1, by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'.2⟩
            have hnoIn_split : (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) ∧
                (∀ σ e, (SymVal.slice elemTy vs').containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :=
              ⟨fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨v, .head _⟩, List.mem_attach _ _, hs⟩),
                fun σ e hs => hnoIn σ e (by
                  simp only [SymVal.containsSymB, List.any_eq_true] at hs ⊢
                  obtain ⟨⟨x, hx⟩, _, hxs⟩ := hs; exact ⟨⟨x, .tail _ hx⟩, List.mem_attach _ _, hxs⟩)⟩
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy ty' (v :: vs') (v_l :: vl')).1.trans ?_
            iintro ⟨%hl, Hlist⟩; simp only [List.length_cons, Nat.succ.injEq] at hl
            irevert Hlist; rw [List.length_cons, List.replicate_succ]; iintro Hlist
            icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F 0 v vs' ty' (List.replicate vs'.length ty') v_l vl').mp $$ Hlist with ⟨Hhd, Htl⟩
            ihave Hsh := ovs_OwnValLoanFracList_shift env L Γ Γ_symB S γt F 0 vs' (List.replicate vs'.length ty') vl' $$ Htl
            ihave Htail := (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt (ovsShiftFrac 1 F) elemTy ty' vs' vl').mpr $$ [Hsh]
            · isplitr; · { ipureintro; exact hl }; iexact Hsh
            icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
              v ty' (F.atIdx 0) v_l hcan_split.1 hok_split.1 hOrig_split.1 hnoIn_split.1) $$ Hhd with
              ⟨%es0, %fso0, %fss0, %⟨hve0, hl0, hsum0⟩, Hout0, Hpipe0, Hc0⟩
            icases (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne
              (.slice elemTy vs') (.slice ty') (ovsShiftFrac 1 F) (.slice vl') hcan_split.2 hok_split.2 hOrig_split.2 hnoIn_split.2) $$ Htail with
              ⟨%es_tl, %fso_tl, %fss_tl, %⟨hve_tl, hl_tl, hsum_tl⟩, Hout_tl, Hpipe_tl, Hc_tl⟩
            ihave %hlo0 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt es0 fso0 $$ Hout0
            icases (ovs_bigSepL_targetsF_append env L Γ Γ_symB S γt
              (fun t' => (splitPendingByTyDag t'.R_reg v ty').2)
              (fun t' => (splitPendingByTyDag t'.R_reg (.slice elemTy vs') (.slice ty')).2)
              targets fss0 fss_tl) $$ [Hpipe0 Hpipe_tl] with ⟨%⟨hl_app, hsum_app⟩, Hcomb⟩
            · isplitr; · ipureintro; exact ⟨hl0, hl_tl⟩
              iframe Hpipe0 Hpipe_tl
            rw [ovs_splitPendingByTyDag_slice_unfold]; rw [ovs_splitPendingByTyDag_slice_unfold] at hve_tl
            simp only [List.map_cons]
            iexists (es0 ++ es_tl), (fso0 ++ fso_tl), (List.zipWith (· ++ ·) fss0 fss_tl)
            have hsl_eq : (fun t' : SplitPendingTarget =>
                (splitPendingByTyDag t'.R_reg v ty').2 ++ (splitPendingByTyDag t'.R_reg (.slice elemTy vs') (.slice ty')).2) =
                (fun t' : SplitPendingTarget =>
                (splitPendingByTyDag t'.R_reg (.slice elemTy (v :: vs')) (.slice ty')).2) := by
              funext t'
              rw [ovs_splitPendingByTyDag_slice_unfold (vs := v :: vs')]
              dsimp only; simp only [List.map_cons, List.flatten_cons]
              rw [ovs_splitPendingByTyDag_slice_unfold (vs := vs')]
            isplitr
            · ipureintro; refine ⟨?_, hl_app, fun ℓ_phys => ?_⟩
              · rw [ovs_valToAbsEntries_slice_eq]; rw [ovs_valToAbsEntries_slice_eq] at hve_tl
                rw [valListToAbsEntries?.eq_def]; simp only [hve0, List.map_map, Function.comp_def] at hve_tl ⊢
                rw [hve_tl]; rfl
              · rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList.eq_def]; dsimp only
                rw [absEntriesShrFracSum_append S.ownsSnapFn L es0 es_tl fso0 fso_tl ℓ_phys hlo0, ← hsl_eq, hsum_app ℓ_phys]
                have h1 := hsum0 ℓ_phys
                have h2 := hsum_tl ℓ_phys
                rw [valShrFracSum.eq_def] at h2; dsimp only at h2
                rw [← valShrFracSumList_shift] at h2
                rw [h1, h2]; grind
            isplitl [Hout0 Hout_tl]
            · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es0 es_tl fso0 fso_tl hlo0).mpr
              iframe Hout0 Hout_tl
            isplitl [Hcomb]
            · have hlist_eq := congrArg (fun (fn : SplitPendingTarget → List AbsProjEntry) =>
                  [∗list] p ∈ targets.zip (List.zipWith (· ++ ·) fss0 fss_tl),
                    InterpAbsEntriesF env L Γ Γ_symB S γt (fn p.1) p.2) hsl_eq
              rw [← hlist_eq]; iexact Hcomb
            · rw [symValErasedComplBag_slice_cons]
              iframe Hc0 Hc_tl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => simp [splitPendingArgOKDag] at hok
  | .boxDerefPtr _ _, _, _, _, _, hok, _, _ | .variant _ _ _ _, _, _, _, _, hok, _, _ => by
    simp [splitPendingArgOKDag] at hok
  | .bot _, _, _, _, hcan, _, _, _ | .loanShr _ _, _, _, _, hcan, _, _, _
  | .borrowRes _ _, _, _, _, hcan, _, _, _ | .ignored _, _, _, _, hcan, _, _, _ => by
    simp [SymVal.canSplitPendingMut] at hcan
  | .borrowFake _, ty, _, _, _, hok, _, _ => by cases ty <;> simp [splitPendingArgOKDag] at hok
termination_by v _ _ _ => sizeOf v
decreasing_by
  all_goals (try subst_vars)
  all_goals simp_wf
  all_goals omega

/-- Explicit-fraction multi-target DAG `splitPendingByTyDag` (`ReorgOne.splitPendingMutBorrowMulti`, `[P1-1]`+`[P1-2]`):
    conserves `valShrFracSum S.ownsSnapFn L F` into `fs_out` + `fss_pipes` across all disjoint `targets`,
    and preserves `symValErasedComplBag` for `.symB` leaves. -/
theorem OwnValLoanFrac_splitPendingByTyDag_multiF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (targets : List SplitPendingTarget) (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal)
    (outerEs : List AbsProjEntry)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ targets, .erased ∉ t.R_reg)
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hnoIn : ∀ σ e, v_inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none)
    (hve : valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
      some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      ∃ (fs_out : List AbsEntryFrac) (fss_pipes : List (List AbsEntryFrac)),
        ⌜fss_pipes.length = targets.length ∧
          ∀ ℓ_phys : LLBC.Loan,
            valShrFracSum S.ownsSnapFn L F ℓ_phys v_inner =
              absEntriesShrFracSum S.ownsSnapFn L outerEs fs_out ℓ_phys +
                ovsTargetsFracSum S.ownsSnapFn L (fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2)
                  targets fss_pipes ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        ([∗list] p ∈ targets.zip fss_pipes,
          InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ∗
        symValErasedComplBag env.krate L S γt Γ_symB v_inner := by
  refine (ovs_splitPendingByTyDag_multi_coreF env L Γ Γ_symB S γt targets hdisj hR_ne v_inner ty_in F
    v_llbc hcan hok hOrig hnoIn).trans ?_
  iintro ⟨%es', %fs_out, %fss_pipes, %⟨hve', hl, hsum⟩, Hout, Hpipes, Hc⟩
  rw [hve] at hve'; cases hve'
  iexists fs_out, fss_pipes
  isplitr; · ipureintro; exact ⟨hl, hsum⟩
  iframe Hout Hpipes Hc

/-- Explicit-fraction single-target DAG `splitPendingByTyDag` resource splitting (corollary of `_multiF`, `[P1-1]`+`[P1-2]`). -/
theorem OwnValLoanFrac_splitPendingByTyDag_absF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (R : List RegionVar) (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal)
    (outerEs : List AbsProjEntry)
    (hR_ne : .erased ∉ R)
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag R v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hnoIn : ∀ σ e, v_inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none)
    (hve : valToAbsEntries? (splitPendingByTyDag R v_inner ty_in).1 = some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      ∃ (fs_out fs_pipe : List AbsEntryFrac),
        ⌜∀ ℓ_phys : LLBC.Loan,
          valShrFracSum S.ownsSnapFn L F ℓ_phys v_inner =
            absEntriesShrFracSum S.ownsSnapFn L outerEs fs_out ℓ_phys +
              absEntriesShrFracSum S.ownsSnapFn L (splitPendingByTyDag R v_inner ty_in).2 fs_pipe ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag R v_inner ty_in).2 fs_pipe ∗
        symValErasedComplBag env.krate L S γt Γ_symB v_inner := by
  have hm := OwnValLoanFrac_splitPendingByTyDag_multiF env L Γ Γ_symB S γt F [{ pipeId := 0, R_reg := R }]
    v_inner ty_in v_llbc outerEs (List.pairwise_singleton _ _)
    (fun t ht => by simp at ht; subst ht; exact hR_ne)
    hcan (by simpa using hok) hOrig hnoIn (by simpa using hve)
  refine hm.trans ?_
  iintro ⟨%fs_out, %fss_pipes, %⟨hl, hsum⟩, Hout, Hlist, Hc⟩
  cases fss_pipes with
  | nil => simp at hl
  | cons fs_pipe fss_tl =>
    cases fss_tl with
    | cons _ _ => simp at hl
    | nil =>
      irevert Hlist; simp only [List.zip_cons_cons, List.zip_nil_left]; iintro Hlist
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hpipe, _⟩
      iexists fs_out, fs_pipe
      isplitr
      · ipureintro; intro ℓ_phys
        simpa [ovsTargetsFracSum, Rat.add_zero] using hsum ℓ_phys
      iframe Hout Hpipe Hc

end PendingSplitFracLaws

end Aeneas.IrisWP
