/-
  Shared & Two-Phase LLBC Reorganization Rules (`LLBC/Reorg.lean`).

  Implements Part 2 of Wave 2 (`Reorg`), building on `LLBC/ReorgMut.lean` and
  `LLBC/ValShare.lean`:
  - Section 1: Loan Token Share/Unshare, Fractional Splitting & Ghost Updates
  - Section 2: Creating Shared Loans (`Reorg-Create-Shr-Loan`)
  - Section 3: Ending Shared Loans (`Reorg-End-Shared-Loan`)
  - Section 4: Activating Reserved Borrows (`Reorg-Activate-Reserved`)
  - Section 5: Fractional Shared Sub-borrowing (`reorg_subborrow_shr_frac_cofinite`)
-/
import Proofs.LLBC.ReorgMut
import Proofs.LLBC.ValShare

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 1: Loan Token Share/Unshare, Fractional Splitting & Ghost Updates -/

section LoanTokenShareUnshare

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Share a detached mutable loan token `loanMutAppTok κ γt ℓ t v` into a full shared
    loan token `loanShrAppTok κ γt 1 ℓ t v_sh` with `ShareRel v v_sh`. -/
theorem loanMutAppTok_share (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    loanMutAppTok κ γt ℓ t v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F := by
  unfold loanMutAppTok
  iintro ⟨⟨%p, #Hp, Hown⟩, Hpool⟩
  imod evalTyAppPreds_share_keyed κ hShareWf t hShareable γt p v E F hno hbot $$ [Hown Hpool] with
    ⟨%v_sh, %hrel, Hshr, Hpool'⟩
  · iframe Hown Hpool
  imodintro
  iexists v_sh
  isplitr; · ipureintro; exact hrel
  isplitr [Hpool']
  · iapply loanShrAppTok_of_place κ γt $$ Hp Hshr
  · iexact Hpool'

/-- Share a detached polymorphic mutable loan token `loanMutTok κ γt ℓ pty v` into
    `loanShrTok κ γt 1 ℓ pty v_sh`. -/
theorem loanMutTok_share (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    loanMutTok κ γt ℓ pty v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F :=
  loanMutAppTok_share κ hShareWf hShareable hno hbot

/-- Unshare a full shared loan token `loanShrAppTok κ γt 1 ℓ t v_sh` into a mutable loan
    token `loanMutAppTok κ γt ℓ t v` with `ShareRel v v_sh`. -/
theorem loanShrAppTok_unshare (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E) :
    loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v ∗ NaPool γt F := by
  unfold loanShrAppTok
  iintro ⟨⟨%p, #Hp, Hshr⟩, Hpool⟩
  imod evalTyAppPreds_unshare_keyed κ hShareWf t hShareable γt p v_sh E F hmask $$
      [Hshr Hpool] with ⟨%v, %hrel, Hown, Hpool'⟩
  · iframe Hshr Hpool
  imodintro
  iexists v
  isplitr; · ipureintro; exact hrel
  isplitr [Hpool']
  · iapply loanMutAppTok_of_place κ γt $$ Hp Hown
  · iexact Hpool'

/-- Deep-freeze specialization of `loanShrAppTok_unshare` when `v_sh.isDeepFreezeVal = true`,
    recovering `loanMutAppTok κ γt ℓ t v_sh` directly. -/
theorem loanShrAppTok_unshare_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> loanMutAppTok κ γt ℓ t v_sh ∗ NaPool γt F := by
  iintro H
  imod loanShrAppTok_unshare κ hShareWf hShareable hmask $$ H with ⟨%v, %hrel, Hmut, Hpool⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf]
  imodintro; iframe Hmut Hpool

/-- Unshare a full polymorphic shared loan token `loanShrTok κ γt 1 ℓ pty v_sh` into
    `loanMutTok κ γt ℓ pty v`. -/
theorem loanShrTok_unshare (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E) :
    loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutTok κ γt ℓ pty v ∗ NaPool γt F :=
  loanShrAppTok_unshare κ hShareWf hShareable hmask

/-- Deep-freeze specialization of `loanShrTok_unshare`. -/
theorem loanShrTok_unshare_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> loanMutTok κ γt ℓ pty v_sh ∗ NaPool γt F :=
  loanShrAppTok_unshare_deepFreeze κ hShareWf hShareable hmask hdf

/-- Lift `loanShrAppTok_unshare` into `LUpd1`. -/
theorem lupd_unshare_loanShrAppTok (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E) :
    loanShrAppTok κ γt 1 ℓ t v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v)) := by
  unfold LUpd1 LUpd
  iintro Htok Hframe Hpool
  imod loanShrAppTok_unshare κ hShareWf hShareable hmask $$ [Htok Hpool] with
    ⟨%v, %hrel, Hmut, Hpool'⟩
  · iframe Htok Hpool
  imodintro
  iframe Hframe Hpool'
  iexists v
  isplitr; · ipureintro; exact hrel
  iexact Hmut

/-- Split and combine `loanShrAppTok` across fractional permissions `q₁ + q₂`. -/
theorem loanShrAppTok_split (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem)
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    loanShrAppTok κ γt (q₁ + q₂) ℓ t v ⊣⊢@{IProp GF}
      loanShrAppTok κ γt q₁ ℓ t v ∗ loanShrAppTok κ γt q₂ ℓ t v := by
  unfold loanShrAppTok
  isplit
  · iintro ⟨%p, #Hp, Hshr⟩
    have hfrac := evalTyAppPreds_shrPlace_fractional hSemWf κ t γt p v
    icases (hfrac.fractional q₁ q₂).mp $$ Hshr with ⟨Hs1, Hs2⟩
    isplitl [Hs1]
    · iexists p; iframe Hp Hs1
    · iexists p; iframe Hp Hs2
  · iintro ⟨⟨%p₁, #Hp1, Hs1⟩, ⟨%p₂, #Hp2, Hs2⟩⟩
    icases (loanAddrTok_agree_wand (GF := GF)) $$ Hp1 Hp2 with %heq
    subst p₂
    have hfrac := evalTyAppPreds_shrPlace_fractional hSemWf κ t γt p₁ v
    iexists p₁
    isplitr; · iexact Hp1
    iapply (hfrac.fractional q₁ q₂).mpr
    iframe Hs1 Hs2

/-- Split and combine `loanShrAppTok` into equal halves `q.half + q.half = q`. -/
theorem loanShrAppTok_half (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem)
    (γt : LLBCThreadId) (q : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    loanShrAppTok κ γt q ℓ t v ⊣⊢@{IProp GF}
      loanShrAppTok κ γt q.half ℓ t v ∗ loanShrAppTok κ γt q.half ℓ t v := by
  have h := loanShrAppTok_split κ hSemWf γt q.half q.half ℓ t v
  rw [Qp.half_add_half] at h
  exact h

/-- Wand form combining two `loanShrAppTok` fractions into `q₁ + q₂`. -/
theorem loanShrAppTok_combine (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem)
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    ⊢@{IProp GF} loanShrAppTok κ γt q₁ ℓ t v -∗ loanShrAppTok κ γt q₂ ℓ t v -∗
      loanShrAppTok κ γt (q₁ + q₂) ℓ t v := by
  iintro H1 H2
  iapply (loanShrAppTok_split κ hSemWf γt q₁ q₂ ℓ t v).mpr
  iframe H1 H2

/-- Split and combine `loanShrTok` across fractional permissions `q₁ + q₂`. -/
theorem loanShrTok_split (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem)
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    loanShrTok κ γt (q₁ + q₂) ℓ pty v ⊣⊢@{IProp GF}
      loanShrTok κ γt q₁ ℓ pty v ∗ loanShrTok κ γt q₂ ℓ pty v :=
  loanShrAppTok_split κ hSemWf γt q₁ q₂ ℓ (TyApp.ofPoly κ pty) v

/-- Split and combine `loanShrTok` into equal halves `q.half + q.half = q`. -/
theorem loanShrTok_half (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem)
    (γt : LLBCThreadId) (q : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    loanShrTok κ γt q ℓ pty v ⊣⊢@{IProp GF}
      loanShrTok κ γt q.half ℓ pty v ∗ loanShrTok κ γt q.half ℓ pty v :=
  loanShrAppTok_half κ hSemWf γt q ℓ (TyApp.ofPoly κ pty) v

/-- Wand form combining two `loanShrTok` fractions into `q₁ + q₂`. -/
theorem loanShrTok_combine (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem)
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) :
    ⊢@{IProp GF} loanShrTok κ γt q₁ ℓ pty v -∗ loanShrTok κ γt q₂ ℓ pty v -∗
      loanShrTok κ γt (q₁ + q₂) ℓ pty v :=
  loanShrAppTok_combine κ hSemWf γt q₁ q₂ ℓ (TyApp.ofPoly κ pty) v

theorem loanShrAppTok_fractional [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => loanShrAppTok κ γt q ℓ t v) :=
  ⟨fun q₁ q₂ => loanShrAppTok_split κ hSemWf.wf γt q₁ q₂ ℓ t v⟩

instance instFractionalLoanShrAppTok [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (ℓ : Loan) (t : TyApp) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => loanShrAppTok κ γt q ℓ t v) :=
  loanShrAppTok_fractional κ γt ℓ t v

instance instAsFractionalLoanShrAppTok {ioΦ ioq} [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (ℓ : Loan)
    (t : TyApp) (v : LLBCVal) :
    AsFractional (PROP := IProp GF) (loanShrAppTok κ γt q ℓ t v) ioΦ
      (fun r => loanShrAppTok κ γt r ℓ t v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := loanShrAppTok_fractional κ γt ℓ t v

instance instFractionalLoanShrTok [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (ℓ : Loan)
    (pty : PolyTyId) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => loanShrTok κ γt q ℓ pty v) :=
  loanShrAppTok_fractional κ γt ℓ (TyApp.ofPoly κ pty) v

instance instAsFractionalLoanShrTok {ioΦ ioq} [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (ℓ : Loan)
    (pty : PolyTyId) (v : LLBCVal) :
    AsFractional (PROP := IProp GF) (loanShrTok κ γt q ℓ pty v) ioΦ
      (fun r => loanShrTok κ γt r ℓ pty v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := loanShrAppTok_fractional κ γt ℓ (TyApp.ofPoly κ pty) v

/-- Perform a ghost update in `LUpd1` on `(evalTyAppPreds κ t).shrPlace γt q p v`
    inside a detached `loanShrAppTok κ γt q ℓ t v`. -/
theorem ghost_update_inside_sharedValue (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q : Qp} {ℓ : Loan} {t : TyApp} {v v' : LLBCVal} :
    loanShrAppTok κ γt q ℓ t v -∗
    (∀ p : MrPlace, (ℓ ↦addr p) -∗ (evalTyAppPreds κ t).shrPlace γt q p v -∗
      LUpd1 κ γt γf E F ((evalTyAppPreds κ t).shrPlace γt q p v')) -∗
    LUpd1 κ γt γf E F (loanShrAppTok κ γt q ℓ t v') := by
  unfold loanShrAppTok
  iintro ⟨%p, #Hp, Hshr⟩ Hupd
  ihave Hstep := Hupd $$ %p Hp Hshr
  iapply (LUpd_mono κ γt γf) $$ [] Hstep
  iintro Hshr'
  iexists p
  iframe Hp Hshr'

/-- Place-pinned variant of `ghost_update_inside_sharedValue`. -/
theorem ghost_update_inside_sharedValue_at (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v v' : LLBCVal} :
    (ℓ ↦addr p) -∗
    loanShrAppTok κ γt q ℓ t v -∗
    ((evalTyAppPreds κ t).shrPlace γt q p v -∗
      LUpd1 κ γt γf E F ((evalTyAppPreds κ t).shrPlace γt q p v')) -∗
    LUpd1 κ γt γf E F (loanShrAppTok κ γt q ℓ t v') := by
  iintro #Hp Htok Hupd
  ihave Hshr := loanShrAppTok_at_place κ γt $$ Hp Htok
  ihave Hstep := Hupd $$ Hshr
  iapply (LUpd_mono κ γt γf) $$ [] Hstep
  iintro Hshr'
  iapply loanShrAppTok_of_place κ γt $$ Hp Hshr'

end LoanTokenShareUnshare

/-! ## Section 2: Creating Shared Loans (`Reorg-Create-Shr-Loan`) -/

section CreateShrLoan

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Convert `(evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ)` into
    `(evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap)` in 0 steps. -/
theorem evalTyAppPreds_ownPlace_loanMut_to_loanShr (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    (evalTyAppPreds κ t).ownPlace γt p (.loanMut ℓ) ⊢@{IProp GF}
      (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap) := by
  rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace]
  cases t with
  | base i =>
    unfold evalOwnPlace
    cases κ.tyArgs[i]? with
    | none => exact BIBase.Entails.rfl
    | some I =>
      iintro H
      iapply (I.ownPlace_loanShr γt p ℓ snap).mpr
      iapply (I.ownPlace_loanMut γt p ℓ).mp
      iexact H
  | assoc c a =>
    unfold evalOwnPlace
    cases κ.traitArgs[c]?.bind (·.assocSem a) with
    | none => exact BIBase.Entails.rfl
    | some I =>
      iintro H
      iapply (I.ownPlace_loanShr γt p ℓ snap).mpr
      iapply (I.ownPlace_loanMut γt p ℓ).mp
      iexact H
  | poly id tyApps cArgs trArgs =>
    unfold evalOwnPlace
    cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 <;>
    cases TyApp.resolveList? T pc κ tyApps true 64 <;>
    cases TyApp.resolveTraitArgs? T pc κ trArgs <;>
    cases getPolyTy? pc.bundle id <;>
    exact BIBase.Entails.rfl

/-- Given any valid `(evalTyAppPreds κ t).ownPlace γt p v` and `ℓ ↦addr p`, produce
    `(evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap)` while retaining `ownPlace γt p v`. -/
theorem evalTyAppPreds_ownPlace_fork_loanShr (κ : InstCtx T GF pc sem)
    (t : TyApp) (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (ℓ : Loan) (snap : LLBCVal) :
    (ℓ ↦addr p) -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p (.loanShr ℓ snap) ∗
      (evalTyAppPreds κ t).ownPlace γt p v := by
  iintro #Haddr Hown
  icases evalTyAppPreds_ownPlace_fork_loanMut κ t γt p v ℓ $$ Haddr Hown with ⟨Hmut, Hv⟩
  isplitr [Hv]
  · iapply evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t γt p ℓ snap $$ Hmut
  · iexact Hv

/-- Cofinite shared-loan creation at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`,
    allocating fresh `ℓ ∉ L` with `(ℓ ↦addr p')`, sharing `v_sub` into `v_sh`, replacing the
    hole with `.loanShr ℓ v_sh`, and emitting `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem ownValPlace_create_shr_loan_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    HasHolePlace κ t p v hole t' p' v_sub -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    NaPool γt F -∗
      |={E}=> ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hhole Hown Hpool
  icases HasHolePlace_getHole κ t p v hole t' p' v_sub $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t p v hole t' p' v_sub $$ Hhole with %hnd
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hv_sub, Hclose⟩
  imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ, %hnot, #Haddr⟩
  icases evalTyAppPreds_ownPlace_fork_loanMut κ t' γt p' v_sub ℓ $$ Haddr Hv_sub with
    ⟨HloanMut, Hv_sub'⟩
  imod evalTyAppPreds_share_keyed κ hShareWf t' hShareable γt p' v_sub E F hno hbot $$
      [Hv_sub' Hpool] with ⟨%v_sh, %hrel, Hshr, Hpool'⟩
  · iframe Hv_sub' Hpool
  ihave HloanShr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t' γt p' ℓ v_sh $$ HloanMut
  obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget (.loanShr ℓ v_sh)
  imodintro
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact ⟨hnot, hrel, hset⟩
  isplitr; · iexact Haddr
  isplitl [Hclose HloanShr]
  · iapply Hclose $$ %(.loanShr ℓ v_sh) %v' %hset HloanShr
  isplitl [Hshr]
  · iapply loanShrAppTok_of_place κ γt $$ Haddr Hshr
  · iexact Hpool'

/-- Unconstrained fresh-loan variant of `ownValPlace_create_shr_loan_cofinite`. -/
theorem ownValPlace_create_shr_loan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    HasHolePlace κ t p v hole t' p' v_sub -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    NaPool γt F -∗
      |={E}=> ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hhole Hown Hpool
  imod ownValPlace_create_shr_loan_cofinite κ hShareWf ([] : List Loan) hShareable hno hbot $$
      Hhole Hown Hpool with ⟨%ℓ, %v_sh, %v', ⟨_, %hrel, %hset⟩, #Haddr, Hout, Htok, Hpool'⟩
  imodintro
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Hout Htok Hpool'

/-- Cofinite shared-loan creation in stack slot `.alloc id` inside `LUpd1`. -/
theorem reorg_create_shr_loan_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (v_sh v' : LLBCVal),
          ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
          (ℓ ↦addr p') ∗
          locOwn (GF := GF) γf (.alloc id) pty v' ∗
          loanShrAppTok κ γt 1 ℓ t' v_sh)) := by
  iintro #Hinfo #Hhole Hown
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub $$
    Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v
    hole t' p' v_sub $$ Hhole with %hnd
  ihave Hupd := lupd_loc_acc κ γt γf (E₁ := E) (E₂ := E) (F₁ := F) (F₂ := F)
    (.alloc id) pty v
    (Q := fun v' => iprop(∃ (ℓ : Loan) (v_sh : LLBCVal),
      ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
      (ℓ ↦addr p') ∗ loanShrAppTok κ γt 1 ℓ t' v_sh)) $$ Hown [Hinfo Hhole]
  · iintro Hcell Hpool
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hv_sub, Hclose⟩
    imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ, %hnot, #Haddr⟩
    icases evalTyAppPreds_ownPlace_fork_loanMut κ t' γt p' v_sub ℓ $$ Haddr Hv_sub with
      ⟨HloanMut, Hv_sub'⟩
    imod evalTyAppPreds_share_keyed κ hShareWf t' hShareable γt p' v_sub E F hno hbot $$
        [Hv_sub' Hpool] with ⟨%v_sh, %hrel, Hshr, Hpool'⟩
    · iframe Hv_sub' Hpool
    ihave HloanShr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t' γt p' ℓ v_sh $$ HloanMut
    obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget (.loanShr ℓ v_sh)
    ihave Hcell' := Hclose $$ %(.loanShr ℓ v_sh) %v' %hset HloanShr
    ihave Htok := loanShrAppTok_of_place κ γt $$ Haddr Hshr
    imodintro
    iexists v'
    iframe Hcell' Hpool'
    iexists ℓ, v_sh
    isplitr; · ipureintro; exact ⟨hnot, hrel, hset⟩
    iframe Haddr Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v', Hown', %ℓ, %v_sh, %hmeta, #Haddr, Htok⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact hmeta
  iframe Haddr Hown' Htok

/-- Unconstrained fresh-loan variant of `reorg_create_shr_loan_cofinite`. -/
theorem reorg_create_shr_loan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (v_sh v' : LLBCVal),
          ⌜ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
          (ℓ ↦addr p') ∗
          locOwn (GF := GF) γf (.alloc id) pty v' ∗
          loanShrAppTok κ γt 1 ℓ t' v_sh)) := by
  iintro #Hinfo #Hhole Hown
  ihave Hupd := reorg_create_shr_loan_cofinite κ hShareWf γt γf ([] : List Loan)
    hShareable hno hbot (E := E) (F := F) $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%ℓ, %v_sh, %v', ⟨_, %hrel, %hset⟩, #Haddr, Hown', Htok⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Hown' Htok

/-- Root-only variant of `reorg_create_shr_loan` requiring no `alloc_info` witness. -/
theorem reorg_create_shr_loan_root (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (p : MrPlace) (v_sh : LLBCVal),
          ⌜ShareRel v v_sh⌝ ∗
          (ℓ ↦addr p) ∗
          locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ v_sh) ∗
          loanShrTok κ γt 1 ℓ pty v_sh)) := by
  iintro Hown
  ihave Hinfo_upd := lupd_loc_stack_info κ γt γf (E := E) (F := F) id pty v $$ Hown
  iapply (LUpd_bind κ γt γf) $$ Hinfo_upd
  iintro ⟨Hown', %ba, %sz, %al, %rty, _, #Hinfo⟩
  ihave Hcr := reorg_create_shr_loan κ hShareWf γt γf (E := E) (F := F)
    (hole := []) (t' := TyApp.ofPoly κ pty) (p' := stackPlace id ba) (v_sub := v)
    hShareable hno hbot $$ Hinfo [] Hown'
  · iapply HasHolePlace_nil
  iapply (LUpd_mono κ γt γf) $$ [] Hcr
  iintro ⟨%ℓ, %v_sh, %v', ⟨%hrel, %hset⟩, #Haddr, Hown'', Htok⟩
  simp only [setHole_nil, Option.some.injEq] at hset
  subst hset
  iexists ℓ, (stackPlace id ba), v_sh
  isplitr; · ipureintro; exact hrel
  rw [loanShrTok_eq_app]
  iframe Haddr Hown'' Htok

/-- Create a shared loan `.loanShr ℓ v_sh` (`ℓ ∉ L`) at `hole` inside a detached
    `loanMutAppTok κ γt ℓ_root t_root v_root`. -/
theorem loanMutAppTok_create_shr_loan_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' v_sub -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    NaPool γt F -∗
      |={E}=> ∃ (ℓ : Loan) (v_sh v_loan : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_root hole (.loanShr ℓ v_sh) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        loanMutAppTok κ γt ℓ_root t_root v_loan ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok Hpool
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  imod ownValPlace_create_shr_loan_cofinite κ hShareWf L hShareable hno hbot $$
      Hhole Hown Hpool with ⟨%ℓ, %v_sh, %v_loan, %hmeta, #Haddr, Hown', Hsub, Hpool'⟩
  imodintro
  iexists ℓ, v_sh, v_loan
  isplitr; · ipureintro; exact hmeta
  isplitr; · iexact Haddr
  isplitr [Hsub Hpool']
  · iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'
  iframe Hsub Hpool'

/-- Unconstrained fresh-loan variant creating a shared loan inside a detached `loanMutTok`. -/
theorem loanMutTok_create_shr_loan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' v_sub -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    NaPool γt F -∗
      |={E}=> ∃ (ℓ : Loan) (v_sh v_loan : LLBCVal),
        ⌜ShareRel v_sub v_sh ∧ setHole v_root hole (.loanShr ℓ v_sh) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        loanMutTok κ γt ℓ_root pty_root v_loan ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok Hpool
  simp only [loanMutTok_eq_app] at *
  imod loanMutAppTok_create_shr_loan_cofinite κ hShareWf γt ([] : List Loan)
      hShareable hno hbot $$ Hroot Hhole Htok Hpool with
    ⟨%ℓ, %v_sh, %v_loan, ⟨_, %hrel, %hset⟩, #Haddr, Htok', Hsub, Hpool'⟩
  imodintro
  iexists ℓ, v_sh, v_loan
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Htok' Hsub Hpool'

/-- Create a shared loan `.loanShr ℓ v_sh` (`ℓ ∉ L`) at `hole` in stack slot `.alloc id`
    and immediately split the resulting `loanShrAppTok` into `q₁ + q₂ = 1` (convenience wrapper
    for `&T` borrowing in `ExprValWP`). -/
theorem reorg_create_shr_loan_split_cofinite (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem) (hShareWf : SemCtxShareWf sem)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (L : List Loan) (q₁ q₂ : Qp) (hq : q₁ + q₂ = 1)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (v_sh v' : LLBCVal),
          ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
          (ℓ ↦addr p') ∗
          locOwn (GF := GF) γf (.alloc id) pty v' ∗
          loanShrAppTok κ γt q₁ ℓ t' v_sh ∗
          loanShrAppTok κ γt q₂ ℓ t' v_sh)) := by
  iintro #Hinfo #Hhole Hown
  ihave Hcr := reorg_create_shr_loan_cofinite κ hShareWf γt γf L hShareable hno hbot
    (E := E) (F := F) $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [] Hcr
  iintro ⟨%ℓ, %v_sh, %v', %hmeta, #Haddr, Hown', Htok⟩
  irevert Htok
  rw [← hq]
  iintro Htok
  icases (loanShrAppTok_split κ hSemWf γt q₁ q₂ ℓ t' v_sh).mp $$ Htok with ⟨Hq1, Hq2⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact hmeta
  iframe Haddr Hown' Hq1 Hq2

/-- Half-permission specialization (`1/2 + 1/2 = 1`) of `reorg_create_shr_loan_split_cofinite`. -/
theorem reorg_create_shr_loan_half_cofinite (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem) (hShareWf : SemCtxShareWf sem)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (v_sh v' : LLBCVal),
          ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
          (ℓ ↦addr p') ∗
          locOwn (GF := GF) γf (.alloc id) pty v' ∗
          loanShrAppTok κ γt (1 : Qp).half ℓ t' v_sh ∗
          loanShrAppTok κ γt (1 : Qp).half ℓ t' v_sh)) :=
  reorg_create_shr_loan_split_cofinite κ hSemWf hShareWf γt γf L
    (1 : Qp).half (1 : Qp).half (Qp.half_add_half 1) hShareable hno hbot

end CreateShrLoan

/-! ## Section 3: Ending Shared Loans (`Reorg-End-Shared-Loan`) -/

section EndSharedLoan

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Place-level ending of a shared loan `.loanShr ℓ snap` at `hole` inside
    `(evalTyAppPreds κ t).ownPlace γt p v` using full `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem ownValPlace_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E) :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        NaPool γt F := by
  iintro #Hhole Hown Htok Hpool
  icases HasHolePlace_getHole κ t p v hole t' p' (.loanShr ℓ snap) $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t p v hole t' p' (.loanShr ℓ snap) $$ Hhole with %hnd
  imod loanShrAppTok_unshare κ hShareWf hShareable hmask $$ [Htok Hpool] with
    ⟨%v_ret, %hrel, Hmut, Hpool'⟩
  · iframe Htok Hpool
  obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget v_ret
  ihave Hown' := ownValPlace_endSharedLoan_mut κ $$ Hhole %hset Hown Hmut
  imodintro
  iexists v_ret, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Hown' Hpool'

/-- End a shared loan `.loanShr ℓ snap` at `hole` in stack slot `.alloc id` using full
    `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem reorg_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (v_ret v' : LLBCVal),
          ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v')) := by
  iintro #Hinfo #Hhole Hown Htok
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p'
    (.loanShr ℓ snap) $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p'
    (.loanShr ℓ snap) $$ Hhole with %hnd
  ihave Hun := lupd_unshare_loanShrAppTok κ hShareWf γt γf (E := E) (F := F) hShareable hmask $$
    Htok
  iapply (LUpd_bind κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget v_ret
  ihave Hend := reorg_endSharedLoan_mut κ γt γf (E := E) (F := F) $$ Hinfo Hhole %hset Hown Hmut
  iapply (LUpd_mono κ γt γf) $$ [] Hend
  iintro Hown'
  iexists v_ret, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iexact Hown'

/-- Deep-freeze specialization of `reorg_endSharedLoan` when `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_endSharedLoan_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v' : LLBCVal,
          ⌜setHole v hole v_sh = some v'⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v')) := by
  iintro #Hinfo #Hhole Hown Htok
  ihave Hupd := reorg_endSharedLoan κ hShareWf γt γf (E := E) (F := F) hShareable hmask $$
    Hinfo Hhole Hown Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v', ⟨%hrel, %hset⟩, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hset
  iexists v'
  isplitr
  · ipureintro; exact hset
  · iexact Hown'

/-- Root-only variant of `reorg_endSharedLoan` requiring no `alloc_info` witness. -/
theorem reorg_endSharedLoan_root (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ snap) -∗
    loanShrTok κ γt 1 ℓ pty v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v_ret : LLBCVal,
          ⌜ShareRel v_ret v_sh⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v_ret)) := by
  iintro Hown Htok
  irevert Htok
  rw [loanShrTok_eq_app]
  iintro Htok
  ihave Hun := lupd_unshare_loanShrAppTok κ hShareWf γt γf (E := E) (F := F) hShareable hmask $$
    Htok
  iapply (LUpd_bind κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  ihave Hmut_upd : LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v_ret) $$ [Hown Hmut]
  · iapply (lupd_loc_update κ γt γf (.alloc id) pty (.loanShr ℓ snap) v_ret) $$ Hown
    unfold locCells
    dsimp only
    iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok_s, Hval⟩
    iunfold ownValPlace at Hval
    ihave #Haddr := evalTyAppPreds_ownPlace_loanShr_to_addr κ (TyApp.ofPoly κ pty) γt
      (stackPlace id ba) ℓ snap $$ Hval
    ihave Hret := loanMutAppTok_at_place κ γt $$ Haddr Hmut
    iexists ba, sz, al, rty
    isplitr; · ipureintro; exact hmeta
    iframe Htok_s
    unfold ownValPlace
    iexact Hret
  iapply (LUpd_mono κ γt γf) $$ [] Hmut_upd
  iintro Hown'
  iexists v_ret
  isplitr; · ipureintro; exact hrel
  iexact Hown'

/-- End a shared loan `.loanShr ℓ snap` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole v_ret = some v_root'⌝ ∗
        loanMutAppTok κ γt ℓ_root t_root v_root' ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok1 Htok2 Hpool
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok1
  imod ownValPlace_endSharedLoan κ hShareWf hShareable hmask $$ Hhole Hown Htok2 Hpool with
    ⟨%v_ret, %v_root', %hmeta, Hown', Hpool'⟩
  imodintro
  iexists v_ret, v_root'
  isplitr; · ipureintro; exact hmeta
  isplitr [Hpool']
  · iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'
  · iexact Hpool'

/-- End a shared loan `.loanShr ℓ snap` inside a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole v_ret = some v_root'⌝ ∗
        loanMutTok κ γt ℓ_root pty_root v_root' ∗
        NaPool γt F :=
  loanMutAppTok_endSharedLoan κ hShareWf γt hShareable hmask

end EndSharedLoan

/-! ## Section 4: Activating Reserved Borrows (`Reorg-Activate-Reserved`) -/

section ActivateReserved

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Two-slot reserved-borrow activation combining `loanShrAppTok_unshare` and
    `ReorgMut.reorg_activateReserved_mut`: turns `.loanShr ℓ snap` at `h₁` in `.alloc id₁`
    into `.loanMut ℓ` and activates `.borrowRes ℓ` at `h₂` in `.alloc id₂` in place into
    `.borrowMut ℓ v_ret`, consuming full `loanShrAppTok κ γt 1 ℓ (.poly inner ...) v_sh`. -/
theorem reorg_activateReserved (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ : PolyTyId} {v₁ v₁' v₂ : LLBCVal}
    {ba₁ ba₂ : Address} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {h₁ h₂ : ValHole} {t₁ : TyApp} {p₁ p₂ : MrPlace}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp κ (.poly inner tyApps cArgs trArgs))
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E) :
    alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ -∗
    alloc_info (T := T) id₂ .Stack ba₂ sz₂ al₂ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₁) (stackPlace id₁ ba₁) v₁ h₁ t₁ p₁ (.loanShr ℓ snap) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
      (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) -∗
    ⌜setHole v₁ h₁ (.loanMut ℓ) = some v₁'⌝ -∗
    locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁ -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂ -∗
    loanShrAppTok κ γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (v_ret v₂' : LLBCVal),
          ⌜ShareRel v_ret v_sh ∧ setHole v₂ h₂ (.borrowMut ℓ v_ret) = some v₂'⌝ ∗
          locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁' ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂')) := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 Hown1 Hown2 Htok
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
    (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) $$ Hh2 with %hget2
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
    (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) $$ Hh2 with %hnd2
  ihave Hun := lupd_unshare_loanShrAppTok κ hShareWf γt γf (E := E) (F := F) hShareable hmask $$
    Htok
  iapply (LUpd_bind κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  obtain ⟨v₂', hs2⟩ := setHole_some_of_getHole hnd2 hget2 (.borrowMut ℓ v_ret)
  ihave Hact := reorg_activateReserved_mut κ γt γf (E := E) (F := F) hgp $$
    Hi1 Hi2 Hh1 Hh2 %hs1 %hs2 Hown1 Hown2 Hmut
  iapply (LUpd_mono κ γt γf) $$ [] Hact
  iintro ⟨Hown1', Hown2'⟩
  iexists v_ret, v₂'
  isplitr; · ipureintro; exact ⟨hrel, hs2⟩
  iframe Hown1' Hown2'

/-- Deep-freeze specialization of `reorg_activateReserved` when `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_activateReserved_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ : PolyTyId} {v₁ v₁' v₂ : LLBCVal}
    {ba₁ ba₂ : Address} {sz₁ sz₂ : Size} {al₁ al₂ : Align}
    {h₁ h₂ : ValHole} {t₁ : TyApp} {p₁ p₂ : MrPlace}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp κ (.poly inner tyApps cArgs trArgs))
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ -∗
    alloc_info (T := T) id₂ .Stack ba₂ sz₂ al₂ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₁) (stackPlace id₁ ba₁) v₁ h₁ t₁ p₁ (.loanShr ℓ snap) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
      (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) -∗
    ⌜setHole v₁ h₁ (.loanMut ℓ) = some v₁'⌝ -∗
    locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁ -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂ -∗
    loanShrAppTok κ γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v₂' : LLBCVal,
          ⌜setHole v₂ h₂ (.borrowMut ℓ v_sh) = some v₂'⌝ ∗
          locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁' ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂')) := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 Hown1 Hown2 Htok
  ihave Hupd := reorg_activateReserved κ hShareWf γt γf (E := E) (F := F) hgp hShareable hmask $$
    Hi1 Hi2 Hh1 Hh2 %hs1 Hown1 Hown2 Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v₂', ⟨%hrel, %hs2⟩, H1, H2⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hs2
  iexists v₂'
  isplitr
  · ipureintro; exact hs2
  · iframe H1 H2

/-- Same-slot disjoint-hole reserved-borrow activation combining `loanShrAppTok_unshare` and
    `ReorgMut.reorg_activateReserved_same_from_mut`. -/
theorem reorg_activateReserved_same (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v_mid : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole_l hole_b : ValHole} {t_l : TyApp} {p_l p_b : MrPlace}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hdisj : ValHole.Disjoint hole_l hole_b)
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp κ (.poly inner tyApps cArgs trArgs))
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_l t_l p_l
      (.loanShr ℓ snap) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
      (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) -∗
    ⌜setHole v hole_l (.loanMut ℓ) = some v_mid⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanShrAppTok κ γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (v_ret v' : LLBCVal),
          ⌜ShareRel v_ret v_sh ∧ setHole v_mid hole_b (.borrowMut ℓ v_ret) = some v'⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v')) := by
  iintro #Hinfo #Hhl #Hhb %hsl Hown Htok
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
    (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) $$ Hhb with %hget_b
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
    (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) $$ Hhb with %hnd_b
  have hget_mid : getHole v_mid hole_b = some (.borrowRes ℓ) :=
    (getHole_setHole_disjoint hdisj hsl).trans hget_b
  ihave Hun := lupd_unshare_loanShrAppTok κ hShareWf γt γf (E := E) (F := F) hShareable hmask $$
    Htok
  iapply (LUpd_bind κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  obtain ⟨v', hsb⟩ := setHole_some_of_getHole hnd_b hget_mid (.borrowMut ℓ v_ret)
  ihave Hact := reorg_activateReserved_same_from_mut κ γt γf (E := E) (F := F) hdisj hgp $$
    Hinfo Hhl Hhb %hsl %hsb Hown Hmut
  iapply (LUpd_mono κ γt γf) $$ [] Hact
  iintro Hown'
  iexists v_ret, v'
  isplitr; · ipureintro; exact ⟨hrel, hsb⟩
  iexact Hown'

/-- Deep-freeze specialization of `reorg_activateReserved_same` when `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_activateReserved_same_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v_mid : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole_l hole_b : ValHole} {t_l : TyApp} {p_l p_b : MrPlace}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hdisj : ValHole.Disjoint hole_l hole_b)
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp κ (.poly inner tyApps cArgs trArgs))
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_l t_l p_l
      (.loanShr ℓ snap) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
      (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) -∗
    ⌜setHole v hole_l (.loanMut ℓ) = some v_mid⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanShrAppTok κ γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v' : LLBCVal,
          ⌜setHole v_mid hole_b (.borrowMut ℓ v_sh) = some v'⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v')) := by
  iintro #Hinfo #Hhl #Hhb %hsl Hown Htok
  ihave Hupd := reorg_activateReserved_same κ hShareWf γt γf (E := E) (F := F)
    hdisj hgp hShareable hmask $$ Hinfo Hhl Hhb %hsl Hown Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v', ⟨%hrel, %hsb⟩, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hsb
  iexists v'
  isplitr
  · ipureintro; exact hsb
  · iexact Hown'

/-- Activate `.borrowRes ℓ` in place into `.borrowMut ℓ v_ret` inside a detached
    `loanMutAppTok`, unsharing full `loanShrAppTok κ γt 1 ℓ (.poly inner ...) v_sh`. -/
theorem loanMutAppTok_activateReserved (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p_b : MrPlace} {ℓ : Loan}
    {v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp κ (.poly inner tyApps cArgs trArgs)) {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole (.poly id_ref tyApps cArgs trArgs) p_b
      (.borrowRes ℓ) -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    loanShrAppTok κ γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole (.borrowMut ℓ v_ret) = some v_root'⌝ ∗
        loanMutAppTok κ γt ℓ_root t_root v_root' ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok1 Htok2 Hpool
  icases HasHolePlace_getHole κ t_root p_root v_root hole (.poly id_ref tyApps cArgs trArgs) p_b
    (.borrowRes ℓ) $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t_root p_root v_root hole
    (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) $$ Hhole with %hnd
  imod loanShrAppTok_unshare κ hShareWf hShareable hmask $$ [Htok2 Hpool] with
    ⟨%v_ret, %hrel, Hmut, Hpool'⟩
  · iframe Htok2 Hpool
  obtain ⟨v_root', hset⟩ := setHole_some_of_getHole hnd hget (.borrowMut ℓ v_ret)
  ihave Htok1' := loanMutAppTok_activateReserved_borrow κ γt hgp $$
    Hroot Hhole %hset Htok1 Hmut
  imodintro
  iexists v_ret, v_root'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Htok1' Hpool'

/-- Activate `.borrowRes ℓ` in place into `.borrowMut ℓ v_ret` inside a detached
    polymorphic `loanMutTok`. -/
theorem loanMutTok_activateReserved (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p_b : MrPlace} {ℓ : Loan}
    {v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp κ (.poly inner tyApps cArgs trArgs)) {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole (.poly id_ref tyApps cArgs trArgs) p_b
      (.borrowRes ℓ) -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    loanShrAppTok κ γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole (.borrowMut ℓ v_ret) = some v_root'⌝ ∗
        loanMutTok κ γt ℓ_root pty_root v_root' ∗
        NaPool γt F :=
  loanMutAppTok_activateReserved κ hShareWf γt hgp hShareable hmask

end ActivateReserved

/-! ## Section 5: Fractional Shared Sub-borrowing (`reorg_subborrow_shr_frac_cofinite`) -/

section SubborrowShrFrac

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Cofinite fractional shared sub-borrow splitting `(q₁ + q₂)` at `ℓ` into `q₁` at `ℓ` and
    `q₂` sub-borrowed at fresh `ℓ' ∉ L`, automatically discharging `Fractional` via
    `evalTyAppPreds_shrPlace_fractional`. -/
theorem reorg_subborrow_shr_frac_cofinite (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q₁ q₂ : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt (q₁ + q₂) ℓ t v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
          loanShrAppTok κ γt q₁ ℓ t v ∗
          loanShrAppTok κ γt q₂ ℓ' t' v')) :=
  reorg_subborrow_shr_split_cofinite κ γt γf L
    (evalTyAppPreds_shrPlace_fractional hSemWf κ t γt p v)

/-- Half-permission specialization (`q.half + q.half = q`) of `reorg_subborrow_shr_frac_cofinite`. -/
theorem reorg_subborrow_shr_half_cofinite (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q : Qp} {ℓ : Loan} {p : MrPlace} {t : TyApp} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ t p v hole t' p' v' -∗
    loanShrAppTok κ γt q ℓ t v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
          loanShrAppTok κ γt q.half ℓ t v ∗
          loanShrAppTok κ γt q.half ℓ' t' v')) := by
  have h := reorg_subborrow_shr_frac_cofinite κ hSemWf γt γf (E := E) (F := F)
    (q₁ := q.half) (q₂ := q.half) (ℓ := ℓ) (p := p) (t := t) (v := v)
    (hole := hole) (t' := t') (p' := p') (v' := v') L
  rw [Qp.half_add_half] at h
  exact h

end SubborrowShrFrac

end LLBC
