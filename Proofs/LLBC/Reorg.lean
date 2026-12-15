/-
  Shared & Two-Phase LLBC Reorganization Rules (`LLBC/Reorg.lean`).

  Implements Part 2 of Wave 2 (`Reorg`), building on `LLBC/ReorgMut.lean`,
  `LLBC/ValShare.lean`, and `LLBC/ValShareSteps.lean`:
  - Section 1: Loan Token Share/Unshare, Fractional Splitting & Ghost Updates
  - Section 2: Creating Shared Loans (`Reorg-Create-Shr-Loan`)
  - Section 3: Ending Shared Loans (`Reorg-End-Shared-Loan`)
  - Section 4: Activating Reserved Borrows (`Reorg-Activate-Reserved`)
  - Section 5: Fractional Shared Sub-borrowing (`reorg_subborrow_shr_frac_cofinite`)
-/
import Proofs.LLBC.ReorgMut
import Proofs.LLBC.ValShare
-- Re-exported for downstream callers (e.g. `ExprValWP.lean`).
import Proofs.LLBC.ValShareSteps

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst


section StepFupdNHelpers

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]

private theorem fupd_step_fupdN_fupd {E : CoPset} {m : Nat} {P : IProp GF} :
    (|={E}=> |={E}[∅]▷=>^[m] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[m] |={E}=> P := by
  cases m with
  | zero => exact BIFUpdate.trans
  | succ m' => exact BIFUpdate.trans

private theorem step_fupdN_fupd_zero_elim {E : CoPset} {P : IProp GF} :
    (|={E}[∅]▷=>^[0] |={E}=> P) ⊢@{IProp GF} |={E}=> P := by
  dsimp only [step_fupdN]
  exact BIBase.Entails.rfl

private theorem step_fupdN_fupd_mono {E : CoPset} {n : Nat} {P Q : IProp GF}
    (h : P ⊢@{IProp GF} Q) :
    (|={E}[∅]▷=>^[n] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q :=
  step_fupdN_mono (BIFUpdate.mono h)

private theorem step_fupdN_fupd_mono_fupd {E : CoPset} {n : Nat} {P Q : IProp GF}
    (h : P ⊢@{IProp GF} |={E}=> Q) :
    (|={E}[∅]▷=>^[n] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q := by
  refine step_fupdN_mono ?_
  iintro HP
  imod HP
  iapply h $$ HP

private theorem step_fupdN_fupd_frame_l {E : CoPset} {n : Nat} {R P : IProp GF} :
    R ∗ (|={E}[∅]▷=>^[n] |={E}=> P) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> (R ∗ P) :=
  step_fupdN_frame_left.trans (step_fupdN_mono fupd_frame_left)

end StepFupdNHelpers

section LUpdStepsHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem lupd_loc_acc_steps (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E : CoPset} {n : Nat} {F₁ F₂ : CoPset} (loc : RtLoc) (pty : PolyTyId) (v : LLBCVal)
    {Q : LLBCVal → IProp GF} :
    ⊢@{IProp GF} locOwn (GF := GF) γf loc pty v -∗
      (locCells κ γt loc ⟨pty, v⟩ -∗ NaPool γt F₁ -∗
        |={E}[∅]▷=>^[n] |={E}=> ∃ v' : LLBCVal, locCells κ γt loc ⟨pty, v'⟩ ∗ NaPool γt F₂ ∗ Q v') -∗
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
        ∃ v' : LLBCVal, locOwn (GF := GF) γf loc pty v' ∗ Q v') := by
  iintro Hown Hbody Hframe Hpool
  iapply fupd_step_fupdN_fupd
  imod LLBCFrame.loc_acc κ γt γf loc pty v $$ Hown Hframe with ⟨Hcell, Hclose⟩
  imodintro
  ihave Hsteps := Hbody $$ Hcell Hpool
  have hpost :
      (∀ v' : LLBCVal, locCells κ γt loc ⟨pty, v'⟩ ==∗
        LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf loc pty v') ∗
      (∃ v' : LLBCVal, locCells κ γt loc ⟨pty, v'⟩ ∗ NaPool γt F₂ ∗ Q v') ⊢@{IProp GF}
      |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
        ∃ v' : LLBCVal, locOwn (GF := GF) γf loc pty v' ∗ Q v') := by
    iintro ⟨Hclose, %v', Hcell', Hpool', HQ⟩
    imod Hclose $$ Hcell' with ⟨Hframe', Hown'⟩
    imodintro
    iframe Hframe' Hpool'
    iexists v'
    iframe Hown' HQ
  iapply (step_fupdN_fupd_mono_fupd hpost)
  iapply step_fupdN_fupd_frame_l
  iframe Hclose Hsteps

private theorem lupd_bind_steps_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E : CoPset} {n : Nat} {F₁ F₂ F₃ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} LUpd κ γt γf E E F₁ F₂ P -∗
      (P -∗ LLBCFrame κ γt γf -∗ NaPool γt F₂ -∗
        |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Q)) -∗
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Q) := by
  unfold LUpd
  iintro H1 H2 Hframe Hpool
  iapply fupd_step_fupdN_fupd
  imod H1 $$ Hframe Hpool with ⟨Hframe', Hpool', HP⟩
  imodintro
  iapply H2 $$ HP Hframe' Hpool'

private theorem lupd_bind_steps_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E : CoPset} {n : Nat} {F₁ F₂ F₃ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF}
      (LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ P)) -∗
      (P -∗ LUpd κ γt γf E E F₂ F₃ Q) -∗
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Q) := by
  unfold LUpd
  iintro H1 H2 Hframe Hpool
  ihave Hsteps := H1 $$ Hframe Hpool
  have hpost :
      (P -∗ LLBCFrame κ γt γf -∗ NaPool γt F₂ -∗ |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Q)) ∗
      (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ P) ⊢@{IProp GF}
      |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Q) := by
    iintro ⟨H2, Hframe', Hpool', HP⟩
    iapply H2 $$ HP Hframe' Hpool'
  iapply (step_fupdN_fupd_mono_fupd hpost)
  iapply step_fupdN_fupd_frame_l
  iframe H2 Hsteps

private theorem lupd_steps_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E : CoPset} {n : Nat} {F₁ F₂ : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗
      (LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ P)) -∗
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Q) := by
  iintro Hpq Hsteps Hframe Hpool
  ihave H1 := Hsteps $$ Hframe Hpool
  have hpost :
      (P -∗ Q) ∗ (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ P) ⊢@{IProp GF}
      (LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Q) := by
    iintro ⟨Hpq, Hframe', Hpool', HP⟩
    iframe Hframe' Hpool'
    iapply Hpq $$ HP
  iapply (step_fupdN_fupd_mono hpost)
  iapply step_fupdN_fupd_frame_l
  iframe Hpq H1

private theorem lupd1_of_steps_zero (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {n : Nat} {P : IProp GF} (hz : n = 0) :
    (LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[n] |={E}=> (LLBCFrame κ γt γf ∗ NaPool γt F ∗ P)) ⊢@{IProp GF}
      LUpd1 κ γt γf E F P := by
  subst hz
  unfold LUpd1 LUpd
  iintro h Hframe Hpool
  iapply (step_fupdN_fupd_zero_elim (E := E))
  iapply h $$ Hframe Hpool

end LUpdStepsHelpers

/-! ## Section 1: Loan Token Share/Unshare, Fractional Splitting & Ghost Updates -/

section LoanTokenShareUnshare

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Share a detached mutable loan token `loanMutAppTok κ γt ℓ t v` into a full shared
    loan token `loanShrAppTok κ γt 1 ℓ t v_sh` with `ShareRel v v_sh` (step-indexed). -/
theorem loanMutAppTok_share_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    loanMutAppTok κ γt ℓ t v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareStepsApp κ t v 64] |={E}=>
        ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F := by
  unfold loanMutAppTok
  iintro ⟨⟨%p, #Hp, Hown⟩, Hpool⟩
  ihave Hsteps := evalTyAppPreds_share_keyed κ hShareWf t hShareable γt p v E F hno hbot $$
    [Hown Hpool]
  · iframe Hown Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := shareStepsApp κ t v 64)
    (P := iprop((ℓ ↦addr p) ∗
      ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ (evalTyAppPreds κ t).shrPlace γt 1 p v_sh ∗ NaPool γt F)))
  · iintro ⟨#Hp', %v_sh, %hrel, Hshr, Hpool'⟩
    iexists v_sh
    isplitr; · ipureintro; exact hrel
    isplitr [Hpool']
    · iapply loanShrAppTok_of_place κ γt $$ Hp' Hshr
    · iexact Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Hp Hsteps

/-- Share a detached mutable loan token `loanMutAppTok κ γt ℓ t v` into a full shared
    loan token `loanShrAppTok κ γt 1 ℓ t v_sh` with `ShareRel v v_sh`. -/
theorem loanMutAppTok_share (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hz : shareStepsApp κ t v 64 = 0) :
    loanMutAppTok κ γt ℓ t v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F := by
  have h := loanMutAppTok_share_steps κ hShareWf hShareable hno hbot (γt := γt) (ℓ := ℓ) (E := E)
    (F := F)
  rw [hz] at h
  exact h.trans step_fupdN_fupd_zero_elim

/-- Share a detached polymorphic mutable loan token `loanMutTok κ γt ℓ pty v` into
    `loanShrTok κ γt 1 ℓ pty v_sh` (step-indexed). -/
theorem loanMutTok_share_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    loanMutTok κ γt ℓ pty v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareStepsPoly κ pty v] |={E}=>
        ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F :=
  loanMutAppTok_share_steps κ hShareWf hShareable hno hbot

/-- Share a detached polymorphic mutable loan token `loanMutTok κ γt ℓ pty v` into
    `loanShrTok κ γt 1 ℓ pty v_sh`. -/
theorem loanMutTok_share (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hz : shareStepsPoly κ pty v = 0) :
    loanMutTok κ γt ℓ pty v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F :=
  loanMutAppTok_share κ hShareWf hShareable hno hbot hz

/-- Unshare a full shared loan token `loanShrAppTok κ γt 1 ℓ t v_sh` into a mutable loan
    token `loanMutAppTok κ γt ℓ t v` with `ShareRel v v_sh` (step-indexed). -/
theorem loanShrAppTok_unshare_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E) :
    loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsApp κ t v_sh 64] |={E}=>
        ∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v ∗ NaPool γt F := by
  unfold loanShrAppTok
  iintro ⟨⟨%p, #Hp, Hshr⟩, Hpool⟩
  ihave Hsteps := evalTyAppPreds_unshare_keyed κ hShareWf t hShareable γt p v_sh E F hmask $$
    [Hshr Hpool]
  · iframe Hshr Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := unshareStepsApp κ t v_sh 64)
    (P := iprop((ℓ ↦addr p) ∗
      ∃ v, ⌜ShareRel v v_sh⌝ ∗ (evalTyAppPreds κ t).ownPlace γt p v ∗ NaPool γt F)))
  · iintro ⟨#Hp', %v, %hrel, Hown, Hpool'⟩
    iexists v
    isplitr; · ipureintro; exact hrel
    isplitr [Hpool']
    · iapply loanMutAppTok_of_place κ γt $$ Hp' Hown
    · iexact Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Hp Hsteps

/-- Unshare a full shared loan token `loanShrAppTok κ γt 1 ℓ t v_sh` into a mutable loan
    token `loanMutAppTok κ γt ℓ t v` with `ShareRel v v_sh`. -/
theorem loanShrAppTok_unshare (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ t v_sh 64 = 0) :
    loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v ∗ NaPool γt F := by
  have h := loanShrAppTok_unshare_steps κ hShareWf hShareable hmask (γt := γt) (ℓ := ℓ) (F := F)
  rw [hz] at h
  exact h.trans step_fupdN_fupd_zero_elim

/-- Deep-freeze specialization of `loanShrAppTok_unshare_steps` when `v_sh.isDeepFreezeVal = true`,
    recovering `loanMutAppTok κ γt ℓ t v_sh` directly. -/
theorem loanShrAppTok_unshare_deepFreeze_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsApp κ t v_sh 64] |={E}=>
        loanMutAppTok κ γt ℓ t v_sh ∗ NaPool γt F := by
  iintro H
  ihave Hsteps := loanShrAppTok_unshare_steps κ hShareWf hShareable hmask $$ H
  have hpost :
      (∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v ∗ NaPool γt F) ⊢@{IProp GF}
      (loanMutAppTok κ γt ℓ t v_sh ∗ NaPool γt F) := by
    iintro ⟨%v, %hrel, Hmut, Hpool⟩
    rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf]
    iframe Hmut Hpool
  iapply (step_fupdN_fupd_mono hpost)
  iexact Hsteps

/-- Deep-freeze specialization of `loanShrAppTok_unshare` when `v_sh.isDeepFreezeVal = true`,
    recovering `loanMutAppTok κ γt ℓ t v_sh` directly. -/
theorem loanShrAppTok_unshare_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsApp κ t v_sh 64 = 0) :
    loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> loanMutAppTok κ γt ℓ t v_sh ∗ NaPool γt F := by
  have h := loanShrAppTok_unshare_deepFreeze_steps κ hShareWf hShareable hmask hdf
    (γt := γt) (ℓ := ℓ) (F := F)
  rw [hz] at h
  exact h.trans step_fupdN_fupd_zero_elim

/-- Unshare a full polymorphic shared loan token `loanShrTok κ γt 1 ℓ pty v_sh` into
    `loanMutTok κ γt ℓ pty v` (step-indexed). -/
theorem loanShrTok_unshare_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E) :
    loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsPoly κ pty v_sh] |={E}=>
        ∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutTok κ γt ℓ pty v ∗ NaPool γt F :=
  loanShrAppTok_unshare_steps κ hShareWf hShareable hmask

/-- Unshare a full polymorphic shared loan token `loanShrTok κ γt 1 ℓ pty v_sh` into
    `loanMutTok κ γt ℓ pty v`. -/
theorem loanShrTok_unshare (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hz : unshareStepsPoly κ pty v_sh = 0) :
    loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutTok κ γt ℓ pty v ∗ NaPool γt F :=
  loanShrAppTok_unshare κ hShareWf hShareable hmask hz

/-- Deep-freeze specialization of `loanShrTok_unshare_steps`. -/
theorem loanShrTok_unshare_deepFreeze_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsPoly κ pty v_sh] |={E}=>
        loanMutTok κ γt ℓ pty v_sh ∗ NaPool γt F :=
  loanShrAppTok_unshare_deepFreeze_steps κ hShareWf hShareable hmask hdf

/-- Deep-freeze specialization of `loanShrTok_unshare`. -/
theorem loanShrTok_unshare_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {ℓ : Loan} {pty : PolyTyId} {v_sh : LLBCVal} {E F : CoPset}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsPoly κ pty v_sh = 0) :
    loanShrTok κ γt 1 ℓ pty v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> loanMutTok κ γt ℓ pty v_sh ∗ NaPool γt F :=
  loanShrAppTok_unshare_deepFreeze κ hShareWf hShareable hmask hdf hz

/-- Step-indexed lift of `loanShrAppTok_unshare_steps` over `LLBCFrame` and `NaPool`. -/
theorem lupd_unshare_loanShrAppTok_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E) :
    loanShrAppTok κ γt 1 ℓ t v_sh -∗
      LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ t v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v) := by
  iintro Htok Hframe Hpool
  ihave Hsteps := loanShrAppTok_unshare_steps κ hShareWf hShareable hmask $$ [Htok Hpool]
  · iframe Htok Hpool
  have hpost :
      LLBCFrame κ γt γf ∗
      (∃ v, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v ∗ NaPool γt F) ⊢@{IProp GF}
      (LLBCFrame κ γt γf ∗ NaPool γt F ∗
        ∃ v : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v) := by
    iintro ⟨Hframe', %v, %hrel, Hmut, Hpool'⟩
    iframe Hframe' Hpool'
    iexists v
    isplitr; · ipureintro; exact hrel
    iexact Hmut
  iapply (step_fupdN_fupd_mono hpost)
  iapply step_fupdN_fupd_frame_l
  iframe Hframe Hsteps

/-- Lift `loanShrAppTok_unshare` into `LUpd1`. -/
theorem lupd_unshare_loanShrAppTok (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {ℓ : Loan} {t : TyApp} {v_sh : LLBCVal}
    (hShareable : ShareableApp κ t)
    (hmask : unshareMaskApp κ hShareWf t v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ t v_sh 64 = 0) :
    loanShrAppTok κ γt 1 ℓ t v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanMutAppTok κ γt ℓ t v)) := by
  iintro Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply lupd_unshare_loanShrAppTok_steps κ hShareWf γt γf hShareable hmask $$
    Htok Hframe Hpool

/-- Step-indexed lift of `loanMutAppTok_share_steps` over `LLBCFrame` and `NaPool`. -/
theorem lupd_share_loanMutAppTok_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {ℓ : Loan} {t : TyApp} {v : LLBCVal}
    (hShareable : ShareableApp κ t)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    loanMutAppTok κ γt ℓ t v -∗
      LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t v 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v_sh : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh) := by
  iintro Htok Hframe Hpool
  ihave Hsteps := loanMutAppTok_share_steps κ hShareWf hShareable hno hbot $$ [Htok Hpool]
  · iframe Htok Hpool
  have hpost :
      LLBCFrame κ γt γf ∗
      (∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh ∗ NaPool γt F) ⊢@{IProp GF}
      (LLBCFrame κ γt γf ∗ NaPool γt F ∗
        ∃ v_sh : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh) := by
    iintro ⟨Hframe', %v_sh, %hrel, Hshr, Hpool'⟩
    iframe Hframe' Hpool'
    iexists v_sh
    isplitr; · ipureintro; exact hrel
    iexact Hshr
  iapply (step_fupdN_fupd_mono hpost)
  iapply step_fupdN_fupd_frame_l
  iframe Hframe Hsteps

/-- Lift `loanMutAppTok_share` into `LUpd1`. -/
theorem lupd_share_loanMutAppTok (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {ℓ : Loan} {t : TyApp} {v : LLBCVal}
    (hShareable : ShareableApp κ t)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hz : shareStepsApp κ t v 64 = 0) :
    loanMutAppTok κ γt ℓ t v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v_sh : LLBCVal, ⌜ShareRel v v_sh⌝ ∗ loanShrAppTok κ γt 1 ℓ t v_sh)) := by
  iintro Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply lupd_share_loanMutAppTok_steps κ hShareWf γt γf hShareable hno hbot $$
    Htok Hframe Hpool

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

private theorem evalOwnPlacePoly_loanMut_to_loanShr (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (γt : LLBCThreadId) (p : MrPlace)
    (ℓ : Loan) (snap : LLBCVal) :
    evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanMut ℓ) 64 ⊢@{IProp GF}
      evalOwnPlacePoly κ (evalTyAppPreds κ) nst id tyApps cArgs trArgs γt p (.loanShr ℓ snap) 64 := by
  unfold evalOwnPlacePoly
  cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 <;>
  cases TyApp.resolveList? T pc κ tyApps true 64 <;>
  cases TyApp.resolveTraitArgs? T pc κ trArgs <;>
  cases getPolyTy? pc.bundle id <;>
  exact BIBase.Entails.rfl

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
  | polyNoTrees id tyApps cArgs trArgs =>
    rw [evalOwnPlace_polyNoTrees, evalOwnPlace_polyNoTrees]
    exact evalOwnPlacePoly_loanMut_to_loanShr κ false id tyApps cArgs trArgs γt p ℓ snap
  | poly id tyApps cArgs trArgs =>
    rw [evalOwnPlace_poly, evalOwnPlace_poly]
    exact evalOwnPlacePoly_loanMut_to_loanShr κ true id tyApps cArgs trArgs γt p ℓ snap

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

/-- Convert a mutable loan `.loanMut ℓ` at `hole` into a shared loan `.loanShr ℓ snap` in 0 steps. -/
theorem ownValPlace_loanMut_to_loanShr (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v v' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    HasHolePlace κ t p v hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v hole (.loanShr ℓ snap) = some v'⌝ -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t).ownPlace γt p v' := by
  iintro #Hhole %hset Hown
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hmut, Hclose⟩
  ihave Hshr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t' γt p' ℓ snap $$ Hmut
  iapply Hclose $$ %(.loanShr ℓ snap) %v' %hset Hshr

/-- Step-indexed cofinite shared-loan creation at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`,
    allocating fresh `ℓ ∉ L` with `(ℓ ↦addr p')`, sharing `v_sub` into `v_sh`, replacing the
    hole with `.loanShr ℓ v_sh`, and emitting `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem ownValPlace_create_shr_loan_cofinite_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    HasHolePlace κ t p v hole t' p' v_sub -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=> ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hhole Hown Hpool
  icases HasHolePlace_getHole κ t p v hole t' p' v_sub $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t p v hole t' p' v_sub $$ Hhole with %hnd
  icases ownValPlace_hole_acc κ $$ Hhole Hown with ⟨Hv_sub, Hclose⟩
  iapply fupd_step_fupdN_fupd
  imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ, %hnot, #Haddr⟩
  imodintro
  icases evalTyAppPreds_ownPlace_fork_loanMut κ t' γt p' v_sub ℓ $$ Haddr Hv_sub with
    ⟨HloanMut, Hv_sub'⟩
  ihave Hsteps := evalTyAppPreds_share_keyed κ hShareWf t' hShareable γt p' v_sub E F hno hbot $$
    [Hv_sub' Hpool]
  · iframe Hv_sub' Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := shareStepsApp κ t' v_sub 64)
    (P := iprop(((ℓ ↦addr p') ∗ (evalTyAppPreds κ t').ownPlace γt p' (.loanMut ℓ) ∗
      (∀ (u v' : LLBCVal), ⌜setHole v hole u = some v'⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗ (evalTyAppPreds κ t).ownPlace γt p v')) ∗
      ∃ v_sh, ⌜ShareRel v_sub v_sh⌝ ∗ (evalTyAppPreds κ t').shrPlace γt 1 p' v_sh ∗ NaPool γt F)))
  · iintro ⟨⟨#Haddr', HloanMut', Hclose'⟩, %v_sh, %hrel, Hshr, Hpool'⟩
    ihave HloanShr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t' γt p' ℓ v_sh $$ HloanMut'
    obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget (.loanShr ℓ v_sh)
    iexists ℓ, v_sh, v'
    isplitr; · ipureintro; exact ⟨hnot, hrel, hset⟩
    isplitr; · iexact Haddr'
    isplitl [Hclose' HloanShr]
    · iapply Hclose' $$ %(.loanShr ℓ v_sh) %v' %hset HloanShr
    isplitl [Hshr]
    · iapply loanShrAppTok_of_place κ γt $$ Haddr' Hshr
    · iexact Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Haddr HloanMut Hclose Hsteps

/-- Cofinite shared-loan creation at `hole` inside `(evalTyAppPreds κ t).ownPlace γt p v`,
    allocating fresh `ℓ ∉ L` with `(ℓ ↦addr p')`, sharing `v_sub` into `v_sh`, replacing the
    hole with `.loanShr ℓ v_sh`, and emitting `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem ownValPlace_create_shr_loan_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset}
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
  ihave H := ownValPlace_create_shr_loan_cofinite_steps κ hShareWf L hShareable hno hbot
    (E := E) (F := F) $$ Hhole Hown Hpool
  irevert H
  rw [hz]
  iapply (step_fupdN_fupd_zero_elim (E := E))

/-- Step-indexed unconstrained fresh-loan variant of `ownValPlace_create_shr_loan_cofinite_steps`. -/
theorem ownValPlace_create_shr_loan_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    HasHolePlace κ t p v hole t' p' v_sub -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=> ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
        ⌜ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hhole Hown Hpool
  ihave Hsteps := ownValPlace_create_shr_loan_cofinite_steps κ hShareWf ([] : List Loan)
    hShareable hno hbot (E := E) (F := F) $$ Hhole Hown Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := shareStepsApp κ t' v_sub 64)
    (P := iprop(∃ (ℓ : Loan) (v_sh v' : LLBCVal),
      ⌜ℓ ∉ ([] : List Loan) ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
      (ℓ ↦addr p') ∗ (evalTyAppPreds κ t).ownPlace γt p v' ∗
      loanShrAppTok κ γt 1 ℓ t' v_sh ∗ NaPool γt F)))
  · iintro ⟨%ℓ, %v_sh, %v', ⟨_, %hrel, %hset⟩, #Haddr, Hout, Htok, Hpool'⟩
    iexists ℓ, v_sh, v'
    isplitr; · ipureintro; exact ⟨hrel, hset⟩
    iframe Haddr Hout Htok Hpool'
  iexact Hsteps

/-- Unconstrained fresh-loan variant of `ownValPlace_create_shr_loan_cofinite`. -/
theorem ownValPlace_create_shr_loan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset}
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
  imod ownValPlace_create_shr_loan_cofinite κ hShareWf ([] : List Loan) hShareable hno hbot hz $$
      Hhole Hown Hpool with ⟨%ℓ, %v_sh, %v', ⟨_, %hrel, %hset⟩, #Haddr, Hout, Htok, Hpool'⟩
  imodintro
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Hout Htok Hpool'

/-- Step-indexed cofinite shared-loan creation in stack slot `.alloc id`. -/
theorem reorg_create_shr_loan_cofinite_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
            (ℓ ↦addr p') ∗
            locOwn (GF := GF) γf (.alloc id) pty v' ∗
            loanShrAppTok κ γt 1 ℓ t' v_sh) := by
  iintro #Hinfo #Hhole Hown
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub $$
    Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v
    hole t' p' v_sub $$ Hhole with %hnd
  ihave Hupd := lupd_loc_acc_steps κ γt γf (E := E) (n := shareStepsApp κ t' v_sub 64)
    (F₁ := F) (F₂ := F) (.alloc id) pty v
    (Q := fun v' => iprop(∃ (ℓ : Loan) (v_sh : LLBCVal),
      ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
      (ℓ ↦addr p') ∗ loanShrAppTok κ γt 1 ℓ t' v_sh)) $$ Hown [Hinfo Hhole]
  · iintro Hcell Hpool
    icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hv_sub, Hclose⟩
    iapply fupd_step_fupdN_fupd
    imod loanAddrTok_alloc_cofinite (GF := GF) L p' with ⟨%ℓ, %hnot, #Haddr⟩
    imodintro
    icases evalTyAppPreds_ownPlace_fork_loanMut κ t' γt p' v_sub ℓ $$ Haddr Hv_sub with
      ⟨HloanMut, Hv_sub'⟩
    ihave Hsteps := evalTyAppPreds_share_keyed κ hShareWf t' hShareable γt p' v_sub E F hno hbot $$
      [Hv_sub' Hpool]
    · iframe Hv_sub' Hpool
    iapply (step_fupdN_fupd_mono (E := E) (n := shareStepsApp κ t' v_sub 64)
      (P := iprop(((ℓ ↦addr p') ∗ (evalTyAppPreds κ t').ownPlace γt p' (.loanMut ℓ) ∗
        (∀ (u v' : LLBCVal), ⌜setHole v hole u = some v'⌝ -∗
          (evalTyAppPreds κ t').ownPlace γt p' u -∗ locCells κ γt (.alloc id) ⟨pty, v'⟩)) ∗
        ∃ v_sh, ⌜ShareRel v_sub v_sh⌝ ∗ (evalTyAppPreds κ t').shrPlace γt 1 p' v_sh ∗ NaPool γt F)))
    · iintro ⟨⟨#Haddr', HloanMut', Hclose'⟩, %v_sh, %hrel, Hshr, Hpool'⟩
      ihave HloanShr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t' γt p' ℓ v_sh $$ HloanMut'
      obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget (.loanShr ℓ v_sh)
      ihave Hcell' := Hclose' $$ %(.loanShr ℓ v_sh) %v' %hset HloanShr
      ihave Htok := loanShrAppTok_of_place κ γt $$ Haddr' Hshr
      iexists v'
      iframe Hcell' Hpool'
      iexists ℓ, v_sh
      isplitr; · ipureintro; exact ⟨hnot, hrel, hset⟩
      iframe Haddr' Htok
    iapply step_fupdN_fupd_frame_l
    iframe Haddr HloanMut Hclose Hsteps
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v', Hown', %ℓ, %v_sh, %hmeta, #Haddr, Htok⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact hmeta
  iframe Haddr Hown' Htok

/-- Cofinite shared-loan creation in stack slot `.alloc id` inside `LUpd1`. -/
theorem reorg_create_shr_loan_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true)
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_create_shr_loan_cofinite_steps κ hShareWf γt γf L hShareable hno hbot $$
    Hinfo Hhole Hown Hframe Hpool

/-- Step-indexed unconstrained fresh-loan variant of `reorg_create_shr_loan_cofinite_steps`. -/
theorem reorg_create_shr_loan_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' v_sub -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
            (ℓ ↦addr p') ∗
            locOwn (GF := GF) γf (.alloc id) pty v' ∗
            loanShrAppTok κ γt 1 ℓ t' v_sh) := by
  iintro #Hinfo #Hhole Hown
  ihave Hupd := reorg_create_shr_loan_cofinite_steps κ hShareWf γt γf ([] : List Loan)
    hShareable hno hbot (E := E) (F := F) $$ Hinfo Hhole Hown
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%ℓ, %v_sh, %v', ⟨_, %hrel, %hset⟩, #Haddr, Hown', Htok⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Hown' Htok

/-- Unconstrained fresh-loan variant of `reorg_create_shr_loan_cofinite`. -/
theorem reorg_create_shr_loan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true)
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
    hShareable hno hbot hz (E := E) (F := F) $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%ℓ, %v_sh, %v', ⟨_, %hrel, %hset⟩, #Haddr, Hown', Htok⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Hown' Htok

/-- Step-indexed cofinite root-only variant of `reorg_create_shr_loan_cofinite_steps`
    requiring no `alloc_info` witness. -/
theorem reorg_create_shr_loan_root_cofinite_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal} (L : List Loan)
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsPoly κ pty v] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (ℓ : Loan) (p : MrPlace) (v_sh : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v v_sh⌝ ∗
            (ℓ ↦addr p) ∗
            locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ v_sh) ∗
            loanShrTok κ γt 1 ℓ pty v_sh) := by
  iintro Hown
  ihave Hinfo_upd := lupd_loc_stack_info κ γt γf (E := E) (F := F) id pty v $$ Hown
  iapply (lupd_bind_steps_l κ γt γf) $$ Hinfo_upd
  iintro ⟨Hown', %ba, %sz, %al, %rty, _, #Hinfo⟩
  ihave Hcr := reorg_create_shr_loan_cofinite_steps κ hShareWf γt γf L (E := E) (F := F)
    (hole := []) (t' := TyApp.ofPoly κ pty) (p' := stackPlace id ba) (v_sub := v)
    hShareable hno hbot $$ Hinfo [] Hown'
  · iapply HasHolePlace_nil
  unfold shareStepsPoly
  iapply (lupd_steps_mono κ γt γf) $$ [] Hcr
  iintro ⟨%ℓ, %v_sh, %v', ⟨%hnot, %hrel, %hset⟩, #Haddr, Hown'', Htok⟩
  simp only [setHole_nil, Option.some.injEq] at hset
  subst hset
  iexists ℓ, (stackPlace id ba), v_sh
  isplitr; · ipureintro; exact ⟨hnot, hrel⟩
  rw [loanShrTok_eq_app]
  iframe Haddr Hown'' Htok

/-- Cofinite root-only variant of `reorg_create_shr_loan_cofinite` requiring no `alloc_info`
    witness. -/
theorem reorg_create_shr_loan_root_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal} (L : List Loan)
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hz : shareStepsPoly κ pty v = 0) :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (p : MrPlace) (v_sh : LLBCVal),
          ⌜ℓ ∉ L ∧ ShareRel v v_sh⌝ ∗
          (ℓ ↦addr p) ∗
          locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ v_sh) ∗
          loanShrTok κ γt 1 ℓ pty v_sh)) := by
  iintro Hown
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_create_shr_loan_root_cofinite_steps κ hShareWf γt γf L hShareable hno hbot $$
    Hown Hframe Hpool

/-- Step-indexed root-only variant of `reorg_create_shr_loan_steps` requiring no `alloc_info` witness. -/
theorem reorg_create_shr_loan_root_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsPoly κ pty v] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (ℓ : Loan) (p : MrPlace) (v_sh : LLBCVal),
            ⌜ShareRel v v_sh⌝ ∗
            (ℓ ↦addr p) ∗
            locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ v_sh) ∗
            loanShrTok κ γt 1 ℓ pty v_sh) := by
  iintro Hown
  ihave Hcr := reorg_create_shr_loan_root_cofinite_steps κ hShareWf γt γf ([] : List Loan)
    hShareable hno hbot (E := E) (F := F) $$ Hown
  iapply (lupd_steps_mono κ γt γf) $$ [] Hcr
  iintro ⟨%ℓ, %p, %v_sh, ⟨_, %hrel⟩, #Haddr, Hown', Htok⟩
  iexists ℓ, p, v_sh
  isplitr; · ipureintro; exact hrel
  iframe Haddr Hown' Htok

/-- Root-only variant of `reorg_create_shr_loan` requiring no `alloc_info` witness. -/
theorem reorg_create_shr_loan_root (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hz : shareStepsPoly κ pty v = 0) :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (ℓ : Loan) (p : MrPlace) (v_sh : LLBCVal),
          ⌜ShareRel v v_sh⌝ ∗
          (ℓ ↦addr p) ∗
          locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ v_sh) ∗
          loanShrTok κ γt 1 ℓ pty v_sh)) := by
  iintro Hown
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_create_shr_loan_root_steps κ hShareWf γt γf hShareable hno hbot $$
    Hown Hframe Hpool

/-- Convert a mutable loan `.loanMut ℓ` at `hole` in stack slot `.alloc id` into
    `.loanShr ℓ snap` in 0 steps. -/
theorem reorg_loanMut_to_loanShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v hole (.loanShr ℓ snap) = some v'⌝ -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole %hset Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty v v') $$ Hown
  iintro Hcell
  icases locCells_stack_hole_acc κ γt $$ Hinfo Hhole Hcell with ⟨Hmut, Hclose⟩
  ihave Hshr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ t' γt p' ℓ snap $$ Hmut
  iapply Hclose $$ %(.loanShr ℓ snap) %v' %hset Hshr

/-- Root-only variant of `reorg_loanMut_to_loanShr` requiring no `alloc_info` witness. -/
theorem reorg_loanMut_to_loanShr_root (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} (snap : LLBCVal) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanMut ℓ) -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ snap)) := by
  iintro Hown
  iapply (lupd_loc_update κ γt γf (.alloc id) pty (.loanMut ℓ) (.loanShr ℓ snap)) $$ Hown
  unfold locCells
  dsimp only
  iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok_s, Hval⟩
  iunfold ownValPlace at Hval
  ihave Hshr := evalTyAppPreds_ownPlace_loanMut_to_loanShr κ (TyApp.ofPoly κ pty) γt
    (stackPlace id ba) ℓ snap $$ Hval
  iexists ba, sz, al, rty
  isplitr; · ipureintro; exact hmeta
  iframe Htok_s
  unfold ownValPlace
  iexact Hshr

/-- Step-indexed creation of a shared loan `.loanShr ℓ v_sh` (`ℓ ∉ L`) at `hole` inside a
    detached `loanMutAppTok κ γt ℓ_root t_root v_root`. -/
theorem loanMutAppTok_create_shr_loan_cofinite_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' v_sub -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
    NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=> ∃ (ℓ : Loan) (v_sh v_loan : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_root hole (.loanShr ℓ v_sh) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        loanMutAppTok κ γt ℓ_root t_root v_loan ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok Hpool
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  ihave Hsteps := ownValPlace_create_shr_loan_cofinite_steps κ hShareWf L hShareable hno hbot
    (E := E) (F := F) $$ Hhole Hown Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := shareStepsApp κ t' v_sub 64)
    (P := iprop((ℓ_root ↦addr p_root) ∗
      ∃ (ℓ : Loan) (v_sh v_loan : LLBCVal),
        ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v_root hole (.loanShr ℓ v_sh) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ t_root).ownPlace γt p_root v_loan ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F)))
  · iintro ⟨#Hroot', %ℓ, %v_sh, %v_loan, %hmeta, #Haddr, Hown', Hsub, Hpool'⟩
    iexists ℓ, v_sh, v_loan
    isplitr; · ipureintro; exact hmeta
    isplitr; · iexact Haddr
    isplitr [Hsub Hpool']
    · iapply loanMutAppTok_of_place κ γt $$ Hroot' Hown'
    · iframe Hsub Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Hroot Hsteps

/-- Create a shared loan `.loanShr ℓ v_sh` (`ℓ ∉ L`) at `hole` inside a detached
    `loanMutAppTok κ γt ℓ_root t_root v_root`. -/
theorem loanMutAppTok_create_shr_loan_cofinite (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset}
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
  ihave H := loanMutAppTok_create_shr_loan_cofinite_steps κ hShareWf γt L hShareable hno hbot
    (E := E) (F := F) $$ Hroot Hhole Htok Hpool
  irevert H
  rw [hz]
  iapply (step_fupdN_fupd_zero_elim (E := E))

/-- Step-indexed unconstrained fresh-loan variant creating a shared loan inside a detached
    `loanMutTok`. -/
theorem loanMutTok_create_shr_loan_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' v_sub -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=> ∃ (ℓ : Loan) (v_sh v_loan : LLBCVal),
        ⌜ShareRel v_sub v_sh ∧ setHole v_root hole (.loanShr ℓ v_sh) = some v_loan⌝ ∗
        (ℓ ↦addr p') ∗
        loanMutTok κ γt ℓ_root pty_root v_loan ∗
        loanShrAppTok κ γt 1 ℓ t' v_sh ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok Hpool
  simp only [loanMutTok_eq_app] at *
  ihave Hsteps := loanMutAppTok_create_shr_loan_cofinite_steps κ hShareWf γt ([] : List Loan)
    hShareable hno hbot (E := E) (F := F) $$ Hroot Hhole Htok Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := shareStepsApp κ t' v_sub 64)
    (P := iprop(∃ (ℓ : Loan) (v_sh v_loan : LLBCVal),
      ⌜ℓ ∉ ([] : List Loan) ∧ ShareRel v_sub v_sh ∧
        setHole v_root hole (.loanShr ℓ v_sh) = some v_loan⌝ ∗
      (ℓ ↦addr p') ∗
      loanMutAppTok κ γt ℓ_root (TyApp.ofPoly κ pty_root) v_loan ∗
      loanShrAppTok κ γt 1 ℓ t' v_sh ∗
      NaPool γt F)))
  · iintro ⟨%ℓ, %v_sh, %v_loan, ⟨_, %hrel, %hset⟩, #Haddr, Htok', Hsub, Hpool'⟩
    iexists ℓ, v_sh, v_loan
    isplitr; · ipureintro; exact ⟨hrel, hset⟩
    iframe Haddr Htok' Hsub Hpool'
  iexact Hsteps

/-- Unconstrained fresh-loan variant creating a shared loan inside a detached `loanMutTok`. -/
theorem loanMutTok_create_shr_loan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true) {E F : CoPset}
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
      hShareable hno hbot hz $$ Hroot Hhole Htok Hpool with
    ⟨%ℓ, %v_sh, %v_loan, ⟨_, %hrel, %hset⟩, #Haddr, Htok', Hsub, Hpool'⟩
  imodintro
  iexists ℓ, v_sh, v_loan
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iframe Haddr Htok' Hsub Hpool'

/-- Step-indexed variant of `reorg_create_shr_loan_split_cofinite`. -/
theorem reorg_create_shr_loan_split_cofinite_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
            (ℓ ↦addr p') ∗
            locOwn (GF := GF) γf (.alloc id) pty v' ∗
            loanShrAppTok κ γt q₁ ℓ t' v_sh ∗
            loanShrAppTok κ γt q₂ ℓ t' v_sh) := by
  iintro #Hinfo #Hhole Hown
  ihave Hcr := reorg_create_shr_loan_cofinite_steps κ hShareWf γt γf L hShareable hno hbot
    (E := E) (F := F) $$ Hinfo Hhole Hown
  iapply (lupd_steps_mono κ γt γf) $$ [] Hcr
  iintro ⟨%ℓ, %v_sh, %v', %hmeta, #Haddr, Hown', Htok⟩
  irevert Htok
  rw [← hq]
  iintro Htok
  icases (loanShrAppTok_split κ hSemWf γt q₁ q₂ ℓ t' v_sh).mp $$ Htok with ⟨Hq1, Hq2⟩
  iexists ℓ, v_sh, v'
  isplitr; · ipureintro; exact hmeta
  iframe Haddr Hown' Hq1 Hq2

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
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true)
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
  ihave Hcr := reorg_create_shr_loan_cofinite κ hShareWf γt γf L hShareable hno hbot hz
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

/-- Step-indexed half-permission specialization (`1/2 + 1/2 = 1`) of
    `reorg_create_shr_loan_split_cofinite_steps`. -/
theorem reorg_create_shr_loan_half_cofinite_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[shareStepsApp κ t' v_sub 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (ℓ : Loan) (v_sh v' : LLBCVal),
            ⌜ℓ ∉ L ∧ ShareRel v_sub v_sh ∧ setHole v hole (.loanShr ℓ v_sh) = some v'⌝ ∗
            (ℓ ↦addr p') ∗
            locOwn (GF := GF) γf (.alloc id) pty v' ∗
            loanShrAppTok κ γt (1 : Qp).half ℓ t' v_sh ∗
            loanShrAppTok κ γt (1 : Qp).half ℓ t' v_sh) :=
  reorg_create_shr_loan_split_cofinite_steps κ hSemWf hShareWf γt γf L
    (1 : Qp).half (1 : Qp).half (Qp.half_add_half 1) hShareable hno hbot

/-- Half-permission specialization (`1/2 + 1/2 = 1`) of `reorg_create_shr_loan_split_cofinite`. -/
theorem reorg_create_shr_loan_half_cofinite (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem) (hShareWf : SemCtxShareWf sem)
    (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v_sub : LLBCVal} (L : List Loan)
    (hShareable : ShareableApp κ t')
    (hno : v_sub.hasNoLoans = true) (hbot : v_sub.hasNoBot = true)
    (hz : shareStepsApp κ t' v_sub 64 = 0) :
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
    (1 : Qp).half (1 : Qp).half (Qp.half_add_half 1) hShareable hno hbot hz

/-- Convert `.loanMut ℓ` to `.loanShr ℓ snap` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_loanMut_to_loanShr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root v_root' : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap : LLBCVal} :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ t_root p_root v_root hole t' p' (.loanMut ℓ) -∗
    ⌜setHole v_root hole (.loanShr ℓ snap) = some v_root'⌝ -∗
    loanMutAppTok κ γt ℓ_root t_root v_root -∗
      loanMutAppTok κ γt ℓ_root t_root v_root' := by
  iintro #Hroot #Hhole %hset Htok
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok
  ihave Hown' := ownValPlace_loanMut_to_loanShr κ $$ Hhole %hset Hown
  iapply loanMutAppTok_of_place κ γt $$ Hroot Hown'

end CreateShrLoan

/-! ## Section 3: Ending Shared Loans (`Reorg-End-Shared-Loan`) -/

section EndSharedLoan

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Step-indexed place-level ending of a shared loan `.loanShr ℓ snap` at `hole` inside
    `(evalTyAppPreds κ t).ownPlace γt p v` using full `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem ownValPlace_endSharedLoan_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E) :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
    NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ t' v_sh 64] |={E}=> ∃ (v_ret v' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        NaPool γt F := by
  iintro #Hhole Hown Htok Hpool
  icases HasHolePlace_getHole κ t p v hole t' p' (.loanShr ℓ snap) $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t p v hole t' p' (.loanShr ℓ snap) $$ Hhole with %hnd
  ihave Hsteps := loanShrAppTok_unshare_steps κ hShareWf hShareable hmask $$ [Htok Hpool]
  · iframe Htok Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := unshareStepsApp κ t' v_sh 64)
    (P := iprop((HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) ∗
        (evalTyAppPreds κ t).ownPlace γt p v) ∗
      ∃ v_ret, ⌜ShareRel v_ret v_sh⌝ ∗ loanMutAppTok κ γt ℓ t' v_ret ∗ NaPool γt F)))
  · iintro ⟨⟨#Hhole', Hown'⟩, %v_ret, %hrel, Hmut, Hpool'⟩
    obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget v_ret
    ihave Hown'' := ownValPlace_endSharedLoan_mut κ $$ Hhole' %hset Hown' Hmut
    iexists v_ret, v'
    isplitr; · ipureintro; exact ⟨hrel, hset⟩
    iframe Hown'' Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Hhole Hown Hsteps

/-- Place-level ending of a shared loan `.loanShr ℓ snap` at `hole` inside
    `(evalTyAppPreds κ t).ownPlace γt p v` using full `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem ownValPlace_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ t' v_sh 64 = 0) :
    HasHolePlace κ t p v hole t' p' (.loanShr ℓ snap) -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
        (evalTyAppPreds κ t).ownPlace γt p v' ∗
        NaPool γt F := by
  iintro #Hhole Hown Htok Hpool
  ihave H := ownValPlace_endSharedLoan_steps κ hShareWf hShareable hmask $$ Hhole Hown Htok Hpool
  irevert H
  rw [hz]
  iapply (step_fupdN_fupd_zero_elim (E := E))

/-- Step-indexed ending of a shared loan `.loanShr ℓ snap` at `hole` in stack slot `.alloc id`
    using full `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem reorg_endSharedLoan_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ t' v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (v_ret v' : LLBCVal),
            ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
            locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole Hown Htok
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p'
    (.loanShr ℓ snap) $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p'
    (.loanShr ℓ snap) $$ Hhole with %hnd
  ihave Hun := lupd_unshare_loanShrAppTok_steps κ hShareWf γt γf (E := E) (F := F)
    hShareable hmask $$ Htok
  iapply (lupd_bind_steps_r κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  obtain ⟨v', hset⟩ := setHole_some_of_getHole hnd hget v_ret
  ihave Hend := reorg_endSharedLoan_mut κ γt γf (E := E) (F := F) $$ Hinfo Hhole %hset Hown Hmut
  iapply (LUpd_mono κ γt γf) $$ [] Hend
  iintro Hown'
  iexists v_ret, v'
  isplitr; · ipureintro; exact ⟨hrel, hset⟩
  iexact Hown'

/-- End a shared loan `.loanShr ℓ snap` at `hole` in stack slot `.alloc id` using full
    `loanShrAppTok κ γt 1 ℓ t' v_sh`. -/
theorem reorg_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ t' v_sh 64 = 0) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ (v_ret v' : LLBCVal),
          ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v')) := by
  iintro #Hinfo #Hhole Hown Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_endSharedLoan_steps κ hShareWf γt γf hShareable hmask $$
    Hinfo Hhole Hown Htok Hframe Hpool

/-- Step-indexed deep-freeze specialization of `reorg_endSharedLoan_steps` when
    `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_endSharedLoan_deepFreeze_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ t' v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v' : LLBCVal,
            ⌜setHole v hole v_sh = some v'⌝ ∗
            locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhole Hown Htok
  ihave Hupd := reorg_endSharedLoan_steps κ hShareWf γt γf (E := E) (F := F) hShareable hmask $$
    Hinfo Hhole Hown Htok
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v', ⟨%hrel, %hset⟩, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hset
  iexists v'
  isplitr
  · ipureintro; exact hset
  · iexact Hown'

/-- Deep-freeze specialization of `reorg_endSharedLoan` when `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_endSharedLoan_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {v : LLBCVal}
    {baseAddr : Address} {sz₀ : Size} {al₀ : Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t')
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsApp κ t' v_sh 64 = 0) :
    alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v' : LLBCVal,
          ⌜setHole v hole v_sh = some v'⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v')) := by
  iintro #Hinfo #Hhole Hown Htok
  ihave Hupd := reorg_endSharedLoan κ hShareWf γt γf (E := E) (F := F) hShareable hmask hz $$
    Hinfo Hhole Hown Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v', ⟨%hrel, %hset⟩, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hset
  iexists v'
  isplitr
  · ipureintro; exact hset
  · iexact Hown'

/-- Step-indexed root-only variant of `reorg_endSharedLoan_steps` requiring no `alloc_info` witness. -/
theorem reorg_endSharedLoan_root_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ snap) -∗
    loanShrTok κ γt 1 ℓ pty v_sh -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsPoly κ pty v_sh] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v_ret : LLBCVal,
            ⌜ShareRel v_ret v_sh⌝ ∗
            locOwn (GF := GF) γf (.alloc id) pty v_ret) := by
  iintro Hown Htok
  irevert Htok
  rw [loanShrTok_eq_app]
  iintro Htok
  unfold unshareStepsPoly
  ihave Hun := lupd_unshare_loanShrAppTok_steps κ hShareWf γt γf (E := E) (F := F)
    hShareable hmask $$ Htok
  iapply (lupd_bind_steps_r κ γt γf) $$ Hun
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

/-- Root-only variant of `reorg_endSharedLoan` requiring no `alloc_info` witness. -/
theorem reorg_endSharedLoan_root (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hz : unshareStepsPoly κ pty v_sh = 0) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ snap) -∗
    loanShrTok κ γt 1 ℓ pty v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v_ret : LLBCVal,
          ⌜ShareRel v_ret v_sh⌝ ∗
          locOwn (GF := GF) γf (.alloc id) pty v_ret)) := by
  iintro Hown Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_endSharedLoan_root_steps κ hShareWf γt γf hShareable hmask $$ Hown Htok Hframe Hpool

/-- Step-indexed deep-freeze specialization of `reorg_endSharedLoan_root_steps` when
    `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_endSharedLoan_root_deepFreeze_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ snap) -∗
    loanShrTok κ γt 1 ℓ pty v_sh -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsPoly κ pty v_sh] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          locOwn (GF := GF) γf (.alloc id) pty v_sh) := by
  iintro Hown Htok
  ihave Hupd := reorg_endSharedLoan_root_steps κ hShareWf γt γf (E := E) (F := F)
    hShareable hmask $$ Hown Htok
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %hrel, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf]
  iexact Hown'

/-- Deep-freeze specialization of `reorg_endSharedLoan_root` when `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_endSharedLoan_root_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id : AllocId} {pty : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareablePoly κ pty)
    (hmask : unshareMaskPoly κ hShareWf pty v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsPoly κ pty v_sh = 0) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanShr ℓ snap) -∗
    loanShrTok κ γt 1 ℓ pty v_sh -∗
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id) pty v_sh) := by
  iintro Hown Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_endSharedLoan_root_deepFreeze_steps κ hShareWf γt γf hShareable hmask hdf $$
    Hown Htok Hframe Hpool

/-- Step-indexed ending of a shared loan `.loanShr ℓ snap` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_endSharedLoan_steps (κ : InstCtx T GF pc sem)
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
      |={E}[∅]▷=>^[unshareStepsApp κ t' v_sh 64] |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole v_ret = some v_root'⌝ ∗
        loanMutAppTok κ γt ℓ_root t_root v_root' ∗
        NaPool γt F := by
  iintro #Hroot #Hhole Htok1 Htok2 Hpool
  ihave Hown := loanMutAppTok_at_place κ γt $$ Hroot Htok1
  ihave Hsteps := ownValPlace_endSharedLoan_steps κ hShareWf hShareable hmask $$
    Hhole Hown Htok2 Hpool
  iapply (step_fupdN_fupd_mono (E := E) (n := unshareStepsApp κ t' v_sh 64)
    (P := iprop((ℓ_root ↦addr p_root) ∗
      ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole v_ret = some v_root'⌝ ∗
        (evalTyAppPreds κ t_root).ownPlace γt p_root v_root' ∗
        NaPool γt F)))
  · iintro ⟨#Hroot', %v_ret, %v_root', %hmeta, Hown', Hpool'⟩
    iexists v_ret, v_root'
    isplitr; · ipureintro; exact hmeta
    isplitr [Hpool']
    · iapply loanMutAppTok_of_place κ γt $$ Hroot' Hown'
    · iexact Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Hroot Hsteps

/-- End a shared loan `.loanShr ℓ snap` inside a detached `loanMutAppTok`. -/
theorem loanMutAppTok_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {t_root : TyApp} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ t' v_sh 64 = 0) :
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
  ihave H := loanMutAppTok_endSharedLoan_steps κ hShareWf γt hShareable hmask $$
    Hroot Hhole Htok1 Htok2 Hpool
  irevert H
  rw [hz]
  iapply (step_fupdN_fupd_zero_elim (E := E))

/-- Step-indexed ending of a shared loan `.loanShr ℓ snap` inside a detached polymorphic
    `loanMutTok`. -/
theorem loanMutTok_endSharedLoan_steps (κ : InstCtx T GF pc sem)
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
      |={E}[∅]▷=>^[unshareStepsApp κ t' v_sh 64] |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole v_ret = some v_root'⌝ ∗
        loanMutTok κ γt ℓ_root pty_root v_root' ∗
        NaPool γt F :=
  loanMutAppTok_endSharedLoan_steps κ hShareWf γt hShareable hmask

/-- End a shared loan `.loanShr ℓ snap` inside a detached polymorphic `loanMutTok`. -/
theorem loanMutTok_endSharedLoan (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId)
    {ℓ_root : Loan} {p_root : MrPlace} {pty_root : PolyTyId} {v_root : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp κ t') {E F : CoPset}
    (hmask : unshareMaskApp κ hShareWf t' v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ t' v_sh 64 = 0) :
    (ℓ_root ↦addr p_root) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty_root) p_root v_root hole t' p' (.loanShr ℓ snap) -∗
    loanMutTok κ γt ℓ_root pty_root v_root -∗
    loanShrAppTok κ γt 1 ℓ t' v_sh -∗
    NaPool γt F -∗
      |={E}=> ∃ (v_ret v_root' : LLBCVal),
        ⌜ShareRel v_ret v_sh ∧ setHole v_root hole v_ret = some v_root'⌝ ∗
        loanMutTok κ γt ℓ_root pty_root v_root' ∗
        NaPool γt F :=
  loanMutAppTok_endSharedLoan κ hShareWf γt hShareable hmask hz

end EndSharedLoan

/-! ## Section 4: Activating Reserved Borrows (`Reorg-Activate-Reserved`) -/

section ActivateReserved

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Step-indexed two-slot reserved-borrow activation combining `loanShrAppTok_unshare_steps` and
    `ReorgMut.reorg_activateReserved_mut`. -/
theorem reorg_activateReserved_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (v_ret v₂' : LLBCVal),
            ⌜ShareRel v_ret v_sh ∧ setHole v₂ h₂ (.borrowMut ℓ v_ret) = some v₂'⌝ ∗
            locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁' ∗
            locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂') := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 Hown1 Hown2 Htok
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
    (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) $$ Hh2 with %hget2
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty₂) (stackPlace id₂ ba₂) v₂ h₂
    (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) $$ Hh2 with %hnd2
  ihave Hun := lupd_unshare_loanShrAppTok_steps κ hShareWf γt γf (E := E) (F := F)
    hShareable hmask $$ Htok
  iapply (lupd_bind_steps_r κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  obtain ⟨v₂', hs2⟩ := setHole_some_of_getHole hnd2 hget2 (.borrowMut ℓ v_ret)
  have hact := reorg_activateReserved_mut κ γt γf (E := E) (F := F) (nst := true)
    (id₁ := id₁) (id₂ := id₂) (pty₁ := pty₁) (pty₂ := pty₂)
    (v₁ := v₁) (v₁' := v₁') (v₂ := v₂) (v₂' := v₂')
    (ba₁ := ba₁) (ba₂ := ba₂) (sz₁ := sz₁) (sz₂ := sz₂) (al₁ := al₁) (al₂ := al₂)
    (h₁ := h₁) (h₂ := h₂) (t₁ := t₁) (p₁ := p₁) (p₂ := p₂)
    (tyApps := tyApps) (cArgs := cArgs) (trArgs := trArgs)
    (ℓ := ℓ) (snap := snap) (v_ret := v_ret) hgp
  rw [TyApp.polyWith_true] at hact
  ihave Hact := hact $$ Hi1 Hi2 Hh1 Hh2 %hs1 %hs2 Hown1 Hown2 Hmut
  iapply (LUpd_mono κ γt γf) $$ [] Hact
  iintro ⟨Hown1', Hown2'⟩
  iexists v_ret, v₂'
  isplitr; · ipureintro; exact ⟨hrel, hs2⟩
  iframe Hown1' Hown2'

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
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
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
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_activateReserved_steps κ hShareWf γt γf hgp hShareable hmask $$
    Hi1 Hi2 Hh1 Hh2 %hs1 Hown1 Hown2 Htok Hframe Hpool

/-- Step-indexed deep-freeze specialization of `reorg_activateReserved_steps` when
    `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_activateReserved_deepFreeze_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v₂' : LLBCVal,
            ⌜setHole v₂ h₂ (.borrowMut ℓ v_sh) = some v₂'⌝ ∗
            locOwn (GF := GF) γf (.alloc id₁) pty₁ v₁' ∗
            locOwn (GF := GF) γf (.alloc id₂) pty₂ v₂') := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 Hown1 Hown2 Htok
  ihave Hupd := reorg_activateReserved_steps κ hShareWf γt γf (E := E) (F := F)
    hgp hShareable hmask $$ Hi1 Hi2 Hh1 Hh2 %hs1 Hown1 Hown2 Htok
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v₂', ⟨%hrel, %hs2⟩, H1, H2⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hs2
  iexists v₂'
  isplitr
  · ipureintro; exact hs2
  · iframe H1 H2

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
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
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
  ihave Hupd := reorg_activateReserved κ hShareWf γt γf (E := E) (F := F) hgp hShareable hmask hz $$
    Hi1 Hi2 Hh1 Hh2 %hs1 Hown1 Hown2 Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v₂', ⟨%hrel, %hs2⟩, H1, H2⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hs2
  iexists v₂'
  isplitr
  · ipureintro; exact hs2
  · iframe H1 H2

/-- Step-indexed root-only two-slot reserved-borrow activation requiring no `alloc_info`,
    `HasHolePlace_nil`, or manual `TyApp.ofPoly` unfolding. -/
theorem reorg_activateReserved_root_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty₂ = .ok (.Ref .Mutable inner))
    (hShareable : ShareablePoly κ inner)
    (hmask : unshareMaskPoly κ hShareWf inner v_sh ⊆ E) :
    locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowRes ℓ) -∗
    loanShrTok κ γt 1 ℓ inner v_sh -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsPoly κ inner v_sh] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v_ret : LLBCVal,
            ⌜ShareRel v_ret v_sh⌝ ∗
            locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanMut ℓ) ∗
            locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowMut ℓ v_ret)) := by
  iintro Hown1 Hown2 Htok
  irevert Htok
  rw [loanShrTok_eq_app]
  iintro Htok
  unfold unshareStepsPoly
  ihave Hun := lupd_unshare_loanShrAppTok_steps κ hShareWf γt γf (E := E) (F := F)
    hShareable hmask $$ Htok
  iapply (lupd_bind_steps_r κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  ihave Hupd1 :
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanMut ℓ)) $$ [Hown1]
  · iapply (lupd_loc_update κ γt γf (.alloc id₁) pty₁ (.loanShr ℓ snap) (.loanMut ℓ)) $$ Hown1
    unfold locCells
    dsimp only
    iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok_s, Hval⟩
    iunfold ownValPlace at Hval
    ihave Hloan := evalTyAppPreds_ownPlace_loanShr_to_loanMut κ (TyApp.ofPoly κ pty₁) γt
      (stackPlace id₁ ba) ℓ snap $$ Hval
    iexists ba, sz, al, rty
    isplitr; · ipureintro; exact hmeta
    iframe Htok_s
    unfold ownValPlace
    iexact Hloan
  iapply (LUpd_bind κ γt γf) $$ Hupd1
  iintro Hown1'
  ihave Hupd2 :
      LUpd1 κ γt γf E F (locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowMut ℓ v_ret)) $$
      [Hown2 Hmut]
  · iapply (lupd_loc_update κ γt γf (.alloc id₂) pty₂ (.borrowRes ℓ) (.borrowMut ℓ v_ret)) $$
      Hown2
    unfold locCells ownValPlace TyApp.ofPoly
    dsimp only
    iintro ⟨%ba, %sz, %al, %rty, %hmeta, Htok_s, Hval⟩
    have hbm := ownValPlace_borrowRes_to_borrowMut κ (nst := true)
      (tyApps := (List.range κ.tyArgs.length).map .base) (cArgs := κ.constArgs)
      (trArgs := (List.range κ.traitArgs.length).map .clause) hgp γt (stackPlace id₂ ba) ℓ v_ret
    simp only [TyApp.polyWith_true] at hbm
    ihave Hact := hbm $$ Hval Hmut
    iexists ba, sz, al, rty
    isplitr; · ipureintro; exact hmeta
    iframe Htok_s
    iexact Hact
  iapply (LUpd_mono κ γt γf) $$ [Hown1'] Hupd2
  iintro Hown2'
  iexists v_ret
  isplitr; · ipureintro; exact hrel
  iframe Hown1' Hown2'

/-- Root-only two-slot reserved-borrow activation requiring no `alloc_info`,
    `HasHolePlace_nil`, or manual `TyApp.ofPoly` unfolding. -/
theorem reorg_activateReserved_root (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty₂ = .ok (.Ref .Mutable inner))
    (hShareable : ShareablePoly κ inner)
    (hmask : unshareMaskPoly κ hShareWf inner v_sh ⊆ E)
    (hz : unshareStepsPoly κ inner v_sh = 0) :
    locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowRes ℓ) -∗
    loanShrTok κ γt 1 ℓ inner v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(∃ v_ret : LLBCVal,
          ⌜ShareRel v_ret v_sh⌝ ∗
          locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanMut ℓ) ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowMut ℓ v_ret))) := by
  iintro Hown1 Hown2 Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_activateReserved_root_steps κ hShareWf γt γf hgp hShareable hmask $$
    Hown1 Hown2 Htok Hframe Hpool

/-- Step-indexed deep-freeze specialization of `reorg_activateReserved_root_steps` when
    `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_activateReserved_root_deepFreeze_steps (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty₂ = .ok (.Ref .Mutable inner))
    (hShareable : ShareablePoly κ inner)
    (hmask : unshareMaskPoly κ hShareWf inner v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true) :
    locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowRes ℓ) -∗
    loanShrTok κ γt 1 ℓ inner v_sh -∗
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsPoly κ inner v_sh] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanMut ℓ) ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowMut ℓ v_sh)) := by
  iintro Hown1 Hown2 Htok
  ihave Hupd := reorg_activateReserved_root_steps κ hShareWf γt γf (E := E) (F := F)
    hgp hShareable hmask $$ Hown1 Hown2 Htok
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %hrel, H1, H2⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf]
  iframe H1 H2

/-- Deep-freeze specialization of `reorg_activateReserved_root` when
    `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_activateReserved_root_deepFreeze (κ : InstCtx T GF pc sem)
    (hShareWf : SemCtxShareWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {id₁ id₂ : AllocId} {pty₁ pty₂ inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle pty₂ = .ok (.Ref .Mutable inner))
    (hShareable : ShareablePoly κ inner)
    (hmask : unshareMaskPoly κ hShareWf inner v_sh ⊆ E)
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsPoly κ inner v_sh = 0) :
    locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanShr ℓ snap) -∗
    locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowRes ℓ) -∗
    loanShrTok κ γt 1 ℓ inner v_sh -∗
      LUpd1 κ γt γf E F
        (iprop(locOwn (GF := GF) γf (.alloc id₁) pty₁ (.loanMut ℓ) ∗
          locOwn (GF := GF) γf (.alloc id₂) pty₂ (.borrowMut ℓ v_sh))) := by
  iintro Hown1 Hown2 Htok
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_activateReserved_root_deepFreeze_steps κ hShareWf γt γf hgp hShareable hmask hdf $$
    Hown1 Hown2 Htok Hframe Hpool

/-- Step-indexed same-slot disjoint-hole reserved-borrow activation combining
    `loanShrAppTok_unshare_steps` and `ReorgMut.reorg_activateReserved_same_from_mut`. -/
theorem reorg_activateReserved_same_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ (v_ret v' : LLBCVal),
            ⌜ShareRel v_ret v_sh ∧ setHole v_mid hole_b (.borrowMut ℓ v_ret) = some v'⌝ ∗
            locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhl #Hhb %hsl Hown Htok
  icases HasHolePlace_getHole κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
    (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) $$ Hhb with %hget_b
  icases HasHolePlace_no_last_downcast κ (TyApp.ofPoly κ pty) (stackPlace id baseAddr) v hole_b
    (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) $$ Hhb with %hnd_b
  have hget_mid : getHole v_mid hole_b = some (.borrowRes ℓ) :=
    (getHole_setHole_disjoint hdisj hsl).trans hget_b
  ihave Hun := lupd_unshare_loanShrAppTok_steps κ hShareWf γt γf (E := E) (F := F)
    hShareable hmask $$ Htok
  iapply (lupd_bind_steps_r κ γt γf) $$ Hun
  iintro ⟨%v_ret, %hrel, Hmut⟩
  obtain ⟨v', hsb⟩ := setHole_some_of_getHole hnd_b hget_mid (.borrowMut ℓ v_ret)
  have hact := reorg_activateReserved_same_from_mut κ γt γf (E := E) (F := F) (nst := true)
    (id := id) (pty := pty) (v := v) (v_mid := v_mid) (v' := v')
    (baseAddr := baseAddr) (sz₀ := sz₀) (al₀ := al₀)
    (hole_l := hole_l) (hole_b := hole_b) (t_l := t_l) (p_l := p_l) (p_b := p_b)
    (tyApps := tyApps) (cArgs := cArgs) (trArgs := trArgs)
    (ℓ := ℓ) (snap := snap) (v_ret := v_ret) hdisj hgp
  rw [TyApp.polyWith_true] at hact
  ihave Hact := hact $$ Hinfo Hhl Hhb %hsl %hsb Hown Hmut
  iapply (LUpd_mono κ γt γf) $$ [] Hact
  iintro Hown'
  iexists v_ret, v'
  isplitr; · ipureintro; exact ⟨hrel, hsb⟩
  iexact Hown'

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
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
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
  iapply (lupd1_of_steps_zero κ γt γf hz)
  iintro Hframe Hpool
  iapply reorg_activateReserved_same_steps κ hShareWf γt γf hdisj hgp hShareable hmask $$
    Hinfo Hhl Hhb %hsl Hown Htok Hframe Hpool

/-- Step-indexed deep-freeze specialization of `reorg_activateReserved_same_steps` when
    `v_sh.isDeepFreezeVal = true`. -/
theorem reorg_activateReserved_same_deepFreeze_steps (κ : InstCtx T GF pc sem)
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
    LLBCFrame κ γt γf -∗ NaPool γt F -∗
      |={E}[∅]▷=>^[unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64] |={E}=>
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗
          ∃ v' : LLBCVal,
            ⌜setHole v_mid hole_b (.borrowMut ℓ v_sh) = some v'⌝ ∗
            locOwn (GF := GF) γf (.alloc id) pty v') := by
  iintro #Hinfo #Hhl #Hhb %hsl Hown Htok
  ihave Hupd := reorg_activateReserved_same_steps κ hShareWf γt γf (E := E) (F := F)
    hdisj hgp hShareable hmask $$ Hinfo Hhl Hhb %hsl Hown Htok
  iapply (lupd_steps_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v', ⟨%hrel, %hsb⟩, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hsb
  iexists v'
  isplitr
  · ipureintro; exact hsb
  · iexact Hown'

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
    (hdf : v_sh.isDeepFreezeVal = true)
    (hz : unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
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
    hdisj hgp hShareable hmask hz $$ Hinfo Hhl Hhb %hsl Hown Htok
  iapply (LUpd_mono κ γt γf) $$ [] Hupd
  iintro ⟨%v_ret, %v', ⟨%hrel, %hsb⟩, Hown'⟩
  rw [ShareRel.eq_of_isDeepFreezeVal_right hrel hdf] at hsb
  iexists v'
  isplitr
  · ipureintro; exact hsb
  · iexact Hown'

/-- Step-indexed activation of `.borrowRes ℓ` in place into `.borrowMut ℓ v_ret` inside a detached
    `loanMutAppTok`, unsharing full `loanShrAppTok κ γt 1 ℓ (.poly inner ...) v_sh`. -/
theorem loanMutAppTok_activateReserved_steps (κ : InstCtx T GF pc sem)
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
      |={E}[∅]▷=>^[unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64] |={E}=>
        ∃ (v_ret v_root' : LLBCVal),
          ⌜ShareRel v_ret v_sh ∧ setHole v_root hole (.borrowMut ℓ v_ret) = some v_root'⌝ ∗
          loanMutAppTok κ γt ℓ_root t_root v_root' ∗
          NaPool γt F := by
  iintro #Hroot #Hhole Htok1 Htok2 Hpool
  icases HasHolePlace_getHole κ t_root p_root v_root hole (.poly id_ref tyApps cArgs trArgs) p_b
    (.borrowRes ℓ) $$ Hhole with %hget
  icases HasHolePlace_no_last_downcast κ t_root p_root v_root hole
    (.poly id_ref tyApps cArgs trArgs) p_b (.borrowRes ℓ) $$ Hhole with %hnd
  ihave Hsteps := loanShrAppTok_unshare_steps κ hShareWf hShareable hmask $$ [Htok2 Hpool]
  · iframe Htok2 Hpool
  iapply (step_fupdN_fupd_mono (E := E)
    (n := unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64)
    (P := iprop(((ℓ_root ↦addr p_root) ∗
        HasHolePlace κ t_root p_root v_root hole (.poly id_ref tyApps cArgs trArgs) p_b
          (.borrowRes ℓ) ∗
        loanMutAppTok κ γt ℓ_root t_root v_root) ∗
      ∃ v_ret, ⌜ShareRel v_ret v_sh⌝ ∗
        loanMutAppTok κ γt ℓ (.poly inner tyApps cArgs trArgs) v_ret ∗ NaPool γt F)))
  · iintro ⟨⟨#Hroot', #Hhole', Htok1'⟩, %v_ret, %hrel, Hmut, Hpool'⟩
    obtain ⟨v_root', hset⟩ := setHole_some_of_getHole hnd hget (.borrowMut ℓ v_ret)
    have htok := loanMutAppTok_activateReserved_borrow κ γt (nst := true)
      (ℓ_root := ℓ_root) (p_root := p_root) (t_root := t_root)
      (v_root := v_root) (v_root' := v_root') (hole := hole)
      (tyApps := tyApps) (cArgs := cArgs) (trArgs := trArgs)
      (p_b := p_b) (ℓ := ℓ) (v_ret := v_ret) hgp
    rw [TyApp.polyWith_true] at htok
    ihave Htok1'' := htok $$ Hroot' Hhole' %hset Htok1' Hmut
    iexists v_ret, v_root'
    isplitr; · ipureintro; exact ⟨hrel, hset⟩
    iframe Htok1'' Hpool'
  iapply step_fupdN_fupd_frame_l
  iframe Hroot Hhole Htok1 Hsteps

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
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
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
  ihave H := loanMutAppTok_activateReserved_steps κ hShareWf γt hgp hShareable hmask $$
    Hroot Hhole Htok1 Htok2 Hpool
  irevert H
  rw [hz]
  iapply (step_fupdN_fupd_zero_elim (E := E))

/-- Step-indexed activation of `.borrowRes ℓ` in place into `.borrowMut ℓ v_ret` inside a detached
    polymorphic `loanMutTok`. -/
theorem loanMutTok_activateReserved_steps (κ : InstCtx T GF pc sem)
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
      |={E}[∅]▷=>^[unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64] |={E}=>
        ∃ (v_ret v_root' : LLBCVal),
          ⌜ShareRel v_ret v_sh ∧ setHole v_root hole (.borrowMut ℓ v_ret) = some v_root'⌝ ∗
          loanMutTok κ γt ℓ_root pty_root v_root' ∗
          NaPool γt F :=
  loanMutAppTok_activateReserved_steps κ hShareWf γt hgp hShareable hmask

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
    (hmask : unshareMaskApp κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ E)
    (hz : unshareStepsApp κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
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
  loanMutAppTok_activateReserved κ hShareWf γt hgp hShareable hmask hz

end ActivateReserved

/-! ## Section 5: Fractional Shared Sub-borrowing (`reorg_subborrow_shr_frac_cofinite`) -/

section SubborrowShrFrac

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Cofinite fractional shared sub-borrow splitting `(q₁ + q₂)` at `ℓ` into `q₁` at `ℓ` and
    `q₂` sub-borrowed at fresh `ℓ' ∉ L`, preserving the closing wand restoring
    `loanShrAppTok κ γt q₂ ℓ t v`, and automatically discharging `Fractional` via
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
          loanShrAppTok κ γt q₂ ℓ' t' v' ∗
          (loanShrAppTok κ γt q₂ ℓ' t' v' -∗ loanShrAppTok κ γt q₂ ℓ t v))) :=
  reorg_subborrow_shr_split_cofinite κ γt γf L
    (evalTyAppPreds_shrPlace_fractional hSemWf κ t γt p v)

/-- Half-permission specialization (`q.half + q.half = q`) of `reorg_subborrow_shr_frac_cofinite`,
    preserving the closing wand restoring `loanShrAppTok κ γt q.half ℓ t v`. -/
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
          loanShrAppTok κ γt q.half ℓ' t' v' ∗
          (loanShrAppTok κ γt q.half ℓ' t' v' -∗ loanShrAppTok κ γt q.half ℓ t v))) := by
  have h := reorg_subborrow_shr_frac_cofinite κ hSemWf γt γf (E := E) (F := F)
    (q₁ := q.half) (q₂ := q.half) (ℓ := ℓ) (p := p) (t := t) (v := v)
    (hole := hole) (t' := t') (p' := p') (v' := v') L
  rw [Qp.half_add_half] at h
  exact h

/-- Polymorphic `loanShrTok` wrapper around `reorg_subborrow_shr_half_cofinite`, avoiding
    `rw [loanShrTok_eq_app]` boilerplate for polymorphic shared sub-borrows. -/
theorem reorg_subborrow_shrTok_half_cofinite (κ : InstCtx T GF pc sem)
    (hSemWf : SemCtxPredsWf sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {q : Qp} {ℓ : Loan} {p : MrPlace} {pty : PolyTyId} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} (L : List Loan) :
    (ℓ ↦addr p) -∗
    HasHolePlace κ (TyApp.ofPoly κ pty) p v hole t' p' v' -∗
    loanShrTok κ γt q ℓ pty v -∗
      LUpd1 κ γt γf E F
        (iprop(∃ ℓ' : Loan, ⌜ℓ' ∉ L⌝ ∗ (ℓ' ↦addr p') ∗
          loanShrTok κ γt q.half ℓ pty v ∗
          loanShrAppTok κ γt q.half ℓ' t' v' ∗
          (loanShrAppTok κ γt q.half ℓ' t' v' -∗ loanShrTok κ γt q.half ℓ pty v))) :=
  reorg_subborrow_shr_half_cofinite κ hSemWf γt γf L

end SubborrowShrFrac

end LLBC
