/-
  LLBC Polymorphic CFG WP — Statement, Terminator & CFG Rules (`LLBC/StmtWP.lean`).

  Wave 3 Part 3: defines `LStmtWP` and `LCfgWP` over `LLBCFrame`, `NaPool`, and MiniRust's
  `cfg_region_wp`, and lifts all statement, terminator, intrinsic, and `StmtInst` rules:

  - Section 1: `LStmtWP` & `LCfgWP` Judgments and Structural Rules (incl. `LUpd`, `NaCInv`, Löb)
  - Section 2: Statement Rules (`Assign`, `SetDiscriminant`, `Deinit`, `Validate`, `PlaceMention`,
      `StorageLive` fresh & reuse, `StorageDead` uninit & none)
  - Section 3: Terminator & Intrinsic Rules (`Goto`, `Switch`, `Enum` discriminant switch,
      `Abort`, `Unreachable`, `Intrinsic` step, `PrintStdout`, `PrintStderr`, `Assume`, `Exit`)
  - Section 4: `StmtInst` Polymorphic Statement Wrappers

  Re-exports the public `SpecMapLocals` toolkit (`Proofs.LLBC.Lib.SpecMapLocals`) for
  closing `fr.locals` across `StorageLive`/`StorageDead`, loops, and returns.
-/
import Proofs.LLBC.ExprOpsWP
import Proofs.LLBC.IrisExt.StorageLiveReuse
import Proofs.LLBC.Lib.SpecMapLocals
import Proofs.MiniRust.Iris.CfgWP
import Proofs.MiniRust.Iris.LangWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 1: `LStmtWP` & `LCfgWP` Judgments and Structural Rules -/

section CoreStmtAndCfgWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Core Wave 3 statement weakest-precondition judgment threading `LLBCFrame κ γt γf` and
    thread-local non-atomic invariant pool `NaPool γt F₁ → F₂` across `Thread.evalStatementLang`. -/
noncomputable def LStmtWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (stmt : Statement)
    (Φ : Thread (BasicMem T) → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    WPi (embedLangStep tid (self.evalStatementLang pc.env stmt).run) @>
      langH T SpawnOblig TermPost; E
      {{ th', LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ th' }})

/-- Core Wave 3 CFG-region weakest-precondition judgment threading `LLBCFrame κ γt γf` and
    thread-local non-atomic invariant pool `NaPool γt F` into and out of `cfg_region_wp`. -/
noncomputable def LCfgWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F -∗
    cfg_region_wp pc.env TermPost tid
      (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th')) th)

/-! ### `LStmtWP` Structural Rules -/

theorem LStmtWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} :
    LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        WPi (embedLangStep tid (self.evalStatementLang pc.env stmt).run) @>
          langH T SpawnOblig TermPost; E
          {{ th', LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ th' }} :=
  .rfl

theorem LStmtWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ Ψ : Thread (BasicMem T) → IProp GF} :
    ⊢@{IProp GF}
      (∀ th', Φ th' -∗ Ψ th') -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Ψ := by
  unfold LStmtWP
  iintro Hwand Hwp Hframe Hpool
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %th' ⟨Hframe', Hpool', HΦ⟩
  iframe Hframe' Hpool'
  iapply Hwand $$ HΦ

theorem LStmtWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ Ψ : Thread (BasicMem T) → IProp GF}
    (h : ∀ th', Φ th' ⊢@{IProp GF} Ψ th') :
    LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Ψ := by
  iintro Hwp
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %th' HΦ; iapply h $$ HΦ

theorem LStmtWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {R : IProp GF} {Φ : Thread (BasicMem T) → IProp GF} :
    ⊢@{IProp GF}
      R ∗ LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt
        (fun th' => iprop(R ∗ Φ th')) := by
  iintro ⟨HR, Hwp⟩
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %th' HΦ
  iframe HR HΦ

theorem LStmtWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} {R : IProp GF} :
    ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ ∗ R -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt
        (fun th' => iprop(Φ th' ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %th' HΦ
  iframe HΦ HR

theorem LStmtWP_fupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} :
    (|={E}=> LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ := by
  unfold LStmtWP
  iintro Hwp Hframe Hpool
  imod Hwp
  iapply Hwp $$ Hframe Hpool

theorem LStmtWP_fupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} :
    LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt
      (fun th' => iprop(|={E}=> Φ th')) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ := by
  unfold LStmtWP
  iintro Hwp Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %th' ⟨Hframe', Hpool', >HΦ⟩
  imodintro
  iframe Hframe' Hpool' HΦ

theorem LStmtWP_lupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {R : IProp GF} {Φ : Thread (BasicMem T) → IProp GF} :
    ⊢@{IProp GF}
      LUpd κ γt γf E E F₁ F₁' R -∗
      (R -∗ LStmtWP κ γt γf SpawnOblig TermPost tid E F₁' F₂ self stmt Φ) -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ := by
  unfold LUpd LStmtWP
  iintro Hupd Hcont Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HR⟩
  iapply Hcont $$ HR Hframe' Hpool'

theorem LStmtWP_lupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ Ψ : Thread (BasicMem T) → IProp GF} :
    ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ -∗
      (∀ th', Φ th' -∗ LUpd κ γt γf E E F₂ F₃ (Ψ th')) -∗
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self stmt Ψ := by
  unfold LUpd LStmtWP
  iintro Hwp Hcont Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %th' ⟨Hframe', Hpool', HΦ⟩
  imod Hcont $$ %th' HΦ Hframe' Hpool' with ⟨Hframe'', Hpool'', HΨ⟩
  imodintro
  iframe Hframe'' Hpool'' HΨ

theorem LStmtWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F_ext : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} (hdisj : F₁ ## F_ext) :
    LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E (F₁ ∪ F_ext) (F₂ ∪ F_ext) self stmt Φ := by
  unfold LStmtWP
  iintro Hwp Hframe HpoolU
  icases (NaPool_union hdisj).mp $$ HpoolU with ⟨Hpool1, HpoolExt⟩
  ihave H1 := Hwp $$ Hframe Hpool1
  iapply wpi_wand $$ H1
  iintro %th' ⟨Hframe', Hpool2, HΦ⟩
  icases NaPool_disjoint $$ Hpool2 HpoolExt with %hdisj2
  iframe Hframe' HΦ
  iapply (NaPool_union hdisj2).mpr
  iframe Hpool2 HpoolExt

theorem LStmtWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} (hsub : F₁ ⊆ F₁') :
    LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₁ self stmt Φ ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁' F₁' self stmt Φ := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LStmtWP_naPool_frame κ γt γf SpawnOblig TermPost tid LawfulSet.disjoint_diff_right

theorem LStmtWP_noErr_weaken (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {stmt : Statement}
    {Φ : Thread (BasicMem T) → IProp GF} :
    LStmtWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self stmt Φ ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ := by
  unfold LStmtWP
  iintro Hwp Hframe Hpool
  iapply (wpi_lang_noErr_weaken SpawnOblig TermPost tid E E)
  iapply Hwp $$ Hframe Hpool

/-! ### `LCfgWP` Structural Rules -/

theorem LCfgWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {exits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} :
    LCfgWP κ γt γf TermPost tid F exits th ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F -∗
        cfg_region_wp pc.env TermPost tid
          (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th')) th :=
  .rfl

theorem LCfgWP_adequacy (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LCfgWP κ γt γf TermPost tid F exits th ∗
      LLBCFrame κ γt γf ∗ NaPool γt F ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ LLBCFrame κ γt γf -∗ NaPool γt F -∗
        exits bb th' -∗ threadWP pc.env TermPost tid th') ⊢@{IProp GF}
      threadWP pc.env TermPost tid th := by
  unfold LCfgWP
  iintro ⟨Hwp, Hframe, Hpool, HK⟩
  iapply (cfg_region_wp_adequacy pc.env TermPost tid _ th)
  isplitl [Hwp Hframe Hpool]
  · iapply Hwp $$ Hframe Hpool
  · iintro %bb %th' %hcur ⟨Hframe', Hpool', Hex⟩
    iapply HK $$ [] Hframe' Hpool' Hex
    ipureintro; exact hcur

theorem LCfgWP_exit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (bb : BbName) (th : Thread (BasicMem T)) :
    ⌜th.curBlock? = some bb⌝ ∗ exits bb th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro ⟨%hcur, Hex⟩ Hframe Hpool
  iapply (cfg_region_wp_exit pc.env TermPost tid _ bb th)
  isplitr; · ipureintro; exact hcur
  iframe Hframe Hpool Hex

theorem LCfgWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    ⊢@{IProp GF}
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗ exits2 bb th') -∗
      LCfgWP κ γt γf TermPost tid F exits1 th -∗
      LCfgWP κ γt γf TermPost tid F exits2 th := by
  unfold LCfgWP
  iintro Hw Hwp Hframe Hpool
  iapply (cfg_region_wp_wand pc.env TermPost tid _ _ th)
  isplitl [Hwp Hframe Hpool]
  · iapply Hwp $$ Hframe Hpool
  · iintro %bb %th' %hcur ⟨Hframe', Hpool', Hex1⟩
    iframe Hframe' Hpool'
    iapply Hw $$ [] Hex1
    ipureintro; exact hcur

theorem LCfgWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T))
    (hmono : ∀ bb th', th'.curBlock? = some bb → (exits1 bb th' ⊢@{IProp GF} exits2 bb th')) :
    LCfgWP κ γt γf TermPost tid F exits1 th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits2 th := by
  iintro Hwp
  iapply (LCfgWP_wand κ γt γf TermPost tid exits1 exits2 th) $$ [] Hwp
  iintro %bb %th' %hcur Hex1
  iapply (hmono bb th' hcur) $$ Hex1

theorem LCfgWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    R ∗ LCfgWP κ γt γf TermPost tid F exits th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F (fun bb th' => iprop(R ∗ exits bb th')) th := by
  iintro ⟨HR, Hwp⟩
  iapply (LCfgWP_wand κ γt γf TermPost tid exits _ th) $$ [HR] Hwp
  iintro %bb %th' _ Hex
  iframe HR Hex

theorem LCfgWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    LCfgWP κ γt γf TermPost tid F exits th ∗ R ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F (fun bb th' => iprop(exits bb th' ∗ R)) th := by
  iintro ⟨Hwp, HR⟩
  iapply (LCfgWP_wand κ γt γf TermPost tid exits _ th) $$ [HR] Hwp
  iintro %bb %th' _ Hex
  iframe Hex HR

theorem LCfgWP_fupd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    (|={⊤}=> LCfgWP κ γt γf TermPost tid F exits th) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro Hwp Hframe Hpool
  iapply cfg_region_wp_fupd
  imod Hwp
  imodintro
  iapply Hwp $$ Hframe Hpool

theorem LCfgWP_fupd_exits (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LCfgWP κ γt γf TermPost tid F (fun bb th' => iprop(|={⊤}=> exits bb th')) th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro Hwp Hframe Hpool
  iapply cfg_region_wp_fupd_exits
  iapply (cfg_region_wp_wand pc.env TermPost tid _ _ th)
  isplitl [Hwp Hframe Hpool]
  · iapply Hwp $$ Hframe Hpool
  · iintro %bb %th' _ ⟨Hframe', Hpool', >Hex⟩
    imodintro
    iframe Hframe' Hpool' Hex

theorem LCfgWP_lupd (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {P : IProp GF} {exits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} :
    ⊢@{IProp GF}
      LUpd1 κ γt γf ⊤ F P -∗
      (P -∗ LCfgWP κ γt γf TermPost tid F exits th) -∗
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LUpd1 LUpd LCfgWP
  iintro Hupd Hcont Hframe Hpool
  iapply cfg_region_wp_fupd
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HP⟩
  imodintro
  iapply Hcont $$ HP Hframe' Hpool'

theorem LCfgWP_lupd_exits (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LCfgWP κ γt γf TermPost tid F (fun bb th' => LUpd1 κ γt γf ⊤ F (exits bb th')) th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LUpd1 LUpd LCfgWP
  iintro Hwp Hframe Hpool
  iapply cfg_region_wp_fupd_exits
  iapply (cfg_region_wp_wand pc.env TermPost tid _ _ th)
  isplitl [Hwp Hframe Hpool]
  · iapply Hwp $$ Hframe Hpool
  · iintro %bb %th' _ ⟨Hframe', Hpool', Hupd⟩
    iapply Hupd $$ Hframe' Hpool'

theorem LCfgWP_fupd_naPool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    {P : IProp GF} {exits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} :
    ⊢@{IProp GF}
      (NaPool γt F -∗ |={⊤}=> NaPool γt F ∗ P) -∗
      (P -∗ LCfgWP κ γt γf TermPost tid F exits th) -∗
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro Hupd Hcont Hframe Hpool
  iapply cfg_region_wp_fupd
  imod Hupd $$ Hpool with ⟨Hpool', HP⟩
  imodintro
  iapply Hcont $$ HP Hframe Hpool'

theorem LCfgWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F F_ext : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) (hdisj : F ## F_ext) :
    LCfgWP κ γt γf TermPost tid F exits th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid (F ∪ F_ext) exits th := by
  unfold LCfgWP
  iintro Hwp Hframe HpoolU
  icases (NaPool_union hdisj).mp $$ HpoolU with ⟨Hpool, HpoolExt⟩
  iapply (cfg_region_wp_wand pc.env TermPost tid _ _ th)
  isplitl [Hwp Hframe Hpool HpoolExt]
  · ihave Hreg := Hwp $$ Hframe Hpool
    iapply (cfg_region_wp_frame_r pc.env TermPost tid _ (NaPool γt F_ext) th)
    iframe Hreg HpoolExt
  · iintro %bb %th' _ ⟨⟨Hframe', Hpool', Hex⟩, HpoolExt'⟩
    icases NaPool_disjoint $$ Hpool' HpoolExt' with %hdisj2
    iframe Hframe' Hex
    iapply (NaPool_union hdisj2).mpr
    iframe Hpool' HpoolExt'

theorem LCfgWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F F' : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) (hsub : F ⊆ F') :
    LCfgWP κ γt γf TermPost tid F exits th ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F' exits th := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LCfgWP_naPool_frame κ γt γf TermPost tid exits th LawfulSet.disjoint_diff_right

/-- Open a thread-pinned cancelable non-atomic invariant `NaCInv.na_cinv γt.naPool N γ P`
    across an entire `LCfgWP` CFG region (`F → F \ ↑N`), closing it automatically at all exits. -/
theorem LCfgWP_naCInv_open (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P : IProp GF}
    {exits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)}
    (HNF : ↑N ⊆ F) :
    ⊢@{IProp GF}
      NaCInv.na_cinv γt.naPool N γ P -∗
      NaCInv.own γ q -∗
      (▷ P -∗ LCfgWP κ γt γf TermPost tid (F \ ↑N)
        (fun bb th' => iprop(▷ P ∗ exits bb th')) th) -∗
      LCfgWP κ γt γf TermPost tid F
        (fun bb th' => iprop(NaCInv.own γ q ∗ exits bb th')) th := by
  unfold LCfgWP NaPool
  iintro #Hinv Hown Hbody Hframe Hpool
  iapply cfg_region_wp_fupd
  imod (NaCInv.acc (by simp) HNF) $$ Hinv Hown Hpool with ⟨HP, Hpool', Hclose⟩
  imodintro
  iapply cfg_region_wp_fupd_exits
  iapply (cfg_region_wp_wand pc.env TermPost tid _ _ th)
  isplitl [Hbody HP Hframe Hpool' Hclose]
  · ihave Hreg := Hbody $$ HP Hframe Hpool'
    iapply (cfg_region_wp_frame_r pc.env TermPost tid _ _ th)
    isplitl [Hreg]; · iexact Hreg
    · iexact Hclose
  · iintro %bb %th' _ ⟨⟨Hframe', Hpool'', HP', Hex⟩, Hcl⟩
    imod Hcl $$ [HP' Hpool''] with ⟨Hown', HpoolBack⟩
    · iframe HP' Hpool''
    imodintro
    dsimp only
    iframe Hframe' HpoolBack Hown' Hex

theorem LCfgWP_seq (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    LCfgWP κ γt γf TermPost tid F exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗
        LCfgWP κ γt γf TermPost tid F exits2 th') ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits2 th := by
  unfold LCfgWP
  iintro ⟨H1, H2⟩ Hframe Hpool
  iapply (cfg_region_wp_seq pc.env TermPost tid _ _ th)
  isplitl [H1 Hframe Hpool]
  · iapply H1 $$ Hframe Hpool
  · iintro %bb %th' %hcur ⟨Hframe', Hpool', Hex1⟩
    iapply H2 $$ [] Hex1 Hframe' Hpool'
    ipureintro; exact hcur

theorem LCfgWP_step (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    (LLBCFrame κ γt γf -∗ NaPool γt F -∗
      ▷ WPi (embedLangStep tid (th.stepLang pc.env).run) @>
        langH T (threadWP pc.env TermPost) TermPost; ⊤
        {{ th', ⌜th'.state = .Enabled⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
          LCfgWP κ γt γf TermPost tid F exits th' }}) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro Hstep Hframe Hpool
  iapply (cfg_region_wp_step pc.env TermPost tid _ th)
  ihave Hwp := Hstep $$ Hframe Hpool
  inext
  iapply wpi_wand $$ Hwp
  iintro %th' ⟨%hst, Hf', Hp', Hcont⟩
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hf' Hp'

theorem LCfgWP_stmt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt) :
    ▷ LStmtWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } stmt
        (fun th1 => iprop(∃ init1 fr1,
          ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
          LCfgWP κ γt γf TermPost tid F exits
            { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP LStmtWP
  iintro Hstep Hframe Hpool
  iapply (cfg_region_wp_stmt_wp pc.env TermPost tid _ callers fr up blk stmt hblk hne hstmt)
  inext
  ihave Hwp := Hstep $$ Hframe Hpool
  iapply wpi_wand $$ Hwp
  iintro %th1 ⟨Hframe', Hpool', %init1, %fr1, %⟨hst1, hena1⟩, Hcont⟩
  iexists init1, fr1
  isplitr; · ipureintro; exact ⟨hst1, hena1⟩
  iapply Hcont $$ Hframe' Hpool'

theorem LCfgWP_goto (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro Hcont Hframe Hpool
  iapply (cfg_region_wp_goto pc.env TermPost tid _ callers fr up blk target hblk heq hterm)
  inext
  iapply Hcont $$ Hframe Hpool

theorem LCfgWP_switch (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback) :
    ▷ LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } value
        (fun val _ => iprop(∃ v th2,
          ⌜val = .Int v ∧
            ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
            th2.state = .Enabled⌝ ∗
          LCfgWP κ γt γf TermPost tid F exits th2)) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP LValWP
  iintro Hval Hframe Hpool
  iapply (cfg_region_wp_switch_wp pc.env TermPost tid _ callers fr up blk value cases fallback hblk heq hterm)
  inext
  ihave Hwp := Hval $$ Hframe Hpool
  iapply wpi_wand $$ Hwp
  iintro %res
  rcases res with ⟨⟨val, ty⟩, th1⟩
  iintro ⟨%hth1, Hframe', Hpool', %v, %th2, %⟨hval, hjmp, hena⟩, Hcont⟩
  subst th1
  iexists v, th2
  isplitr; · ipureintro; exact ⟨hval, hjmp, hena⟩
  iapply Hcont $$ Hframe' Hpool'

/-- Helper evaluating a list of value expressions via `SpecList.mapStateM` in `LLBCFrame` + `NaPool`
    (matching MiniRust's `evalTerminatorLang (.Intrinsic ...)` argument-evaluation order). -/
noncomputable def LValTypedListWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (ves : List ValueExpr)
    (Φ : List (MrValue × Ty) → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    WPi (embedLangStep tid
      (SpecList.mapStateM ves self fun arg th => th.evalValueLang pc.env arg).run) @>
      langH T SpawnOblig TermPost; E
      {{ fun (evalArgs, th1) =>
        iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ evalArgs) }})

theorem LValTypedListWP_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F F self []
        (fun evalArgs => iprop(⌜evalArgs = []⌝)) := by
  unfold LValTypedListWP
  iintro _ Hframe Hpool
  dsimp only [SpecList.mapStateM, Pure.pure, ExceptT.pure, Specr.ITree.pure, ExceptT.run, ExceptT.mk]
  rw [embedLangStep_ret_ok]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  ipureintro; rfl

theorem LValTypedListWP_cons (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (e : ValueExpr) (rest : List ValueExpr)
    (Φ : List (MrValue × Ty) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self e
        (fun mv mty => LValTypedListWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self rest
          (fun mvs => Φ ((mv, mty) :: mvs)))) :
    P ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (e :: rest) Φ := by
  unfold LValTypedListWP
  iintro HP Hframe Hpool
  have hcons : SpecList.mapStateM (e :: rest) self (fun arg th => th.evalValueLang pc.env arg) = (do
      let (v, th1) ← self.evalValueLang pc.env e
      let (vs, th2) ← SpecList.mapStateM rest th1 (fun arg th => th.evalValueLang pc.env arg)
      return (v :: vs, th2)) := rfl
  rw [hcons]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E)
  have hstep' := hstep
  unfold LValWP at hstep'
  ihave H1 := hstep' $$ HP Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨v, ty⟩, th1⟩
  iintro ⟨%hth1, Hf1, Hp1, Hrest⟩
  subst th1
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E)
  unfold LValTypedListWP
  ihave H2 := Hrest $$ Hf1 Hp1
  iapply wpi_wand $$ H2
  iintro %res2 ⟨%hth2, Hf2, Hp2, HΦ⟩
  rcases res2 with ⟨vs, th2⟩
  dsimp only at hth2; subst th2
  rw [embedLangStep_pure]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem LValTypedListWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} :
    LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        WPi (embedLangStep tid
          (SpecList.mapStateM ves self fun arg th => th.evalValueLang pc.env arg).run) @>
          langH T SpawnOblig TermPost; E
          {{ fun (evalArgs, th1) =>
            iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ evalArgs) }} :=
  .rfl

theorem LValTypedListWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ValueExpr}
    {Φ Ψ : SpecList (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      (∀ evalArgs, Φ evalArgs -∗ Ψ evalArgs) -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self args Φ -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self args Ψ := by
  unfold LValTypedListWP
  iintro Hwand Hwp Hf Hp
  ihave H1 := Hwp $$ Hf Hp
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hf', Hp', HΦ⟩
  isplitr; · ipureintro; exact hth
  iframe Hf' Hp'
  iapply Hwand $$ HΦ

theorem LValTypedListWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ Ψ : SpecList (MrValue × Ty) → IProp GF}
    (h : ∀ evalArgs, Φ evalArgs ⊢@{IProp GF} Ψ evalArgs) :
    LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Ψ := by
  iintro Hwp
  iapply (LValTypedListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %evalArgs HΦ; iapply h $$ HΦ

theorem LValTypedListWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {R : IProp GF} {Φ : SpecList (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      R ∗ LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves
        (fun evalArgs => iprop(R ∗ Φ evalArgs)) := by
  iintro ⟨HR, Hwp⟩
  iapply (LValTypedListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %evalArgs HΦ
  iframe HR HΦ

theorem LValTypedListWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} {R : IProp GF} :
    ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ∗ R -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves
        (fun evalArgs => iprop(Φ evalArgs ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply (LValTypedListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %evalArgs HΦ
  iframe HΦ HR

theorem LValTypedListWP_fupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} :
    (|={E}=> LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ) ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LValTypedListWP
  iintro Hwp Hframe Hpool
  imod Hwp
  iapply Hwp $$ Hframe Hpool

theorem LValTypedListWP_fupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} :
    LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves
      (fun evalArgs => iprop(|={E}=> Φ evalArgs)) ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LValTypedListWP
  iintro Hwp Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', >HΦ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool' HΦ

theorem LValTypedListWP_lupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {R : IProp GF} {Φ : SpecList (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      LUpd κ γt γf E E F₁ F₁' R -∗
      (R -∗ LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁' F₂ self ves Φ) -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LUpd LValTypedListWP
  iintro Hupd Hcont Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HR⟩
  iapply Hcont $$ HR Hframe' Hpool'

theorem LValTypedListWP_lupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ Ψ : SpecList (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ -∗
      (∀ evalArgs, Φ evalArgs -∗ LUpd κ γt γf E E F₂ F₃ (Ψ evalArgs)) -∗
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self ves Ψ := by
  unfold LUpd LValTypedListWP
  iintro Hwp Hcont Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  imod Hcont $$ %res.1 HΦ Hframe' Hpool' with ⟨Hframe'', Hpool'', HΨ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe'' Hpool'' HΨ

theorem LValTypedListWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F_ext : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} (hdisj : F₁ ## F_ext) :
    LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E (F₁ ∪ F_ext) (F₂ ∪ F_ext) self ves Φ := by
  unfold LValTypedListWP
  iintro Hwp Hframe HpoolU
  icases (NaPool_union hdisj).mp $$ HpoolU with ⟨Hpool1, HpoolExt⟩
  ihave H1 := Hwp $$ Hframe Hpool1
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool2, HΦ⟩
  icases NaPool_disjoint $$ Hpool2 HpoolExt with %hdisj2
  isplitr; · ipureintro; exact hth
  iframe Hframe' HΦ
  iapply (NaPool_union hdisj2).mpr
  iframe Hpool2 HpoolExt

theorem LValTypedListWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} (hsub : F₁ ⊆ F₁') :
    LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₁ self ves Φ ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁' F₁' self ves Φ := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LValTypedListWP_naPool_frame κ γt γf SpawnOblig TermPost tid LawfulSet.disjoint_diff_right

theorem LValTypedListWP_noErr_weaken (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : SpecList ValueExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} :
    LValTypedListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LValTypedListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LValTypedListWP
  iintro Hwp Hframe Hpool
  iapply (wpi_lang_noErr_weaken SpawnOblig TermPost tid E E)
  iapply Hwp $$ Hframe Hpool

theorem LValTypedListWP_nil_post (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (Φ : SpecList (MrValue × Ty) → IProp GF) :
    Φ [] ⊢@{IProp GF} LValTypedListWP κ γt γf SpawnOblig TermPost tid E F F self [] Φ := by
  iintro HΦ
  ihave Hnil := LValTypedListWP_nil κ γt γf SpawnOblig TermPost tid (E := E) (F := F) self $$ []
  · itrivial
  iapply (LValTypedListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HΦ] Hnil
  iintro %evalArgs %heq
  subst heq
  iexact HΦ

theorem LCfgWP_abort (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort arguments ret_expr next_block) :
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    ▷ LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self ret_expr
        (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
          self arguments (fun _ => TermPost .Abort)) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F₁ exits self := by
  intro self
  unfold LCfgWP
  iintro Hstep Hframe Hpool
  iapply (cfg_region_wp_abort pc.env TermPost tid _ callers fr up blk arguments ret_expr next_block
    hblk heq hterm (iprop(LLBCFrame κ γt γf ∗ NaPool γt F₁ ∗
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self ret_expr
        (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
          self arguments (fun _ => TermPost .Abort)))))
  · iintro ⟨Hf1, Hp1, Hpl⟩
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hpl Hf1 Hp1
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨p, ty⟩, th1⟩
    iintro ⟨%hth1, Hf2, Hp2, Hargs⟩
    subst th1
    ihave H2 := LValTypedListWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$
      Hargs Hf2 Hp2
    iapply wpi_wand $$ H2
    iintro %res2 ⟨_, _, _, Habort⟩
    iexact Habort
  · inext
    iframe Hframe Hpool Hstep

theorem LCfgWP_unreachable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Unreachable) :
    iprop(False) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro Hf _ _
  iapply (cfg_region_wp_unreachable pc.env TermPost tid _ callers fr up blk hblk heq hterm)
  iexact Hf

theorem LCfgWP_loop (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗
          LCfgWP κ γt γf TermPost tid F exits th') -∗
        LCfgWP κ γt γf TermPost tid F exits th) ⊢@{IProp GF}
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro #Hstep %th %hcur Hinv Hframe Hpool
  let Inv' (t : Thread (BasicMem T)) : IProp GF :=
    iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ Inv t)
  iapply (cfg_region_wp_loop pc.env TermPost tid header Inv'
    (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th')))
  · iintro !> %t %hcur_t ⟨Hf_t, Hp_t, Hinv_t⟩ Hih
    iapply Hstep $$ [] Hinv_t [Hih] Hf_t Hp_t
    · ipureintro; exact hcur_t
    · inext
      iintro %t' %hcur_t' Hinv_t' Hf_t' Hp_t'
      iapply Hih $$ [] [Hf_t' Hp_t' Hinv_t']
      · ipureintro; exact hcur_t'
      · dsimp only [Inv']; iframe Hf_t' Hp_t' Hinv_t'
  · ipureintro; exact hcur
  · dsimp only [Inv']; iframe Hframe Hpool Hinv

theorem LCfgWP_loop_step (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F : CoPset)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        LLBCFrame κ γt γf -∗ NaPool γt F -∗
        WPi (embedLangStep tid (th.stepLang pc.env).run) @>
          langH T (threadWP pc.env TermPost) TermPost; ⊤
          {{ th1, ⌜th1.state = .Enabled⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
            LCfgWP κ γt γf TermPost tid F
              (fun bb th2 => iprop((⌜bb = header⌝ ∗ Inv th2) ∨ exits bb th2)) th1 }}) ⊢@{IProp GF}
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        LCfgWP κ γt γf TermPost tid F exits th := by
  unfold LCfgWP
  iintro #Hstep %th %hcur Hinv Hframe Hpool
  let Inv' (t : Thread (BasicMem T)) : IProp GF :=
    iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ Inv t)
  iapply (cfg_region_wp_loop_step pc.env TermPost tid header Inv'
    (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th')))
  · iintro !> %t %hcur_t ⟨Hf_t, Hp_t, Hinv_t⟩
    ihave Hwp := Hstep $$ [] Hinv_t Hf_t Hp_t
    · ipureintro; exact hcur_t
    iapply wpi_wand $$ Hwp
    iintro %th1 ⟨%hst1, Hf1, Hp1, Hreg⟩
    isplitr; · ipureintro; exact hst1
    iapply (cfg_region_wp_wand pc.env TermPost tid _ _ th1)
    isplitl [Hreg Hf1 Hp1]
    · iapply Hreg $$ Hf1 Hp1
    · iintro %bb %th2 _ ⟨Hf2, Hp2, (⟨%hbb, Hinv2⟩ | Hex2)⟩
      · ileft; isplitr; · ipureintro; exact hbb
        dsimp only [Inv']; iframe Hf2 Hp2 Hinv2
      · iright; iframe Hf2 Hp2 Hex2
  · ipureintro; exact hcur
  · dsimp only [Inv']; iframe Hframe Hpool Hinv

end CoreStmtAndCfgWP

/-! ## Section 2: Statement Rules (`LStmtWP`) -/

section StatementRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem lstmt_intro {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {TermPost : TerminationInfo → IProp GF}
    {tid : ThreadId} {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)}
    {stmt : Statement} {Φ : Thread (BasicMem T) → IProp GF} {P : IProp GF}
    (h : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalStatementLang pc.env stmt).run) @>
        langH T SpawnOblig TermPost; E
        {{ th', LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ th' }}) :
    P ⊢@{IProp GF} LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self stmt Φ := by
  unfold LStmtWP; iintro HP Hf Hp; iapply h; iframe HP Hf Hp

private theorem lstmt_place_step_sub {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {tid : ThreadId} {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)}
    {target : PlaceExpr} {Ψ : MrPlace → Ty → IProp GF} {P : IProp GF}
    {post1 : (MrPlace × Ty) × Thread (BasicMem T) → IProp GF}
    (hplace : P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target Ψ)
    (hpost : ∀ p ty, iprop(LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Ψ p ty) ⊢ post1 ((p, ty), self)) :
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env target).run) @>
        langH T SpawnOblig NoErrPost; E {{ post1 }} := by
  iintro ⟨HP, Hf, Hp⟩
  have hplace' := hplace
  unfold LPlaceWP at hplace'
  ihave H1 := hplace' $$ HP Hf Hp
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hf', Hp', HΨ⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩; dsimp only at hth; subst hth
  iapply hpost; iframe Hf' Hp' HΨ

private theorem lstmt_place_val_step_sub {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {tid : ThreadId} {E F₁ F₂ F₃ : CoPset} {self : Thread (BasicMem T)}
    {dst : PlaceExpr} {src : ValueExpr}
    {Ψ : MrPlace → Ty → MrValue → Ty → IProp GF} {P : IProp GF}
    {post1 : (MrPlace × Ty) × Thread (BasicMem T) → IProp GF}
    {post2 : MrPlace → Ty → (MrValue × Ty) × Thread (BasicMem T) → IProp GF}
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self dst
        (fun p pty => LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self src (Ψ p pty)))
    (hmid : ∀ p pty,
      WPi (embedLangStep tid (self.evalValueLang pc.env src).run) @>
        langH T SpawnOblig NoErrPost; E {{ post2 p pty }} ⊢ post1 ((p, pty), self))
    (hpost : ∀ p pty v vty,
      iprop(LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Ψ p pty v vty) ⊢ post2 p pty ((v, vty), self)) :
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env dst).run) @>
        langH T SpawnOblig NoErrPost; E {{ post1 }} := by
  iintro ⟨HP, Hf, Hp⟩
  have hstep' := hstep
  unfold LPlaceWP at hstep'
  ihave H1 := hstep' $$ HP Hf Hp
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨p, pty⟩, th1⟩
  iintro ⟨%hth1, Hf1, Hp1, Hsrc⟩
  subst th1
  iapply hmid
  ihave H2 := LValWP_elim κ γt γf SpawnOblig NoErrPost tid $$ Hsrc Hf1 Hp1
  iapply wpi_wand $$ H2
  iintro %res2
  rcases res2 with ⟨⟨v, vty⟩, th2⟩
  iintro ⟨%hth2, Hf2, Hp2, HΨ⟩
  subst th2
  iapply hpost; iframe Hf2 Hp2 HΨ

theorem lstmt_assign_uninit_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self dst
        (fun p ty_dst =>
          LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self src
            (fun v ty_src =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                val_valid T pc.env v ty_dst ∗
                (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self (.Assign dst src) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_assign_uninit_live SpawnOblig TermPost tid self pc.env dst src _ _)
  refine lstmt_place_val_step_sub hstep (fun _ _ => .rfl) (fun p ty_dst v ty_src => ?_)
  iintro ⟨Hf', Hp', %hp, Huninit, Hv, Hwand⟩
  isplitr; · ipureintro; exact hp
  isplitl [Huninit]; · iexact Huninit
  isplitl [Hv]; · iexact Hv
  iintro Hlive'
  iframe Hf' Hp'
  iapply Hwand $$ Hlive'

theorem lstmt_assign_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self dst
        (fun p ty_dst =>
          LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self src
            (fun v ty_src => ∃ v_old,
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts T pc.env p (.own 1) v_old ty_dst ∗
                val_valid T pc.env v ty_dst ∗
                (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self (.Assign dst src) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_assign_live SpawnOblig TermPost tid self pc.env dst src _ _)
  refine lstmt_place_val_step_sub hstep (fun _ _ => .rfl) (fun p ty_dst v ty_src => ?_)
  iintro ⟨Hf', Hp', %v_old, %hp, Hlive, Hv, Hwand⟩
  iexists v_old
  isplitr; · ipureintro; exact hp
  isplitl [Hlive]; · iexact Hlive
  isplitl [Hv]; · iexact Hv
  iintro Hlive'
  iframe Hf' Hp'
  iapply Hwand $$ Hlive'

theorem lstmt_setDiscriminant_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (value : Int)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hdst : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self dst
        (fun p ty => iprop(∃ variants discr_ty disc size align var data,
          ⌜ty = .Enum variants discr_ty disc size align ∧
            ty.Wf T pc.env.prog ∧
            variants.get value = some var ∧
            align.isAligned p.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_pts T pc.env p (.own 1) data var.ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p (.own 1) (.Variant value data) ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.SetDiscriminant dst value) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_setDiscriminant_live SpawnOblig TermPost tid self pc.env dst value _ _)
  refine lstmt_place_step_sub hdst (fun p ty => ?_)
  iintro ⟨Hf', Hp', %variants, %dt, %disc, %sz, %al, %var, %data, %hp, Hdata, Hinb, Hwand⟩
  iexists variants, dt, disc, sz, al, var, data
  isplitr; · ipureintro; exact hp
  isplitl [Hdata]; · iexact Hdata
  isplitl [Hinb]; · iexact Hinb
  iintro Hvar
  iframe Hf' Hp'
  iapply Hwand $$ Hvar

theorem lstmt_deinit_uninit_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self place
        (fun p ty =>
          iprop(live_place_pts_uninit T pc.env p (.own 1) ty ∗
            (live_place_pts_uninit T pc.env p (.own 1) ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Deinit place) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_deinit_uninit_live SpawnOblig TermPost tid self pc.env place _ _)
  refine lstmt_place_step_sub hplace (fun p ty => ?_)
  iintro ⟨Hf', Hp', Huninit, Hwand⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'
  iframe Hf' Hp'
  iapply Hwand $$ Huninit'

theorem lstmt_deinit_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self place
        (fun p ty => ∃ v,
          iprop(live_place_pts T pc.env p (.own 1) v ty ∗
            (live_place_pts_uninit T pc.env p (.own 1) ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Deinit place) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_deinit_live SpawnOblig TermPost tid self pc.env place _ _)
  refine lstmt_place_step_sub hplace (fun p ty => ?_)
  iintro ⟨Hf', Hp', %v, Hlive, Hwand⟩
  iexists v
  isplitl [Hlive]; · iexact Hlive
  iintro Huninit'
  iframe Hf' Hp'
  iapply Hwand $$ Huninit'

theorem lstmt_validate_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr) (fn_entry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self place
        (fun p ty =>
          iprop(∃ (v : MrValue) (D : IProp GF),
            ⌜ty.Wf T pc.env.prog ∧ Target.WidePtrWf T ∧
              (∃ init frame, self.stack = init ++ [frame]) ∧
              (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
                langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
            live_place_pts T pc.env p (.own 1) v ty ∗ D ∗
            (live_place_pts T pc.env p (.own 1) v ty ∗ D -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Validate place fn_entry) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_validate_live SpawnOblig TermPost tid self pc.env place fn_entry _ _)
  refine lstmt_place_step_sub hplace (fun p ty => ?_)
  iintro ⟨Hf', Hp', %v, %D, %hp, Hlive, HD, Hwand⟩
  iexists v, D
  isplitr; · ipureintro; exact hp
  isplitl [Hlive]; · iexact Hlive
  isplitl [HD]; · iexact HD
  iintro ⟨Hlive', HD'⟩
  iframe Hf' Hp'
  iapply Hwand
  iframe Hlive' HD'

/-- `Statement.Validate` rule in `LStmtWP` for `noSafePtrs` types (`ty.hasNoSafePtrs = true`),
    discharging `checkValueDerefLang` automatically via `iwp_checkValueDerefLang_of_noSafePtrs`. -/
theorem lstmt_validate_noSafePtrs_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr) (fn_entry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self place
        (fun p ty =>
          iprop(∃ (v : MrValue),
            ⌜ty.Wf T pc.env.prog ∧ Target.WidePtrWf T ∧ ty.hasNoSafePtrs = true ∧
              (∃ init frame, self.stack = init ++ [frame])⌝ ∗
            live_place_pts T pc.env p (.own 1) v ty ∗
            (live_place_pts T pc.env p (.own 1) v ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Validate place fn_entry) Φ := by
  refine lstmt_validate_live κ γt γf SpawnOblig TermPost tid self place fn_entry Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p %ty ⟨%v, %⟨hwf, hwide, hno, hstk⟩, Hlive, Hwand⟩
  icases live_place_pts_decode pc.env p (.own 1) v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  iexists v, iprop(val_valid T pc.env v ty)
  isplitr
  · ipureintro
    refine ⟨hwf, hwide, hstk, ?_⟩
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := ⊤)
      pc.env v ty hno $$ Hv'
    iapply wpi_wand $$ Hdf
    iintro %u _; cases u; iexact Hv'
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  isplitr [Hwand]; · iexact Hv
  iintro ⟨Hlive', _⟩
  iapply Hwand $$ Hlive'

theorem lstmt_placeMention (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self place
        (fun _ _ => Φ self)) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.PlaceMention place) Φ := by
  refine lstmt_intro ?_
  iapply (iwp_evalStatement_placeMention SpawnOblig TermPost tid (Ms := E) self pc.env place _ _)
  refine lstmt_place_step_sub hplace (fun _ _ => ?_)
  iintro ⟨Hf', Hp', HΦ⟩
  dsimp only
  iframe Hf' Hp' HΦ

/-! ### `StorageLive` & `StorageDead` Frame-Registration Rules -/

/-- Unconditional fresh `Statement.StorageLive` rule (working uniformly for both `sz = 0` and
    `sz > 0`, even when other locals in `LLBCFrame` are borrowed): allocates a fresh stack slot
    `id ∉ allocIdsOf Ω` via `iwp_evalStatement_storageLive_fresh_ids` and registers `(.alloc id)`
    into `LLBCFrame κ γt γf` with `.bot` via `frame_insert_fresh_stack_slot_uninit`. -/
theorem lstmt_storageLive_fresh (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hstack : self.stack = init ++ [frame])
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some rty.ty)
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive ⟨mkName x⟩)
        (fun th' => iprop(∃ (id : AllocId) (ba : Address),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with stack := init ++ [{ frame with
              locals := frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) } }] }⌝ ∗
          localPlace T { frame with
            locals := frame.locals.insertOnly ⟨mkName x⟩
              { addr := ba, provenance := some (id, ()) } } x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty .bot)) := by
  have hidx : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret rty.ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hlay_ret : rty.ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T rty.ty (.Sized sz al) hlay
  have hsz : Target.validSize T sz = true :=
    ty_wf_layout_sized_validSize T pc.env.prog rty.ty sz al hwf hlay
  have hrem : frame.locals.remove ⟨mkName x⟩ = (none, frame.locals) :=
    specMap_remove_none_of_get_none frame.locals ⟨mkName x⟩ hget
  unfold LStmtWP
  iintro _ Hframe Hpool
  icases LLBCFrame.alloc_infos_acc κ γt γf $$ Hframe with ⟨%Ω, #Hinfos, Hauth, Hcells⟩
  iapply wpi_fupd
  ihave Hsl := iwp_evalStatement_storageLive_fresh_ids SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame ⟨mkName x⟩ rty.ty sz al frame.locals (allocIdsOf Ω)
    hstack hidx hlay_ret hrem hsz $$ Hinfos
  iapply wpi_wand $$ Hsl
  iintro %th' ⟨%id, %ba, ⟨%hfresh, %hgt, %hal, %hinb, %hth⟩, #Hinfo, Halive, Hslice⟩
  ihave ⟨Htok, Huninit⟩ := live_place_pts_uninit_of_whole_alloc pc.env id .Stack ba sz al
    (List.replicate sz.bytesNat .Uninit) rty.ty hlay List.length_replicate hal $$ [Halive Hslice]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    have hz0 : (⟨0⟩ : Offset) = Size.ZERO := rfl
    rw [← hz0]; iexact Hslice
  imod (frame_insert_fresh_stack_slot_uninit κ γt γf Ω hfresh hres hlay) $$
    Hauth Hcells Htok [Huninit] with ⟨Hframe', Hown⟩
  · rw [stackPlace_eq]; iexact Huninit
  imodintro
  iframe Hframe' Hpool
  iexists id, ba
  isplitr; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  isplitr [Hown]
  · unfold localPlace
    isplitr
    · ipureintro
      exact ⟨hfty, LLBC.IrisExt.specMap_get_insertOnly_self frame.locals ⟨mkName x⟩
        { addr := ba, provenance := some (id, ()) }⟩
    · iexact Hinfo
  · iexact Hown

/-- Unconditional reuse `Statement.StorageLive` rule (working uniformly for both `sz = 0` and
    `sz > 0`, even when other locals in `LLBCFrame` are borrowed): unregisters `old_id` via
    `lupd_loc_free_stack`, executes `iwp_evalStatement_storageLive_reuse_raw_fresh_ids`, and
    registers `new_id ∉ allocIdsOf Ω` into `LLBCFrame κ γt γf` with `.bot`. -/
theorem lstmt_storageLive_reuse_uninit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (old_id : AllocId) (old_ba : Address)
    (hstack : self.stack = init ++ [frame])
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog) :
    localPlace T frame x old_id old_ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc old_id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive ⟨mkName x⟩)
      (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
        ⌜new_ptr.provenance = some (new_id, ()) ∧
          0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
          SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          th' = { self with stack := init ++ [{ frame with
            locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
        localPlace T { frame with
          locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }
          x new_id new_ptr.addr rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc new_id) pty .bot)) := by
  iintro #Hloc Hown_old
  unfold localPlace
  icases Hloc with ⟨⟨%hfty, %hget⟩, #Hinfo_old⟩
  unfold LStmtWP
  iintro Hframe Hpool
  iapply wpi_fupd
  ihave Hfree := lupd_loc_free_stack κ γt γf old_id pty $$ Hown_old
  unfold LUpd1 LUpd
  imod Hfree $$ Hframe Hpool with ⟨Hframe1, Hpool1, %ba', %sz', %al', %rty', ⟨%hres', %hlay'⟩, Htok_old, Huninit_old⟩
  have hrty : rty' = rty := by rw [hres] at hres'; cases hres'; rfl
  subst rty'
  icases stackSlotTok_extract_info old_id .Stack ba' sz' al' $$ Htok_old with ⟨Htok_old', #Hinfo'⟩
  ihave %heq := alloc_info_agree (T := T) old_id .Stack .Stack ba' old_ba sz' sz al' al $$ Hinfo' Hinfo_old
  obtain ⟨_, rfl, rfl, rfl⟩ := heq
  let old_ptr : ThinPointer (BasicProvenance Unit) := { addr := ba', provenance := some (old_id, ()) }
  icases live_place_pts_uninit_to_whole_alloc pc.env old_id .Stack ba' sz' al' rty.ty hlay' $$
      [Htok_old' Huninit_old] with ⟨%old_bs, %hlen, _, Halive_old, Hslice_old⟩
  · isplitl [Htok_old']; · iexact Htok_old'
    rw [stackPlace_eq]; iexact Huninit_old
  icases LLBCFrame.alloc_infos_acc κ γt γf $$ Hframe1 with ⟨%Ω, #Hinfos, Hauth, Hcells⟩
  ihave Hsl := iwp_evalStatement_storageLive_reuse_raw_fresh_ids SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame ⟨mkName x⟩ rty.ty sz' al' old_ptr old_id old_bs (allocIdsOf Ω)
    hstack hfty hlay' hwf hget rfl hlen $$ [Halive_old Hslice_old]
  · isplitr; · iexact Hinfos
    isplitr; · iexact Hinfo_old
    iframe Halive_old Hslice_old
  iapply wpi_wand $$ Hsl
  iintro %th' ⟨%new_id, %new_ptr, ⟨%hfresh, %hnp, %hgt, %hal, %hinb, %hth⟩, #Hni, Hal, Hraw_new⟩
  unfold place_pts_raw
  icases Hraw_new with ⟨%nid', %nkind', %nba', %nasz', %naal', %noff', %nsz', %nal',
    ⟨_, %hnprov', %hnoff', %hnlay', _, _, %hnlen'⟩, #Hni', Hnsl⟩
  have hnid : nid' = new_id := by
    simp only [ThinPointer.widen] at hnp hnprov'
    rw [hnp] at hnprov'; cases hnprov'; rfl
  subst nid'
  ihave %heq_new := alloc_info_agree (T := T) new_id .Stack nkind' new_ptr.addr nba' sz' nasz' al' naal' $$
    Hni Hni'
  obtain ⟨_, rfl, _, _⟩ := heq_new
  have hoff0 : noff' = Size.ZERO := by
    cases noff' with | mk ob =>
    congr 1
    have hob : (ob : Int) = 0 := by simpa [Size.bytes, ThinPointer.widen] using hnoff'
    exact Int.ofNat.inj hob
  subst hoff0
  have hnsz : nsz' = sz' := by rw [hlay'] at hnlay'; cases hnlay'; rfl
  subst nsz'
  have hlen_rep : (List.replicate sz'.bytesNat (.Uninit : ByteVal)).length = sz'.bytesNat :=
    List.length_replicate
  ihave ⟨Htok_new, Huninit_new⟩ := live_place_pts_uninit_of_whole_alloc pc.env new_id
    .Stack new_ptr.addr sz' al' (List.replicate sz'.bytesNat (.Uninit : ByteVal)) rty.ty hlay'
    hlen_rep hal $$ [Hal Hnsl]
  · isplitr; · iexact Hni
    isplitl [Hal]; · iexact Hal
    iexact Hnsl
  imod (frame_insert_fresh_stack_slot_uninit κ γt γf Ω hfresh hres hlay') $$
    Hauth Hcells Htok_new [Huninit_new] with ⟨Hframe2, Hown_new⟩
  · rw [stackPlace_eq]; iexact Huninit_new
  imodintro
  iframe Hframe2 Hpool1
  iexists new_id, new_ptr
  isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, hth⟩
  isplitr [Hown_new]
  · have hnew_ptr_eq : new_ptr = { addr := new_ptr.addr, provenance := some (new_id, ()) } := by
      cases new_ptr; dsimp only at hnp; subst hnp; rfl
    isplitr
    · ipureintro
      refine ⟨hfty, ?_⟩
      have hself := LLBC.IrisExt.specMap_get_insertOnly_self (frame.locals.remove ⟨mkName x⟩).2 ⟨mkName x⟩ new_ptr
      conv => rhs; rw [← hnew_ptr_eq]
      exact hself
    · iexact Hni
  · iexact Hown_new

/-- Unregister `locOwn γf (.alloc id) pty .bot` from `LLBCFrame` via `lupd_loc_free_stack` and
    deallocate local `x` via `iwp_evalStatement_storageDead_uninit_live`. -/
theorem lstmt_storageDead_uninit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (id : AllocId) (ba : Address)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hrem : frame.locals.remove ⟨mkName x⟩ = (some ptr, locals')) :
    localPlace T frame x id ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead ⟨mkName x⟩)
      (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  iintro #Hloc Hown
  unfold localPlace
  icases Hloc with ⟨⟨%hfty, %hget⟩, #Hinfo⟩
  have hptr : ptr = { addr := ba, provenance := some (id, ()) } :=
    specMap_remove_some_eq_get frame.locals ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }
      ptr locals' hget hrem
  subst hptr
  have hidx : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret rty.ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  unfold LStmtWP
  iintro Hframe Hpool
  iapply wpi_fupd
  ihave Hfree := lupd_loc_free_stack κ γt γf id pty $$ Hown
  unfold LUpd1 LUpd
  imod Hfree $$ Hframe Hpool with ⟨Hframe', Hpool', %ba', %sz', %al', %rty', ⟨%hres', %hlay'⟩, Htok, Huninit⟩
  have hrty : rty' = rty := by rw [hres] at hres'; cases hres'; rfl
  subst rty'
  icases stackSlotTok_extract_info id .Stack ba' sz' al' $$ Htok with ⟨Htok', #Hinfo'⟩
  ihave %heq := alloc_info_agree (T := T) id .Stack .Stack ba' ba sz' sz al' al $$ Hinfo' Hinfo
  obtain ⟨_, rfl, rfl, rfl⟩ := heq
  have hplace_eq : stackPlace id ba' =
      { ptr := ({ addr := ba', provenance := some (id, ()) } :
        ThinPointer (BasicProvenance Unit)).widen none, aligned := true } := rfl
  ihave Hsd := iwp_evalStatement_storageDead_uninit_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame ⟨mkName x⟩ rty.ty sz' al' { addr := ba', provenance := some (id, ()) }
    locals' id hstack hidx hlay' hrem rfl $$ [Htok' Huninit]
  · isplitl [Htok']; · iexact Htok'
    rw [← hplace_eq]; iexact Huninit
  iapply wpi_wand $$ Hsd
  iintro %th' %hth
  imodintro
  iframe Hframe' Hpool'
  ipureintro; exact hth

/-- `Statement.StorageDead` rule when local `x` is not live in `frame.locals`. -/
theorem lstmt_storageDead_none (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead ⟨mkName x⟩)
        (fun th' => iprop(⌜th' = self⌝)) := by
  have hidx : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hlay : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  have hrem : frame.locals.remove ⟨mkName x⟩ = (none, frame.locals) :=
    specMap_remove_none_of_get_none frame.locals ⟨mkName x⟩ hget
  unfold LStmtWP
  iintro _ Hframe Hpool
  ihave Hsd := iwp_evalStatement_storageDead_none SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame ⟨mkName x⟩ ty sz al frame.locals hstack hidx hlay hrem
  iapply wpi_wand $$ [Hsd]
  · iapply Hsd; itrivial
  · iintro %th' %hth
    iframe Hframe Hpool
    ipureintro
    rw [hth]
    have hfr : ({ frame with locals := frame.locals } : StackFrame (BasicMem T)) = frame := by
      cases frame; rfl
    rw [hfr, ← hstack]

/-! ### Raw / Untracked `StorageLive` & `StorageDead` Rules -/

/-- Raw (untracked-slot) fresh `Statement.StorageLive` rule lifting
    `iwp_evalStatement_storageLive_live` into `LStmtWP`. -/
theorem lstmt_storageLive_raw_fresh (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty)
    (sz : Size) (al : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T sz = true) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (id : AllocId) (addr : Address),
          ⌜addr > 0 ∧ al.isAligned addr = true ∧
            SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          stackSlotTok T id .Stack addr sz al ∗
          live_place_pts_uninit T pc.env
            { ptr := ({ addr := addr, provenance := some (id, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty)) := by
  unfold LStmtWP
  iintro _ Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al locals' hstack hfty hlay_opt hrem hsz $$ []
  · itrivial
  iapply wpi_wand $$ Hsl
  iintro %th' Hpost
  iframe Hframe Hpool Hpost

/-- Raw (untracked-slot) reuse `Statement.StorageLive` rule consuming uninitialized
    `stackSlotTok ∗ live_place_pts_uninit` (`iwp_evalStatement_storageLive_reuse_uninit_live`). -/
theorem lstmt_storageLive_raw_reuse_uninit (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_reuse_uninit_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al old_ptr old_id hstack hfty hlay_opt hwf hloc hprov $$ Hpre
  iapply wpi_wand $$ Hsl
  iintro %th' Hpost
  iframe Hframe Hpool Hpost

/-- Raw (untracked-slot) reuse `Statement.StorageLive` rule consuming initialized
    `stackSlotTok ∗ live_place_pts` (`iwp_evalStatement_storageLive_reuse_pts_live`). -/
theorem lstmt_storageLive_raw_reuse_live (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_reuse_pts_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al old_ptr old_id v_old hstack hfty hlay_opt hwf hloc hprov $$ Hpre
  iapply wpi_wand $$ Hsl
  iintro %th' Hpost
  iframe Hframe Hpool Hpost

/-- Unified raw (untracked-slot) `Statement.StorageLive` rule handling both `none` and `some old_ptr`
    (`iwp_evalStatement_storageLive_any_live`). -/
theorem lstmt_storageLive_raw_any (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog) :
    (match frame.locals.get loc with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_any_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al hstack hfty hlay_opt hwf $$ Hpre
  iapply wpi_wand $$ Hsl
  iintro %th' Hpost
  iframe Hframe Hpool Hpost

/-- Raw (untracked-slot) `Statement.StorageDead` rule consuming uninitialized
    `stackSlotTok ∗ live_place_pts_uninit` (`iwp_evalStatement_storageDead_uninit_live`). -/
theorem lstmt_storageDead_raw_uninit (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead loc)
        (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsd := iwp_evalStatement_storageDead_uninit_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al ptr locals' id hstack hfty hlay_opt hrem hprov $$ Hpre
  iapply wpi_wand $$ Hsd
  iintro %th' %hth
  iframe Hframe Hpool
  ipureintro; exact hth

/-- Raw (untracked-slot) `Statement.StorageDead` rule consuming initialized
    `stackSlotTok ∗ live_place_pts` (`iwp_evalStatement_storageDead_live`). -/
theorem lstmt_storageDead_raw_live (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead loc)
        (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsd := iwp_evalStatement_storageDead_live SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al ptr locals' id v hstack hfty hlay_opt hrem hprov $$ Hpre
  iapply wpi_wand $$ Hsd
  iintro %th' %hth
  iframe Hframe Hpool
  ipureintro; exact hth

/-! ### `specMapSorted`-Preserving `StorageLive` & `StorageDead` Rules -/

/-- `specMapSorted`-preserving `lstmt_storageLive_fresh`. -/
theorem lstmt_storageLive_fresh_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some rty.ty)
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive ⟨mkName x⟩)
        (fun th' => iprop(∃ (id : AllocId) (ba : Address),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insertOnly ⟨mkName x⟩
              { addr := ba, provenance := some (id, ()) }) ∧
            (∀ y, y ≠ ⟨mkName x⟩ →
              (frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) }).get y = frame.locals.get y) ∧
            th' = { self with stack := init ++ [{ frame with
              locals := frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) } }] }⌝ ∗
          localPlace T { frame with
            locals := frame.locals.insertOnly ⟨mkName x⟩
              { addr := ba, provenance := some (id, ()) } } x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty .bot)) := by
  iintro Hemp
  ihave Hsl := lstmt_storageLive_fresh κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self init frame x pty hstack hres hlay hwf hfty hget $$ Hemp
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hsl
  iintro %th' ⟨%id, %ba, %⟨hgt, hal, hinb, hth⟩, Hloc, Hown⟩
  iexists id, ba
  isplitr
  · ipureintro
    refine ⟨hgt, hal, hinb,
      LLBC.IrisExt.specMapSorted_insertOnly frame.locals ⟨mkName x⟩ _ hsorted,
      fun y hy => LLBC.IrisExt.specMap_get_insertOnly_ne frame.locals hy.symm _,
      hth⟩
  iframe Hloc Hown

/-- `specMapSorted`-preserving `lstmt_storageLive_reuse_uninit`, simplifying the updated locals
    to `frame.locals.insertOnly ⟨mkName x⟩ new_ptr`. -/
theorem lstmt_storageLive_reuse_uninit_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (old_id : AllocId) (old_ba : Address)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog) :
    localPlace T frame x old_id old_ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc old_id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive ⟨mkName x⟩)
      (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
        ⌜new_ptr.provenance = some (new_id, ()) ∧
          0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
          SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          LLBC.IrisExt.specMapSorted (frame.locals.insertOnly ⟨mkName x⟩ new_ptr) ∧
          (∀ y, y ≠ ⟨mkName x⟩ →
            (frame.locals.insertOnly ⟨mkName x⟩ new_ptr).get y = frame.locals.get y) ∧
          th' = { self with stack := init ++ [{ frame with
            locals := frame.locals.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
        localPlace T { frame with
          locals := frame.locals.insertOnly ⟨mkName x⟩ new_ptr }
          x new_id new_ptr.addr rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc new_id) pty .bot)) := by
  iintro Hloc Hown
  ihave Hsl := lstmt_storageLive_reuse_uninit κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self init frame x pty old_id old_ba hstack hres hlay hwf $$ Hloc Hown
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hsl
  iintro %th' ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hth⟩, Hloc', Hown'⟩
  have heq_map : (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr =
      frame.locals.insertOnly ⟨mkName x⟩ new_ptr :=
    LLBC.IrisExt.specMap_remove_insertOnly_eq_insert_of_sorted frame.locals ⟨mkName x⟩ new_ptr hsorted
  rw [heq_map] at hth
  iexists new_id, new_ptr
  isplitr
  · ipureintro
    refine ⟨hnp, hgt, hal, hinb,
      LLBC.IrisExt.specMapSorted_insertOnly frame.locals ⟨mkName x⟩ new_ptr hsorted,
      fun y hy => LLBC.IrisExt.specMap_get_insertOnly_ne frame.locals hy.symm new_ptr,
      hth⟩
  rw [heq_map]
  iframe Hloc' Hown'

/-- `specMapSorted`-preserving `lstmt_storageDead_uninit`, discharging `hrem` internally from
    `localPlace` and `hsorted` and exposing `specMapSorted` and `get` facts in the postcondition. -/
theorem lstmt_storageDead_uninit_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (id : AllocId) (ba : Address)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hres : κ.resolvePoly? pty false 64 = .ok rty) :
    localPlace T frame x id ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead ⟨mkName x⟩)
      (fun th' => iprop(∃ locals',
        ⌜frame.locals.remove ⟨mkName x⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
          LLBC.IrisExt.specMapSorted locals' ∧
          locals'.get ⟨mkName x⟩ = none ∧
          (∀ y, y ≠ ⟨mkName x⟩ → locals'.get y = frame.locals.get y) ∧
          th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  iintro #Hloc Hown
  have hget_extract : localPlace T frame x id ba rty.ty sz al ⊢@{IProp GF}
      ⌜frame.func.locals.get ⟨mkName x⟩ = some rty.ty ∧
        frame.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }⌝ := by
    unfold localPlace; iintro ⟨%h, _⟩; ipureintro; exact h
  icases hget_extract $$ Hloc with %⟨_, hget⟩
  obtain ⟨locals', hrem, hsorted', hnone, hne⟩ :=
    LLBC.IrisExt.specMap_remove_of_sorted_get_some frame.locals ⟨mkName x⟩
      { addr := ba, provenance := some (id, ()) } hsorted hget
  ihave Hsd := lstmt_storageDead_uninit κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self init frame x pty id ba { addr := ba, provenance := some (id, ()) } locals'
    hstack hres hrem $$ Hloc Hown
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hsd
  iintro %th' %hth
  iexists locals'
  ipureintro
  exact ⟨hrem, hsorted', hnone, hne, hth⟩

/-- `specMapSorted`-preserving raw fresh `Statement.StorageLive` rule. -/
theorem lstmt_storageLive_raw_fresh_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty)
    (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hget : frame.locals.get loc = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (id : AllocId) (addr : Address),
          ⌜addr > 0 ∧ al.isAligned addr = true ∧
            SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insertOnly loc
              { addr := addr, provenance := some (id, ()) }) ∧
            (frame.locals.insertOnly loc
              { addr := addr, provenance := some (id, ()) }).get loc =
              some { addr := addr, provenance := some (id, ()) } ∧
            (∀ y, y ≠ loc →
              (frame.locals.insertOnly loc
                { addr := addr, provenance := some (id, ()) }).get y = frame.locals.get y) ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := frame.locals.insertOnly loc
                  { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          stackSlotTok T id .Stack addr sz al ∗
          live_place_pts_uninit T pc.env
            { ptr := ({ addr := addr, provenance := some (id, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty)) := by
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hsz : Target.validSize T sz = true :=
    ty_wf_layout_sized_validSize T pc.env.prog ty sz al hwf hlay_opt
  have hrem : frame.locals.remove loc = (none, frame.locals) :=
    specMap_remove_none_of_get_none frame.locals loc hget
  iintro Hemp
  ihave Hsl := lstmt_storageLive_raw_fresh κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self init frame loc ty sz al frame.locals hstack hidx hlay_opt hrem hsz $$ Hemp
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hsl
  iintro %th' ⟨%id, %addr, %⟨hgt, hal, hinb, hth⟩, Htok, Huninit⟩
  iexists id, addr
  isplitr
  · ipureintro
    refine ⟨hgt, hal, hinb,
      LLBC.IrisExt.specMapSorted_insertOnly frame.locals loc _ hsorted,
      LLBC.IrisExt.specMap_get_insertOnly_self frame.locals loc _,
      fun y hy => LLBC.IrisExt.specMap_get_insertOnly_ne frame.locals hy.symm _,
      hth⟩
  iframe Htok Huninit

/-- `specMapSorted`-preserving raw reuse `Statement.StorageLive` rule (uninitialized slot). -/
theorem lstmt_storageLive_raw_reuse_uninit_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insertOnly loc new_ptr) ∧
            (frame.locals.insertOnly loc new_ptr).get loc = some new_ptr ∧
            (∀ y, y ≠ loc →
              (frame.locals.insertOnly loc new_ptr).get y = frame.locals.get y) ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := frame.locals.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_reuse_uninit_live_sorted SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al old_ptr old_id hstack hsorted hfty hlay_opt hwf hloc hprov $$ Hpre
  iapply wpi_wand $$ Hsl
  iintro %th' ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', hth⟩, Htok, Huninit⟩
  iframe Hframe Hpool
  iexists new_id, new_ptr
  isplitr
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted',
      LLBC.IrisExt.specMap_get_insertOnly_self frame.locals loc new_ptr,
      fun y hy => LLBC.IrisExt.specMap_get_insertOnly_ne frame.locals hy.symm new_ptr,
      hth⟩
  iframe Htok Huninit

/-- `specMapSorted`-preserving raw reuse `Statement.StorageLive` rule (initialized slot). -/
theorem lstmt_storageLive_raw_reuse_live_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insertOnly loc new_ptr) ∧
            (frame.locals.insertOnly loc new_ptr).get loc = some new_ptr ∧
            (∀ y, y ≠ loc →
              (frame.locals.insertOnly loc new_ptr).get y = frame.locals.get y) ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := frame.locals.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_reuse_pts_live_sorted SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al old_ptr old_id v_old hstack hsorted hfty hlay_opt hwf hloc hprov $$ Hpre
  iapply wpi_wand $$ Hsl
  iintro %th' ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', hth⟩, Htok, Huninit⟩
  iframe Hframe Hpool
  iexists new_id, new_ptr
  isplitr
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted',
      LLBC.IrisExt.specMap_get_insertOnly_self frame.locals loc new_ptr,
      fun y hy => LLBC.IrisExt.specMap_get_insertOnly_ne frame.locals hy.symm new_ptr,
      hth⟩
  iframe Htok Huninit

/-- `specMapSorted`-preserving unified raw `Statement.StorageLive` rule. -/
theorem lstmt_storageLive_raw_any_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog) :
    (match frame.locals.get loc with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageLive loc)
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insertOnly loc new_ptr) ∧
            (frame.locals.insertOnly loc new_ptr).get loc = some new_ptr ∧
            (∀ y, y ≠ loc →
              (frame.locals.insertOnly loc new_ptr).get y = frame.locals.get y) ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := frame.locals.insertOnly loc new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  unfold LStmtWP
  iintro Hpre Hframe Hpool
  ihave Hsl := iwp_evalStatement_storageLive_any_live_sorted SpawnOblig TermPost tid (Ms := E)
    self pc.env init frame loc ty sz al hstack hsorted hfty hlay_opt hwf $$ Hpre
  iapply wpi_wand $$ Hsl
  iintro %th' ⟨%new_id, %new_ptr, %⟨hnp, hgt, hal, hinb, hsorted', hth⟩, Htok, Huninit⟩
  iframe Hframe Hpool
  iexists new_id, new_ptr
  isplitr
  · ipureintro
    exact ⟨hnp, hgt, hal, hinb, hsorted',
      LLBC.IrisExt.specMap_get_insertOnly_self frame.locals loc new_ptr,
      fun y hy => LLBC.IrisExt.specMap_get_insertOnly_ne frame.locals hy.symm new_ptr,
      hth⟩
  iframe Htok Huninit

/-- `specMapSorted`-preserving raw `Statement.StorageDead` rule (uninitialized slot),
    discharging `hrem` internally from `hloc` and `hsorted`. -/
theorem lstmt_storageDead_raw_uninit_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hloc : frame.locals.get loc = some ptr)
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead loc)
        (fun th' => iprop(∃ locals',
          ⌜frame.locals.remove loc = (some ptr, locals') ∧
            LLBC.IrisExt.specMapSorted locals' ∧
            locals'.get loc = none ∧
            (∀ y, y ≠ loc → locals'.get y = frame.locals.get y) ∧
            th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  obtain ⟨locals', hrem, hsorted', hnone, hne⟩ :=
    LLBC.IrisExt.specMap_remove_of_sorted_get_some frame.locals loc ptr hsorted hloc
  iintro Hpre
  ihave Hsd := lstmt_storageDead_raw_uninit κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self init frame loc ty sz al ptr locals' id hstack hidx hlay_opt hrem hprov $$ Hpre
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hsd
  iintro %th' %hth
  iexists locals'
  ipureintro
  exact ⟨hrem, hsorted', hnone, hne, hth⟩

/-- `specMapSorted`-preserving raw `Statement.StorageDead` rule (initialized slot),
    discharging `hrem` internally from `hloc` and `hsorted`. -/
theorem lstmt_storageDead_raw_live_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (loc : LocalName) (ty : Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (v : MrValue)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hloc : frame.locals.get loc = some ptr)
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self (.StorageDead loc)
        (fun th' => iprop(∃ locals',
          ⌜frame.locals.remove loc = (some ptr, locals') ∧
            LLBC.IrisExt.specMapSorted locals' ∧
            locals'.get loc = none ∧
            (∀ y, y ≠ loc → locals'.get y = frame.locals.get y) ∧
            th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  obtain ⟨locals', hrem, hsorted', hnone, hne⟩ :=
    LLBC.IrisExt.specMap_remove_of_sorted_get_some frame.locals loc ptr hsorted hloc
  iintro Hpre
  ihave Hsd := lstmt_storageDead_raw_live κ γt γf SpawnOblig TermPost tid (E := E) (F := F)
    self init frame loc ty sz al ptr locals' id v hstack hidx hlay_opt hrem hprov $$ Hpre
  iapply (LStmtWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hsd
  iintro %th' %hth
  iexists locals'
  ipureintro
  exact ⟨hrem, hsorted', hnone, hne, hth⟩

end StatementRules

/-! ## Section 3: Terminator & Intrinsic Rules (`LCfgWP`) -/

section TerminatorAndIntrinsicRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- `Terminator.Goto` stepping rule in `LCfgWP` (with `▷`). -/
theorem lcfg_goto (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  LCfgWP_goto κ γt γf TermPost tid exits callers fr up blk target hblk heq hterm

/-- General value-based `Terminator.Switch` rule in `LCfgWP` (with `▷`). -/
theorem lcfg_switch_val (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } value
        (fun val _ => iprop(∃ v th2,
          ⌜val = .Int v ∧
            ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
            th2.state = .Enabled⌝ ∗
          LCfgWP κ γt γf TermPost tid F exits th2))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (LCfgWP_switch κ γt γf TermPost tid exits callers fr up blk value cases fallback
    hblk heq hterm)
  inext
  iapply hval $$ HP

/-- Boolean-branching `Terminator.Switch` rule in `LCfgWP` (with `▷`). -/
theorem lcfg_switch_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (then_bb else_bb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF) (P_then P_else : Thread (BasicMem T) → IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } value
        (fun val _ => iprop(∃ v b th2,
          ⌜val = .Int v ∧
            (cases.get v).getD fallback = (if (b : Bool) then then_bb else else_bb) ∧
            ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock (if b then then_bb else else_bb) = .ret th2 ∧
            th2.state = .Enabled⌝ ∗
          (if b then P_then th2 else P_else th2))))
    (hthen : ∀ th, th.curBlock? = some then_bb → th.state = .Enabled →
      (P_then th ⊢@{IProp GF} LCfgWP κ γt γf TermPost tid F exits th))
    (helse : ∀ th, th.curBlock? = some else_bb → th.state = .Enabled →
      (P_else th ⊢@{IProp GF} LCfgWP κ γt γf TermPost tid F exits th)) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (lcfg_switch_val κ γt γf TermPost tid exits callers fr up blk value cases fallback
    hblk heq hterm P) $$ HP
  iintro HP'
  ihave H1 := hval $$ HP'
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %val %_ ⟨%v, %b, %th2, %⟨hv, hcase, hjmp, hst2⟩, Hbranch⟩
  have hcur2 : th2.curBlock? = some (if b then then_bb else else_bb) :=
    Thread.jumpToBlock_curBlock? hjmp
  iexists v, th2
  isplitr [Hbranch]
  · ipureintro; refine ⟨hv, ?_, hst2⟩; rw [hcase]; exact hjmp
  · cases b
    · ihave Hbr := (show (if (false : Bool) then P_then th2 else P_else th2) ⊢ P_else th2 from by
        simp) $$ Hbranch
      iapply (helse th2 hcur2 hst2) $$ Hbr
    · ihave Hbr := (show (if (true : Bool) then P_then th2 else P_else th2) ⊢ P_then th2 from by
        simp) $$ Hbranch
      iapply (hthen th2 hcur2 hst2) $$ Hbr

/-- General n-variant enum discriminant switch rule in `LCfgWP`, composing
    `lval_getDiscriminant_live` with `LCfgWP_switch`. -/
theorem lcfg_switch_enum_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (placeExpr : PlaceExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.GetDiscriminant placeExpr) cases fallback)
    (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } placeExpr
        (fun p ty => iprop(∃ variants discr_ty disc size align dq d data th2,
          ⌜ty = .Enum variants discr_ty disc size align ∧
            ty.Wf T pc.env.prog ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock ((cases.get d).getD fallback) = .ret th2 ∧
            th2.state = .Enabled⌝ ∗
          live_place_pts T pc.env p dq (.Variant d data) ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p dq (.Variant d data) ty -∗
            LCfgWP κ γt γf TermPost tid F exits th2)))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_switch_val κ γt γf TermPost tid exits callers fr up blk (.GetDiscriminant placeExpr)
    cases fallback hblk heq hterm P ?_
  refine lval_getDiscriminant_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } placeExpr _ P ?_
  iintro HP''
  ihave H1 := hplace $$ HP''
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %p %ty ⟨%vs, %dt, %disc, %sz, %al, %dq, %d, %data, %th2,
    ⟨%hty, %hwf, %hinb_sz, %hinb_b, %hinb_e, %hjmp, %hst2⟩, Hlive, Hinb, Hwand⟩
  iexists vs, dt, disc, sz, al, dq, d, data
  isplitr; · ipureintro; exact ⟨hty, hwf, hinb_sz, hinb_b, hinb_e⟩
  isplitl [Hlive]; · iexact Hlive
  isplitl [Hinb]; · iexact Hinb
  iintro Hlive'
  iexists d, th2
  isplitr; · ipureintro; exact ⟨rfl, hjmp, hst2⟩
  iapply Hwand $$ Hlive'

/-- `Terminator.Intrinsic .Abort` rule in `LCfgWP`. -/
theorem lcfg_abort (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort arguments ret_expr next_block) :
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    ▷ LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self ret_expr
        (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
          self arguments (fun _ => TermPost .Abort)) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F₁ exits self :=
  LCfgWP_abort κ γt γf TermPost tid exits callers fr up blk arguments ret_expr next_block
    hblk heq hterm

/-- `Terminator.Unreachable` exfalso rule in `LCfgWP`. -/
theorem lcfg_unreachable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Unreachable) :
    iprop(False) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  LCfgWP_unreachable κ γt γf TermPost tid exits callers fr up blk hblk heq hterm

/-- General helper stepping any returning `Terminator.Intrinsic intrinsic arguments ret_expr (some nb)`
    block in `LCfgWP`, using `cfg_region_wp_step` + `iwp_evalTerminator_intrinsic` lifted to
    `live_place_pts_uninit` → `live_place_pts`. -/
theorem lcfg_intrinsic_step (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs =>
              WPi (embedLangStep tid (self.evalIntrinsicLang pc.env intrinsic evalArgs ret_ty).run) @>
                langH T (threadWP pc.env TermPost) NoErrPost; ⊤
                {{ fun (value, th3) =>
                  iprop(∃ th4,
                    ⌜ret_ty.Wf T pc.env.prog ∧ th3.state = .Enabled ∧
                      th3.jumpToBlock nb = .ret th4⌝ ∗
                    val_valid T pc.env value ret_ty ∗
                    live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                    (live_place_pts T pc.env ret_place (.own 1) value ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits th4)) }}))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP
  iintro HP Hframe Hpool
  iapply (cfg_region_wp_step pc.env TermPost tid _ self)
  inext
  iapply (iwp_stepLang_terminator (threadWP pc.env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up pc.env blk hblk heq _ iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F))
  · iintro ⟨HP', Hf1, Hp1⟩
    rw [hterm]
    iapply (iwp_evalTerminator_intrinsic hwide (threadWP pc.env TermPost) TermPost tid
      self pc.env intrinsic arguments ret_expr nb _
      iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F))
    · iintro ⟨HP'', Hf1', Hp1'⟩
      ihave Hpl := hstep $$ HP''
      ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$
        Hpl Hf1' Hp1'
      iapply wpi_wand $$ H1
      iintro %res1
      rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
      iintro ⟨%hth1, Hf2, Hp2, Hargs⟩
      subst th1
      ihave H2 := LValTypedListWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$
        Hargs Hf2 Hp2
      iapply wpi_wand $$ H2
      iintro %res2
      rcases res2 with ⟨evalArgs, th2⟩
      iintro ⟨%hth2, Hf3, Hp3, Hintr⟩
      subst th2
      iapply wpi_wand $$ Hintr
      iintro %res3 ⟨%th4, ⟨%hwf, %hst3, %hjmp⟩, Hv, Huninit, Hwand⟩
      rcases res3 with ⟨value, th3⟩
      icases live_place_pts_uninit_acc_write pc.env ret_place (.own 1) ret_ty $$ Huninit with
        ⟨Hun_raw, Hclose⟩
      iexists th4
      isplitr; · ipureintro; exact ⟨hwf, hjmp⟩
      isplitl [Hv]; · iexact Hv
      isplitl [Hun_raw]; · iexact Hun_raw
      iintro Hpts
      have hst4 : th4.state = .Enabled := (Thread.jumpToBlock_state hjmp).trans hst3
      isplitr; · ipureintro; exact hst4
      ihave Hclose' := BI.and_elim_l $$ Hclose
      ihave Hlive := Hclose' $$ %value Hpts
      ihave Hcfg := Hwand $$ Hlive
      ihave Hcfg' := (show LCfgWP κ γt γf TermPost tid F exits th4 ⊢
        iprop(LLBCFrame κ γt γf -∗ NaPool γt F -∗
          cfg_region_wp pc.env TermPost tid
            (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th')) th4)
        from by unfold LCfgWP; exact BI.entails_refl) $$ Hcfg
      iapply Hcfg' $$ Hf3 Hp3
    · iframe HP' Hf1 Hp1
  · iframe HP Hframe Hpool

/-- Direct `output_is pc.env.stdout` I/O rule for `Terminator.Intrinsic .PrintStdout` in `LCfgWP`
    (with no local-var restriction on `ret_expr` or `arguments`). -/
theorem lcfg_intrinsic_printStdout (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PrintStdout arguments ret_expr (some nb))
    (hunit_wf : MiniRust.unitTy.Wf T pc.env.prog)
    (s : String) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs =>
              iprop(⌜ret_ty = MiniRust.unitTy ∧
                (∀ p ∈ evalArgs, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))⌝ ∗
                output_is pc.env.stdout s ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
                (∀ th4, ⌜self.jumpToBlock nb = .ret th4⌝ -∗
                  output_is pc.env.stdout (s ++ evalPrintOutput evalArgs) -∗
                  live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_intrinsic_step hwide κ γt γf TermPost tid (F := F)
    exits callers fr up blk .PrintStdout arguments ret_expr nb hblk heq hterm P ?_
  iintro HP'
  ihave H1 := hstep $$ HP'
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty Hargs
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %evalArgs ⟨⟨%hret_ty, %hargs_ok⟩, Hout, Huninit, Hcont⟩
  subst hret_ty
  ihave Hpr := iwp_evalIntrinsic_printStdout (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env evalArgs hargs_ok s $$ Hout
  iapply wpi_wand $$ Hpr
  iintro %res3 ⟨%hres3, Hout'⟩
  rcases res3 with ⟨val, th3⟩
  have hval_eq : val = unitValue := (Prod.mk.inj hres3).1
  have hth3_eq : th3 = self := (Prod.mk.inj hres3).2
  subst hval_eq hth3_eq
  have hvalid_unit : (⊢@{IProp GF} val_valid T pc.env unitValue MiniRust.unitTy) := by
    unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  have hjmp := Thread.jumpToBlock_append_singleton callers fr .Enabled up nb
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; · ipureintro; exact ⟨hunit_wf, rfl, hjmp⟩
  isplitr; · iapply hvalid_unit
  isplitl [Huninit]; · iexact Huninit
  iintro Hlive
  iapply Hcont $$ %_ [] Hout' Hlive
  ipureintro; exact hjmp

/-- Direct `output_is pc.env.stderr` I/O rule for `Terminator.Intrinsic .PrintStderr` in `LCfgWP`
    (with no local-var restriction on `ret_expr` or `arguments`). -/
theorem lcfg_intrinsic_printStderr (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .PrintStderr arguments ret_expr (some nb))
    (hunit_wf : MiniRust.unitTy.Wf T pc.env.prog)
    (s : String) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs =>
              iprop(⌜ret_ty = MiniRust.unitTy ∧
                (∀ p ∈ evalArgs, (∃ i, p.1 = .Int i) ∨ (∃ b, p.1 = .Bool b))⌝ ∗
                output_is pc.env.stderr s ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
                (∀ th4, ⌜self.jumpToBlock nb = .ret th4⌝ -∗
                  output_is pc.env.stderr (s ++ evalPrintOutput evalArgs) -∗
                  live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                  LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_intrinsic_step hwide κ γt γf TermPost tid (F := F)
    exits callers fr up blk .PrintStderr arguments ret_expr nb hblk heq hterm P ?_
  iintro HP'
  ihave H1 := hstep $$ HP'
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty Hargs
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %evalArgs ⟨⟨%hret_ty, %hargs_ok⟩, Hout, Huninit, Hcont⟩
  subst hret_ty
  ihave Hpr := iwp_evalIntrinsic_printStderr (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env evalArgs hargs_ok s $$ Hout
  iapply wpi_wand $$ Hpr
  iintro %res3 ⟨%hres3, Hout'⟩
  rcases res3 with ⟨val, th3⟩
  have hval_eq : val = unitValue := (Prod.mk.inj hres3).1
  have hth3_eq : th3 = self := (Prod.mk.inj hres3).2
  subst hval_eq hth3_eq
  have hvalid_unit : (⊢@{IProp GF} val_valid T pc.env unitValue MiniRust.unitTy) := by
    unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  have hjmp := Thread.jumpToBlock_append_singleton callers fr .Enabled up nb
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; · ipureintro; exact ⟨hunit_wf, rfl, hjmp⟩
  isplitr; · iapply hvalid_unit
  isplitl [Huninit]; · iexact Huninit
  iintro Hlive
  iapply Hcont $$ %_ [] Hout' Hlive
  ipureintro; exact hjmp

/-- `Terminator.Intrinsic .Assume` rule in `LCfgWP` for an arbitrary `b : Bool` with `⌜b = true⌝`. -/
theorem lcfg_intrinsic_assume (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Assume arguments ret_expr (some nb))
    (hunit_wf : MiniRust.unitTy.Wf T pc.env.prog)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty =>
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(∃ b argTy,
              ⌜ret_ty = MiniRust.unitTy ∧ evalArgs = [(.Bool b, argTy)] ∧ (b : Bool) = true⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
              (∀ th4, ⌜self.jumpToBlock nb = .ret th4⌝ -∗
                live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                LCfgWP κ γt γf TermPost tid F exits th4))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_intrinsic_step hwide κ γt γf TermPost tid (F := F)
    exits callers fr up blk .Assume arguments ret_expr nb hblk heq hterm P ?_
  iintro HP'
  ihave H1 := hstep $$ HP'
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty Hargs
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %evalArgs ⟨%b, %argTy, ⟨%hret_ty, %heval, %hb⟩, Huninit, Hcont⟩
  subst hret_ty heval
  ihave Hass := iwp_evalIntrinsic_assume_bool (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    self pc.env b argTy
  iapply wpi_wand $$ [Hass]
  · iapply Hass; ipureintro; exact hb
  · iintro %res3 %hres3
    rcases res3 with ⟨val, th3⟩
    have hval_eq : val = unitValue := (Prod.mk.inj hres3).1
    have hth3_eq : th3 = self := (Prod.mk.inj hres3).2
    subst hval_eq hth3_eq
    have hvalid_unit : (⊢@{IProp GF} val_valid T pc.env unitValue MiniRust.unitTy) := by
      unfold val_valid unitValue MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
    have hjmp := Thread.jumpToBlock_append_singleton callers fr .Enabled up nb
    iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
    isplitr; · ipureintro; exact ⟨hunit_wf, rfl, hjmp⟩
    isplitr; · iapply hvalid_unit
    isplitl [Huninit]; · iexact Huninit
    iintro Hlive
    iapply Hcont $$ %_ [] Hlive
    ipureintro; exact hjmp

/-- `Terminator.Intrinsic .Exit` rule in `LCfgWP`, lifting `iwp_evalIntrinsic_exit` for
    any `next_block : Option BbName`. -/
theorem lcfg_intrinsic_exit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Exit arguments ret_expr next_block) :
    let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    ▷ LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self ret_expr
        (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
          self arguments (fun _ => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F₁ exits self := by
  intro self
  unfold LCfgWP
  iintro Hstep Hframe Hpool
  iapply (cfg_region_wp_step pc.env TermPost tid _ self)
  inext
  iapply (iwp_stepLang_terminator (threadWP pc.env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up pc.env blk hblk heq _
    iprop(LLBCFrame κ γt γf ∗ NaPool γt F₁ ∗
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₁ F₂ self ret_expr
        (fun _ _ => LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F₂ F₃
          self arguments (fun _ => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)))))
  · iintro ⟨Hf1, Hp1, Hpl⟩
    rw [hterm]
    unfold Thread.evalTerminatorLang
    dsimp only
    iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) TermPost tid ⊤ ⊤ ⊤)
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hpl Hf1 Hp1
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf2, Hp2, Hargs⟩
    subst th1
    iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) TermPost tid ⊤ ⊤ ⊤)
    ihave H2 := LValTypedListWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$
      Hargs Hf2 Hp2
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨evalArgs, th2⟩
    iintro ⟨%hth2, _, _, Hexit⟩
    subst th2
    rw [embedLangStep_bind]
    iapply (wpi_bind (A := Value (BasicProvenance Unit) × Thread (BasicMem T)))
    iapply (iwp_evalIntrinsic_exit (threadWP pc.env TermPost) TermPost tid self pc.env evalArgs ret_ty)
    iexact Hexit
  · iframe Hframe Hpool Hstep

end TerminatorAndIntrinsicRules

/-! ## Section 4: `StmtInst` Polymorphic Statement Wrappers -/

section PolyStmtWrappers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Polymorphic `StmtInst` wrapper for `.Assign dst src` writing to uninitialized `live_place_pts_uninit`. -/
theorem lstmt_poly_assign_uninit_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (dst : PolyPlaceExpr) (src : PolyValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Assign dst src) mStmt)
    (hstep : ∀ mDst mSrc,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv dst mDst →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv src mSrc →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mDst
          (fun p ty_dst =>
            LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self mSrc
              (fun v ty_src =>
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                  live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self mStmt Φ := by
  cases hinst with
  | assign _ _ mDst mSrc hpi hvi =>
    exact lstmt_assign_uninit_live κ γt γf SpawnOblig TermPost tid self mDst mSrc Φ P
      (hstep mDst mSrc hpi hvi)

/-- Polymorphic `StmtInst` wrapper for `.Assign dst src` overwriting initialized `live_place_pts`. -/
theorem lstmt_poly_assign_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (dst : PolyPlaceExpr) (src : PolyValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Assign dst src) mStmt)
    (hstep : ∀ mDst mSrc,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv dst mDst →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv src mSrc →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mDst
          (fun p ty_dst =>
            LValWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₂ F₃ self mSrc
              (fun v ty_src => ∃ v_old,
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                  live_place_pts T pc.env p (.own 1) v_old ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self))))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₃ self mStmt Φ := by
  cases hinst with
  | assign _ _ mDst mSrc hpi hvi =>
    exact lstmt_assign_live κ γt γf SpawnOblig TermPost tid self mDst mSrc Φ P
      (hstep mDst mSrc hpi hvi)

/-- Polymorphic `StmtInst` wrapper for `.PlaceMention p`. -/
theorem lstmt_poly_placeMention (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (p : PolyPlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.PlaceMention p) mStmt)
    (hplace : ∀ mP,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv p mP →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mP (fun _ _ => Φ self)) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self mStmt Φ := by
  cases hinst with
  | placeMention _ mP hpi =>
    exact lstmt_placeMention κ γt γf SpawnOblig TermPost tid self mP Φ P (hplace mP hpi)

/-- Polymorphic `StmtInst` wrapper for `.SetDiscriminant dst adtId variantIdx`. -/
theorem lstmt_poly_setDiscriminant_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (dst : PolyPlaceExpr) (adtId variantIdx : Nat)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv
      (.SetDiscriminant dst adtId variantIdx) mStmt)
    (hdst : ∀ mDst value,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv dst mDst →
      variantDiscriminant? pc.bundle adtId variantIdx = .ok value →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mDst
          (fun p ty => iprop(∃ variants discr_ty disc size align var data,
            ⌜ty = .Enum variants discr_ty disc size align ∧
              ty.Wf T pc.env.prog ∧
              variants.get value = some var ∧
              align.isAligned p.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_pts T pc.env p (.own 1) data var.ty ∗
            live_place_inbounds T p size ∗
            (live_place_pts T pc.env p (.own 1) (.Variant value data) ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mStmt Φ := by
  cases hinst with
  | setDiscriminant _ _ _ mDst value hpi hdisc =>
    exact lstmt_setDiscriminant_live κ γt γf SpawnOblig TermPost tid self mDst value Φ P
      (hdst mDst value hpi hdisc)

/-- Polymorphic `StmtInst` wrapper for `.Validate p fnEntry`. -/
theorem lstmt_poly_validate_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (p : PolyPlaceExpr) (fnEntry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Validate p fnEntry) mStmt)
    (hplace : ∀ mP,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv p mP →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mP
          (fun p ty =>
            iprop(∃ (v : MrValue) (D : IProp GF),
              ⌜ty.Wf T pc.env.prog ∧ Target.WidePtrWf T ∧
                (∃ init frame, self.stack = init ++ [frame]) ∧
                (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
                  langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
              live_place_pts T pc.env p (.own 1) v ty ∗ D ∗
              (live_place_pts T pc.env p (.own 1) v ty ∗ D -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mStmt Φ := by
  cases hinst with
  | validate _ _ mP hpi =>
    exact lstmt_validate_live κ γt γf SpawnOblig TermPost tid self mP fnEntry Φ P (hplace mP hpi)

/-- Polymorphic `StmtInst` wrapper for `.Validate p fnEntry` on `noSafePtrs` types. -/
theorem lstmt_poly_validate_noSafePtrs_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (p : PolyPlaceExpr) (fnEntry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Validate p fnEntry) mStmt)
    (hplace : ∀ mP,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv p mP →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mP
          (fun p ty =>
            iprop(∃ (v : MrValue),
              ⌜ty.Wf T pc.env.prog ∧ Target.WidePtrWf T ∧ ty.hasNoSafePtrs = true ∧
                (∃ init frame, self.stack = init ++ [frame])⌝ ∗
              live_place_pts T pc.env p (.own 1) v ty ∗
              (live_place_pts T pc.env p (.own 1) v ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mStmt Φ := by
  cases hinst with
  | validate _ _ mP hpi =>
    exact lstmt_validate_noSafePtrs_live κ γt γf SpawnOblig TermPost tid self mP fnEntry Φ P
      (hplace mP hpi)

/-- Polymorphic `StmtInst` wrapper for `.Deinit p` on uninitialized `live_place_pts_uninit`. -/
theorem lstmt_poly_deinit_uninit_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (p : PolyPlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Deinit p) mStmt)
    (hplace : ∀ mP,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv p mP →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mP
          (fun p ty =>
            iprop(live_place_pts_uninit T pc.env p (.own 1) ty ∗
              (live_place_pts_uninit T pc.env p (.own 1) ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mStmt Φ := by
  cases hinst with
  | deinit _ mP hpi =>
    exact lstmt_deinit_uninit_live κ γt γf SpawnOblig TermPost tid self mP Φ P (hplace mP hpi)

/-- Polymorphic `StmtInst` wrapper for `.Deinit p` deinitializing `live_place_pts`. -/
theorem lstmt_poly_deinit_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (p : PolyPlaceExpr)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.Deinit p) mStmt)
    (hplace : ∀ mP,
      PlaceInst T pc.bundle pc.env.prog tbl κ.monoEnv p mP →
      P ⊢@{IProp GF}
        LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self mP
          (fun p ty => ∃ v,
            iprop(live_place_pts T pc.env p (.own 1) v ty ∗
              (live_place_pts_uninit T pc.env p (.own 1) ty -∗ Φ self)))) :
    P ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self mStmt Φ := by
  cases hinst with
  | deinit _ mP hpi =>
    exact lstmt_deinit_live κ γt γf SpawnOblig TermPost tid self mP Φ P (hplace mP hpi)

/-- Polymorphic `StmtInst` wrapper for fresh `.StorageLive x`. -/
theorem lstmt_poly_storageLive_fresh (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some rty.ty)
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(∃ (id : AllocId) (ba : Address),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with stack := init ++ [{ frame with
              locals := frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) } }] }⌝ ∗
          localPlace T { frame with
            locals := frame.locals.insertOnly ⟨mkName x⟩
              { addr := ba, provenance := some (id, ()) } } x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty .bot)) := by
  cases hinst
  exact lstmt_storageLive_fresh κ γt γf SpawnOblig TermPost tid self init frame x pty
    hstack hres hlay hwf hfty hget

/-- Polymorphic `StmtInst` wrapper for reuse `.StorageLive x`. -/
theorem lstmt_poly_storageLive_reuse_uninit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (old_id : AllocId) (old_ba : Address)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog) :
    localPlace T frame x old_id old_ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc old_id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
      (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
        ⌜new_ptr.provenance = some (new_id, ()) ∧
          0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
          SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          th' = { self with stack := init ++ [{ frame with
            locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
        localPlace T { frame with
          locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }
          x new_id new_ptr.addr rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc new_id) pty .bot)) := by
  cases hinst
  exact lstmt_storageLive_reuse_uninit κ γt γf SpawnOblig TermPost tid self init frame x pty
    old_id old_ba hstack hres hlay hwf

/-- Polymorphic `StmtInst` wrapper for `.StorageDead x` on an uninitialized live local. -/
theorem lstmt_poly_storageDead_uninit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (id : AllocId) (ba : Address)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageDead x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hrem : frame.locals.remove ⟨mkName x⟩ = (some ptr, locals')) :
    localPlace T frame x id ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
      (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  cases hinst
  exact lstmt_storageDead_uninit κ γt γf SpawnOblig TermPost tid self init frame x pty
    id ba ptr locals' hstack hres hrem

/-- Polymorphic `StmtInst` wrapper for `.StorageDead x` when `x` is not live in `frame.locals`. -/
theorem lstmt_poly_storageDead_none (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageDead x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(⌜th' = self⌝)) := by
  cases hinst
  exact lstmt_storageDead_none κ γt γf SpawnOblig TermPost tid self init frame x ty sz al
    hstack hfty hlay_opt hget

/-- Polymorphic `StmtInst` wrapper for raw fresh `.StorageLive x`. -/
theorem lstmt_poly_storageLive_raw_fresh (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hrem : frame.locals.remove ⟨mkName x⟩ = (none, locals'))
    (hsz : Target.validSize T sz = true) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(∃ (id : AllocId) (addr : Address),
          ⌜addr > 0 ∧ al.isAligned addr = true ∧
            SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := locals'.insertOnly ⟨mkName x⟩ { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          stackSlotTok T id .Stack addr sz al ∗
          live_place_pts_uninit T pc.env
            { ptr := ({ addr := addr, provenance := some (id, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty)) := by
  cases hinst
  exact lstmt_storageLive_raw_fresh κ γt γf SpawnOblig TermPost tid self init frame ⟨mkName x⟩ ty
    sz al locals' hstack hfty hlay_opt hrem hsz

/-- Polymorphic `StmtInst` wrapper for raw reuse `.StorageLive x` (uninitialized slot). -/
theorem lstmt_poly_storageLive_raw_reuse_uninit (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hloc : frame.locals.get ⟨mkName x⟩ = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  cases hinst
  exact lstmt_storageLive_raw_reuse_uninit κ γt γf SpawnOblig TermPost tid self init frame ⟨mkName x⟩
    ty sz al old_ptr old_id hstack hfty hlay_opt hwf hloc hprov

/-- Polymorphic `StmtInst` wrapper for raw reuse `.StorageLive x` (initialized slot). -/
theorem lstmt_poly_storageLive_raw_reuse_live (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId) (v_old : MrValue)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog)
    (hloc : frame.locals.get ⟨mkName x⟩ = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  cases hinst
  exact lstmt_storageLive_raw_reuse_live κ γt γf SpawnOblig TermPost tid self init frame ⟨mkName x⟩
    ty sz al old_ptr old_id v_old hstack hfty hlay_opt hwf hloc hprov

/-- Polymorphic `StmtInst` wrapper for unified raw `.StorageLive x`. -/
theorem lstmt_poly_storageLive_raw_any (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog) :
    (match frame.locals.get ⟨mkName x⟩ with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          stackSlotTok T old_id .Stack old_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th' = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove ⟨mkName x⟩).2.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
          stackSlotTok T new_id .Stack new_ptr.addr sz al ∗
          live_place_pts_uninit T pc.env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty)) := by
  cases hinst
  exact lstmt_storageLive_raw_any κ γt γf SpawnOblig TermPost tid self init frame ⟨mkName x⟩
    ty sz al hstack hfty hlay_opt hwf

/-- Polymorphic `StmtInst` wrapper for raw `.StorageDead x` (uninitialized slot). -/
theorem lstmt_poly_storageDead_raw_uninit (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageDead x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hrem : frame.locals.remove ⟨mkName x⟩ = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  cases hinst
  exact lstmt_storageDead_raw_uninit κ γt γf SpawnOblig TermPost tid self init frame ⟨mkName x⟩
    ty sz al ptr locals' id hstack hfty hlay_opt hrem hprov

/-- Polymorphic `StmtInst` wrapper for raw `.StorageDead x` (initialized slot). -/
theorem lstmt_poly_storageDead_raw_live (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (ty : Ty)
    (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : MrValue)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageDead x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM ⟨mkName x⟩ = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hrem : frame.locals.remove ⟨mkName x⟩ = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(⌜th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  cases hinst
  exact lstmt_storageDead_raw_live κ γt γf SpawnOblig TermPost tid self init frame ⟨mkName x⟩
    ty sz al ptr locals' id v hstack hfty hlay_opt hrem hprov

/-- Polymorphic `StmtInst` wrapper for `specMapSorted`-preserving fresh `.StorageLive x`. -/
theorem lstmt_poly_storageLive_fresh_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog)
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some rty.ty)
    (hget : frame.locals.get ⟨mkName x⟩ = none) :
    (emp : IProp GF) ⊢@{IProp GF}
      LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
        (fun th' => iprop(∃ (id : AllocId) (ba : Address),
          ⌜0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            LLBC.IrisExt.specMapSorted (frame.locals.insertOnly ⟨mkName x⟩
              { addr := ba, provenance := some (id, ()) }) ∧
            (∀ y, y ≠ ⟨mkName x⟩ →
              (frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) }).get y = frame.locals.get y) ∧
            th' = { self with stack := init ++ [{ frame with
              locals := frame.locals.insertOnly ⟨mkName x⟩
                { addr := ba, provenance := some (id, ()) } }] }⌝ ∗
          localPlace T { frame with
            locals := frame.locals.insertOnly ⟨mkName x⟩
              { addr := ba, provenance := some (id, ()) } } x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty .bot)) := by
  cases hinst
  exact lstmt_storageLive_fresh_sorted κ γt γf SpawnOblig TermPost tid self init frame x pty
    hstack hsorted hres hlay hwf hfty hget

/-- Polymorphic `StmtInst` wrapper for `specMapSorted`-preserving reuse `.StorageLive x`. -/
theorem lstmt_poly_storageLive_reuse_uninit_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (old_id : AllocId) (old_ba : Address)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageLive x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hwf : rty.ty.Wf T pc.env.prog) :
    localPlace T frame x old_id old_ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc old_id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
      (fun th' => iprop(∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
        ⌜new_ptr.provenance = some (new_id, ()) ∧
          0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
          SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          LLBC.IrisExt.specMapSorted (frame.locals.insertOnly ⟨mkName x⟩ new_ptr) ∧
          (∀ y, y ≠ ⟨mkName x⟩ →
            (frame.locals.insertOnly ⟨mkName x⟩ new_ptr).get y = frame.locals.get y) ∧
          th' = { self with stack := init ++ [{ frame with
            locals := frame.locals.insertOnly ⟨mkName x⟩ new_ptr }] }⌝ ∗
        localPlace T { frame with
          locals := frame.locals.insertOnly ⟨mkName x⟩ new_ptr }
          x new_id new_ptr.addr rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc new_id) pty .bot)) := by
  cases hinst
  exact lstmt_storageLive_reuse_uninit_sorted κ γt γf SpawnOblig TermPost tid self init frame x pty
    old_id old_ba hstack hsorted hres hlay hwf

/-- Polymorphic `StmtInst` wrapper for `specMapSorted`-preserving `.StorageDead x`. -/
theorem lstmt_poly_storageDead_uninit_sorted (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {mStmt : Statement}
    (self : Thread (BasicMem T)) (init : List (StackFrame (BasicMem T)))
    (frame : StackFrame (BasicMem T)) (x : Nat) (pty : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align} (id : AllocId) (ba : Address)
    (hinst : StmtInst T pc.bundle pc.env.prog tbl κ.monoEnv (.StorageDead x) mStmt)
    (hstack : self.stack = init ++ [frame])
    (hsorted : LLBC.IrisExt.specMapSorted frame.locals)
    (hres : κ.resolvePoly? pty false 64 = .ok rty) :
    localPlace T frame x id ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty .bot -∗
    LStmtWP κ γt γf SpawnOblig TermPost tid E F F self mStmt
      (fun th' => iprop(∃ locals',
        ⌜frame.locals.remove ⟨mkName x⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
          LLBC.IrisExt.specMapSorted locals' ∧
          locals'.get ⟨mkName x⟩ = none ∧
          (∀ y, y ≠ ⟨mkName x⟩ → locals'.get y = frame.locals.get y) ∧
          th' = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  cases hinst
  exact lstmt_storageDead_uninit_sorted κ γt γf SpawnOblig TermPost tid self init frame x pty
    id ba hstack hsorted hres

end PolyStmtWrappers

end LLBC
