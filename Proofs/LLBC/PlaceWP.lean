/-
  LLBC Polymorphic CFG WP — Place Evaluation & Core `LPlaceWP`/`LValWP` Judgments (`LLBC/PlaceWP.lean`).

  Starts Wave 3 by lifting MiniRust's `evalPlaceLang` and `evalValueLang` WP judgments into
  frame-aware, thread-pool-aware LLBC judgments (`LPlaceWP`, `LValWP`) and proving all
  base, projection, dereference, and polymorphic `PlaceInst` rules:

  - Section 1: Core Wave 3 Judgments (`localPlace`, `LPlaceWP`, `LValWP`) & Full Combinator Suites
  - Section 2: Base Place Rules (`lplace_local`, `lplace_local_own`, `lplace_global`,
      `lplace_global_init`, `lplace_global_ro`)
  - Section 3: Projection Place Rules (`Field`, `Downcast`, `Index` for arrays and slices)
  - Section 4: `Deref` Place Rules (`*const`/`*mut`, safe ptrs, `ptr_inbounds_alive` bridges,
      `&mut T`, `&T`, `.borrowRes`, `Box<T>`)
  - Section 5: `PlaceInstCore` / `PlaceInst` Polymorphic Wrappers & Chained Projections
      (`PlaceProjStep`, `applyPlaceProjSteps`, `lplace_proj_chain`)
-/
import Proofs.LLBC.ReorgMut
import Proofs.LLBC.IrisExt.VTableWP
import Proofs.LLBC.IrisExt.AtomicExtWP
import Proofs.LLBC.Poly.MonoSound

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 1: Core Wave 3 Judgments (`localPlace`, `LPlaceWP`, `LValWP`) & Combinators -/

section CoreJudgments

/-- Persistent bridge from MiniRust's `StackFrame` local-slot map to `LLBCFrame`'s
    `stackPlace id ba`, carrying the static local type and persistent `alloc_info`. -/
def localPlace (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId) (ba : Int)
    (ty : Ty) (sz : Size) (al : Align) : IProp GF :=
  iprop(⌜frame.func.locals.get ⟨mkName x⟩ = some ty ∧
    frame.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
    alloc_info (T := T) id .Stack ba sz al)

instance instPersistentLocalPlace {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId) (ba : Int)
    (ty : Ty) (sz : Size) (al : Align) :
    Persistent (PROP := IProp GF) (localPlace T frame x id ba ty sz al) := by
  unfold localPlace; infer_instance

instance instTimelessLocalPlace {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId) (ba : Int)
    (ty : Ty) (sz : Size) (al : Align) :
    Timeless (PROP := IProp GF) (localPlace T frame x id ba ty sz al) := by
  unfold localPlace; infer_instance

/-- Combining `localPlace` with persistent `alloc_info` at `.Stack` yields agreement on `(ba, sz, al)`. -/
theorem localPlace_agree_alloc_info {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {frame : StackFrame (BasicMem T)} {x : Nat} {id : AllocId} {ba ba' : Int}
    {ty : Ty} {sz sz' : Size} {al al' : Align} :
    ⊢@{IProp GF}
      localPlace T frame x id ba ty sz al -∗
      alloc_info (T := T) id .Stack ba' sz' al' -∗
      ⌜ba' = ba ∧ sz' = sz ∧ al' = al⌝ := by
  unfold localPlace
  iintro ⟨_, #Hinfo⟩ #Hinfo'
  ihave %heq := alloc_info_agree (T := T) id .Stack .Stack ba' ba sz' sz al' al $$ Hinfo' Hinfo
  ipureintro
  exact ⟨heq.2.1, heq.2.2.1, heq.2.2.2⟩

/-- Combining `localPlace` with linear `stackSlotTok T id .Stack ba' sz' al'` yields
    `⌜ba' = ba ∧ sz' = sz ∧ al' = al⌝` while preserving `stackSlotTok`. -/
theorem localPlace_agree_stackSlotTok {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {frame : StackFrame (BasicMem T)} {x : Nat} {id : AllocId} {ba ba' : Int}
    {ty : Ty} {sz sz' : Size} {al al' : Align} :
    ⊢@{IProp GF}
      localPlace T frame x id ba ty sz al -∗
      stackSlotTok T id .Stack ba' sz' al' -∗
      stackSlotTok T id .Stack ba' sz' al' ∗ ⌜ba' = ba ∧ sz' = sz ∧ al' = al⌝ := by
  iintro #Hloc Htok
  icases stackSlotTok_extract_info id .Stack ba' sz' al' $$ Htok with ⟨Htok', #Hinfo'⟩
  ihave %heq := localPlace_agree_alloc_info $$ Hloc Hinfo'
  isplitl [Htok']; · iexact Htok'
  ipureintro; exact heq

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Core Wave 3 place-evaluation judgment threading `LLBCFrame κ γt γf` and thread-local
    non-atomic invariant pool `NaPool γt F₁ → F₂` across `Thread.evalPlaceLang`. -/
noncomputable def LPlaceWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (pe : PlaceExpr)
    (Φ : MrPlace → Ty → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    WPi (embedLangStep tid (self.evalPlaceLang pc.env pe).run) @>
      langH T SpawnOblig TermPost; E
      {{ fun ((p, mty), th1) =>
        iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty) }})

/-- Core Wave 3 value-evaluation judgment threading `LLBCFrame κ γt γf` and thread-local
    non-atomic invariant pool `NaPool γt F₁ → F₂` across `Thread.evalValueLang`. -/
noncomputable def LValWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (ve : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    WPi (embedLangStep tid (self.evalValueLang pc.env ve).run) @>
      langH T SpawnOblig TermPost; E
      {{ fun ((mv, mty), th1) =>
        iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty) }})

theorem LPlaceWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} :
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        WPi (embedLangStep tid (self.evalPlaceLang pc.env pe).run) @>
          langH T SpawnOblig TermPost; E
          {{ fun ((p, mty), th1) =>
            iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty) }} :=
  .rfl

theorem LValWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        WPi (embedLangStep tid (self.evalValueLang pc.env ve).run) @>
          langH T SpawnOblig TermPost; E
          {{ fun ((mv, mty), th1) =>
            iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty) }} :=
  .rfl

/-! ### `LPlaceWP` Combinators -/

theorem LPlaceWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ Ψ : MrPlace → Ty → IProp GF} :
    ⊢@{IProp GF}
      (∀ p mty, Φ p mty -∗ Ψ p mty) -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Ψ := by
  unfold LPlaceWP
  iintro Hwand Hwp Hframe Hpool
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool'
  iapply Hwand $$ HΦ

theorem LPlaceWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ Ψ : MrPlace → Ty → IProp GF}
    (h : ∀ p mty, Φ p mty ⊢@{IProp GF} Ψ p mty) :
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Ψ := by
  iintro Hwp
  iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %p %mty HΦ; iapply h $$ HΦ

theorem LPlaceWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {R : IProp GF} {Φ : MrPlace → Ty → IProp GF} :
    ⊢@{IProp GF}
      R ∗ LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe
        (fun p mty => iprop(R ∗ Φ p mty)) := by
  iintro ⟨HR, Hwp⟩
  iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %p %mty HΦ
  iframe HR HΦ

theorem LPlaceWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} {R : IProp GF} :
    ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ ∗ R -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe
        (fun p mty => iprop(Φ p mty ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %p %mty HΦ
  iframe HΦ HR

theorem LPlaceWP_fupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} :
    (|={E}=> LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  unfold LPlaceWP
  iintro Hwp Hframe Hpool
  imod Hwp
  iapply Hwp $$ Hframe Hpool

theorem LPlaceWP_fupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} :
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe
      (fun p mty => iprop(|={E}=> Φ p mty)) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  unfold LPlaceWP
  iintro Hwp Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', >HΦ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool' HΦ

theorem LPlaceWP_lupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {R : IProp GF} {Φ : MrPlace → Ty → IProp GF} :
    ⊢@{IProp GF}
      LUpd κ γt γf E E F₁ F₁' R -∗
      (R -∗ LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁' F₂ self pe Φ) -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  unfold LUpd LPlaceWP
  iintro Hupd Hcont Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HR⟩
  iapply Hcont $$ HR Hframe' Hpool'

theorem LPlaceWP_lupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ Ψ : MrPlace → Ty → IProp GF} :
    ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ -∗
      (∀ p mty, Φ p mty -∗ LUpd κ γt γf E E F₂ F₃ (Ψ p mty)) -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self pe Ψ := by
  unfold LUpd LPlaceWP
  iintro Hwp Hcont Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  imod Hcont $$ %res.1.1 %res.1.2 HΦ Hframe' Hpool' with ⟨Hframe'', Hpool'', HΨ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe'' Hpool'' HΨ

theorem LPlaceWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F_ext : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} (hdisj : F₁ ## F_ext) :
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E (F₁ ∪ F_ext) (F₂ ∪ F_ext) self pe Φ := by
  unfold LPlaceWP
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

theorem LPlaceWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} (hsub : F₁ ⊆ F₁') :
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₁ self pe Φ ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁' F₁' self pe Φ := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LPlaceWP_naPool_frame κ γt γf SpawnOblig TermPost tid LawfulSet.disjoint_diff_right

theorem LPlaceWP_noErr_weaken (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → Ty → IProp GF} :
    LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self pe Φ ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  unfold LPlaceWP
  iintro Hwp Hframe Hpool
  iapply (wpi_lang_noErr_weaken SpawnOblig TermPost tid E E)
  iapply Hwp $$ Hframe Hpool

/-! ### `LValWP` Combinators -/

theorem LValWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ Ψ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      (∀ mv mty, Φ mv mty -∗ Ψ mv mty) -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Ψ := by
  unfold LValWP
  iintro Hwand Hwp Hframe Hpool
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool'
  iapply Hwand $$ HΦ

theorem LValWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ Ψ : MrValue → Ty → IProp GF}
    (h : ∀ mv mty, Φ mv mty ⊢@{IProp GF} Ψ mv mty) :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Ψ := by
  iintro Hwp
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %mv %mty HΦ; iapply h $$ HΦ

theorem LValWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {R : IProp GF} {Φ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      R ∗ LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve
        (fun mv mty => iprop(R ∗ Φ mv mty)) := by
  iintro ⟨HR, Hwp⟩
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %mv %mty HΦ
  iframe HR HΦ

theorem LValWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} {R : IProp GF} :
    ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ ∗ R -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve
        (fun mv mty => iprop(Φ mv mty ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %mv %mty HΦ
  iframe HΦ HR

theorem LValWP_fupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} :
    (|={E}=> LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ := by
  unfold LValWP
  iintro Hwp Hframe Hpool
  imod Hwp
  iapply Hwp $$ Hframe Hpool

theorem LValWP_fupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve
      (fun mv mty => iprop(|={E}=> Φ mv mty)) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ := by
  unfold LValWP
  iintro Hwp Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', >HΦ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool' HΦ

theorem LValWP_lupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {R : IProp GF} {Φ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      LUpd κ γt γf E E F₁ F₁' R -∗
      (R -∗ LValWP κ γt γf SpawnOblig TermPost tid E F₁' F₂ self ve Φ) -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ := by
  unfold LUpd LValWP
  iintro Hupd Hcont Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HR⟩
  iapply Hcont $$ HR Hframe' Hpool'

theorem LValWP_lupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ Ψ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ -∗
      (∀ mv mty, Φ mv mty -∗ LUpd κ γt γf E E F₂ F₃ (Ψ mv mty)) -∗
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self ve Ψ := by
  unfold LUpd LValWP
  iintro Hwp Hcont Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  imod Hcont $$ %res.1.1 %res.1.2 HΦ Hframe' Hpool' with ⟨Hframe'', Hpool'', HΨ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe'' Hpool'' HΨ

theorem LValWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F_ext : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} (hdisj : F₁ ## F_ext) :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E (F₁ ∪ F_ext) (F₂ ∪ F_ext) self ve Φ := by
  unfold LValWP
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

theorem LValWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} (hsub : F₁ ⊆ F₁') :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₁ self ve Φ ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁' F₁' self ve Φ := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LValWP_naPool_frame κ γt γf SpawnOblig TermPost tid LawfulSet.disjoint_diff_right

theorem LValWP_noErr_weaken (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → Ty → IProp GF} :
    LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self ve Φ ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ := by
  unfold LValWP
  iintro Hwp Hframe Hpool
  iapply (wpi_lang_noErr_weaken SpawnOblig TermPost tid E E)
  iapply Hwp $$ Hframe Hpool

end CoreJudgments

/-! ## Section 2: Base Place Rules (`Local` and `Global`) -/

section BasePlaces

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Evaluate a local variable place `.Local ⟨mkName x⟩` under `localPlace`, returning
    `stackPlace id ba` and static type `ty` at arbitrary masks `(E, F)`. -/
theorem lplace_local (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ba : Int) (ty : Ty) (sz : Size) (al : Align)
    (hcur : self.curFrame = .ret frame) :
    localPlace T frame x id ba ty sz al ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self (.Local ⟨mkName x⟩)
        (fun p mty => iprop(⌜p = stackPlace id ba ∧ mty = ty⌝)) := by
  unfold localPlace LPlaceWP
  iintro ⟨⟨%hfty, %hget⟩, _⟩ Hframe Hpool
  ihave Hwp := iwp_evalPlace_local SpawnOblig TermPost tid (Ms := E) self pc.env ⟨mkName x⟩
    frame ty { addr := ba, provenance := some (id, ()) } hcur hfty hget
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro
    exact ⟨rfl, rfl⟩

/-- Convenience variant of `lplace_local` combining `localPlace` with `locOwn γf (.alloc id) pty v`,
    preserving `locOwn` and deriving `rty.ty.layout? T = some (.Sized sz al)` via `lupd_loc_stack_info`. -/
theorem lplace_local_own (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ba : Int) (ty : Ty) (sz : Size) (al : Align)
    (pty : PolyTyId) (rty : ResolvedTy) (v : LLBCVal)
    (hcur : self.curFrame = .ret frame)
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hty : ty = rty.ty) :
    localPlace T frame x id ba ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self (.Local ⟨mkName x⟩)
      (fun p mty => iprop(⌜p = stackPlace id ba ∧ mty = rty.ty ∧
        rty.ty.layout? T = some (.Sized sz al)⌝ ∗ locOwn (GF := GF) γf (.alloc id) pty v)) := by
  iintro #Hloc Hown
  iapply (LPlaceWP_lupd_l κ γt γf SpawnOblig TermPost tid) $$ [Hown]
  · iapply (lupd_loc_stack_info κ γt γf id pty v) $$ Hown
  · iintro ⟨Hown', %ba', %sz', %al', %rty', ⟨%hres', %hlay'⟩, #Hinfo'⟩
    have hrty : rty' = rty := by rw [hres] at hres'; cases hres'; rfl
    subst hrty
    ihave %heq := localPlace_agree_alloc_info $$ Hloc Hinfo'
    obtain ⟨rfl, rfl, rfl⟩ := heq
    ihave HlocWp := lplace_local κ γt γf SpawnOblig TermPost tid self frame x id ba' ty sz' al' hcur $$ Hloc
    iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [Hown'] HlocWp
    iintro %p %mty ⟨%hp, %hmty⟩
    iframe Hown'
    ipureintro
    exact ⟨hp, hmty.trans hty, hlay'⟩

/-- General global place evaluation matching `PlaceInst.global`, given `env.global_ptrs.get gName`
    and an unsigned in-bounds witness for `basePtr.addr`. -/
theorem lplace_global (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (gName : GlobalName) (gty : Ty)
    (basePtr : ThinPointer (BasicProvenance Unit)) (tyLay : LayoutStrategy) (tyAlign : Align)
    (hptr : pc.env.global_ptrs.get gName = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : gty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    (emp : IProp GF) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self
        (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
          (.Ptr (.Raw gty.metaKind))) gty)
        (fun p mty => iprop(⌜p = resPlace ∧ mty = gty⌝)) := by
  intro resPlace
  unfold LPlaceWP
  iintro _ Hframe Hpool
  have hinb0 : SpecInt.inBounds (basePtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
    simpa [Size.ZERO, Size.bytes] using hinb
  have hptr_eq : ({ addr := basePtr.addr + Size.ZERO.bytes, provenance := basePtr.provenance } :
      ThinPointer (BasicProvenance Unit)) = basePtr := by
    rcases basePtr with ⟨addr, prov⟩
    simp [Size.ZERO, Size.bytes]
  iapply (iwp_evalPlace_deref_raw SpawnOblig TermPost tid (Ms := E) self pc.env
    (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw gty.metaKind)))
    gty _ (iprop(LLBCFrame κ γt γf ∗ NaPool γt F)))
  · iintro ⟨Hf, Hp⟩
    ihave Hval := iwp_evalValue_constant_globalPointer SpawnOblig NoErrPost tid (Ms := E) self pc.env
      { name := gName, offset := Size.ZERO } (.Ptr (.Raw gty.metaKind)) basePtr hptr hinb0
    iapply wpi_wand $$ [Hval]
    · iapply Hval; itrivial
    · iintro %res %hres
      subst hres
      rw [hptr_eq]
      iexists basePtr.widen none, (.Raw gty.metaKind), tyLay, tyAlign
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, hlay, hal⟩
      · isplitr; · ipureintro; rfl
        iframe Hf Hp
        ipureintro; exact ⟨rfl, rfl⟩
  · iframe Hframe Hpool

/-- Global place evaluation backed by `global_init_res T pc.env (gName, g)` from `MachineInit`. -/
theorem lplace_global_init (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (gName : GlobalName) (g : Global) (gty : Ty)
    (tyLay : LayoutStrategy) (tyAlign : Align)
    (hlay : gty.layout T = .ret tyLay)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign) :
    global_init_res T pc.env (gName, g) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self
        (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
          (.Ptr (.Raw gty.metaKind))) gty)
        (fun p mty => iprop(∃ basePtr id bs,
          ⌜pc.env.global_ptrs.get gName = some basePtr ∧
            basePtr.provenance = some (id, ()) ∧
            0 < basePtr.addr ∧
            g.align.isAligned basePtr.addr = true ∧
            SpecInt.inBounds (basePtr.addr + g.bytes.length) .Unsigned (Target.ptrSize T) = true ∧
            initGlobalBytes T pc.env.global_ptrs g = .ret bs ∧
            p = { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr } ∧
            mty = gty⌝ ∗
          alloc_info (T := T) id .Global basePtr.addr ⟨g.bytes.length⟩ g.align ∗
          alloc_alive (T := T) id .Global ⟨g.bytes.length⟩ (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs)) := by
  unfold LPlaceWP
  iintro Hinit Hframe Hpool
  have hrel_le : Size.ZERO ≤ ⟨g.bytes.length⟩ := Nat.zero_le _
  iapply (iwp_evalPlace_deref_raw SpawnOblig TermPost tid (Ms := E) self pc.env
    (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw gty.metaKind)))
    gty _ (iprop(global_init_res T pc.env (gName, g) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)))
  · iintro ⟨Hi, Hf, Hp⟩
    ihave Hval := iwp_evalValue_constant_globalPointer_init SpawnOblig NoErrPost tid (Ms := E) self pc.env
      { name := gName, offset := Size.ZERO } g (.Ptr (.Raw gty.metaKind)) hrel_le $$ Hi
    iapply wpi_wand $$ Hval
    iintro %res ⟨%basePtr, %id, %bs,
      ⟨%hget, %hprov, %hpos, %hal_g, %hinb_end, %hinb_off, %hinit, %hres⟩,
      Hinfo, Halive, Hslice⟩
    subst hres
    have hptr_eq : ({ addr := basePtr.addr + Size.ZERO.bytes, provenance := basePtr.provenance } :
        ThinPointer (BasicProvenance Unit)) = basePtr := by
      rcases basePtr with ⟨addr, prov⟩
      simp [Size.ZERO, Size.bytes]
    rw [hptr_eq]
    iexists basePtr.widen none, (.Raw gty.metaKind), tyLay, tyAlign
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, hlay, hal⟩
    · isplitr; · ipureintro; rfl
      iframe Hf Hp
      iexists basePtr, id, bs
      isplitr
      · ipureintro; exact ⟨hget, hprov, hpos, hal_g, hinb_end, hinit, rfl, rfl⟩
      · iframe Hinfo Halive Hslice
  · iframe Hinit Hframe Hpool

/-- Persistent global place evaluation backed by `global_ro_pts T pc.env gName gp v gty`. -/
theorem lplace_global_ro (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (gName : GlobalName) (gp : MrPlace) (v : MrValue) (gty : Ty)
    (hinb : SpecInt.inBounds gp.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) :
    global_ro_pts T pc.env gName gp v gty ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self
        (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
          (.Ptr (.Raw gty.metaKind))) gty)
        (fun p mty => iprop(⌜p = gp ∧ mty = gty⌝)) := by
  unfold global_ro_pts
  iintro ⟨⟨%hget, %hmeta⟩, #Hpts⟩
  unfold place_pts place_pts_raw
  icases Hpts with ⟨%bs, _, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, _, _⟩, _⟩
  have hgp : gp = { ptr := gp.ptr.thin_pointer.widen none, aligned := al.isAligned gp.ptr.thin_pointer.addr } := by
    rcases gp with ⟨⟨tp, md⟩, b⟩
    dsimp only at hmeta hp
    subst hmeta
    have hb : b = true := hp.1
    have hal : al.isAligned tp.addr = true := hp.2.2.2.2.2.1
    simp [ThinPointer.widen, hb, hal]
  have hal_comp : pc.env.computeAlign (.Sized sz al) none = .ret al := rfl
  let resPlace : MrPlace :=
    { ptr := gp.ptr.thin_pointer.widen none, aligned := al.isAligned gp.ptr.thin_pointer.addr }
  have hgl : (emp : IProp GF) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self
        (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO })
          (.Ptr (.Raw gty.metaKind))) gty)
        (fun p mty => iprop(⌜p = resPlace ∧ mty = gty⌝)) :=
    lplace_global κ γt γf SpawnOblig TermPost tid self gName gty gp.ptr.thin_pointer
      (.Sized sz al) al hget hinb hp.2.2.2.2.1 hal_comp
  ihave Hgl := hgl $$ []
  · itrivial
  iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hgl
  iintro %p %mty ⟨%hp_eq, %hmty⟩
  ipureintro
  exact ⟨hp_eq.trans hgp.symm, hmty⟩

end BasePlaces

/-! ## Section 3: Projection Place Rules (`Field`, `Downcast`, `Index`) -/

section ProjectionPlaces

private theorem size_mulM_of_nonneg (s : Size) (n : Int) (hn : 0 ≤ n) :
    s.mulM n = .ret ⟨s.bytesNat * n.toNat⟩ := by
  unfold Size.mulM Size.fromBytes
  have hce : n = Int.ofNat n.toNat := (Int.toNat_of_nonneg hn).symm
  have hnn : ¬ (s.bytes * n < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hn)
  simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
  congr 1; congr 1
  change (s.bytes * n).toNat = s.bytesNat * n.toNat
  conv => lhs; arg 1; arg 2; rw [hce]
  change (Int.ofNat s.bytesNat * Int.ofNat n.toNat).toNat = _
  simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]

private theorem size_mulNat_bytes (s : Size) (n : Int) (hn : 0 ≤ n) :
    (⟨s.bytesNat * n.toNat⟩ : Size).bytes = s.bytes * n := by
  have hce : n = Int.ofNat n.toNat := (Int.toNat_of_nonneg hn).symm
  change (Int.ofNat (s.bytesNat * n.toNat)) = s.bytes * n
  conv => rhs; arg 2; rw [hce]
  change Int.ofNat (s.bytesNat * n.toNat) = Int.ofNat s.bytesNat * Int.ofNat n.toNat
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]

private theorem specList_indexAtM_eq_ret {α : Type} (l : SpecList α) (i : Int) (x : α)
    (hge : 0 ≤ i) (hget : l[i.toNat]? = some x) :
    SpecList.indexAtM l i = .ret x := by
  unfold SpecList.indexAtM assertM
  have hb : decide (i ≥ 0) = true := decide_eq_true (by omega)
  simp only [hb, ↓reduceIte, pure_bind, Option.unwrapM, hget]
  rfl

private theorem specMap_indexAtM_eq_ret {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V)
    (hget : m.get k = some v) :
    m.indexAtM k = .ret v := by
  unfold SpecMap.indexAtM Option.unwrapM
  rw [hget]; rfl

private theorem layout_isSized_false_of_computeSizeAndAlign_some {M : Type} [Memory M]
    (lay : LayoutStrategy) (metaVal : PointerMeta (Memory.Provenance M))
    (vtl : ThinPointer (Memory.Provenance M) → PanicM VTable)
    (res : Size × Align)
    (h : lay.computeSizeAndAlign (some metaVal) vtl = .ret res) :
    lay.isSized = false := by
  cases lay with
  | Sized _ _ =>
    unfold LayoutStrategy.computeSizeAndAlign specPanic at h
    cases h
  | Slice _ _ | TraitObject _ | Tuple _ _ => rfl

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- General tuple field projection rule in `LPlaceWP` (covers both sized and unsized-tail-by-index
    fields; see `lplace_field_sized` for sized fields returning `placeOffset root offset`). -/
theorem lplace_field (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (field : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ sized_fields headLay unsized offset field_ty tyLay totalSize fieldLay dq,
          ⌜ty = .Tuple sized_fields headLay unsized ∧
            field ≥ 0 ∧ field < SpecList.len sized_fields ∧
            SpecList.indexAtM sized_fields field = .ret (offset, field_ty) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
            offset ≤ totalSize ∧ field_ty.layout T = .ret fieldLay ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
            let ptr_off : MrThinPtr :=
              { addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance }
            let ptr' := if !fieldLay.isSized then ptr_off.widen root.ptr.metadata else ptr_off.widen none
            Φ { root with ptr := ptr' } field_ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Field rootExpr field) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_field SpawnOblig TermPost tid (Ms := E) self pc.env rootExpr field
    (fun ((p, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hroot' := hroot
    unfold LPlaceWP at hroot'
    ihave H1 := hroot' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %sf, %hl, %us, %off, %fty, %tl, %tsz, %fl, %dq, %hpure, Hpi, Hwand⟩
    rcases res with ⟨⟨root, ty⟩, th1⟩
    dsimp only at hth
    subst hth
    iexists sf, hl, us, off, fty, tl, tsz, fl, dq
    isplitr; · ipureintro; exact hpure
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ Hpi'
  · iframe HP Hframe Hpool

/-- Sized tuple/struct field projection rule in `LPlaceWP`, returning `placeOffset root offset`. -/
theorem lplace_field_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (field : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ sized_fields headLay unsized offset field_ty tyLay totalSize fsz fal dq,
          ⌜ty = .Tuple sized_fields headLay unsized ∧
            field ≥ 0 ∧ field < SpecList.len sized_fields ∧
            SpecList.indexAtM sized_fields field = .ret (offset, field_ty) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
            offset ≤ totalSize ∧ field_ty.layout T = .ret (.Sized fsz fal) ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
            Φ (placeOffset root offset) field_ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Field rootExpr field) Φ := by
  refine lplace_field κ γt γf SpawnOblig TermPost tid self rootExpr field Φ P ?_
  iintro HP
  ihave Hroot := hroot
  ihave H1 := Hroot $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %root %ty ⟨%sf, %hl, %us, %off, %fty, %tl, %tsz, %fsz, %fal, %dq,
    ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10⟩, Hpi, Hwand⟩
  iexists sf, hl, us, off, fty, tl, tsz, (.Sized fsz fal), dq
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  dsimp only
  simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let ptr_off : MrThinPtr :=
    { addr := root.ptr.thin_pointer.addr + Size.bytes off, provenance := root.ptr.thin_pointer.provenance }
  have heq : ({ root with ptr := ptr_off.widen none } : MrPlace) = placeOffset root off := rfl
  rw [heq]
  iapply Hwand $$ Hpi'

/-- Well-formed union field projection rule in `LPlaceWP`. -/
theorem lplace_field_union (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (field : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ fields chunks size align offset field_ty dq,
          ⌜ty = .Union fields chunks size align ∧
            ty.Wf T pc.env.prog ∧
            root.ptr.metadata = none ∧
            0 ≤ field ∧ field < SpecList.len fields ∧
            fields[field.toNat]? = some (offset, field_ty) ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
            Φ (placeOffset root offset) field_ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Field rootExpr field) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_field_union_wf SpawnOblig TermPost tid (Ms := E) self pc.env rootExpr field
    (fun ((p, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hroot' := hroot
    unfold LPlaceWP at hroot'
    ihave H1 := hroot' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %fs, %cs, %sz, %al, %off, %fty, %dq, %hpure, Hpi, Hwand⟩
    rcases res with ⟨⟨root, ty⟩, th1⟩
    dsimp only at hth
    subst hth
    iexists fs, cs, sz, al, off, fty, dq
    isplitr; · ipureintro; exact hpure
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ Hpi'
  · iframe HP Hframe Hpool

/-- Unsized tail field projection rule in `LPlaceWP`. -/
theorem lplace_field_unsizedTail (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (idx : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ sizedFields head unsizedTy metaVal tailLay tailSize tailAlign dq,
          ⌜ty = .Tuple sizedFields head (some unsizedTy) ∧
            idx = SpecList.len sizedFields ∧
            root.ptr.metadata = some metaVal ∧
            unsizedTy.layout T = .ret tailLay ∧
            tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign) ∧
            SpecInt.inBounds (head.tailOffset tailAlign).bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes)
              .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq -∗
            Φ (dstTailPlace root (head.tailOffset tailAlign)) unsizedTy)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Field rootExpr idx) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_field_unsizedTail SpawnOblig TermPost tid (Ms := E) self pc.env rootExpr idx
    (fun ((p, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hroot' := hroot
    unfold LPlaceWP at hroot'
    ihave H1 := hroot' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %sf, %hd, %ut, %mv, %tl, %tsz, %tal, %dq, %hpure, Hpi, Hwand⟩
    rcases res with ⟨⟨root, ty⟩, th1⟩
    dsimp only at hth
    subst hth
    iexists sf, hd, ut, mv, tl, tsz, tal, dq
    isplitr; · ipureintro; exact hpure
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ Hpi'
  · iframe HP Hframe Hpool

/-- Specialization of `lplace_field_unsizedTail` to `.TraitObject traitName`. -/
theorem lplace_field_unsizedTail_traitObject (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (idx : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ sizedFields head traitName vtPtr vt dq,
          ⌜ty = .Tuple sizedFields head (some (.TraitObject traitName)) ∧
            idx = SpecList.len sizedFields ∧
            root.ptr.metadata = some (.VTablePointer vtPtr) ∧
            pc.env.vtableLookup vtPtr = .ret vt ∧
            SpecInt.inBounds (head.tailOffset vt.align).bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset vt.align).bytes)
              .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset vt.align).bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset vt.align).bytes dq -∗
            Φ (dstTailPlace root (head.tailOffset vt.align)) (.TraitObject traitName))))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Field rootExpr idx) Φ := by
  refine lplace_field_unsizedTail κ γt γf SpawnOblig TermPost tid self rootExpr idx Φ P ?_
  iintro HP
  ihave Hroot := hroot
  ihave H1 := Hroot $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %root %ty ⟨%sf, %hd, %tn, %vtp, %vt, %dq, ⟨%h1, %h2, %h3, %h4, %h5, %h6⟩, Hpi, Hwand⟩
  iexists sf, hd, (.TraitObject tn), (.VTablePointer vtp), (.TraitObject tn), vt.size, vt.align, dq
  isplitr
  · ipureintro
    refine ⟨h1, h2, h3, rfl, ?_, h5, h6⟩
    unfold LayoutStrategy.computeSizeAndAlign; rw [h4]; rfl
  · isplitl [Hpi]; · iexact Hpi
    iexact Hwand

/-- Specialization of `lplace_field_unsizedTail` to `.Slice elemTy`. -/
theorem lplace_field_unsizedTail_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (idx : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ sizedFields head elemTy count elemSize elemAlign dq,
          ⌜ty = .Tuple sizedFields head (some (.Slice elemTy)) ∧
            idx = SpecList.len sizedFields ∧
            root.ptr.metadata = some (.ElementCount count) ∧
            0 ≤ count ∧
            elemTy.layout T = .ret (.Sized elemSize elemAlign) ∧
            SpecInt.inBounds (head.tailOffset elemAlign).bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset elemAlign).bytes)
              .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset elemAlign).bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset elemAlign).bytes dq -∗
            Φ (dstTailPlace root (head.tailOffset elemAlign)) (.Slice elemTy))))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Field rootExpr idx) Φ := by
  refine lplace_field_unsizedTail κ γt γf SpawnOblig TermPost tid self rootExpr idx Φ P ?_
  iintro HP
  ihave Hroot := hroot
  ihave H1 := Hroot $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %root %ty ⟨%sf, %hd, %et, %cnt, %esz, %eal, %dq, ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hpi, Hwand⟩
  iexists sf, hd, (.Slice et), (.ElementCount cnt), (.Slice esz eal), ⟨esz.bytesNat * cnt.toNat⟩, eal, dq
  isplitr
  · ipureintro
    refine ⟨h1, h2, h3, ?_, ?_, h6, h7⟩
    · have hq : et.layout? T = some (.Sized esz eal) := by
        cases hq : et.layout? T with
        | none => simp [Ty.layout, Option.unwrapM, specPanic, hq] at h5
        | some l =>
          unfold Ty.layout Option.unwrapM at h5
          rw [hq] at h5
          exact congrArg some (ITree.ret.inj h5)
      simp only [Ty.layout, Ty.layout?, hq, Option.unwrapM]; rfl
    · unfold LayoutStrategy.computeSizeAndAlign; rw [size_mulM_of_nonneg esz cnt h4]; rfl
  · isplitl [Hpi]; · iexact Hpi
    iexact Hwand

/-- Well-formed enum variant downcast rule in `LPlaceWP`. -/
theorem lplace_downcast (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (discr : Int)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hroot : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty => iprop(∃ variants discr_ty disc size align var,
          ⌜ty = .Enum variants discr_ty disc size align ∧
            ty.Wf T pc.env.prog ∧
            variants.get discr = some var⌝ ∗
          (∀ var_al : Align,
            ⌜var.ty.Wf T pc.env.prog ∧
              var.ty.layout? T = some (.Sized size var_al) ∧
              var_al ≤ align ∧
              (align.isAligned root.ptr.thin_pointer.addr = true →
                var_al.isAligned root.ptr.thin_pointer.addr = true)⌝ -∗
            Φ root var.ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Downcast rootExpr discr) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_downcast_wf SpawnOblig TermPost tid (Ms := E) self pc.env rootExpr discr
    (fun ((p, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hroot' := hroot
    unfold LPlaceWP at hroot'
    ihave H1 := hroot' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %vs, %dt, %disc, %sz, %al, %var, %hpure, Hwand⟩
    rcases res with ⟨⟨root, ty⟩, th1⟩
    dsimp only at hth
    subst hth
    iexists vs, dt, disc, sz, al, var
    isplitr; · ipureintro; exact hpure
    iintro %var_al %hvp
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ %var_al %hvp
  · iframe HP Hframe Hpool

/-- Array indexing rule in `LPlaceWP`, composing `LPlaceWP` for `rootExpr` (`F₁ → F₂`) with
    `LValWP` for `indexExpr` (`F₂ → F₃`). -/
theorem lplace_index_array (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self indexExpr
            (fun idxVal _ => iprop(∃ elem_ty count index elemLay elem_size offset tyLay totalSize dq,
              ⌜ty = .Array elem_ty count ∧ idxVal = .Int index ∧ 0 ≤ index ∧ index < count ∧
                elem_ty.layout T = .ret elemLay ∧
                elemLay.expectSize "WF ensures array & slice elements are sized" = .ret elem_size ∧
                elem_size.mulM index = .ret offset ∧
                ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
                offset ≤ totalSize ∧
                SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
              (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
                Φ (placeOffset root offset) elem_ty))))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.Index rootExpr indexExpr) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_index SpawnOblig TermPost tid (Ms := E) self pc.env rootExpr indexExpr
    (fun ((p, mty), th2) => iprop(⌜th2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hstep' := hstep
    unfold LPlaceWP at hstep'
    ihave H1 := hstep' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨root, ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hval⟩
    subst hth1
    ihave H2 := LValWP_elim κ γt γf SpawnOblig NoErrPost tid $$ Hval Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨idxVal, _⟩, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, %et, %cnt, %idx, %el, %esz, %off, %tl, %tsz, %dq, %hpure, Hpi, Hwand⟩
    subst hth2
    iexists et, cnt, idx, el, esz, off, tl, tsz, dq
    isplitr; · ipureintro; exact hpure
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · ipureintro; rfl
    iframe Hf2 Hp2
    let ptr_off : MrThinPtr :=
      { addr := root.ptr.thin_pointer.addr + off.bytes, provenance := root.ptr.thin_pointer.provenance }
    have heq : ({ root with ptr := ptr_off.widen none } : MrPlace) = placeOffset root off := rfl
    rw [heq]
    iapply Hwand $$ Hpi'
  · iframe HP Hframe Hpool

/-- Slice indexing rule in `LPlaceWP`, composing `LPlaceWP` for `rootExpr` (`F₁ → F₂`) with
    `LValWP` for `indexExpr` (`F₂ → F₃`). -/
theorem lplace_index_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self rootExpr
        (fun root ty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self indexExpr
            (fun idxVal _ => iprop(∃ elem_ty count index elem_size elem_align dq,
              ⌜ty = .Slice elem_ty ∧
                root.ptr.metadata = some (.ElementCount count) ∧
                idxVal = .Int index ∧
                0 ≤ index ∧ index < count ∧
                elem_ty.layout T = .ret (.Sized elem_size elem_align) ∧
                SpecInt.inBounds (elem_size.bytes * index) .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (root.ptr.thin_pointer.addr + elem_size.bytes * index) .Unsigned
                  (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq ∗
              (ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq -∗
                let ptr' : MrThinPtr :=
                  { addr := root.ptr.thin_pointer.addr + elem_size.bytes * index,
                    provenance := root.ptr.thin_pointer.provenance }
                Φ { root with ptr := ptr'.widen none } elem_ty))))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.Index rootExpr indexExpr) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_index_slice SpawnOblig TermPost tid (Ms := E) self pc.env rootExpr indexExpr
    (fun ((p, mty), th2) => iprop(⌜th2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hstep' := hstep
    unfold LPlaceWP at hstep'
    ihave H1 := hstep' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨root, ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hval⟩
    subst hth1
    ihave H2 := LValWP_elim κ γt γf SpawnOblig NoErrPost tid $$ Hval Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨idxVal, _⟩, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, %et, %cnt, %idx, %esz, %eal, %dq, %hpure, Hpi, Hwand⟩
    subst hth2
    iexists et, cnt, idx, esz, eal, dq
    isplitr; · ipureintro; exact hpure
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · ipureintro; rfl
    iframe Hf2 Hp2
    iapply Hwand $$ Hpi'
  · iframe HP Hframe Hpool

end ProjectionPlaces

/-! ## Section 4: `Deref` Place Rules (`*const`/`*mut`, Safe Ptrs, `&mut T`, `&T`/`.borrowRes`, `Box<T>`) -/

section DerefPlaces

instance instTimelessPtrInboundsAlive {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : MrThinPtr) (offset : Int) (dq : DFrac) :
    Timeless (PROP := IProp GF) (ptr_inbounds_alive T ptr offset dq) := by
  unfold ptr_inbounds_alive
  split <;> infer_instance

/-- Shrink a non-negative `ptr_inbounds_alive T ptr n dq` witness to any sub-range `0 ≤ m ≤ n`,
    returning a reversible accessor that restores the original `n`-byte witness. -/
theorem ptr_inbounds_alive_shrink {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : MrThinPtr) (m n : Int) (dq : DFrac)
    (hm : 0 ≤ m) (hle : m ≤ n) :
    ptr_inbounds_alive T ptr n dq ⊢@{IProp GF}
      ptr_inbounds_alive T ptr m dq ∗
      (ptr_inbounds_alive T ptr m dq -∗ ptr_inbounds_alive T ptr n dq) := by
  by_cases hm0 : m = 0
  · subst hm0
    unfold ptr_inbounds_alive
    simp only [↓reduceIte]
    iintro Hn
    isplitr; · itrivial
    iintro _; iexact Hn
  · have hm_pos : m > 0 := by omega
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : n > 0 := by omega
    unfold ptr_inbounds_alive
    simp only [hm0, ↓reduceIte, hm_pos, hn_ne, hn_pos]
    iintro ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hprov, %hge, %hle_sz⟩, #Hinfo, Halive⟩
    isplitl [Halive]
    · iexists id, kind, base_addr, alloc_sz, alloc_al
      isplitr
      · ipureintro
        refine ⟨hprov, hge, ?_⟩
        have hm_abs : (m.natAbs : Int) ≤ (n.natAbs : Int) := by omega
        exact Int.le_trans (Int.add_le_add_left hm_abs _) hle_sz
      isplitr; · iexact Hinfo
      iexact Halive
    · iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov', %hge', %hle'⟩, #Hinfo', Halive'⟩
      have hid : id' = id := by rw [hprov] at hprov'; cases hprov'; rfl
      subst hid
      ihave %hieq := alloc_info_agree (T := T) id' kind' kind ba' base_addr asz' alloc_sz aal' alloc_al $$ Hinfo' Hinfo
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hieq
      iexists id', kind', ba', asz', aal'
      isplitr; · ipureintro; exact ⟨hprov, hge, hle_sz⟩
      isplitr; · iexact Hinfo
      iexact Halive'

/-- Zero-sized `ptr_inbounds_alive` holds unconditionally from `emp`. -/
theorem ptr_inbounds_alive_of_zst {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : MrThinPtr) (sz : Size) (dq : DFrac) (hz : sz.bytesNat = 0) :
    (emp : IProp GF) ⊢ ptr_inbounds_alive T ptr sz.bytes dq := by
  have hz_b : sz.bytes = 0 := by simp [Size.bytes]; exact hz
  unfold ptr_inbounds_alive
  simp only [hz_b, ↓reduceIte]
  exact .rfl

/-- Zero-sized `ptr_inbounds_alive` from `stackSlotTok` when `sz.bytesNat = 0`. -/
theorem ptr_inbounds_alive_of_stackSlotTok_zst {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (hz : sz.bytesNat = 0) :
    stackSlotTok T id kind ba sz al ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗
      ptr_inbounds_alive T { addr := ba, provenance := some (id, ()) } sz.bytes .discard := by
  iintro Htok
  isplitl [Htok]; · iexact Htok
  iapply ptr_inbounds_alive_of_zst _ sz _ hz
  itrivial

/-- Combine `stackSlotTok` + `alloc_alive` into a reversible `ptr_inbounds_alive` accessor.
    Note: this consumes `alloc_alive` even at `sz.bytesNat = 0`; for ZSTs, prefer
    `ptr_inbounds_alive_of_stackSlotTok_zst` (or `ptr_inbounds_alive_of_zst`), which keeps
    `stackSlotTok` intact and needs no `alloc_alive`. -/
theorem ptr_inbounds_alive_of_stackSlotTok_alive {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align) (dq : DFrac) :
    stackSlotTok T id kind ba sz al ∗ alloc_alive (T := T) id kind sz dq ⊢@{IProp GF}
      ptr_inbounds_alive T { addr := ba, provenance := some (id, ()) } sz.bytes dq ∗
      (ptr_inbounds_alive T { addr := ba, provenance := some (id, ()) } sz.bytes dq -∗
        stackSlotTok T id kind ba sz al ∗ alloc_alive (T := T) id kind sz dq) := by
  by_cases hz : sz.bytesNat = 0
  · iintro ⟨Htok, Hal⟩
    isplitr
    · iapply ptr_inbounds_alive_of_zst _ sz _ hz; itrivial
    · iintro _; iframe Htok Hal
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : sz.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hgt0 : sz.bytes > 0 := by change (sz.raw : Int) > 0; simp [Size.bytesNat] at hpos; omega
    have hpi_eq : (ptr_inbounds_alive (T := T) (GF := GF)
          { addr := ba, provenance := some (id, ()) } sz.bytes dq : IProp GF) =
        iprop(∃ id' kind' base_addr alloc_sz alloc_al,
          ⌜({ addr := ba, provenance := some (id, ()) } : MrThinPtr).provenance = some (id', ()) ∧
            0 ≤ ba - base_addr ∧
            (ba - base_addr) + (sz.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id' kind' base_addr alloc_sz alloc_al ∗
          alloc_alive (T := T) id' kind' alloc_sz dq) := by
      unfold ptr_inbounds_alive
      simp only [hne, hgt0, ↓reduceIte]
    iintro ⟨Htok, Hal⟩
    icases stackSlotTok_extract_info id kind ba sz al $$ Htok with ⟨Htok', #Hinfo⟩
    rw [hpi_eq]
    isplitl [Hal]
    · iexists id, kind, ba, sz, al
      isplitr
      · ipureintro
        refine ⟨rfl, ?_, ?_⟩
        · simp
        · simp [Size.bytes]
      · iframe Hinfo Hal
    · iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov, _, _⟩, #Hinfo', Hal'⟩
      have hid : id = id' := by cases hprov; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id kind kind' ba ba' sz asz' al aal' $$ Hinfo Hinfo'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      iframe Htok' Hal'

/-- Package `live_place_pts ∗ live_place_inbounds` into a reversible `ptr_inbounds_alive`
    accessor for sized types (hiding `place_pts` inside the closing wand). -/
theorem ptr_inbounds_alive_of_live_place_pts_sized {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue)
    (innerTy : Ty) (sz : Size) (al : Align)
    (hlay : innerTy.layout? T = some (.Sized sz al)) :
    live_place_pts T env p dq mv innerTy ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      ∃ dq_alive : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive -∗
          live_place_pts T env p dq mv innerTy) := by
  iintro ⟨Hlive, Hinb⟩
  icases live_place_pts_to_ptr_inbounds_acc env p dq mv innerTy sz al hlay $$ [Hlive Hinb] with
    ⟨%dq_al, Hpts, Hpi, Hclose⟩
  · iframe Hlive Hinb
  iexists dq_al
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hclose $$ Hpts Hpi'

/-- Combine `stackSlotTok` + `live_place_pts` via `stackSlotTok_to_live_place_inbounds` into
    `stackSlotTok ∗ ptr_inbounds_alive` with a closing wand back to `live_place_pts`. -/
theorem ptr_inbounds_alive_of_stackSlotTok_live {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (id : AllocId) (kind : AllocationKind)
    (p : MrPlace) (dq : DFrac) (mv : MrValue) (innerTy : Ty) (sz : Size) (al : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hmeta : p.ptr.metadata = none)
    (hal_p : p.aligned = true)
    (hlay : innerTy.layout? T = some (.Sized sz al)) :
    stackSlotTok T id kind p.ptr.thin_pointer.addr sz al ∗
      live_place_pts T env p dq mv innerTy ⊢@{IProp GF}
      stackSlotTok T id kind p.ptr.thin_pointer.addr sz al ∗
        ∃ dq_alive : DFrac,
          ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive ∗
          (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive -∗
            live_place_pts T env p dq mv innerTy) := by
  iintro ⟨Htok, Hlive⟩
  icases stackSlotTok_to_live_place_inbounds id kind p.ptr.thin_pointer.addr sz al $$ Htok with
    ⟨Htok', #Hinb⟩
  have hp_eq : ({ ptr := ({ addr := p.ptr.thin_pointer.addr, provenance := some (id, ()) } :
      MrThinPtr).widen none, aligned := true } : MrPlace) = p := by
    rcases p with ⟨⟨⟨addr, prov⟩, md⟩, b⟩
    dsimp only at hprov hmeta hal_p
    subst hprov hmeta hal_p
    rfl
  rw [hp_eq]
  isplitl [Htok']; · iexact Htok'
  iapply (ptr_inbounds_alive_of_live_place_pts_sized env p dq mv innerTy sz al hlay)
  iframe Hlive Hinb

/-- Combine `stackSlotTok` + `live_place_pts_uninit` via `stackSlotTok_to_live_place_inbounds` into
    `stackSlotTok ∗ ptr_inbounds_alive` with a closing wand back to `live_place_pts_uninit`. -/
theorem ptr_inbounds_alive_of_stackSlotTok_uninit {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (id : AllocId) (kind : AllocationKind)
    (p : MrPlace) (dq : DFrac) (innerTy : Ty) (sz : Size) (al : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hmeta : p.ptr.metadata = none)
    (hal_p : p.aligned = true)
    (hlay : innerTy.layout? T = some (.Sized sz al)) :
    stackSlotTok T id kind p.ptr.thin_pointer.addr sz al ∗
      live_place_pts_uninit T env p dq innerTy ⊢@{IProp GF}
      stackSlotTok T id kind p.ptr.thin_pointer.addr sz al ∗
        ∃ dq_alive : DFrac,
          ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive ∗
          (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive -∗
            live_place_pts_uninit T env p dq innerTy) := by
  iintro ⟨Htok, Hun⟩
  icases stackSlotTok_to_live_place_inbounds id kind p.ptr.thin_pointer.addr sz al $$ Htok with
    ⟨Htok', #Hinb⟩
  have hp_eq : ({ ptr := ({ addr := p.ptr.thin_pointer.addr, provenance := some (id, ()) } :
      MrThinPtr).widen none, aligned := true } : MrPlace) = p := by
    rcases p with ⟨⟨⟨addr, prov⟩, md⟩, b⟩
    dsimp only at hprov hmeta hal_p
    subst hprov hmeta hal_p
    rfl
  rw [hp_eq]
  isplitl [Htok']; · iexact Htok'
  icases live_place_pts_uninit_to_ptr_inbounds_acc env p dq innerTy sz al hlay $$ [Hun Hinb] with
    ⟨%dq_al, Hun_raw, Hpi, Hclose⟩
  · iframe Hun Hinb
  iexists dq_al
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hclose $$ Hun_raw Hpi'

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Raw pointer dereference (`*const T` / `*mut T`, thin or wide) in `LPlaceWP`. -/
theorem lplace_deref_raw (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr ptr_type tyLay tyAlign,
          ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = none ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
          Φ { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } ty))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_deref_raw SpawnOblig TermPost tid (Ms := E) self pc.env operand ty
    (fun ((p, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hval' := hval
    unfold LValWP at hval'
    ihave H1 := hval' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %ptr, %pt, %tl, %tal, %hpure, HΦ⟩
    rcases res with ⟨⟨val, opTy⟩, th1⟩
    dsimp only at hth
    subst hth
    iexists ptr, pt, tl, tal
    isplitr; · ipureintro; exact hpure
    isplitr; · ipureintro; rfl
    iframe Hf' Hp' HΦ
  · iframe HP Hframe Hpool

/-- General safe pointer dereference (`&mut T`, `&T`, `Box<T>`) in `LPlaceWP`,
    borrowing `ptr_inbounds_alive` and returning it via the closing wand. -/
theorem lplace_deref_safe (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign dq,
          ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧
            pAlign.isAligned ptr.thin_pointer.addr = true ∧
            pc.env.computeSize pointee.layout ptr.metadata = .ret pSize ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
          ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ∗
          (ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq -∗
            Φ { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply (iwp_evalPlace_deref_safe SpawnOblig TermPost tid (Ms := E) self pc.env operand ty
    (fun ((p, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hval' := hval
    unfold LValWP at hval'
    ihave H1 := hval' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %ptr, %pt, %pe, %pal, %psz, %tl, %tal, %dq, %hpure, Hpi, Hwand⟩
    rcases res with ⟨⟨val, opTy⟩, th1⟩
    dsimp only at hth
    subst hth
    iexists ptr, pt, pe, pal, psz, tl, tal, dq
    isplitr; · ipureintro; exact hpure
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ Hpi'
  · iframe HP Hframe Hpool

/-- Safe pointer dereference backed by `live_place_pts T pc.env p' dq mv innerTy`
    plus `live_place_inbounds T p' sz` (uniform for ZSTs and non-ZSTs). -/
theorem lplace_deref_ref_live_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' dq mv innerTy sz al tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret al ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret sz ∧
            innerTy.layout? T = some (.Sized sz al) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          live_place_pts T pc.env p' dq mv innerTy ∗
          live_place_inbounds T p' sz ∗
          (live_place_pts T pc.env p' dq mv innerTy -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_safe κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pt, %pe, %p', %dq, %mv, %ity, %sz, %al, %tl, %tal,
    ⟨%hv, %ho, %hsafe, %hpal, %hpsz, %hlay_it, %htl, %htal, %htal_ok⟩, Hlive, #Hinb, Hwand⟩
  icases live_place_pts_extract_layout pc.env p' dq mv ity $$ Hlive with
    ⟨%sz0, %al0, ⟨%hlay_it', _, %hal_ok', %hp_al⟩, Hlive'⟩
  have hsz_eq : sz0 = sz ∧ al0 = al := by
    rw [hlay_it] at hlay_it'; cases hlay_it'; exact ⟨rfl, rfl⟩
  obtain ⟨hsz0, hal0⟩ := hsz_eq
  subst sz0 al0
  have hpal_ok : al.isAligned p'.ptr.thin_pointer.addr = true := hal_ok'
  have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
    rcases p' with ⟨ptr, b⟩
    dsimp only at hp_al htal_ok
    subst hp_al; rw [htal_ok]
  icases ptr_inbounds_alive_of_live_place_pts_sized pc.env p' dq mv ity sz al hlay_it $$ [Hlive' Hinb] with
    ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hlive' Hinb
  iexists p'.ptr, pt, pe, al, sz, tl, tal, dq_al
  isplitr
  · ipureintro; exact ⟨hv, ho, hsafe, hpal, hpal_ok, hpsz, htl, htal⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  rw [hp_eq]
  iapply Hwand
  iapply Hclose $$ Hpi'

/-- ZST specialization of `lplace_deref_ref_live_pts` (`sz.bytesNat = 0`, no `live_place_inbounds`
    hypothesis required). -/
theorem lplace_deref_ref_live_pts_zst (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' dq mv innerTy sz al tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret al ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret sz ∧
            innerTy.layout? T = some (.Sized sz al) ∧ sz.bytesNat = 0 ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          live_place_pts T pc.env p' dq mv innerTy ∗
          (live_place_pts T pc.env p' dq mv innerTy -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_ref_live_pts κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pt, %pe, %p', %dq, %mv, %ity, %sz, %al, %tl, %tal,
    ⟨%h1, %h2, %h3, %h4, %h5, %h6, %hz, %h7, %h8, %h9⟩, Hlive, Hwand⟩
  iexists pt, pe, p', dq, mv, ity, sz, al, tl, tal
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  isplitl [Hlive]; · iexact Hlive
  isplitr
  · unfold live_place_inbounds; simp only [hz, ↓reduceIte]; itrivial
  · iexact Hwand

/-- Safe slice pointer dereference (`&[T]` / `&mut [T]`) backed by
    `live_typed_slice_pts T pc.env p' dq vals elem` plus `live_place_inbounds`
    (uniform for ZST elements, empty slices, and non-empty slices). -/
theorem lplace_deref_slice_live_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' dq vals elem elemSz elemAl tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret elemAl ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret ⟨vals.length * elemSz.raw⟩ ∧
            elem.layout? T = some (.Sized elemSz elemAl) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          live_typed_slice_pts T pc.env p' dq vals elem ∗
          live_place_inbounds T p' ⟨vals.length * elemSz.raw⟩ ∗
          (live_typed_slice_pts T pc.env p' dq vals elem -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_safe κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pt, %pe, %p', %dq, %vals, %elem, %esz, %eal, %tl, %tal,
    ⟨%hv, %ho, %hsafe, %hpal, %hpsz, %helay, %htl, %htal, %htal_ok⟩, Hsl, #Hinb, Hwand⟩
  icases (show live_typed_slice_pts T pc.env p' dq vals elem ⊢@{IProp GF}
      ⌜p'.aligned = true ∧ eal.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
        live_typed_slice_pts T pc.env p' dq vals elem from by
      unfold live_typed_slice_pts
      iintro ⟨%bs, %esz0, %eal0, ⟨%hm0, %hel0, %hdec0⟩, Hraw0, Hv0⟩
      icases (show live_typed_slice_pts_raw T pc.env p' dq bs elem ⊢@{IProp GF}
          ∃ aid off cnt esz1 eal1,
            ⌜elem.layout? T = some (.Sized esz1 eal1) ∧ bs.length = cnt.toNat * esz1.raw⌝ ∗
            slice_meta T p' elem cnt aid off ∗
            live_slice_pts (T := T) aid off dq bs from by
          unfold live_typed_slice_pts_raw; exact .rfl) $$ Hraw0 with
        ⟨%aid, %off, %cnt, %esz1, %eal1, %hp_raw, #Hm, Hsl_raw⟩
      icases (show slice_meta T p' elem cnt aid off ⊢@{IProp GF}
          ⌜p'.aligned = true ∧ eal.isAligned p'.ptr.thin_pointer.addr = true⌝ from by
          unfold slice_meta
          iintro ⟨%_, %_, %_, %_, %esz2, %eal2, ⟨%hp_al, _, _, _, _, %hel2, _, %heal2⟩, _⟩
          have heq2 : esz2 = esz ∧ eal2 = eal := by
            rw [helay] at hel2; cases hel2; exact ⟨rfl, rfl⟩
          obtain ⟨_, rfl⟩ := heq2
          ipureintro; exact ⟨hp_al, heal2⟩) $$ Hm with ⟨%hp_al, %hpal_ok⟩
      isplitr; · ipureintro; exact ⟨hp_al, hpal_ok⟩
      iexists bs, esz0, eal0
      isplitr; · ipureintro; exact ⟨hm0, hel0, hdec0⟩
      isplitl [Hsl_raw]
      · unfold live_typed_slice_pts_raw
        iexists aid, off, cnt, esz1, eal1
        isplitr; · ipureintro; exact hp_raw
        iframe Hm Hsl_raw
      · iexact Hv0) $$ Hsl with ⟨⟨%hp_al, %hpal_ok⟩, Hsl'⟩
  have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
    rcases p' with ⟨ptr, b⟩
    dsimp only at hp_al htal_ok
    subst hp_al; rw [htal_ok]
  icases live_typed_slice_pts_to_ptr_inbounds_acc pc.env p' dq vals elem esz eal helay $$ [Hsl' Hinb] with
    ⟨%dq_al, Hraw, Hpi, Hclose⟩
  · iframe Hsl' Hinb
  iexists p'.ptr, pt, pe, eal, ⟨vals.length * esz.raw⟩, tl, tal, dq_al
  isplitr
  · ipureintro; exact ⟨hv, ho, hsafe, hpal, hpal_ok, hpsz, htl, htal⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  rw [hp_eq]
  iapply Hwand
  iapply Hclose $$ Hraw Hpi'

/-- Dereference of `&mut T` backed by `loanMutTok κ γt ℓ inner v_in`, loan address `ℓ ↦addr p'`,
    and a reversible `ptr_inbounds_alive` accessor on `ownValPlace κ γt p' inner v_in`
    (pinning and restoring `ownValPlace κ γt p' inner v_in`). -/
theorem lplace_deref_refMut_loan (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' ℓ inner v_in pAlign pSize tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret pAlign ∧
            pAlign.isAligned p'.ptr.thin_pointer.addr = true ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret pSize ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            p'.aligned = true ∧ tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          (ℓ ↦addr p') ∗
          loanMutTok κ γt ℓ inner v_in ∗
          (ownValPlace κ γt p' inner v_in -∗
            ∃ dq, ptr_inbounds_alive T p'.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p'.ptr.thin_pointer pSize.bytes dq -∗
                ownValPlace κ γt p' inner v_in)) ∗
          (ownValPlace κ γt p' inner v_in -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_safe κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pt, %pe, %p', %ℓ, %inner, %v_in, %pal, %psz, %tl, %tal,
    ⟨%hv, %ho, %hsafe, %hpal, %hpal_ok, %hpsz, %htl, %htal, %hp_al, %htal_ok⟩,
    #Haddr, Hloan, Hacc, Hwand⟩
  icases loanMutTok_at_place κ γt $$ Haddr Hloan with Hown
  icases Hacc $$ Hown with ⟨%dq, Hpi, Hclose⟩
  have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
    rcases p' with ⟨ptr, b⟩
    dsimp only at hp_al htal_ok
    subst hp_al; rw [htal_ok]
  iexists p'.ptr, pt, pe, pal, psz, tl, tal, dq
  isplitr
  · ipureintro; exact ⟨hv, ho, hsafe, hpal, hpal_ok, hpsz, htl, htal⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  rw [hp_eq]
  ihave Hown' := Hclose $$ Hpi'
  iapply Hwand $$ Hown'

/-- Dereference of `&T` backed by `loanShrTok κ γt q ℓ inner v_in`, loan address `ℓ ↦addr p'`,
    and a reversible `ptr_inbounds_alive` accessor on `shrValPlace κ γt q p' inner v_in`
    (pinning and restoring `shrValPlace κ γt q p' inner v_in`). -/
theorem lplace_deref_refShr_loan (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' q ℓ inner v_in pAlign pSize tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret pAlign ∧
            pAlign.isAligned p'.ptr.thin_pointer.addr = true ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret pSize ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            p'.aligned = true ∧ tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          (ℓ ↦addr p') ∗
          loanShrTok κ γt q ℓ inner v_in ∗
          (shrValPlace κ γt q p' inner v_in -∗
            ∃ dq, ptr_inbounds_alive T p'.ptr.thin_pointer pSize.bytes dq ∗
              (ptr_inbounds_alive T p'.ptr.thin_pointer pSize.bytes dq -∗
                shrValPlace κ γt q p' inner v_in)) ∗
          (shrValPlace κ γt q p' inner v_in -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_safe κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pt, %pe, %p', %q, %ℓ, %inner, %v_in, %pal, %psz, %tl, %tal,
    ⟨%hv, %ho, %hsafe, %hpal, %hpal_ok, %hpsz, %htl, %htal, %hp_al, %htal_ok⟩,
    #Haddr, Hloan, Hacc, Hwand⟩
  icases loanShrTok_at_place κ γt $$ Haddr Hloan with Hshr
  icases Hacc $$ Hshr with ⟨%dq, Hpi, Hclose⟩
  have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
    rcases p' with ⟨ptr, b⟩
    dsimp only at hp_al htal_ok
    subst hp_al; rw [htal_ok]
  iexists p'.ptr, pt, pe, pal, psz, tl, tal, dq
  isplitr
  · ipureintro; exact ⟨hv, ho, hsafe, hpal, hpal_ok, hpsz, htl, htal⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  rw [hp_eq]
  ihave Hshr' := Hclose $$ Hpi'
  iapply Hwand $$ Hshr'

/-- Dereference of a reserved/shared borrow at place `p'` whose dereferenceability witness
    `ptr_inbounds_alive` is checked out from a thread-pinned `NaCInv.na_cinv γt.naPool N γ R`
    across the `dereferenceable` step at masks `(E, F₂)`. -/
theorem lplace_deref_borrowRes (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' N γ q R pAlign pSize tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            ↑N ⊆ E ∧ ↑N ⊆ F₂ ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret pAlign ∧
            pAlign.isAligned p'.ptr.thin_pointer.addr = true ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret pSize ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            p'.aligned = true ∧ tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          NaCInv.na_cinv γt.naPool N γ R ∗
          NaCInv.own γ q ∗
          (▷ R ={E}=∗ ∃ dq, ptr_inbounds_alive T p'.ptr.thin_pointer pSize.bytes dq ∗
            (ptr_inbounds_alive T p'.ptr.thin_pointer pSize.bytes dq ={E}=∗ ▷ R)) ∗
          (NaCInv.own γ q -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  unfold LPlaceWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  iapply (iwp_evalPlace_deref_safe SpawnOblig TermPost tid (Ms := E) self pc.env operand ty
    (fun ((p, mty), th1) => iprop(|={E}=> (⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ p mty)))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    iapply wpi_fupd
    have hval' := hval
    unfold LValWP at hval'
    ihave H1 := hval' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %pt, %pe, %p', %N, %γ, %q, %R, %pal, %psz, %tl, %tal,
      ⟨%hv, %ho, %hsafe, %hNE, %hNF, %hpal, %hpal_ok, %hpsz, %htl, %htal, %hp_al, %htal_ok⟩,
      #Hcinv, Hown, Hsplit, Hwand⟩
    rcases res with ⟨⟨val, opTy⟩, th1⟩
    dsimp only at hth
    subst hth
    imod (NaCInv.acc hNE hNF) $$ Hcinv Hown [Hp'] with ⟨HR, Hp_rem, Hclose⟩
    · unfold NaPool; iexact Hp'
    imod Hsplit $$ HR with ⟨%dq, Hpi, Hback⟩
    have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
      rcases p' with ⟨ptr, b⟩
      dsimp only at hp_al htal_ok
      subst hp_al; rw [htal_ok]
    imodintro
    iexists p'.ptr, pt, pe, pal, psz, tl, tal, dq
    isplitr
    · ipureintro; exact ⟨hv, ho, hsafe, hpal, hpal_ok, hpsz, htl, htal⟩
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    dsimp only
    imod Hback $$ Hpi' with HR'
    imod Hclose $$ [HR' Hp_rem] with ⟨Hown', Hp''⟩
    · iframe HR' Hp_rem
    imodintro
    rw [hp_eq]
    isplitr; · ipureintro; rfl
    unfold NaPool
    iframe Hf' Hp''
    iapply Hwand $$ Hown'
  · iframe HP Hframe Hpool

/-- `Box<T>` dereference in `LPlaceWP` backed by `stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al`
    and `live_place_pts T pc.env p' dq mv innerTy` (discharging `ptr_inbounds_alive` via
    `stackSlotTok_to_live_place_inbounds` and returning both resources intact). -/
theorem lplace_deref_box (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ pointee p' bid dq mv innerTy sz al tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr (.Box pointee) ∧
            p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
            p'.ptr.metadata = none ∧ p'.aligned = true ∧
            al.isAligned p'.ptr.thin_pointer.addr = true ∧
            pointee.layout = .Sized sz al ∧
            innerTy.layout? T = some (.Sized sz al) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay none = .ret tyAlign ∧
            tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
          live_place_pts T pc.env p' dq mv innerTy ∗
          (stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al -∗
            live_place_pts T pc.env p' dq mv innerTy -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_safe κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pe, %p', %bid, %dq, %mv, %ity, %sz, %al, %tl, %tal,
    ⟨%hv, %ho, %hprov, %hmeta, %hp_al, %hal_ok, %hpt_lay, %hlay_it, %htl, %htal, %htal_ok⟩,
    Htok, Hlive, Hwand⟩
  have hsp : (PtrType.Box pe).safePointee = some pe := rfl
  have hpal : pc.env.computeAlign pe.layout p'.ptr.metadata = .ret al := by
    rw [hmeta, hpt_lay]; rfl
  have hpsz : pc.env.computeSize pe.layout p'.ptr.metadata = .ret sz := by
    rw [hmeta, hpt_lay]; rfl
  have htal' : pc.env.computeAlign tl p'.ptr.metadata = .ret tal := by
    rw [hmeta]; exact htal
  have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
    rcases p' with ⟨ptr, b⟩
    dsimp only at hp_al htal_ok
    subst hp_al; rw [htal_ok]
  icases ptr_inbounds_alive_of_stackSlotTok_live pc.env bid .Heap p' dq mv ity sz al
      hprov hmeta hp_al hlay_it $$ [Htok Hlive] with ⟨Htok', %dq_al, Hpi, Hclose⟩
  · iframe Htok Hlive
  iexists p'.ptr, (.Box pe), pe, al, sz, tl, tal, dq_al
  isplitr
  · ipureintro; exact ⟨hv, ho, hsp, hpal, hal_ok, hpsz, htl, htal'⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  rw [hp_eq]
  ihave Hlive' := Hclose $$ Hpi'
  iapply Hwand $$ Htok' Hlive'

/-- ZST `Box<T>` dereference in `LPlaceWP` backed solely by `stackSlotTok` when `sz.bytesNat = 0`. -/
theorem lplace_deref_box_zst (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hval : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun val opTy => iprop(∃ pointee p' bid sz al tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr (.Box pointee) ∧
            p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
            p'.ptr.metadata = none ∧ p'.aligned = true ∧
            al.isAligned p'.ptr.thin_pointer.addr = true ∧
            pointee.layout = .Sized sz al ∧ sz.bytesNat = 0 ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay none = .ret tyAlign ∧
            tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
          (stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al -∗ Φ p' ty)))) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Deref operand ty) Φ := by
  refine lplace_deref_safe κ γt γf SpawnOblig TermPost tid self operand ty Φ P ?_
  iintro HP
  ihave Hval := hval
  ihave H1 := Hval $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %val %opTy ⟨%pe, %p', %bid, %sz, %al, %tl, %tal,
    ⟨%hv, %ho, %hprov, %hmeta, %hp_al, %hal_ok, %hpt_lay, %hz, %htl, %htal, %htal_ok⟩,
    Htok, Hwand⟩
  have hsp : (PtrType.Box pe).safePointee = some pe := rfl
  have hpal : pc.env.computeAlign pe.layout p'.ptr.metadata = .ret al := by
    rw [hmeta, hpt_lay]; rfl
  have hpsz : pc.env.computeSize pe.layout p'.ptr.metadata = .ret sz := by
    rw [hmeta, hpt_lay]; rfl
  have htal' : pc.env.computeAlign tl p'.ptr.metadata = .ret tal := by
    rw [hmeta]; exact htal
  have hp_eq : ({ ptr := p'.ptr, aligned := tal.isAligned p'.ptr.thin_pointer.addr } : MrPlace) = p' := by
    rcases p' with ⟨ptr, b⟩
    dsimp only at hp_al htal_ok
    subst hp_al; rw [htal_ok]
  ihave Hpi := (ptr_inbounds_alive_of_zst (GF := GF) p'.ptr.thin_pointer sz .discard hz) $$ []
  · itrivial
  iexists p'.ptr, (.Box pe), pe, al, sz, tl, tal, .discard
  isplitr
  · ipureintro; exact ⟨hv, ho, hsp, hpal, hal_ok, hpsz, htl, htal'⟩
  isplitl [Hpi]; · iexact Hpi
  iintro _
  rw [hp_eq]
  iapply Hwand $$ Htok

end DerefPlaces

/-! ## Section 5: `PlaceInstCore` / `PlaceInst` Polymorphic Wrappers & Chained Projections -/

section PolyPlaceAndChains

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Polymorphic `PlaceInstCore` wrapper for `.Local x`. -/
theorem lplace_poly_local (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ba : Int) (ty : Ty) (sz : Size) (al : Align)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Local x) pe)
    (hcur : self.curFrame = .ret frame) :
    localPlace T frame x id ba ty sz al ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self pe
        (fun p mty => iprop(⌜p = stackPlace id ba ∧ mty = ty⌝)) := by
  cases hinst
  exact lplace_local κ γt γf SpawnOblig TermPost tid self frame x id ba ty sz al hcur

/-- Polymorphic `PlaceInstCore` wrapper for sized `.Global declId tArgs cArgs`
    (`PlaceInstCore.global`, using `global_ptrs.get`). -/
theorem lplace_poly_global (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
    (basePtr : ThinPointer (BasicProvenance Unit)) (tyLay : LayoutStrategy) (tyAlign : Align)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Global declId tArgs cArgs) pe)
    (hptr : pc.env.global_ptrs.get ⟨mkName declId⟩ = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hlay : ∀ g gty, pc.bundle.globals.find? (·.id == declId) = some g →
      resolvePolyTy? T pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
      gty.layout T = .ret tyLay)
    (hmeta : ∀ g gty, pc.bundle.globals.find? (·.id == declId) = some g →
      resolvePolyTy? T pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
      gty.metaKind = .None)
    (hal : pc.env.computeAlign tyLay none = .ret tyAlign) :
    let resPlace : MrPlace := { ptr := basePtr.widen none, aligned := tyAlign.isAligned basePtr.addr }
    (emp : IProp GF) ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self pe
        (fun p mty => iprop(∃ g gty,
          ⌜pc.bundle.globals.find? (·.id == declId) = some g ∧
            resolvePolyTy? T pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty ∧
            p = resPlace ∧ mty = gty⌝)) := by
  intro resPlace
  cases hinst with
  | global _ _ _ g gty gName hg hres hgm _ hgname =>
    subst hgname
    iintro Hemp
    ihave Hgl := lplace_global κ γt γf SpawnOblig TermPost tid self ⟨mkName declId⟩ gty
      basePtr tyLay tyAlign hptr hinb (hlay g gty hg hres) hal $$ Hemp
    rw [← hgm]
    iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hgl
    iintro %p %mty ⟨%hp, %hmty⟩
    iexists g, gty
    ipureintro; exact ⟨hg, hres, hp, hmty⟩
  | globalWide _ _ _ g gty _ _ _ hg hres hne _ _ _ _ =>
    exact absurd (hmeta g gty hg hres) hne

/-- Polymorphic `PlaceInstCore` wrapper for unsized `.Global declId tArgs cArgs`
    (`PlaceInstCore.globalWide`, covering slice/`str` and `dyn Trait` statics). -/
theorem lplace_poly_global_wide (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
    (basePtr : ThinPointer (BasicProvenance Unit))
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Global declId tArgs cArgs) pe)
    (hptr : pc.env.global_ptrs.get ⟨mkName declId⟩ = some basePtr)
    (hinb : SpecInt.inBounds basePtr.addr .Unsigned (Target.ptrSize T) = true)
    (hmeta : ∀ g gty, pc.bundle.globals.find? (·.id == declId) = some g →
      resolvePolyTy? T pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
      gty.metaKind ≠ .None)
    (hmetaVal : ∀ g gty pm metaVal,
      pc.bundle.globals.find? (·.id == declId) = some g →
      resolvePolyTy? T pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
      gty.metaKind ≠ .None →
      g.ptrMetadata? = some pm →
      ConstInst T pc.bundle pc.env.prog tbl { tyArgs := [], constArgs := [], traitArgs := [] }
        pm (gty.metaKind.ty T) metaVal →
      P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self metaVal
        (fun rv _ =>
          match gty.metaKind with
          | .None => iprop(⌜False⌝)
          | .ElementCount => iprop(∃ count tyLay tyAlign,
              ⌜rv = .Int count ∧ (IntType.usizeTy T).canRepresent count = true ∧
                gty.layout T = .ret tyLay ∧
                pc.env.computeAlign tyLay (some (.ElementCount count)) = .ret tyAlign⌝ ∗
              Φ { ptr := basePtr.widen (some (.ElementCount count)),
                  aligned := tyAlign.isAligned basePtr.addr } gty)
          | .VTablePointer traitName => iprop(∃ vtPtr vt tyLay tyAlign,
              ⌜rv = .Ptr (vtPtr.widen none) ∧
                SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
                vt.trait_name = traitName ∧
                gty.layout T = .ret tyLay ∧
                pc.env.computeAlign tyLay (some (.VTablePointer vtPtr)) = .ret tyAlign⌝ ∗
              Φ { ptr := basePtr.widen (some (.VTablePointer vtPtr)),
                  aligned := tyAlign.isAligned basePtr.addr } gty))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | global _ _ _ g gty gName hg hres hgm _ hgname =>
    exact absurd hgm (hmeta g gty hg hres)
  | globalWide _ _ _ g gty gName pm metaVal hg hres hne hpm hc _ hgname =>
    subst hgname
    have hinb0 : SpecInt.inBounds (basePtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by
      simpa [Size.ZERO, Size.bytes] using hinb
    have hptr_eq : ({ addr := basePtr.addr + Size.ZERO.bytes, provenance := basePtr.provenance } :
        ThinPointer (BasicProvenance Unit)) = basePtr := by
      rcases basePtr with ⟨addr, prov⟩
      simp [Size.ZERO, Size.bytes]
    cases hmk : gty.metaKind
    · exact absurd hmk hne
    · have hmv := hmetaVal g gty pm metaVal hg hres hne hpm hc
      rw [hmk] at hmv
      refine lplace_deref_raw κ γt γf SpawnOblig TermPost tid self _ gty Φ P ?_
      unfold LValWP
      iintro HP Hframe Hpool
      iapply (iwp_evalValue_constructWidePointer_slice_raw SpawnOblig NoErrPost tid (Ms := E)
        self pc.env (.Raw .ElementCount) _ metaVal rfl rfl _
        iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
      · iintro ⟨HP', Hf, Hp⟩
        ihave Hleft := iwp_evalValue_constant_globalPointer SpawnOblig NoErrPost tid (Ms := E)
          self pc.env { name := ⟨mkName declId⟩, offset := Size.ZERO } (.Ptr (.Raw .None))
          basePtr hptr hinb0
        iapply wpi_wand $$ [Hleft]
        · iapply Hleft; itrivial
        · iintro %res1 %hres1
          subst hres1
          rw [hptr_eq]
          unfold LValWP at hmv
          ihave Hright := hmv $$ HP' Hf Hp
          iapply wpi_wand $$ Hright
          iintro %res2 ⟨%hth2, Hf', Hp', Hpost⟩
          rcases res2 with ⟨⟨rv, rty⟩, th2⟩
          dsimp only at hth2
          subst hth2
          icases Hpost with ⟨%count, %tyLay, %tyAlign, ⟨%hrv, %hcan, %hlay, %hal⟩, HΦ⟩
          iexists basePtr, count
          isplitr; · ipureintro; exact ⟨rfl, hrv, hinb, hcan⟩
          isplitr; · ipureintro; rfl
          iframe Hf' Hp'
          iexists (basePtr.widen (some (.ElementCount count))), (.Raw .ElementCount), tyLay, tyAlign
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hlay, hal⟩
          have h_al : (basePtr.widen (some (.ElementCount count))).thin_pointer.addr = basePtr.addr := rfl
          rw [h_al]
          iexact HΦ
      · iframe HP Hframe Hpool
    · rename_i traitName
      have hmv := hmetaVal g gty pm metaVal hg hres hne hpm hc
      rw [hmk] at hmv
      refine lplace_deref_raw κ γt γf SpawnOblig TermPost tid self _ gty Φ P ?_
      unfold LValWP
      iintro HP Hframe Hpool
      iapply (iwp_evalValue_constructWidePointer_vtable_raw SpawnOblig NoErrPost tid (Ms := E)
        self pc.env (.Raw (.VTablePointer traitName)) traitName _ metaVal rfl rfl _
        iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
      · iintro ⟨HP', Hf, Hp⟩
        ihave Hleft := iwp_evalValue_constant_globalPointer SpawnOblig NoErrPost tid (Ms := E)
          self pc.env { name := ⟨mkName declId⟩, offset := Size.ZERO } (.Ptr (.Raw .None))
          basePtr hptr hinb0
        iapply wpi_wand $$ [Hleft]
        · iapply Hleft; itrivial
        · iintro %res1 %hres1
          subst hres1
          rw [hptr_eq]
          unfold LValWP at hmv
          ihave Hright := hmv $$ HP' Hf Hp
          iapply wpi_wand $$ Hright
          iintro %res2 ⟨%hth2, Hf', Hp', Hpost⟩
          rcases res2 with ⟨⟨rv, rty⟩, th2⟩
          dsimp only at hth2
          subst hth2
          icases Hpost with ⟨%vtPtr, %vt, %tyLay, %tyAlign,
            ⟨%hrv, %hvinb, %hvfrom, %hvtrait, %hlay, %hal⟩, HΦ⟩
          iexists basePtr, vtPtr, vt
          isplitr; · ipureintro; exact ⟨rfl, hrv, hinb, hvinb, hvfrom, hvtrait⟩
          isplitr; · ipureintro; rfl
          iframe Hf' Hp'
          iexists (basePtr.widen (some (.VTablePointer vtPtr))),
            (.Raw (.VTablePointer traitName)), tyLay, tyAlign
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hlay, hal⟩
          have h_al : (basePtr.widen (some (.VTablePointer vtPtr))).thin_pointer.addr = basePtr.addr := rfl
          rw [h_al]
          iexact HΦ
      · iframe HP Hframe Hpool

/-- Polymorphic `PlaceInstCore` wrapper for raw pointer `.Deref operand pty`. -/
theorem lplace_poly_deref_raw (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (operand : PolyValueExpr) (pty : PolyTyId)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Deref operand pty) pe)
    (hval : ∀ mOperand mTy,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      (if allowPo then (resolvePoly? T pc.bundle κ.monoEnv pty true).map (·.ty)
       else resolvePolyTy? T pc.bundle κ.monoEnv pty) = .ok mTy →
      P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun val opTy => iprop(∃ ptr ptr_type tyLay tyAlign,
          ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = none ∧
            mTy.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
          Φ { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } mTy))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | deref _ _ mOperand mTy hvi hres =>
    exact lplace_deref_raw κ γt γf SpawnOblig TermPost tid self mOperand mTy Φ P (hval mOperand mTy hvi hres)

/-- Polymorphic `PlaceInstCore` wrapper for safe pointer `.Deref operand pty`. -/
theorem lplace_poly_deref_safe (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (operand : PolyValueExpr) (pty : PolyTyId)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Deref operand pty) pe)
    (hval : ∀ mOperand mTy,
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      (if allowPo then (resolvePoly? T pc.bundle κ.monoEnv pty true).map (·.ty)
       else resolvePolyTy? T pc.bundle κ.monoEnv pty) = .ok mTy →
      P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
        (fun val opTy => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign dq,
          ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧
            pAlign.isAligned ptr.thin_pointer.addr = true ∧
            pc.env.computeSize pointee.layout ptr.metadata = .ret pSize ∧
            mTy.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
          ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ∗
          (ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq -∗
            Φ { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } mTy)))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | deref _ _ mOperand mTy hvi hres =>
    exact lplace_deref_safe κ γt γf SpawnOblig TermPost tid self mOperand mTy Φ P (hval mOperand mTy hvi hres)

/-- Polymorphic `PlaceInstCore` wrapper for sized tuple/struct `.Field root field`. -/
theorem lplace_poly_field_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (root : PolyPlaceExpr) (field : Nat)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Field root field) pe)
    (hroot : ∀ mRoot,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo root mRoot →
      P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mRoot
        (fun r ty => iprop(∃ sized_fields headLay unsized offset field_ty tyLay totalSize fsz fal dq,
          ⌜ty = .Tuple sized_fields headLay unsized ∧
            (Int.ofNat field) ≥ 0 ∧ (Int.ofNat field) < SpecList.len sized_fields ∧
            SpecList.indexAtM sized_fields (Int.ofNat field) = .ret (offset, field_ty) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay r.ptr.metadata = .ret totalSize ∧
            offset ≤ totalSize ∧ field_ty.layout T = .ret (.Sized fsz fal) ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (r.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T r.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T r.ptr.thin_pointer offset.bytes dq -∗
            Φ (placeOffset r offset) field_ty)))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | field _ _ mRoot hri =>
    exact lplace_field_sized κ γt γf SpawnOblig TermPost tid self mRoot (Int.ofNat field) Φ P (hroot mRoot hri)

/-- Polymorphic `PlaceInstCore` wrapper for union `.Field root field`. -/
theorem lplace_poly_field_union (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (root : PolyPlaceExpr) (field : Nat)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Field root field) pe)
    (hroot : ∀ mRoot,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo root mRoot →
      P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mRoot
        (fun r ty => iprop(∃ fields chunks size align offset field_ty dq,
          ⌜ty = .Union fields chunks size align ∧
            ty.Wf T pc.env.prog ∧
            r.ptr.metadata = none ∧
            0 ≤ (Int.ofNat field) ∧ (Int.ofNat field) < SpecList.len fields ∧
            fields[(Int.ofNat field).toNat]? = some (offset, field_ty) ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (r.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T r.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T r.ptr.thin_pointer offset.bytes dq -∗
            Φ (placeOffset r offset) field_ty)))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | field _ _ mRoot hri =>
    exact lplace_field_union κ γt γf SpawnOblig TermPost tid self mRoot (Int.ofNat field) Φ P (hroot mRoot hri)

/-- Polymorphic `PlaceInstCore` wrapper for unsized-tail `.Field root field`. -/
theorem lplace_poly_field_unsizedTail (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (root : PolyPlaceExpr) (field : Nat)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Field root field) pe)
    (hroot : ∀ mRoot,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo root mRoot →
      P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mRoot
        (fun r ty => iprop(∃ sizedFields head unsizedTy metaVal tailLay tailSize tailAlign dq,
          ⌜ty = .Tuple sizedFields head (some unsizedTy) ∧
            Int.ofNat field = SpecList.len sizedFields ∧
            r.ptr.metadata = some metaVal ∧
            unsizedTy.layout T = .ret tailLay ∧
            tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign) ∧
            SpecInt.inBounds (head.tailOffset tailAlign).bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (r.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes)
              .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T r.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq ∗
          (ptr_inbounds_alive T r.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq -∗
            Φ (dstTailPlace r (head.tailOffset tailAlign)) unsizedTy)))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | field _ _ mRoot hri =>
    exact lplace_field_unsizedTail κ γt γf SpawnOblig TermPost tid self mRoot (Int.ofNat field) Φ P (hroot mRoot hri)

/-- Polymorphic `PlaceInstCore` wrapper for `.Downcast root adtId variantIdx`. -/
theorem lplace_poly_downcast (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (root : PolyPlaceExpr) (adtId variantIdx : Nat)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Downcast root adtId variantIdx) pe)
    (hroot : ∀ mRoot discr,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo root mRoot →
      variantDiscriminant? pc.bundle adtId variantIdx = .ok discr →
      P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mRoot
        (fun r ty => iprop(∃ variants discr_ty disc size align var,
          ⌜ty = .Enum variants discr_ty disc size align ∧
            ty.Wf T pc.env.prog ∧
            variants.get discr = some var⌝ ∗
          (∀ var_al : Align,
            ⌜var.ty.Wf T pc.env.prog ∧
              var.ty.layout? T = some (.Sized size var_al) ∧
              var_al ≤ align ∧
              (align.isAligned r.ptr.thin_pointer.addr = true →
                var_al.isAligned r.ptr.thin_pointer.addr = true)⌝ -∗
            Φ r var.ty)))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  cases hinst with
  | downcast _ _ _ mRoot discr hri hdisc =>
    exact lplace_downcast κ γt γf SpawnOblig TermPost tid self mRoot discr Φ P (hroot mRoot discr hri hdisc)

/-- Polymorphic `PlaceInstCore` wrapper for array `.Index root index`. -/
theorem lplace_poly_index_array (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (root : PolyPlaceExpr) (index : PolyValueExpr)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Index root index) pe)
    (hstep : ∀ mRoot mIdx,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo root mRoot →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv index mIdx →
      P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mRoot
        (fun r ty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mIdx
            (fun idxVal _ => iprop(∃ elem_ty count idxValInt elemLay elem_size offset tyLay totalSize dq,
              ⌜ty = .Array elem_ty count ∧ idxVal = .Int idxValInt ∧ 0 ≤ idxValInt ∧ idxValInt < count ∧
                elem_ty.layout T = .ret elemLay ∧
                elemLay.expectSize "WF ensures array & slice elements are sized" = .ret elem_size ∧
                elem_size.mulM idxValInt = .ret offset ∧
                ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay r.ptr.metadata = .ret totalSize ∧
                offset ≤ totalSize ∧
                SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (r.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T r.ptr.thin_pointer offset.bytes dq ∗
              (ptr_inbounds_alive T r.ptr.thin_pointer offset.bytes dq -∗
                Φ (placeOffset r offset) elem_ty))))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self pe Φ := by
  cases hinst with
  | index _ _ mRoot mIdx hri hvi =>
    exact lplace_index_array κ γt γf SpawnOblig TermPost tid self mRoot mIdx Φ P (hstep mRoot mIdx hri hvi)

/-- Polymorphic `PlaceInstCore` wrapper for slice `.Index root index`. -/
theorem lplace_poly_index_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {tbl : MonoTables} {allowPo : Bool} {pe : PlaceExpr}
    (self : Thread (BasicMem T)) (root : PolyPlaceExpr) (index : PolyValueExpr)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hinst : PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo (.Index root index) pe)
    (hstep : ∀ mRoot mIdx,
      PlaceInstCore T pc.bundle pc.env.prog tbl κ.monoEnv allowPo root mRoot →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv index mIdx →
      P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mRoot
        (fun r ty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self mIdx
            (fun idxVal _ => iprop(∃ elem_ty count idxValInt elem_size elem_align dq,
              ⌜ty = .Slice elem_ty ∧
                r.ptr.metadata = some (.ElementCount count) ∧
                idxVal = .Int idxValInt ∧
                0 ≤ idxValInt ∧ idxValInt < count ∧
                elem_ty.layout T = .ret (.Sized elem_size elem_align) ∧
                SpecInt.inBounds (elem_size.bytes * idxValInt) .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (r.ptr.thin_pointer.addr + elem_size.bytes * idxValInt) .Unsigned
                  (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T r.ptr.thin_pointer (elem_size.bytes * idxValInt) dq ∗
              (ptr_inbounds_alive T r.ptr.thin_pointer (elem_size.bytes * idxValInt) dq -∗
                let ptr' : MrThinPtr :=
                  { addr := r.ptr.thin_pointer.addr + elem_size.bytes * idxValInt,
                    provenance := r.ptr.thin_pointer.provenance }
                Φ { r with ptr := ptr'.widen none } elem_ty))))) :
    P ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self pe Φ := by
  cases hinst with
  | index _ _ mRoot mIdx hri hvi =>
    exact lplace_index_slice κ γt γf SpawnOblig TermPost tid self mRoot mIdx Φ P (hstep mRoot mIdx hri hvi)

/-! ### Chained Place Projections (`PlaceProjStep`, `applyPlaceProjSteps`, `lplace_proj_chain`) -/

/-- Single projection step on a MiniRust `PlaceExpr`. -/
inductive PlaceProjStep where
  | field (idx : Int)
  | downcast (discr : Int)
  | index (idxExpr : ValueExpr)

/-- Apply one `PlaceProjStep` to `base : PlaceExpr`. -/
def applyPlaceProjStep (base : PlaceExpr) : PlaceProjStep → PlaceExpr
  | .field idx => .Field base idx
  | .downcast discr => .Downcast base discr
  | .index idxExpr => .Index base idxExpr

/-- Apply a list of `PlaceProjStep`s left-to-right to `base : PlaceExpr`. -/
def applyPlaceProjSteps (base : PlaceExpr) (steps : List PlaceProjStep) : PlaceExpr :=
  steps.foldl applyPlaceProjStep base

@[simp] theorem applyPlaceProjSteps_nil (base : PlaceExpr) :
    applyPlaceProjSteps base [] = base := rfl

@[simp] theorem applyPlaceProjSteps_cons (base : PlaceExpr) (s : PlaceProjStep)
    (steps : List PlaceProjStep) :
    applyPlaceProjSteps base (s :: steps) =
      applyPlaceProjSteps (applyPlaceProjStep base s) steps := rfl

theorem applyPlaceProjSteps_append (base : PlaceExpr) (s1 s2 : List PlaceProjStep) :
    applyPlaceProjSteps base (s1 ++ s2) =
      applyPlaceProjSteps (applyPlaceProjSteps base s1) s2 :=
  List.foldl_append

/-- Single-step projection precondition for `PlaceProjStep` in `LPlaceWP`, covering
    sized tuple fields, union fields, unsized tail fields, enum downcasts, array indexing,
    and slice indexing. -/
noncomputable def LPlaceProjStepPre (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (s : PlaceProjStep)
    (root : MrPlace) (ty : Ty) (Φ : MrPlace → Ty → IProp GF) : IProp GF :=
  match s with
  | .field idx =>
    iprop(⌜F₁ = F₂⌝ ∗
      ((∃ sized_fields headLay unsized offset field_ty tyLay totalSize fsz fal dq,
          ⌜ty = .Tuple sized_fields headLay unsized ∧
            idx ≥ 0 ∧ idx < SpecList.len sized_fields ∧
            SpecList.indexAtM sized_fields idx = .ret (offset, field_ty) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
            offset ≤ totalSize ∧ field_ty.layout T = .ret (.Sized fsz fal) ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
            Φ (placeOffset root offset) field_ty))
       ∨
       (∃ fields chunks size align offset field_ty dq,
          ⌜ty = .Union fields chunks size align ∧
            ty.Wf T pc.env.prog ∧
            root.ptr.metadata = none ∧
            0 ≤ idx ∧ idx < SpecList.len fields ∧
            fields[idx.toNat]? = some (offset, field_ty) ∧
            SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
            Φ (placeOffset root offset) field_ty))
       ∨
       (∃ sizedFields head unsizedTy metaVal tailLay tailSize tailAlign dq,
          ⌜ty = .Tuple sizedFields head (some unsizedTy) ∧
            idx = SpecList.len sizedFields ∧
            root.ptr.metadata = some metaVal ∧
            unsizedTy.layout T = .ret tailLay ∧
            tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign) ∧
            SpecInt.inBounds (head.tailOffset tailAlign).bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds (root.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes)
              .Unsigned (Target.ptrSize T) = true⌝ ∗
          ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq ∗
          (ptr_inbounds_alive T root.ptr.thin_pointer (head.tailOffset tailAlign).bytes dq -∗
            Φ (dstTailPlace root (head.tailOffset tailAlign)) unsizedTy))))
  | .downcast discr =>
    iprop(⌜F₁ = F₂⌝ ∗
      ∃ variants discr_ty disc size align var,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T pc.env.prog ∧
          variants.get discr = some var⌝ ∗
        (∀ var_al : Align,
          ⌜var.ty.Wf T pc.env.prog ∧
            var.ty.layout? T = some (.Sized size var_al) ∧
            var_al ≤ align ∧
            (align.isAligned root.ptr.thin_pointer.addr = true →
              var_al.isAligned root.ptr.thin_pointer.addr = true)⌝ -∗
          Φ root var.ty))
  | .index idxExpr =>
    LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self idxExpr
      (fun idxVal _ =>
        iprop((∃ elem_ty count index elemLay elem_size offset tyLay totalSize dq,
            ⌜ty = .Array elem_ty count ∧ idxVal = .Int index ∧ 0 ≤ index ∧ index < count ∧
              elem_ty.layout T = .ret elemLay ∧
              elemLay.expectSize "WF ensures array & slice elements are sized" = .ret elem_size ∧
              elem_size.mulM index = .ret offset ∧
              ty.layout T = .ret tyLay ∧ pc.env.computeSize tyLay root.ptr.metadata = .ret totalSize ∧
              offset ≤ totalSize ∧
              SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
            (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
              Φ (placeOffset root offset) elem_ty))
          ∨
          (∃ elem_ty count index elem_size elem_align dq,
            ⌜ty = .Slice elem_ty ∧
              root.ptr.metadata = some (.ElementCount count) ∧
              idxVal = .Int index ∧
              0 ≤ index ∧ index < count ∧
              elem_ty.layout T = .ret (.Sized elem_size elem_align) ∧
              SpecInt.inBounds (elem_size.bytes * index) .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (root.ptr.thin_pointer.addr + elem_size.bytes * index) .Unsigned
                (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq ∗
            (ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq -∗
              let ptr' : MrThinPtr :=
                { addr := root.ptr.thin_pointer.addr + elem_size.bytes * index,
                  provenance := root.ptr.thin_pointer.provenance }
              Φ { root with ptr := ptr'.widen none } elem_ty))))

/-- Single-step projection lifting for `PlaceProjStep`. -/
theorem lplace_proj_step (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (pe : PlaceExpr) (s : PlaceProjStep)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self pe
        (fun root ty => LPlaceProjStepPre κ γt γf SpawnOblig tid E F₂ F₃ self s root ty Φ)) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (applyPlaceProjStep pe s) Φ := by
  cases s with
  | field idx =>
    unfold applyPlaceProjStep
    dsimp only
    unfold LPlaceWP Thread.evalPlaceLang
    iintro HP Hframe Hpool
    have hstep' := hstep
    unfold LPlaceWP LPlaceProjStepPre at hstep'
    ihave H1 := hstep' $$ HP Hframe Hpool
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E (self.evalPlaceLang pc.env pe))
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf2, Hp2, %hF, Hdisj⟩
    rcases res with ⟨⟨root, ty⟩, th1⟩
    dsimp only at hth
    subst hth hF
    icases Hdisj with (⟨%sf, %hl, %us, %off, %fty, %tl, %tsz, %fsz, %fal, %dq,
        ⟨%hty, %hge, %hlt, %hidx, %hlay, %hsz, %hle, %hflay, %hinb_off, %hinb_res⟩, Hpi, Hwand⟩ |
      ⟨%fs, %cs, %sz, %al, %off, %fty, %dq,
        ⟨%hty, %hwf, %hmeta, %hge, %hlt, %hfget, %hinb_off, %hinb_res⟩, Hpi, Hwand⟩ |
      ⟨%sf, %hd, %ut, %mv, %tl, %tsz, %tal, %dq,
        ⟨%hty, %hidx, %hmeta, %htlay, %hcsa, %hinb_off, %hinb_res⟩, Hpi, Hwand⟩)
    · subst hty
      have hcond : (idx ≥ 0 && idx < SpecList.len sf) = true := by simp [hge, hlt]
      have h0 : (liftM (SpecList.indexAtM sf idx) : LangStepM (BasicMem T) (Offset × Ty)) =
          pure (off, fty) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hidx]; rfl
      have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Tuple sf hl us)) :
          LangStepM (BasicMem T) LayoutStrategy) = pure tl := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.layout T _)) = _; rw [hlay]; rfl
      have h2 : (liftM (pc.env.computeSize tl root.ptr.metadata) :
          LangStepM (BasicMem T) Size) = pure tsz := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (pc.env.computeSize tl root.ptr.metadata)) = _
        rw [hsz]; rfl
      have h3 : (liftM (assertM (off ≤ tsz) "evalPlace Field: offset exceeds type size") :
          LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
      have h4 : (liftM (fty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
          pure (.Sized fsz fal) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (fty.layout T)) = _; rw [hflay]; rfl
      dsimp only; rw [hcond]; simp only [↓reduceIte]
      rw [h0, pure_bind, h1, pure_bind, h2, pure_bind, h3, pure_bind]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E
        (pc.env.ptrOffsetInboundsLang root.ptr.thin_pointer off.bytes))
      ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := E) pc.env
        root.ptr.thin_pointer off.bytes dq hinb_off hinb_res $$ Hpi
      iapply wpi_wand $$ H2
      iintro %p' ⟨%hp', Hpi'⟩
      subst hp'
      rw [h4, pure_bind, embedLangStep_pure]
      iapply wpi_pure
      let ptr_off : MrThinPtr :=
        { addr := root.ptr.thin_pointer.addr + off.bytes, provenance := root.ptr.thin_pointer.provenance }
      let ptr' := if !LayoutStrategy.isSized (.Sized fsz fal) then ptr_off.widen root.ptr.metadata else ptr_off.widen none
      have hpl : ({ root with ptr := ptr' } : MrPlace) = placeOffset root off := rfl
      rw [hpl]
      isplitr; · ipureintro; rfl
      iframe Hf2 Hp2
      iapply Hwand $$ Hpi'
    · subst hty
      obtain ⟨_, fsz, fal, hflay_opt, hfit⟩ :=
        wf_union_field T pc.env.prog fs cs sz al hwf idx.toNat off fty hfget
      have hflay : fty.layout T = .ret (.Sized fsz fal) :=
        Ty.layout_eq_ret_of_layout? T fty (.Sized fsz fal) hflay_opt
      have h0 : (liftM (SpecList.indexAtM fs idx) : LangStepM (BasicMem T) (Offset × Ty)) =
          pure (off, fty) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
        rw [specList_indexAtM_eq_ret fs idx (off, fty) hge hfget]; rfl
      have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Union fs cs sz al)) :
          LangStepM (BasicMem T) LayoutStrategy) = pure (.Sized sz al) := rfl
      have h2 : (liftM (pc.env.computeSize (.Sized sz al) root.ptr.metadata) :
          LangStepM (BasicMem T) Size) = pure sz := by
        rw [hmeta]; rfl
      have hle : off ≤ sz := by change off.raw ≤ sz.raw; omega
      have hb_le : decide (off ≤ sz) = true := decide_eq_true hle
      have h3 : (liftM (assertM (off ≤ sz) "evalPlace Field: offset exceeds type size" : ITree PanicSig Unit) :
          LangStepM (BasicMem T) Unit) = pure () := by
        unfold assertM; simp [hb_le]
      have h4 : (liftM (fty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
          pure (.Sized fsz fal) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (fty.layout T)) = _; rw [hflay]; rfl
      dsimp only
      rw [h0, pure_bind, h1, pure_bind, h2, pure_bind, h3, pure_bind]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E
        (pc.env.ptrOffsetInboundsLang root.ptr.thin_pointer off.bytes))
      ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := E) pc.env
        root.ptr.thin_pointer off.bytes dq hinb_off hinb_res $$ Hpi
      iapply wpi_wand $$ H2
      iintro %p' ⟨%hp', Hpi'⟩
      subst hp'
      rw [h4, pure_bind, embedLangStep_pure]
      iapply wpi_pure
      let ptr_off : MrThinPtr :=
        { addr := root.ptr.thin_pointer.addr + off.bytes, provenance := root.ptr.thin_pointer.provenance }
      let ptr' := if !LayoutStrategy.isSized (.Sized fsz fal) then ptr_off.widen root.ptr.metadata else ptr_off.widen none
      have hpl : ({ root with ptr := ptr' } : MrPlace) = placeOffset root off := rfl
      rw [hpl]
      isplitr; · ipureintro; rfl
      iframe Hf2 Hp2
      iapply Hwand $$ Hpi'
    · subst hty hidx
      let off := hd.tailOffset tal
      let tsz' := (hd.fullSizeAndAlign tsz tal).1
      have hcond1 : (decide (SpecList.len sf ≥ 0) && decide (SpecList.len sf < SpecList.len sf)) = false := by
        simp
      have hcond2 : (SpecList.len sf == SpecList.len sf) = true := by simp
      have hunsized_unwrap : (liftM ((some ut : Option Ty).unwrapM
          "field projection to non-existing unsized tail") : LangStepM (BasicMem T) Ty) = pure ut := rfl
      have htlay_lift : (liftM (ut.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
          pure tl := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (ut.layout T)) = _; rw [htlay]; rfl
      have hcomp_al : pc.env.computeAlign tl root.ptr.metadata = .ret tal := by
        unfold GlobalEnv.computeAlign; rw [hmeta, hcsa]; rfl
      have hcomp_al_lift : (liftM (pc.env.computeAlign tl root.ptr.metadata) : LangStepM (BasicMem T) Align) =
          pure tal := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hcomp_al]; rfl
      have hlay_tup : (Ty.Tuple sf hd (some ut)).layout (Memory.T (BasicMem T)) = .ret (.Tuple hd tl) := by
        have hq : ut.layout? T = some tl := by
          cases hq : ut.layout? T with
          | none => simp [Ty.layout, Option.unwrapM, specPanic, hq] at htlay
          | some l =>
            unfold Ty.layout Option.unwrapM at htlay
            rw [hq] at htlay
            exact congrArg some (ITree.ret.inj htlay)
        change (Ty.Tuple sf hd (some ut)).layout T = .ret (.Tuple hd tl)
        simp only [Ty.layout, Ty.layout?, hq, Option.unwrapM]; rfl
      have hlay_tup_lift : (liftM ((Ty.Tuple sf hd (some ut)).layout (Memory.T (BasicMem T))) :
          LangStepM (BasicMem T) LayoutStrategy) = pure (.Tuple hd tl) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hlay_tup]; rfl
      have hcomp_sz_tup : pc.env.computeSize (.Tuple hd tl) root.ptr.metadata = .ret tsz' := by
        unfold GlobalEnv.computeSize; rw [hmeta]; unfold LayoutStrategy.computeSizeAndAlign; rw [hcsa]; rfl
      have hcomp_sz_lift : (liftM (pc.env.computeSize (.Tuple hd tl) root.ptr.metadata) :
          LangStepM (BasicMem T) Size) = pure tsz' := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hcomp_sz_tup]; rfl
      have hle : off ≤ tsz' := TupleHeadLayout.tailOffset_le_fullSize_size hd tsz tal
      have hassert : (liftM (assertM (off ≤ tsz') "evalPlace Field: offset exceeds type size") :
          LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
      have hisSized : tl.isSized = false :=
        layout_isSized_false_of_computeSizeAndAlign_some (M := BasicMem T) tl mv pc.env.vtableLookup
          (tsz, tal) hcsa
      have hpbind : ∀ {α β : Type} (x : α) (f : α → LangStepM (BasicMem T) β),
          (Pure.pure x >>= f) = f x := fun _ _ => pure_bind _ _
      dsimp only
      rw [hcond1]; simp only [Bool.false_eq_true, ↓reduceIte, hcond2]
      rw [hunsized_unwrap, pure_bind, htlay_lift, pure_bind, hcomp_al_lift, pure_bind]
      rw [hlay_tup_lift]; simp only [hpbind]
      rw [hcomp_sz_lift]; simp only [hpbind]
      rw [hassert]; simp only [hpbind]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E
        (pc.env.ptrOffsetInboundsLang root.ptr.thin_pointer off.bytes))
      ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := E) pc.env
        root.ptr.thin_pointer off.bytes dq hinb_off hinb_res $$ Hpi
      iapply wpi_wand $$ H2
      iintro %p' ⟨%hp', Hpi'⟩
      subst hp'
      rw [htlay_lift, pure_bind]
      simp only [hisSized, Bool.not_false, ↓reduceIte, embedLangStep_pure]
      iapply wpi_pure
      let ptr_off : MrThinPtr :=
        { addr := root.ptr.thin_pointer.addr + off.bytes, provenance := root.ptr.thin_pointer.provenance }
      have hpl : ({ root with ptr := ptr_off.widen root.ptr.metadata } : MrPlace) =
          dstTailPlace root (hd.tailOffset tal) := rfl
      rw [hpl]
      isplitr; · ipureintro; rfl
      iframe Hf2 Hp2
      iapply Hwand $$ Hpi'
  | downcast discr =>
    unfold applyPlaceProjStep
    dsimp only
    unfold LPlaceWP Thread.evalPlaceLang
    iintro HP Hframe Hpool
    have hstep' := hstep
    unfold LPlaceWP LPlaceProjStepPre at hstep'
    ihave H1 := hstep' $$ HP Hframe Hpool
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E (self.evalPlaceLang pc.env pe))
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf2, Hp2, %hF, %vs, %dt, %disc, %sz, %al, %var, ⟨%hty, %hwf, %hget⟩, Hwand⟩
    rcases res with ⟨⟨root, ty⟩, th1⟩
    dsimp only at hth
    subst hth hF hty
    obtain ⟨hvwf, ⟨var_al, hvlay, hle⟩, _, _, _, _, _⟩ :=
      enum_variant_wf_props T pc.env.prog vs dt disc sz al hwf discr var hget
    have hidx : (liftM (vs.indexAtM discr) : LangStepM (BasicMem T) Variant) = pure var := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [specMap_indexAtM_eq_ret vs discr var hget]; rfl
    dsimp only
    rw [hidx, pure_bind, pure_bind, embedLangStep_pure]
    iapply wpi_pure
    isplitr; · ipureintro; rfl
    iframe Hf2 Hp2
    iapply Hwand $$ %var_al
    ipureintro
    exact ⟨hvwf, hvlay, hle, fun hal => Align.isAligned_of_le hle hal⟩
  | index idxExpr =>
    unfold applyPlaceProjStep
    dsimp only
    unfold LPlaceWP Thread.evalPlaceLang
    iintro HP Hframe Hpool
    have hstep' := hstep
    unfold LPlaceWP LPlaceProjStepPre at hstep'
    ihave H1 := hstep' $$ HP Hframe Hpool
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E (self.evalPlaceLang pc.env pe))
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨root, ty⟩, th1⟩
    iintro ⟨%hth1, Hf2, Hp2, Hval⟩
    subst th1
    ihave H2 := LValWP_elim κ γt γf SpawnOblig NoErrPost tid $$ Hval Hf2 Hp2
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E (self.evalValueLang pc.env idxExpr))
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨idxVal, _⟩, th2⟩
    iintro ⟨%hth2, Hf3, Hp3, Hdisj⟩
    subst th2
    icases Hdisj with (⟨%et, %cnt, %idx, %el, %esz, %off, %tl, %tsz, %dq,
        ⟨%hty, %hidx, %hge, %hlt, %helay, %hesz, %hmul, %hlay, %hsz, %hle, %hinb_off, %hinb_res⟩, Hpi, Hwand⟩ |
      ⟨%et, %cnt, %idx, %esz, %eal, %dq,
        ⟨%hty, %hmeta, %hidx, %hge, %hlt, %helay, %hinb_off, %hinb_res⟩, Hpi, Hwand⟩)
    · subst hty hidx
      have h0 : (decide (idx < 0) || decide (idx ≥ cnt)) = false := by simp; omega
      have h1 : (liftM (et.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
          pure el := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (et.layout T)) = _; rw [helay]; rfl
      have h2 : (liftM (el.expectSize "WF ensures array & slice elements are sized") :
          LangStepM (BasicMem T) Size) = pure esz := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hesz]; rfl
      have h3 : (liftM (esz.mulM idx) : LangStepM (BasicMem T) Size) = pure off := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hmul]; rfl
      have h4 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Array et cnt)) :
          LangStepM (BasicMem T) LayoutStrategy) = pure tl := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (Ty.layout T _)) = _; rw [hlay]; rfl
      have h5 : (liftM (pc.env.computeSize tl root.ptr.metadata) : LangStepM (BasicMem T) Size) =
          pure tsz := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (pc.env.computeSize tl root.ptr.metadata)) = _
        rw [hsz]; rfl
      have h6 : (liftM (assertM (off ≤ tsz)
          "sanity check: the indexed offset should not be outside what the type allows.") :
          LangStepM (BasicMem T) Unit) = pure () := by simp [hle, assertM]
      dsimp only; rw [pure_bind]; dsimp only; rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind, h5, pure_bind, h6, pure_bind]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E
        (pc.env.ptrOffsetInboundsLang root.ptr.thin_pointer off.bytes))
      ihave H3 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := E) pc.env
        root.ptr.thin_pointer off.bytes dq hinb_off hinb_res $$ Hpi
      iapply wpi_wand $$ H3
      iintro %p' ⟨%hp', Hpi'⟩
      subst hp'
      rw [embedLangStep_pure]
      iapply wpi_pure
      isplitr; · ipureintro; rfl
      iframe Hf3 Hp3
      let ptr_off : MrThinPtr :=
        { addr := root.ptr.thin_pointer.addr + off.bytes, provenance := root.ptr.thin_pointer.provenance }
      have hpl : ({ root with ptr := ptr_off.widen none } : MrPlace) = placeOffset root off := rfl
      rw [hpl]
      iapply Hwand $$ Hpi'
    · subst hty hidx
      have hcnt_nn : 0 ≤ cnt := by omega
      have h0 : (decide (idx < 0) || decide (idx ≥ cnt)) = false := by simp; omega
      have h1 : (liftM (et.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
          pure (.Sized esz eal) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (et.layout T)) = _; rw [helay]; rfl
      have h2 : (liftM (LayoutStrategy.expectSize (.Sized esz eal)
          "WF ensures array & slice elements are sized") : LangStepM (BasicMem T) Size) = pure esz := rfl
      have hmul_idx := size_mulM_of_nonneg esz idx hge
      have hmul_cnt := size_mulM_of_nonneg esz cnt hcnt_nn
      have hbytes_idx := size_mulNat_bytes esz idx hge
      have h3 : (liftM (esz.mulM idx) : LangStepM (BasicMem T) Size) =
          pure ⟨esz.bytesNat * idx.toNat⟩ := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hmul_idx]; rfl
      have hlay_slice : (Ty.Slice et).layout T = .ret (.Slice esz eal) := by
        have hq : et.layout? T = some (.Sized esz eal) := by
          cases hq : et.layout? T with
          | none => simp [Ty.layout, Option.unwrapM, specPanic, hq] at helay
          | some l =>
            unfold Ty.layout Option.unwrapM at helay
            rw [hq] at helay
            exact congrArg some (ITree.ret.inj helay)
        simp only [Ty.layout, Ty.layout?, hq, Option.unwrapM]; rfl
      have h4 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Slice et)) :
          LangStepM (BasicMem T) LayoutStrategy) = pure (.Slice esz eal) := by
        change Specr.ITree.liftPanic (Functor.map Except.ok ((Ty.Slice et).layout T)) = _
        rw [hlay_slice]; rfl
      have h5 : (liftM (pc.env.computeSize (.Slice esz eal) (some (.ElementCount cnt))) :
          LangStepM (BasicMem T) Size) = pure ⟨esz.bytesNat * cnt.toNat⟩ := by
        change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hmul_cnt]; rfl
      have hle_sz : (⟨esz.bytesNat * idx.toNat⟩ : Size) ≤ ⟨esz.bytesNat * cnt.toNat⟩ := by
        change esz.bytesNat * idx.toNat ≤ esz.bytesNat * cnt.toNat
        exact Nat.mul_le_mul_left _ (by omega)
      have h6 : (liftM (assertM ((⟨esz.bytesNat * idx.toNat⟩ : Size) ≤ ⟨esz.bytesNat * cnt.toNat⟩)
          "sanity check: the indexed offset should not be outside what the type allows.") :
          LangStepM (BasicMem T) Unit) = pure () := by simp [hle_sz, assertM]
      dsimp only
      rw [hmeta]; dsimp only; rw [pure_bind]; dsimp only
      rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind, h5, pure_bind, h6, pure_bind]
      rw [hbytes_idx]
      iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid E E E
        (pc.env.ptrOffsetInboundsLang root.ptr.thin_pointer (esz.bytes * idx)))
      ihave H3 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := E) pc.env
        root.ptr.thin_pointer (esz.bytes * idx) dq hinb_off hinb_res $$ Hpi
      iapply wpi_wand $$ H3
      iintro %p' ⟨%hp', Hpi'⟩
      subst hp'
      rw [embedLangStep_pure]
      iapply wpi_pure
      isplitr; · ipureintro; rfl
      iframe Hf3 Hp3
      iapply Hwand $$ Hpi'

/-- Multi-step chained projection precondition over `steps : List PlaceProjStep`. -/
noncomputable def LPlaceProjChainPre (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (E F : CoPset)
    (self : Thread (BasicMem T)) :
    List PlaceProjStep → MrPlace → Ty → (MrPlace → Ty → IProp GF) → IProp GF
  | [], p, ty, Φ => Φ p ty
  | s :: ss, p, ty, Φ =>
    LPlaceProjStepPre κ γt γf SpawnOblig tid E F F self s p ty
      (fun p' ty' => LPlaceProjChainPre κ γt γf SpawnOblig tid E F self ss p' ty' Φ)

/-- Compose an arbitrary chain of `PlaceProjStep`s (`field`, `downcast`, `index`) onto a base
    `LPlaceWP` derivation. -/
theorem lplace_proj_chain (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (base : PlaceExpr) (steps : List PlaceProjStep)
    (Φ : MrPlace → Ty → IProp GF) (P : IProp GF)
    (hchain : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self base
        (fun root ty => LPlaceProjChainPre κ γt γf SpawnOblig tid E F₂ self steps root ty Φ)) :
    P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (applyPlaceProjSteps base steps) Φ := by
  induction steps generalizing TermPost base P with
  | nil =>
    rw [applyPlaceProjSteps_nil]
    refine .trans hchain (LPlaceWP_noErr_weaken κ γt γf SpawnOblig TermPost tid)
  | cons s ss ih =>
    rw [applyPlaceProjSteps_cons]
    refine ih TermPost (applyPlaceProjStep base s) P ?_
    exact lplace_proj_step κ γt γf SpawnOblig NoErrPost tid self base s
      (fun p' ty' => LPlaceProjChainPre κ γt γf SpawnOblig tid E F₂ self ss p' ty' Φ) P hchain

end PolyPlaceAndChains

end LLBC
