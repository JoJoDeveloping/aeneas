/-
  LLBC Polymorphic CFG WP — Expression, Operator, Aggregate, Load & AddrOf Rules (`LLBC/ExprOpsWP.lean`).

  Wave 3 Part 2A: lifts MiniRust's value-list, constant, operator, cast/transmute,
  wide-pointer/vtable, layout-query, aggregate, `GetDiscriminant`, `Load`, and `AddrOf`
  WP rules into `LValWP` / `LValListWP`, and integrates LLBC borrow creation/reborrowing
  (`ReorgMut.reorg_createMutBorrow_cofinite`, `reorg_loanShr_addr`, `reorg_subborrow_shr_cofinite`):

  - Section 1: `LValListWP` (definition, combinators, `nil`/`cons`) & Constant Evaluation Rules
  - Section 2: Operators, Casts, Wide Pointers, VTables, & Layout Queries
  - Section 3: Aggregates (`Tuple`, `Variant`, `Union`) & `GetDiscriminant`
  - Section 4: `Load` (`live_place_pts`) & `AddrOf` (`&raw`, safe, `&mut`, existing `&`, subborrow `&`)
-/
import Proofs.LLBC.PlaceWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC.IrisExt

/-! ## Section 1: `LValListWP` & Constant Evaluation Rules -/

section ValListAndConstants

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Core Wave 3 value-list evaluation judgment threading `LLBCFrame κ γt γf` and thread-local
    non-atomic invariant pool `NaPool γt F₁ → F₂` across `Thread.evalValueListLang`. -/
noncomputable def LValListWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (ves : List ValueExpr)
    (Φ : List MrValue → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    WPi (embedLangStep tid (self.evalValueListLang pc.env ves).run) @>
      langH T SpawnOblig TermPost; E
      {{ fun (mvs, th1) =>
        iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mvs) }})

theorem LValListWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} :
    LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        WPi (embedLangStep tid (self.evalValueListLang pc.env ves).run) @>
          langH T SpawnOblig TermPost; E
          {{ fun (mvs, th1) =>
            iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mvs) }} :=
  .rfl

theorem LValListWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ Ψ : List MrValue → IProp GF} :
    ⊢@{IProp GF}
      (∀ mvs, Φ mvs -∗ Ψ mvs) -∗
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ -∗
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Ψ := by
  unfold LValListWP
  iintro Hwand Hwp Hframe Hpool
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool'
  iapply Hwand $$ HΦ

theorem LValListWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ Ψ : List MrValue → IProp GF}
    (h : ∀ mvs, Φ mvs ⊢@{IProp GF} Ψ mvs) :
    LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Ψ := by
  iintro Hwp
  iapply (LValListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %mvs HΦ; iapply h $$ HΦ

theorem LValListWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {R : IProp GF} {Φ : List MrValue → IProp GF} :
    ⊢@{IProp GF}
      R ∗ LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ -∗
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves
        (fun mvs => iprop(R ∗ Φ mvs)) := by
  iintro ⟨HR, Hwp⟩
  iapply (LValListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %mvs HΦ
  iframe HR HΦ

theorem LValListWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} {R : IProp GF} :
    ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ∗ R -∗
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves
        (fun mvs => iprop(Φ mvs ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply (LValListWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %mvs HΦ
  iframe HΦ HR

theorem LValListWP_fupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} :
    (|={E}=> LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ) ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LValListWP
  iintro Hwp Hframe Hpool
  imod Hwp
  iapply Hwp $$ Hframe Hpool

theorem LValListWP_fupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} :
    LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves
      (fun mvs => iprop(|={E}=> Φ mvs)) ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LValListWP
  iintro Hwp Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', >HΦ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool' HΦ

theorem LValListWP_lupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {R : IProp GF} {Φ : List MrValue → IProp GF} :
    ⊢@{IProp GF}
      LUpd κ γt γf E E F₁ F₁' R -∗
      (R -∗ LValListWP κ γt γf SpawnOblig TermPost tid E F₁' F₂ self ves Φ) -∗
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LUpd LValListWP
  iintro Hupd Hcont Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HR⟩
  iapply Hcont $$ HR Hframe' Hpool'

theorem LValListWP_lupd_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ Ψ : List MrValue → IProp GF} :
    ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ -∗
      (∀ mvs, Φ mvs -∗ LUpd κ γt γf E E F₂ F₃ (Ψ mvs)) -∗
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self ves Ψ := by
  unfold LUpd LValListWP
  iintro Hwp Hcont Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  imod Hcont $$ %res.1 HΦ Hframe' Hpool' with ⟨Hframe'', Hpool'', HΨ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe'' Hpool'' HΨ

theorem LValListWP_naPool_frame (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F_ext : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} (hdisj : F₁ ## F_ext) :
    LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E (F₁ ∪ F_ext) (F₂ ∪ F_ext) self ves Φ := by
  unfold LValListWP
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

theorem LValListWP_naPool_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} (hsub : F₁ ⊆ F₁') :
    LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₁ self ves Φ ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁' F₁' self ves Φ := by
  rw [← LawfulSet.subset_union_diff hsub]
  exact LValListWP_naPool_frame κ γt γf SpawnOblig TermPost tid LawfulSet.disjoint_diff_right

theorem LValListWP_noErr_weaken (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ves : List ValueExpr}
    {Φ : List MrValue → IProp GF} :
    LValListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self ves Φ ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ves Φ := by
  unfold LValListWP
  iintro Hwp Hframe Hpool
  iapply (wpi_lang_noErr_weaken SpawnOblig TermPost tid E E)
  iapply Hwp $$ Hframe Hpool

/-- Empty value-expression list evaluation in `LValListWP`. -/
theorem LValListWP_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F F self []
        (fun mvs => iprop(⌜mvs = []⌝)) := by
  unfold LValListWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValueList_nil SpawnOblig TermPost tid (Ms := E) self pc.env
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; rfl

/-- Left-to-right cons composition in `LValListWP`, threading `F₁ → F₂ → F₃`. -/
theorem LValListWP_cons (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (e : ValueExpr) (rest : List ValueExpr)
    (Φ : List MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self e
        (fun mv _ => LValListWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self rest
          (fun mvs => Φ (mv :: mvs)))) :
    P ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (e :: rest) Φ := by
  unfold LValListWP
  iintro HP Hframe Hpool
  iapply (iwp_evalValueList_cons SpawnOblig TermPost tid (Ms := E) self pc.env e rest
    (fun (mvs, th2) => iprop(⌜th2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ mvs))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hstep' := hstep
    unfold LValWP at hstep'
    ihave H1 := hstep' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨v, _⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Hrest⟩
    subst hth1
    ihave H2 := LValListWP_elim κ γt γf SpawnOblig NoErrPost tid $$ Hrest Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨vs, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, HΦ⟩
    subst hth2
    isplitr; · ipureintro; rfl
    iframe Hf2 Hp2 HΦ
  · iframe HP Hframe Hpool

private theorem lval_intro {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {TermPost : TerminationInfo → IProp GF}
    {tid : ThreadId} {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)}
    {ve : ValueExpr} {Φ : MrValue → Ty → IProp GF} {P : IProp GF}
    (h : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalValueLang pc.env ve).run) @>
        langH T SpawnOblig TermPost; E
        {{ fun ((mv, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty) }}) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ := by
  unfold LValWP; iintro HP Hf Hp; iapply h; iframe HP Hf Hp

private theorem lval_wp_step_sub {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {tid : ThreadId} {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)}
    {operand : ValueExpr} {Ψ : MrValue → Ty → IProp GF} {P : IProp GF}
    {post1 : (MrValue × Ty) × Thread (BasicMem T) → IProp GF}
    (hop : P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand Ψ)
    (hpost : ∀ v ty, iprop(LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Ψ v ty) ⊢ post1 ((v, ty), self)) :
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalValueLang pc.env operand).run) @>
        langH T SpawnOblig NoErrPost; E {{ post1 }} := by
  iintro ⟨HP, Hf, Hp⟩
  have hop' := hop; unfold LValWP at hop'
  ihave H1 := hop' $$ HP Hf Hp
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hf', Hp', HΨ⟩
  rcases res with ⟨⟨v, ty⟩, th1⟩; dsimp only at hth; subst hth
  iapply hpost; iframe Hf' Hp' HΨ

private theorem lval_wp_step_bin {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {tid : ThreadId} {E F₁ F₂ F₃ : CoPset} {self : Thread (BasicMem T)}
    {left right : ValueExpr} {Ψ : MrValue → Ty → MrValue → Ty → IProp GF} {P : IProp GF}
    {post1 : (MrValue × Ty) × Thread (BasicMem T) → IProp GF}
    {post2 : MrValue → Ty → (MrValue × Ty) × Thread (BasicMem T) → IProp GF}
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty => LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right (Ψ lv lty)))
    (hmid : ∀ lv lty,
      WPi (embedLangStep tid (self.evalValueLang pc.env right).run) @>
        langH T SpawnOblig NoErrPost; E {{ post2 lv lty }} ⊢ post1 ((lv, lty), self))
    (hpost : ∀ lv lty rv rty,
      iprop(LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Ψ lv lty rv rty) ⊢ post2 lv lty ((rv, rty), self)) :
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalValueLang pc.env left).run) @>
        langH T SpawnOblig NoErrPost; E {{ post1 }} := by
  iintro ⟨HP, Hf, Hp⟩
  have h1 := hstep; unfold LValWP at h1
  ihave H1 := h1 $$ HP Hf Hp
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%hth1, Hf1, Hp1, Hright⟩
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩; dsimp only at hth1; subst hth1
  iapply hmid
  ihave H2 := Hright $$ Hf1 Hp1
  iapply wpi_wand $$ H2
  iintro %res2 ⟨%hth2, Hf2, Hp2, HΨ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩; dsimp only at hth2; subst hth2
  iapply hpost; iframe Hf2 Hp2 HΨ

private theorem lval_place_step_sub {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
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
  have hplace' := hplace; unfold LPlaceWP at hplace'
  ihave H1 := hplace' $$ HP Hf Hp
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hf', Hp', HΨ⟩
  rcases res with ⟨⟨p, ty⟩, th1⟩; dsimp only at hth; subst hth
  iapply hpost; iframe Hf' Hp' HΨ

/-! ### Constant Evaluation Rules in `LValWP` -/

theorem lval_const_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (i : Int) (ty : Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.Int i) ty)
        (fun mv mty => iprop(⌜mv = .Int i ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_int SpawnOblig TermPost tid (Ms := E) self pc.env i ty
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (b : Bool) (ty : Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.Bool b) ty)
        (fun mv mty => iprop(⌜mv = .Bool b ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_bool SpawnOblig TermPost tid (Ms := E) self pc.env b ty
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_fnPointer (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (fnName : FnName) (ty : Ty) (fnPtr : MrThinPtr)
    (hptr : pc.env.fn_ptrs.get fnName = some fnPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.FnPointer fnName) ty)
        (fun mv mty => iprop(⌜mv = .Ptr (fnPtr.widen none) ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_fnPointer SpawnOblig TermPost tid (Ms := E) self pc.env fnName ty fnPtr hptr
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_fnPointer_init (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (fnName : FnName) (fn : Function) (ty : Ty) :
    fn_init_res T pc.env (fnName, fn) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.FnPointer fnName) ty)
        (fun mv mty => iprop(∃ fnPtr id,
          ⌜pc.env.fn_ptrs.get fnName = some fnPtr ∧ fnPtr.provenance = some (id, ()) ∧
            0 < fnPtr.addr ∧ mv = .Ptr (fnPtr.widen none) ∧ mty = ty⌝ ∗
          alloc_info (T := T) id .Function fnPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := T) id .Function Size.ZERO (.own 1))) := by
  unfold LValWP
  iintro Hinit Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_fnPointer_init SpawnOblig TermPost tid (Ms := E) self pc.env fnName fn ty $$ Hinit
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%fnPtr, %id, ⟨%hget, %hprov, %hpos, %hres⟩, Hinfo, Halive⟩
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  iexists fnPtr, id
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, rfl, rfl⟩
  iframe Hinfo Halive

theorem lval_const_globalPointer_wrapping (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (rel : Relocation) (ty : Ty) (basePtr : MrThinPtr)
    (hptr : pc.env.global_ptrs.get rel.name = some basePtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.GlobalPointer rel) ty)
        (fun mv mty => iprop(⌜mv = .Ptr ((basePtr.wrappingOffset T rel.offset.bytes).widen none) ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_globalPointer_wrapping SpawnOblig TermPost tid (Ms := E)
    self pc.env rel ty basePtr hptr
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_globalPointer (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (rel : Relocation) (ty : Ty) (basePtr : MrThinPtr)
    (hptr : pc.env.global_ptrs.get rel.name = some basePtr)
    (hinb : SpecInt.inBounds (basePtr.addr + rel.offset.bytes) .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.GlobalPointer rel) ty)
        (fun mv mty =>
          let ptr' : MrThinPtr := { addr := basePtr.addr + rel.offset.bytes, provenance := basePtr.provenance }
          iprop(⌜mv = .Ptr (ptr'.widen none) ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_globalPointer SpawnOblig TermPost tid (Ms := E)
    self pc.env rel ty basePtr hptr hinb
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_globalPointer_init (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (rel : Relocation) (g : Global) (ty : Ty)
    (hrel_le : rel.offset ≤ ⟨g.bytes.length⟩) :
    global_init_res T pc.env (rel.name, g) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.GlobalPointer rel) ty)
        (fun mv mty => iprop(∃ basePtr id bs,
          ⌜pc.env.global_ptrs.get rel.name = some basePtr ∧
            basePtr.provenance = some (id, ()) ∧
            0 < basePtr.addr ∧
            g.align.isAligned basePtr.addr = true ∧
            SpecInt.inBounds (basePtr.addr + g.bytes.length) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (basePtr.addr + rel.offset.bytes) .Unsigned (Target.ptrSize T) = true ∧
            initGlobalBytes T pc.env.global_ptrs g = .ret bs ∧
            mv = .Ptr (({ addr := basePtr.addr + rel.offset.bytes, provenance := basePtr.provenance } :
              MrThinPtr).widen none) ∧
            mty = ty⌝ ∗
          alloc_info (T := T) id .Global basePtr.addr ⟨g.bytes.length⟩ g.align ∗
          alloc_alive (T := T) id .Global ⟨g.bytes.length⟩ (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs)) := by
  unfold LValWP
  iintro Hinit Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_globalPointer_init SpawnOblig TermPost tid (Ms := E)
    self pc.env rel g ty hrel_le $$ Hinit
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%basePtr, %id, %bs,
    ⟨%hget, %hprov, %hpos, %hal, %hinb_end, %hinb_off, %hinit, %hres⟩,
    Hinfo, Halive, Hslice⟩
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  iexists basePtr, id, bs
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal, hinb_end, hinb_off, hinit, rfl, rfl⟩
  iframe Hinfo Halive Hslice

theorem lval_const_ptrWithoutProvenance (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (addr : Int) (ty : Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.PointerWithoutProvenance addr) ty)
        (fun mv mty =>
          let ptr : MrThinPtr := { addr := addr, provenance := none }
          iprop(⌜mv = .Ptr (ptr.widen none) ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_constant_ptrWithoutProvenance SpawnOblig TermPost tid (Ms := E) self pc.env addr ty
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_nullPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T)) (ty : Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.PointerWithoutProvenance 0) ty)
        (fun mv mty =>
          let ptr : MrThinPtr := { addr := 0, provenance := none }
          iprop(⌜mv = .Ptr (ptr.widen none) ∧ mty = ty⌝)) :=
  lval_const_ptrWithoutProvenance κ γt γf SpawnOblig TermPost tid self 0 ty

theorem lval_const_vtablePointer_pure (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (vtName : VTableName) (ty : Ty) (vtPtr : MrThinPtr)
    (hptr : pc.env.vtable_ptrs.get vtName = some vtPtr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self (.Constant (.VTablePointer vtName) ty)
        (fun mv mty => iprop(⌜mv = .Ptr (vtPtr.widen none) ∧ mty = ty⌝)) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_const_vtablePointer_pure SpawnOblig TermPost tid (Ms := E)
    self pc.env vtName ty vtPtr hptr
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

theorem lval_const_vtablePointer (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F : CoPset} (self : Thread (BasicMem T))
    (vtName : VTableName) (traitName : TraitName)
    (vtPtr : MrThinPtr) (vt : VTable)
    (hptr : pc.env.vtable_ptrs.get vtName = some vtPtr)
    (hinb : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfrom : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (htrait : vt.trait_name = traitName) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F F self
        (.Constant (.VTablePointer vtName) (.Ptr (.VTablePtr traitName)))
        (fun mv mty => iprop(⌜mv = .Ptr (vtPtr.widen none) ∧ mty = .Ptr (.VTablePtr traitName)⌝ ∗
          val_valid T pc.env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)))) := by
  unfold LValWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalValue_const_vtablePointer SpawnOblig TermPost tid (Ms := E)
    self pc.env vtName traitName vtPtr vt hptr hinb hfrom htrait
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res ⟨%hres, Hvv⟩
    subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iexact Hvv

end ValListAndConstants

/-! ## Section 2: Operators, Casts, Wide Pointers, VTables, & Layout Queries -/

section OperatorsAndCasts

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### Integer & Relational Operators -/

theorem lval_unOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (op : IntUnOp) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v ty => iprop(∃ i res int_ty ret_ty,
          ⌜v = .Int i ∧ ty = .Int int_ty ∧
            ret_ty = (match op with | .CountOnes => ⟨.Unsigned, Size.fromBytesConst 4⟩ | _ => int_ty) ∧
            GlobalEnv.evalIntUnOp op i int_ty = .ret (.ok res) ∧
            ret_ty.canRepresent res = true⌝ ∗
          Φ (.Int res) (.Int ret_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.Int op) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_int SpawnOblig TermPost tid (Ms := E) self pc.env op operand _ _)
  refine lval_wp_step_sub hop fun v ty => ?_
  iintro ⟨Hf', Hp', %i, %res, %int_ty, %ret_ty, %hpure, HΦ⟩
  iexists i, res, int_ty, ret_ty; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_binOp_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (op : IntBinOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ l r res int_ty,
              ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                GlobalEnv.evalIntBinOp op l r int_ty = .ret (.ok res)⌝ ∗
              Φ (.Int (int_ty.bringInBounds res)) (.Int int_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Int op) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_binOp_int SpawnOblig TermPost tid (Ms := E) self pc.env op left right _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %l, %r, %res, %int_ty, %hpure, HΦ⟩
  iexists l, r, res, int_ty; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem lval_binOp_intWithOverflow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (op : IntBinOpWithOverflow) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ l r int_ty ty,
              ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
                int_ty.withOverflow T = .ret ty⌝ ∗
              let raw := match op with
                | .Add => l + r
                | .Sub => l - r
                | .Mul => l * r
              let overflow := !int_ty.canRepresent raw
              let res := int_ty.bringInBounds raw
              Φ (.Tuple [.Int res, .Bool overflow]) ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.IntWithOverflow op) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_binOp_intWithOverflow SpawnOblig TermPost tid (Ms := E) self pc.env op left right _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %l, %r, %int_ty, %ty, %hpure, HΦ⟩
  iexists l, r, int_ty, ty; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem lval_binOp_rel (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ ord,
              ⌜(∃ int_ty l r, lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r ∧ ord = compare l r) ∨
               (∃ l r, lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r ∧
                 ord = (match l, r with
                   | false, false | true, true => .eq
                   | false, true => .lt
                   | true, false => .gt)) ∨
               (∃ ptr_ty l r, lty = .Ptr ptr_ty ∧ lv = .Ptr l ∧ rv = .Ptr r ∧
                 GlobalEnv.comparePtr l r = .ret ord)⌝ ∗
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).2)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_binOp_rel SpawnOblig TermPost tid (Ms := E) self pc.env rel_op left right _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %ord, %hpure, HΦ⟩
  iexists ord; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem lval_binOp_rel_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ int_ty l r,
              ⌜lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r⌝ ∗
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op (compare l r)).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op (compare l r)).2)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_binOp_rel κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self rel_op left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%int_ty, %l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  iexists (compare l r)
  isplitr [HΦ]; · ipureintro; left; exact ⟨int_ty, l, r, hlty, hlv, hrv, rfl⟩
  iexact HΦ

theorem lval_binOp_rel_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ l r,
              ⌜lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r⌝ ∗
              let ord := match l, r with
                | false, false | true, true => Ordering.eq
                | false, true => Ordering.lt
                | true, false => Ordering.gt
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).2)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_binOp_rel κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self rel_op left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  cases l <;> cases r
  · iexists .eq; isplitr [HΦ]; · ipureintro; right; left; exact ⟨false, false, hlty, hlv, hrv, rfl⟩
    iexact HΦ
  · iexists .lt; isplitr [HΦ]; · ipureintro; right; left; exact ⟨false, true, hlty, hlv, hrv, rfl⟩
    iexact HΦ
  · iexists .gt; isplitr [HΦ]; · ipureintro; right; left; exact ⟨true, false, hlty, hlv, hrv, rfl⟩
    iexact HΦ
  · iexists .eq; isplitr [HΦ]; · ipureintro; right; left; exact ⟨true, true, hlty, hlv, hrv, rfl⟩
    iexact HΦ

theorem lval_binOp_rel_ptr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ ptr_ty l r ord,
              ⌜lty = .Ptr ptr_ty ∧ lv = .Ptr l ∧ rv = .Ptr r ∧
                GlobalEnv.comparePtr l r = .ret ord⌝ ∗
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).2)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_binOp_rel κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self rel_op left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%ptr_ty, %l, %r, %ord, ⟨%hlty, %hlv, %hrv, %hcmp⟩, HΦ⟩
  iexists ord
  isplitr [HΦ]; · ipureintro; right; right; exact ⟨ptr_ty, l, r, hlty, hlv, hrv, hcmp⟩
  iexact HΦ

theorem lval_binOp_rel_thinPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ ptr_ty l r,
              ⌜lty = .Ptr ptr_ty ∧
                lv = .Ptr (ThinPointer.widen l none) ∧
                rv = .Ptr (ThinPointer.widen r none)⌝ ∗
              let ord := compare (ThinPointer.addr l) (ThinPointer.addr r)
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).2)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_binOp_rel_ptr κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self rel_op left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%ptr_ty, %l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  iexists ptr_ty, (l.widen none), (r.widen none), (compare l.addr r.addr)
  have hcmp : GlobalEnv.comparePtr (l.widen none) (r.widen none) = .ret (compare l.addr r.addr) := by
    unfold GlobalEnv.comparePtr ThinPointer.widen
    dsimp only [Pure.pure, Specr.ITree.pure]
    simp only [bind, Specr.ITree.bind]
    cases compare l.addr r.addr <;> rfl
  isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv, hcmp⟩
  iexact HΦ

theorem lval_binOp_rel_slicePtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ ptr_ty lt rt lc rc,
              ⌜lty = .Ptr ptr_ty ∧
                lv = .Ptr (ThinPointer.widen lt (some (.ElementCount lc))) ∧
                rv = .Ptr (ThinPointer.widen rt (some (.ElementCount rc)))⌝ ∗
              let thin_cmp := compare (ThinPointer.addr lt) (ThinPointer.addr rt)
              let ord := if thin_cmp != .eq then thin_cmp else compare lc rc
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op ord).2)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.Rel rel_op) left right) Φ := by
  refine lval_binOp_rel_ptr κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self rel_op left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%ptr_ty, %lt, %rt, %lc, %rc, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  let thin_cmp := compare lt.addr rt.addr
  let ord := if thin_cmp != .eq then thin_cmp else compare lc rc
  iexists ptr_ty, (lt.widen (some (.ElementCount lc))), (rt.widen (some (.ElementCount rc))), ord
  have hcmp : GlobalEnv.comparePtr (lt.widen (some (.ElementCount lc)))
      (rt.widen (some (.ElementCount rc))) = .ret ord := by
    unfold GlobalEnv.comparePtr ThinPointer.widen
    rfl
  isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv, hcmp⟩
  iexact HΦ

/-! ### Pointer Arithmetic (`PtrOffset`, `PtrOffsetFrom`) -/

theorem lval_ptrOffset_inbounds (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ ptr off dq,
              ⌜lv = .Ptr (ptr.widen none) ∧ rv = .Int off ∧
                SpecInt.inBounds off .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (ptr.addr + off) .Unsigned (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T ptr off dq ∗
              (ptr_inbounds_alive T ptr off dq -∗
                Φ (.Ptr (({ addr := ptr.addr + off, provenance := ptr.provenance } :
                  MrThinPtr).widen none)) lty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.PtrOffset true) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_ptrOffset_inbounds SpawnOblig TermPost tid (Ms := E) self pc.env left right _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %ptr, %off, %dq, %hpure, Hpi, Hwand⟩
  iexists ptr, off, dq; isplitr; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'; isplitr; · ipureintro; rfl
  iframe Hf2 Hp2; iapply Hwand $$ Hpi'

theorem lval_ptrOffset_wrapping (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv lty =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ ptr off,
              ⌜lv = .Ptr (ThinPointer.widen ptr none) ∧ rv = .Int off⌝ ∗
              Φ (.Ptr (ThinPointer.widen (ThinPointer.wrappingOffset T ptr off) none)) lty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.PtrOffset false) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_ptrOffset_wrapping SpawnOblig TermPost tid (Ms := E) self pc.env left right _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %ptr, %off, %hpure, HΦ⟩
  iexists ptr, off; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem lval_ptrOffsetFrom (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (inbounds nonneg : Bool) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ leftPtr rightPtr dq,
              ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                (nonneg = true →
                  0 ≤ (if inbounds then ThinPointer.addr leftPtr - ThinPointer.addr rightPtr
                       else SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                         .Signed (Target.ptrSize T))) ∧
                (inbounds = true → ThinPointer.addr leftPtr = ThinPointer.addr rightPtr ∨
                  ThinPointer.provenance leftPtr = ThinPointer.provenance rightPtr)⌝ ∗
              (if inbounds then ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq else emp) ∗
              ((if inbounds then ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq else emp) -∗
                let distance := if inbounds then ThinPointer.addr leftPtr - ThinPointer.addr rightPtr
                                else SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                                  .Signed (Target.ptrSize T)
                Φ (.Int distance) (.Int { signed := .Signed, size := Target.ptrSize T })))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.PtrOffsetFrom inbounds nonneg) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_ptrOffsetFrom SpawnOblig TermPost tid (Ms := E) self pc.env inbounds nonneg left right _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %lp, %rp, %dq, %hpure, Hpi, Hwand⟩
  iexists lp, rp, dq; isplitr; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'; isplitr; · ipureintro; rfl
  iframe Hf2 Hp2; iapply Hwand $$ Hpi'

theorem lval_ptrOffsetFrom_wrapping (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (nonneg : Bool) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ leftPtr rightPtr,
              ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                (nonneg = true →
                  0 ≤ SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                    .Signed (Target.ptrSize T))⌝ ∗
              let distance := SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                .Signed (Target.ptrSize T)
              Φ (.Int distance) (.Int { signed := .Signed, size := Target.ptrSize T }))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.PtrOffsetFrom false nonneg) left right) Φ := by
  refine lval_ptrOffsetFrom κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self false nonneg left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%lp, %rp, ⟨%hlv, %hrv, %hnn⟩, HΦ⟩
  iexists lp, rp, .discard
  isplitr [HΦ]; · ipureintro; exact ⟨hlv, hrv, hnn, fun h => Bool.noConfusion h⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitr [HΦ]; · itrivial
  iintro _; iexact HΦ

theorem lval_ptrOffsetFrom_inbounds (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (nonneg : Bool) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ leftPtr rightPtr dq,
              ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
                rv = .Ptr (ThinPointer.widen rightPtr none) ∧
                (nonneg = true → 0 ≤ ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) ∧
                (ThinPointer.addr leftPtr = ThinPointer.addr rightPtr ∨
                  ThinPointer.provenance leftPtr = ThinPointer.provenance rightPtr)⌝ ∗
              ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq ∗
              (ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq -∗
                Φ (.Int (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr))
                  (.Int { signed := .Signed, size := Target.ptrSize T })))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.PtrOffsetFrom true nonneg) left right) Φ := by
  refine lval_ptrOffsetFrom κ γt γf SpawnOblig TermPost tid (F₂ := F₂) self true nonneg left right Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %lv %lty Hright
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] Hright
  iintro %rv %rty ⟨%lp, %rp, %dq, ⟨%hlv, %hrv, %hnn, %hprov⟩, Hal, Hwand⟩
  iexists lp, rp, dq
  isplitr [Hal Hwand]; · ipureintro; exact ⟨hlv, hrv, hnn, fun _ => hprov⟩
  simp only [↓reduceIte]
  isplitl [Hal]; · iexact Hal
  iexact Hwand

/-! ### Casts & Transmutes -/

theorem lval_cast_intToInt (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target_ty : IntType) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ i,
          ⌜v = .Int i⌝ ∗
          Φ (.Int (target_ty.bringInBounds i)) (.Int target_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.Cast (.IntToInt target_ty)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_intToInt SpawnOblig TermPost tid (Ms := E) self pc.env target_ty operand _ _)
  refine lval_wp_step_sub hop fun v ty => ?_
  iintro ⟨Hf', Hp', %i, %hv, HΦ⟩
  iexists i; isplitr; · ipureintro; exact hv
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

private instance instLawfulBEqBasicProvOps : LawfulBEq (BasicProvenance Unit) where
  rfl {a} := by rcases a with ⟨⟨x⟩, ⟨⟩⟩; change (x == x && (() == ())) = true; simp
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩; rcases b with ⟨⟨y⟩, ⟨⟩⟩
    change (x == y && (() == ())) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩; rfl

private theorem beq_eq_of_lawful_ops {α : Type} (b1 b2 : BEq α)
    (l1 : @LawfulBEq α b1) (l2 : @LawfulBEq α b2) : b1 = b2 := by
  have hfn : b1.beq = b2.beq := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; have heq := @eq_of_beq α b1 l1 x y h; subst heq; exact @beq_self_eq_true α b2 l2.toReflBEq x
    · intro h; have heq := @eq_of_beq α b2 l2 x y h; subst heq; exact @beq_self_eq_true α b1 l1.toReflBEq x
  cases b1; cases b2; cases hfn; rfl

private theorem basicProv_beq_eq_ops {T : Type} [Target T] :
    (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) =
      (instBEqProd : BEq (BasicProvenance Unit)) :=
  beq_eq_of_lawful_ops _ _ inferInstance instLawfulBEqBasicProvOps

private theorem ty_decode_basicProv_to_mem_ops {T : Type} [Target T] (ty : Ty)
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (v : MrValue)
    (h : @OptionT.run _ _ (@Ty.decode T _ (BasicProvenance Unit) instBEqProd ty bytes) = .ret (some v)) :
    @OptionT.run _ _ (@Ty.decode T _ (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) ty bytes) =
      .ret (some v) := by
  rw [basicProv_beq_eq_ops (T := T)]
  exact h

theorem lval_cast_transmute (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target_ty : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val D,
          ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
            target_ty.layout T = .ret (.Sized sz newAl) ∧
            old_ty.encode T v = .ret bytes ∧
            OptionT.run (target_ty.decode T bytes) = .ret (some raw_val) ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang raw_val target_ty).run) @>
              langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
          val_valid T pc.env raw_val target_ty ∗ D ∗
          (val_valid T pc.env raw_val target_ty ∗ D -∗ Φ raw_val target_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.Cast (.Transmute target_ty)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute SpawnOblig TermPost tid (Ms := E) self pc.env target_ty operand _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %oldAl, %newAl, %sz, %bytes, %raw_val, %D, ⟨%h1, %h2, %h3, %h4, %h5⟩, #Hv, HD, Hwand⟩
  iexists oldAl, newAl, sz, bytes, raw_val, D
  isplitr; · ipureintro; exact ⟨h1, h2, h3, ty_decode_basicProv_to_mem_ops target_ty bytes raw_val h4, h5⟩
  isplitr; · iexact Hv
  isplitl [HD]; · iexact HD
  iintro ⟨#Hv', HD'⟩; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand; isplitr; · iexact Hv'
  iexact HD'

theorem lval_cast_transmute_noSafePtrs (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target_ty : Ty) (operand : ValueExpr)
    (hno : target_ty.hasNoSafePtrs = true)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ oldAl newAl sz bytes raw_val,
          ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
            target_ty.layout T = .ret (.Sized sz newAl) ∧
            old_ty.encode T v = .ret bytes ∧
            OptionT.run (target_ty.decode T bytes) = .ret (some raw_val)⌝ ∗
          val_valid T pc.env raw_val target_ty ∗
          (val_valid T pc.env raw_val target_ty -∗ Φ raw_val target_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.Cast (.Transmute target_ty)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid (Ms := E) self pc.env target_ty operand hno _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %oldAl, %newAl, %sz, %bytes, %raw_val, ⟨%h1, %h2, %h3, %h4⟩, #Hv, Hwand⟩
  iexists oldAl, newAl, sz, bytes, raw_val
  isplitr; · ipureintro; exact ⟨h1, h2, h3, ty_decode_basicProv_to_mem_ops target_ty bytes raw_val h4⟩
  isplitr; · iexact Hv
  iintro #Hv'; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ Hv'

theorem lval_cast_transmute_bool_to_u8 (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ b,
          ⌜v = .Bool b ∧ old_ty = .Bool⌝ ∗
          Φ (.Int (if b then 1 else 0)) (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_bool_to_u8 SpawnOblig TermPost tid (Ms := E) self pc.env operand _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %b, %hpure, HΦ⟩
  iexists b; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_cast_transmute_u8_to_bool (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ b : Bool,
          ⌜v = .Int (if b then 1 else 0) ∧ old_ty = .Int ⟨.Unsigned, Size.fromBytesConst 1⟩⌝ ∗
          Φ (.Bool b) .Bool))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.Cast (.Transmute .Bool)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_u8_to_bool SpawnOblig TermPost tid (Ms := E) self pc.env operand _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %b, %hpure, HΦ⟩
  iexists b; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_cast_transmute_int_to_patterned (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (int_ty : IntType) (niches : SpecList (Int × Int)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ i al,
          ⌜v = .Int i ∧ old_ty = .Int int_ty ∧
            int_ty.align T = .ret al ∧
            int_ty.canRepresent i = true ∧
            niches.any (fun (s, e) => s ≤ i && i < e) = false⌝ ∗
          Φ (.Int i) (.PatternedPrim (.Int int_ty) (.PatternedInt niches))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.Cast (.Transmute (.PatternedPrim (.Int int_ty) (.PatternedInt niches)))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_int_to_patterned SpawnOblig TermPost tid (Ms := E) self pc.env int_ty niches operand _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %i, %al, %hpure, HΦ⟩
  iexists i, al; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_cast_transmute_patterned_to_int (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (int_ty : IntType) (niches : SpecList (Int × Int)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ i al,
          ⌜v = .Int i ∧ old_ty = .PatternedPrim (.Int int_ty) (.PatternedInt niches) ∧
            int_ty.align T = .ret al ∧
            int_ty.canRepresent i = true⌝ ∗
          Φ (.Int i) (.Int int_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.Cast (.Transmute (.Int int_ty))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_patterned_to_int SpawnOblig TermPost tid (Ms := E) self pc.env int_ty niches operand _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %i, %al, %hpure, HΦ⟩
  iexists i, al; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_cast_transmute_rawPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (new_ptr_ty : PtrType) (operand : ValueExpr)
    (hnew_mk : new_ptr_ty.metaKind = .None)
    (hnew_safe : new_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, new_ptr_ty ≠ .VTablePtr tn)
    (hnot_fn : new_ptr_ty ≠ .FnPtr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ old_ptr_ty thin_ptr,
          ⌜v = .Ptr (ThinPointer.widen thin_ptr none) ∧
            old_ty = .Ptr old_ptr_ty ∧
            old_ptr_ty.metaKind = .None ∧
            SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
          Φ (.Ptr (ThinPointer.widen thin_ptr none)) (.Ptr new_ptr_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_rawPtr SpawnOblig TermPost tid (Ms := E) self pc.env new_ptr_ty operand hnew_mk hnew_safe hnot_vt hnot_fn _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %old_pt, %thin_ptr, %hpure, HΦ⟩
  iexists old_pt, thin_ptr; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_cast_transmute_rawSlicePtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (hwide : Target.WidePtrWf T)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (new_ptr_ty : PtrType) (operand : ValueExpr)
    (hwf : (Ty.Ptr (.Raw .ElementCount)).Wf T pc.env.prog)
    (hnew_mk : new_ptr_ty.metaKind = .ElementCount)
    (hnew_safe : new_ptr_ty.safePointee = none)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v old_ty => iprop(∃ old_ptr_ty thin_ptr count,
          ⌜v = .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count))) ∧
            old_ty = .Ptr old_ptr_ty ∧
            old_ptr_ty.metaKind = .ElementCount ∧
            old_ptr_ty.safePointee = none ∧
            SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
            (IntType.usizeTy T).canRepresent count = true⌝ ∗
          Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr new_ptr_ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_cast_transmute_rawSlicePtr hwide SpawnOblig TermPost tid (Ms := E) self pc.env new_ptr_ty operand hwf hnew_mk hnew_safe _ _)
  refine lval_wp_step_sub hop fun v old_ty => ?_
  iintro ⟨Hf', Hp', %old_pt, %thin_ptr, %count, %hpure, HΦ⟩
  iexists old_pt, thin_ptr, count; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

/-! ### Wide Pointers & VTables -/

theorem lval_constructWidePointer_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (ptr_ty : PtrType) (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .ElementCount)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ thin_ptr count D,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
                (D ⊢ WPi (embedLangStep tid
                    (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.ElementCount count))) ptr_ty).run) @>
                  langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
              ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) ptr_ty ∗ D ∗
              (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.ElementCount count))) ptr_ty ∗ D -∗
                Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr ptr_ty)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.ConstructWidePointer ptr_ty) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_constructWidePointer_slice SpawnOblig TermPost tid (Ms := E) self pc.env ptr_ty left right hmk _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %thin_ptr, %count, %D, %hpure, #Hpv, HD, Hwand⟩
  iexists thin_ptr, count, D; isplitr; · ipureintro; exact hpure
  isplitr; · iexact Hpv
  isplitl [HD]; · iexact HD
  iintro ⟨#Hpv', HD'⟩; isplitr; · ipureintro; rfl
  iframe Hf2 Hp2; iapply Hwand; isplitr; · iexact Hpv'
  iexact HD'

theorem lval_constructWidePointer_slice_raw (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (ptr_ty : PtrType) (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .ElementCount)
    (hsafe : ptr_ty.safePointee = none)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ thin_ptr count,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
                SpecInt.inBounds (ThinPointer.addr thin_ptr) .Unsigned (Target.ptrSize T) = true ∧
                (IntType.usizeTy T).canRepresent count = true⌝ ∗
              Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr ptr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.ConstructWidePointer ptr_ty) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_constructWidePointer_slice_raw SpawnOblig TermPost tid (Ms := E) self pc.env ptr_ty left right hmk hsafe _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %thin_ptr, %count, %hpure, HΦ⟩
  iexists thin_ptr, count; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem lval_constructWidePointer_slice_safe (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (ptr_ty : PtrType) (pointee : PointeeInfo)
    (elem_size : Size) (elem_align : Align) (left right : ValueExpr)
    (hsafe : ptr_ty.safePointee = some pointee)
    (hlay : pointee.layout = .Slice elem_size elem_align)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ thin_ptr count dq,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
                SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                (IntType.usizeTy T).canRepresent count = true ∧
                SpecInt.inBounds (⟨elem_size.bytesNat * count.toNat⟩ : Size).bytes .Signed (Target.ptrSize T) = true ∧
                thin_ptr.addr ≠ 0 ∧
                elem_align.isAligned thin_ptr.addr = true ∧
                pointee.inhabited = true⌝ ∗
              ptr_inbounds_alive T thin_ptr (⟨elem_size.bytesNat * count.toNat⟩ : Size).bytes dq ∗
              (ptr_inbounds_alive T thin_ptr (⟨elem_size.bytesNat * count.toNat⟩ : Size).bytes dq -∗
                Φ (.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count)))) (.Ptr ptr_ty)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.ConstructWidePointer ptr_ty) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_constructWidePointer_slice_safe SpawnOblig TermPost tid (Ms := E) self pc.env ptr_ty pointee elem_size elem_align left right hsafe hlay _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %thin_ptr, %count, %dq, %hpure, Hpi, Hwand⟩
  iexists thin_ptr, count, dq; isplitr; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'; isplitr; · ipureintro; rfl
  iframe Hf2 Hp2; iapply Hwand $$ Hpi'

theorem lval_constructWidePointer_vtable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (ptr_ty : PtrType) (traitName : TraitName)
    (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .VTablePointer traitName)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ thin_ptr vtPtr D,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
                rv = .Ptr (ThinPointer.widen vtPtr none) ∧
                (D ⊢ WPi (embedLangStep tid
                    (pc.env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) ptr_ty).run) @>
                  langH T SpawnOblig NoErrPost; E {{ fun () => D }})⌝ ∗
              ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) ptr_ty ∗ D ∗
              (ptr_valid T pc.env (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr))) ptr_ty ∗ D -∗
                Φ (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr ptr_ty)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.ConstructWidePointer ptr_ty) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_constructWidePointer_vtable SpawnOblig TermPost tid (Ms := E) self pc.env ptr_ty traitName left right hmk _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %thin_ptr, %vtPtr, %D, %hpure, #Hpv, HD, Hwand⟩
  iexists thin_ptr, vtPtr, D; isplitr; · ipureintro; exact hpure
  isplitr; · iexact Hpv
  isplitl [HD]; · iexact HD
  iintro ⟨#Hpv', HD'⟩; isplitr; · ipureintro; rfl
  iframe Hf2 Hp2; iapply Hwand; isplitr; · iexact Hpv'
  iexact HD'

theorem lval_constructWidePointer_vtable_raw (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (ptr_ty : PtrType) (traitName : TraitName)
    (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .VTablePointer traitName)
    (hsafe : ptr_ty.safePointee = none)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ thin_ptr vtPtr vt,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
                rv = .Ptr (ThinPointer.widen vtPtr none) ∧
                SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
                vt.trait_name = traitName⌝ ∗
              Φ (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr ptr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.ConstructWidePointer ptr_ty) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_constructWidePointer_vtable_raw SpawnOblig TermPost tid (Ms := E) self pc.env ptr_ty traitName left right hmk hsafe _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %thin_ptr, %vtPtr, %vt, %hpure, HΦ⟩
  iexists thin_ptr, vtPtr, vt; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf2 Hp2 HΦ

theorem lval_constructWidePointer_vtable_safe (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (ptr_ty : PtrType) (pointee : PointeeInfo) (traitName : TraitName)
    (left right : ValueExpr)
    (hsafe : ptr_ty.safePointee = some pointee)
    (hlay : pointee.layout = .TraitObject traitName)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self left
        (fun lv _ =>
          LValWP κ γt γf SpawnOblig NoErrPost tid E F₂ F₃ self right
            (fun rv _ => iprop(∃ thin_ptr vtPtr vt dq,
              ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧
                rv = .Ptr (ThinPointer.widen vtPtr none) ∧
                SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
                vt.trait_name = traitName ∧
                SpecInt.inBounds vt.size.bytes .Signed (Target.ptrSize T) = true ∧
                thin_ptr.addr ≠ 0 ∧
                vt.align.isAligned thin_ptr.addr = true ∧
                pointee.inhabited = true⌝ ∗
              ptr_inbounds_alive T thin_ptr vt.size.bytes dq ∗
              (ptr_inbounds_alive T thin_ptr vt.size.bytes dq -∗
                Φ (.Ptr (ThinPointer.widen thin_ptr (some (.VTablePointer vtPtr)))) (.Ptr ptr_ty)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (.BinOp (.ConstructWidePointer ptr_ty) left right) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_constructWidePointer_vtable_safe SpawnOblig TermPost tid (Ms := E) self pc.env ptr_ty pointee traitName left right hsafe hlay _ _)
  refine lval_wp_step_bin hstep (fun _ _ => .rfl) fun lv lty rv rty => ?_
  iintro ⟨Hf2, Hp2, %thin_ptr, %vtPtr, %vt, %dq, %hpure, Hpi, Hwand⟩
  iexists thin_ptr, vtPtr, vt, dq; isplitr; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'; isplitr; · ipureintro; rfl
  iframe Hf2 Hp2; iapply Hwand $$ Hpi'

theorem lval_getThinPointer (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v ty => iprop(∃ ptr ptr_ty,
          ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty⌝ ∗
          Φ (.Ptr { ptr with metadata := none }) (.Ptr (.Raw .None))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp .GetThinPointer operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_getThinPointer SpawnOblig TermPost tid (Ms := E) self pc.env operand _ _)
  refine lval_wp_step_sub hop fun v ty => ?_
  iintro ⟨Hf', Hp', %ptr, %ptr_ty, %hpure, HΦ⟩
  iexists ptr, ptr_ty; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_getMetadata (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v ty => iprop(∃ ptr ptr_ty count,
          ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
            ptr_ty.metaKind = .ElementCount ∧
            ptr.metadata = some (.ElementCount count) ∧
            (IntType.usizeTy T).canRepresent count = true⌝ ∗
          Φ (.Int count) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp .GetMetadata operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_getMetadata SpawnOblig TermPost tid (Ms := E) self pc.env operand _ _)
  refine lval_wp_step_sub hop fun v ty => ?_
  iintro ⟨Hf', Hp', %ptr, %ptr_ty, %count, %hpure, HΦ⟩
  iexists ptr, ptr_ty, count; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_getMetadata_vtable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v ty => iprop(∃ ptr ptr_ty traitName vtPtr vt,
          ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
            ptr_ty.metaKind = .VTablePointer traitName ∧
            ptr.metadata = some (.VTablePointer vtPtr) ∧
            SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
            (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
            vt.trait_name = traitName⌝ ∗
          (val_valid T pc.env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) -∗
            Φ (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp .GetMetadata operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_getMetadata_vtable SpawnOblig TermPost tid (Ms := E) self pc.env operand _ _)
  refine lval_wp_step_sub hop fun v ty => ?_
  iintro ⟨Hf', Hp', %ptr, %ptr_ty, %traitName, %vtPtr, %vt, %hpure, Hwand⟩
  iexists ptr, ptr_ty, traitName, vtPtr, vt; isplitr; · ipureintro; exact hpure
  iintro #Hvv; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ Hvv

theorem lval_vtableMethodLookup (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (method : TraitMethodName) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v op_ty => iprop(∃ ptr ptr_ty vt fnName fnPtr,
          ⌜v = .Ptr ptr ∧ op_ty = .Ptr ptr_ty ∧
            pc.env.vtableLookup ptr.thin_pointer = .ret vt ∧
            vt.methods.get method = some fnName ∧
            pc.env.fn_ptrs.get fnName = some fnPtr ∧
            SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
            fnPtr.addr ≠ 0⌝ ∗
          (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
            Φ (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.VTableMethodLookup method) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_vtableMethodLookup SpawnOblig TermPost tid (Ms := E) self pc.env method operand _ _)
  refine lval_wp_step_sub hop fun v op_ty => ?_
  iintro ⟨Hf', Hp', %ptr, %ptr_ty, %vt, %fnName, %fnPtr, %hpure, Hwand⟩
  iexists ptr, ptr_ty, vt, fnName, fnPtr; isplitr; · ipureintro; exact hpure
  iintro #Hvv; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ Hvv

theorem lval_vtableMethodLookup_of_vtableFromPtr (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (method : TraitMethodName) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v op_ty => iprop(∃ ptr ptr_ty vt fnName fnPtr,
          ⌜v = .Ptr ptr ∧ op_ty = .Ptr ptr_ty ∧
            (pc.env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt) ∧
            vt.methods.get method = some fnName ∧
            pc.env.fn_ptrs.get fnName = some fnPtr ∧
            SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
            fnPtr.addr ≠ 0⌝ ∗
          (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
            Φ (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.VTableMethodLookup method) operand) Φ := by
  refine lval_vtableMethodLookup κ γt γf SpawnOblig TermPost tid self method operand Φ P ?_
  iintro HP
  ihave H1 := hop $$ HP
  iapply (LValWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %v %op_ty ⟨%ptr, %ptr_ty, %vt, %fnName, %fnPtr, ⟨%hv, %hty, %hfrom, %hmeth, %hfn, %hinb, %hne0⟩, Hwand⟩
  iexists ptr, ptr_ty, vt, fnName, fnPtr
  isplitr [Hwand]
  · ipureintro; exact ⟨hv, hty, vtableLookup_of_vtableFromPtr pc.env ptr.thin_pointer vt hfrom, hmeth, hfn, hinb, hne0⟩
  iexact Hwand

/-! ### Layout Queries (`ComputeSize`, `ComputeAlign`) -/

theorem lval_computeSize_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (ty : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ sz al,
          ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
          Φ (.Int sz.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.ComputeSize ty) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_computeSize_sized SpawnOblig TermPost tid (Ms := E) self pc.env ty operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %sz, %al, %hpure, HΦ⟩
  iexists sz, al; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeAlign_sized (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (ty : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ sz al,
          ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
          Φ (.Int al.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.ComputeAlign ty) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_computeAlign_sized SpawnOblig TermPost tid (Ms := E) self pc.env ty operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %sz, %al, %hpure, HΦ⟩
  iexists sz, al; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeSize_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (elem_ty : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ count elem_size elem_align,
          ⌜v = .Int count ∧ 0 ≤ count ∧
            elem_ty.layout T = .ret (.Sized elem_size elem_align)⌝ ∗
          Φ (.Int (elem_size.bytes * count)) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.ComputeSize (.Slice elem_ty)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_computeSize_slice SpawnOblig TermPost tid (Ms := E) self pc.env elem_ty operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %count, %elem_size, %elem_align, %hpure, HΦ⟩
  iexists count, elem_size, elem_align; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeAlign_slice (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (elem_ty : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ count elem_size elem_align,
          ⌜v = .Int count ∧ 0 ≤ count ∧
            elem_ty.layout T = .ret (.Sized elem_size elem_align)⌝ ∗
          Φ (.Int elem_align.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.ComputeAlign (.Slice elem_ty)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_unOp_computeAlign_slice SpawnOblig TermPost tid (Ms := E) self pc.env elem_ty operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %count, %elem_size, %elem_align, %hpure, HΦ⟩
  iexists count, elem_size, elem_align; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeSize_traitObject (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (traitName : TraitName) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ vtPtr vt,
          ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
            pc.env.vtableLookup vtPtr = .ret vt⌝ ∗
          Φ (.Int vt.size.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.ComputeSize (.TraitObject traitName)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_computeSize_traitObject SpawnOblig TermPost tid (Ms := E) self pc.env traitName operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %vtPtr, %vt, %hpure, HΦ⟩
  iexists vtPtr, vt; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeAlign_traitObject (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (traitName : TraitName) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ vtPtr vt,
          ⌜v = .Ptr (ThinPointer.widen vtPtr none) ∧
            pc.env.vtableLookup vtPtr = .ret vt⌝ ∗
          Φ (.Int vt.align.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.ComputeAlign (.TraitObject traitName)) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_computeAlign_traitObject SpawnOblig TermPost tid (Ms := E) self pc.env traitName operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %vtPtr, %vt, %hpure, HΦ⟩
  iexists vtPtr, vt; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeSize_dstTuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (sizedFields : SpecList (Offset × Ty))
    (head : TupleHeadLayout) (unsizedTy : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ metaVal tailLay tailSize tailAlign,
          ⌜unsizedTy.metaKind.decodeValue v = .ret (some metaVal) ∧
            unsizedTy.layout T = .ret tailLay ∧
            tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign)⌝ ∗
          Φ (.Int (head.fullSizeAndAlign tailSize tailAlign).1.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.ComputeSize (.Tuple sizedFields head (some unsizedTy))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_computeSize_dstTuple SpawnOblig TermPost tid (Ms := E) self pc.env sizedFields head unsizedTy operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %metaVal, %tailLay, %tailSize, %tailAlign, %hpure, HΦ⟩
  iexists metaVal, tailLay, tailSize, tailAlign; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_computeAlign_dstTuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (sizedFields : SpecList (Offset × Ty))
    (head : TupleHeadLayout) (unsizedTy : Ty) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hop : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self operand
        (fun v _ => iprop(∃ metaVal tailLay tailSize tailAlign,
          ⌜unsizedTy.metaKind.decodeValue v = .ret (some metaVal) ∧
            unsizedTy.layout T = .ret tailLay ∧
            tailLay.computeSizeAndAlign (some metaVal) pc.env.vtableLookup = .ret (tailSize, tailAlign)⌝ ∗
          Φ (.Int (head.fullSizeAndAlign tailSize tailAlign).2.bytes) (.Int (IntType.usizeTy T))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.UnOp (.ComputeAlign (.Tuple sizedFields head (some unsizedTy))) operand) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_computeAlign_dstTuple SpawnOblig TermPost tid (Ms := E) self pc.env sizedFields head unsizedTy operand _ _)
  refine lval_wp_step_sub hop fun v _ => ?_
  iintro ⟨Hf', Hp', %metaVal, %tailLay, %tailSize, %tailAlign, %hpure, HΦ⟩
  iexists metaVal, tailLay, tailSize, tailAlign; isplitr; · ipureintro; exact hpure
  isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

end OperatorsAndCasts

/-! ## Section 3: Aggregates & `GetDiscriminant` -/

section AggregatesAndDiscriminant

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Tuple, struct, and lowered array/repeat aggregate evaluation via `LValListWP`. -/
theorem lval_tuple (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (exprs : List ValueExpr) (ty : Ty)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hvals : P ⊢@{IProp GF}
      LValListWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self exprs
        (fun vals => Φ (.Tuple vals) ty)) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Tuple exprs ty) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_tuple SpawnOblig TermPost tid (Ms := E) self pc.env exprs ty _ _)
  · iintro ⟨HP', Hf, Hp⟩
    have hvals' := hvals; unfold LValListWP at hvals'
    ihave H1 := hvals' $$ HP' Hf Hp; iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', HΦ⟩; rcases res with ⟨vals, th1⟩; dsimp only at hth; subst hth
    isplitr; · ipureintro; rfl
    iframe Hf' Hp' HΦ

theorem lval_variant (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hdata : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self data
        (fun v _ => Φ (.Variant discriminant v) enum_ty)) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.Variant discriminant data enum_ty) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_variant SpawnOblig TermPost tid (Ms := E) self pc.env discriminant data enum_ty _ _)
  refine lval_wp_step_sub hdata fun v _ => ?_
  iintro ⟨Hf', Hp', HΦ⟩; isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_union (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (hwide : Target.WidePtrWf T)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (field : Int) (expr : ValueExpr)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (offset : Offset) (expr_ty : Ty)
    (hwf : (Ty.Union fields chunks size align).Wf T pc.env.prog)
    (hge : 0 ≤ field)
    (hfget : fields[field.toNat]? = some (offset, expr_ty))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hexpr : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self expr
        (fun v _ => iprop(
          val_valid T pc.env v expr_ty ∗
          (∀ (enc data1 : List ByteVal),
            ⌜expr_ty.encode T v = .ret enc ∧
              data1 = (List.replicate size.bytesNat .Uninit).take offset.bytesNat ++ enc ++
                (List.replicate size.bytesNat .Uninit).drop (offset.bytesNat + enc.length)⌝ -∗
            (let chunkData := chunks.map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat
             iprop(val_valid T pc.env (.Union chunkData) (.Union fields chunks size align) -∗
               Φ (.Union chunkData) (.Union fields chunks size align))))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.Union field expr (.Union fields chunks size align)) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_union hwide SpawnOblig TermPost tid (Ms := E) self pc.env field expr
    fields chunks size align offset expr_ty hwf hge hfget _ _)
  refine lval_wp_step_sub hexpr fun v _ => ?_
  iintro ⟨Hf', Hp', Hv, Hwand⟩
  isplitl [Hv]; · iexact Hv
  iintro %enc %data1 %hpure Hval_u
  isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ %enc %data1 %hpure Hval_u

theorem lval_union_maybeUninit (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (hwide : Target.WidePtrWf T)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (field : Int) (expr : ValueExpr)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (expr_ty : Ty) (fal : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T pc.env.prog)
    (hge : 0 ≤ field)
    (hfget : fields[field.toNat]? = some (Size.ZERO, expr_ty))
    (hflay : expr_ty.layout? T = some (.Sized size fal))
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hexpr : P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self expr
        (fun v _ => iprop(
          val_valid T pc.env v expr_ty ∗
          (∀ enc : List ByteVal,
            ⌜expr_ty.encode T v = .ret enc⌝ -∗
            val_valid T pc.env (.Union [enc]) (.Union fields [(Size.ZERO, size)] size align) -∗
            Φ (.Union [enc]) (.Union fields [(Size.ZERO, size)] size align))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.Union field expr (.Union fields [(Size.ZERO, size)] size align)) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_union_maybeUninit hwide SpawnOblig TermPost tid (Ms := E) self pc.env field expr
    fields size align expr_ty fal hwf hge hfget hflay _ _)
  refine lval_wp_step_sub hexpr fun v _ => ?_
  iintro ⟨Hf', Hp', Hv, Hwand⟩
  isplitl [Hv]; · iexact Hv
  iintro %enc %henc Hval_u
  isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ %enc %henc Hval_u

theorem lval_getDiscriminant_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p ty => iprop(∃ variants discr_ty disc size align dq d data,
          ⌜ty = .Enum variants discr_ty disc size align ∧
            ty.Wf T pc.env.prog ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_pts T pc.env p dq (.Variant d data) ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p dq (.Variant d data) ty -∗ Φ (.Int d) (.Int discr_ty))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.GetDiscriminant placeExpr) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_getDiscriminant_live SpawnOblig TermPost tid self pc.env placeExpr _ _)
  refine lval_place_step_sub hplace fun p ty => ?_
  iintro ⟨Hf', Hp', %vs, %dt, %disc, %sz, %al, %dq, %d, %data, %hpure, Hlive, Hinb, Hwand⟩
  iexists vs, dt, disc, sz, al, dq, d, data; isplitr; · ipureintro; exact hpure
  isplitl [Hlive]; · iexact Hlive
  isplitl [Hinb]; · iexact Hinb
  iintro Hlive'; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ Hlive'

end AggregatesAndDiscriminant

/-! ## Section 4: `Load` (`live_place_pts`) & `AddrOf` (`&raw`, Safe, `&mut`, Existing `&`, Subborrow `&`) -/

section LoadAndAddrOf

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

theorem lval_load_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p ty => iprop(∃ dq v D,
          ⌜ty.Wf T pc.env.prog ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          live_place_pts T pc.env p dq v ty ∗ D ∗
          (live_place_pts T pc.env p dq v ty ∗ D -∗ Φ v ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source _ _)
  refine lval_place_step_sub hplace fun p ty => ?_
  iintro ⟨Hf', Hp', %dq, %v, %D, %hpure, Hlive, HD, Hwand⟩
  iexists dq, v, D; isplitr; · ipureintro; exact hpure
  isplitl [Hlive]; · iexact Hlive
  isplitl [HD]; · iexact HD
  iintro ⟨Hlive', HD'⟩; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand; iframe Hlive' HD'

theorem lval_load_noSafePtrs_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self source
        (fun p ty => iprop(∃ dq v,
          ⌜ty.Wf T pc.env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
          live_place_pts T pc.env p dq v ty ∗
          (live_place_pts T pc.env p dq v ty -∗ Φ v ty)))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_load_noSafePtrs_live SpawnOblig TermPost tid self pc.env source _ _)
  refine lval_place_step_sub hplace fun p ty => ?_
  iintro ⟨Hf', Hp', %dq, %v, %hpure, Hlive, Hwand⟩
  iexists dq, v; isplitr; · ipureintro; exact hpure
  isplitl [Hlive]; · iexact Hlive
  iintro Hlive'; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ Hlive'

theorem lval_load_local_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ba : Int) (ty : Ty) (sz : Size) (al : Align)
    (dq : DFrac) (v : MrValue) (D : IProp GF)
    (hcur : self.curFrame = .ret frame)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }}) :
    localPlace T frame x id ba ty sz al -∗
    live_place_pts T pc.env (stackPlace id ba) dq v ty -∗
    D -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self (.Load (.Local ⟨mkName x⟩))
      (fun mv mty => iprop(⌜mv = v ∧ mty = ty⌝ ∗
        live_place_pts T pc.env (stackPlace id ba) dq v ty ∗ D)) := by
  unfold localPlace LValWP
  iintro ⟨⟨%hfty, %hget⟩, _⟩ Hlive HD Hframe Hpool
  have hp_eq : (⟨ThinPointer.widen ⟨ba, some (id, ())⟩ none, true⟩ : MrPlace) = stackPlace id ba := rfl
  rw [← hp_eq]
  ihave Hwp := iwp_evalValue_load_local_live SpawnOblig TermPost tid self pc.env frame ⟨mkName x⟩
    ty { addr := ba, provenance := some (id, ()) } dq v D hcur hfty hget hwf hDeref $$ [Hlive HD]
  · iframe Hlive HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hlive', HD'⟩
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hlive' HD'

theorem lval_load_local_noSafePtrs_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ba : Int) (ty : Ty) (sz : Size) (al : Align)
    (dq : DFrac) (v : MrValue)
    (hcur : self.curFrame = .ret frame)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) :
    localPlace T frame x id ba ty sz al -∗
    live_place_pts T pc.env (stackPlace id ba) dq v ty -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F self (.Load (.Local ⟨mkName x⟩))
      (fun mv mty => iprop(⌜mv = v ∧ mty = ty⌝ ∗
        live_place_pts T pc.env (stackPlace id ba) dq v ty)) := by
  unfold localPlace LValWP
  iintro ⟨⟨%hfty, %hget⟩, _⟩ Hlive Hframe Hpool
  have hp_eq : (⟨ThinPointer.widen ⟨ba, some (id, ())⟩ none, true⟩ : MrPlace) = stackPlace id ba := rfl
  rw [← hp_eq]
  ihave Hwp := iwp_evalValue_load_local_noSafePtrs_live SpawnOblig TermPost tid self pc.env frame ⟨mkName x⟩
    ty { addr := ba, provenance := some (id, ()) } dq v hcur hfty hget hwf hno $$ Hlive
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hlive'⟩
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexact Hlive'

/-! ### `AddrOf` Rules (`&raw`, Safe, `&mut`, Existing `&`, Subborrow `&`) -/

private theorem list_ne_nil_append_singleton {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ init x, l = init ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨init, x, heq⟩ := list_ne_nil_append_singleton (b :: rest) (by simp)
    exact ⟨a :: init, x, by simp [heq]⟩

theorem thread_stack_ne_nil_of_curFrame {M : Type} [Memory M]
    {th : Thread M} {frame : StackFrame M} (hcur : th.curFrame = .ret frame) :
    th.stack ≠ [] := by
  intro he
  unfold Thread.curFrame at hcur
  rw [he] at hcur
  cases hcur

theorem lval_addrOf_raw (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (mk : PointerMetaKind)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p _ => iprop(
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match mk, p.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False)⌝ ∗
          Φ (.Ptr p.ptr) (.Ptr (.Raw mk))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.AddrOf target (.Raw mk)) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_addrOf SpawnOblig TermPost tid (Ms := E) self pc.env target (.Raw mk) _ _)
  refine lval_place_step_sub hplace fun p _ => ?_
  iintro ⟨Hf', Hp', ⟨%hne, %hinb, %hmeta⟩, HΦ⟩
  obtain ⟨init, frame, hstack⟩ := list_ne_nil_append_singleton self.stack hne
  iexists init, frame, emp
  isplitr; · ipureintro; exact ⟨hstack, iwp_checkPtrDerefLang_nonSafe SpawnOblig NoErrPost tid (Ms := E) pc.env p.ptr (.Raw mk) rfl⟩
  isplitr
  · unfold ptr_valid PtrType.metaKind PtrType.safePointee
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; exact hmeta
    itrivial
  isplitr; · itrivial
  iintro _; isplitr; · ipureintro; rfl
  iframe Hf' Hp' HΦ

theorem lval_addrOf_safe_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pt : PtrType) (pointee : PointeeInfo)
    (hsafe : pt.safePointee = some pointee)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p _ => iprop(∃ pSize dq,
          ⌜self.stack ≠ [] ∧ pc.env.computeSize pointee.layout p.ptr.metadata = .ret pSize⌝ ∗
          ptr_valid T pc.env p.ptr pt ∗
          ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq ∗
          (ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq -∗ Φ (.Ptr p.ptr) (.Ptr pt))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.AddrOf target pt) Φ := by
  refine lval_intro ?_
  iapply (iwp_evalValue_addrOf SpawnOblig TermPost tid (Ms := E) self pc.env target pt _ _)
  refine lval_place_step_sub hplace fun p _ => ?_
  iintro ⟨Hf', Hp', %pSize, %dq, ⟨%hne, %hpsz⟩, #Hpv, Hpi, Hwand⟩
  obtain ⟨init, frame, hstack⟩ := list_ne_nil_append_singleton self.stack hne
  iexists init, frame, (ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq)
  isplitr; · ipureintro; exact ⟨hstack, iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := E) pc.env p.ptr pt pointee pSize dq hsafe hpsz⟩
  isplitr; · iexact Hpv
  isplitl [Hpi]; · iexact Hpi
  iintro ⟨_, Hpi'⟩; isplitr; · ipureintro; rfl
  iframe Hf' Hp'; iapply Hwand $$ Hpi'

theorem lval_addrOf_safe (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pt : PtrType) (pointee : PointeeInfo)
    (hsafe : pt.safePointee = some pointee)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p _ => iprop(∃ pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pt.metaKind, p.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq ∗
          (ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq -∗ Φ (.Ptr p.ptr) (.Ptr pt))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.AddrOf target pt) Φ := by
  refine lval_addrOf_safe_valid κ γt γf SpawnOblig TermPost tid self target pt pointee hsafe Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p %_ ⟨%pSize, %pAlign, %dq,
    ⟨%hne, %hinb, %hmeta, %hpsz, %hpal, %hsz_inb, %hnz, %hal_ok, %hinh⟩, Hpi, Hwand⟩
  iexists pSize, dq
  isplitr [Hpi Hwand]; · ipureintro; exact ⟨hne, hpsz⟩
  isplitr [Hpi Hwand]
  · unfold ptr_valid
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; exact hmeta
    rw [hsafe]
    iexists pSize, pAlign
    ipureintro; exact ⟨hpsz, hpal, hsz_inb, hnz, hal_ok, hinh⟩
  iframe Hpi Hwand

theorem lval_addrOf_mut_borrow_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo) (L : List Loan)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜ℓ ∉ L ∧ setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_safe κ γt γf SpawnOblig TermPost tid self target (.Ref .Mutable pointee) pointee rfl Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_lupd_r κ γt γf SpawnOblig NoErrPost tid) $$ H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub, %pSize, %pAlign, %dq,
    %hpure, #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  ihave Hreorg := reorg_createMutBorrow_cofinite κ γt γf (E := E) (F := F₂) L $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [Hpi Hwand] Hreorg
  iintro ⟨%ℓ, %v_loan, %hmeta, #Haddr, Hown', Htok⟩
  iexists pSize, pAlign, dq
  isplitr [Hown' Htok Hpi Hwand]; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hwand $$ %ℓ %v_loan %hmeta Haddr Hown' Htok Hpi'

theorem lval_addrOf_mut_borrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub v_sub pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub v_sub ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ (ℓ : Loan) (v_loan : LLBCVal),
            ⌜setHole v_loc hole (.loanMut ℓ) = some v_loan⌝ -∗
            (ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loan -∗
            loanMutAppTok κ γt ℓ t_sub v_sub -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Mutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Mutable pointee)) Φ := by
  refine lval_addrOf_mut_borrow_cofinite κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %v_sub, %pSize, %pAlign, %dq,
    %hpure, #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  iexists id, pty, v_loc, ba, sz₀, al₀, hole, t_sub, v_sub, pSize, pAlign, dq
  isplitr [Hown Hpi Hwand]; · ipureintro; exact hpure
  isplitr [Hown Hpi Hwand]; · iexact Hinfo
  isplitr [Hown Hpi Hwand]; · iexact Hhole
  iframe Hown Hpi
  iintro %ℓ %v_loan ⟨_, %hset⟩ Haddr Hown' Htok Hpi'
  iapply Hwand $$ %ℓ %v_loan %hset Haddr Hown' Htok Hpi'

theorem lval_addrOf_shr_existing (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_sub ℓ snap pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          alloc_info (T := T) id .Stack ba sz₀ al₀ ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) (stackPlace id ba) v_loc hole t_sub p_sub (.loanShr ℓ snap) ∗
          locOwn (GF := GF) γf (.alloc id) pty v_loc ∗
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          ((ℓ ↦addr p_sub) -∗
            locOwn (GF := GF) γf (.alloc id) pty v_loc -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_safe κ γt γf SpawnOblig TermPost tid self target (.Ref .Immutable pointee) pointee rfl Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_lupd_r κ γt γf SpawnOblig NoErrPost tid) $$ H1
  iintro %p_sub %_ ⟨%id, %pty, %v_loc, %ba, %sz₀, %al₀, %hole, %t_sub, %ℓ, %snap, %pSize, %pAlign, %dq,
    %hpure, #Hinfo, #Hhole, Hown, Hpi, Hwand⟩
  ihave Hreorg := reorg_loanShr_addr κ γt γf (E := E) (F := F₂) $$ Hinfo Hhole Hown
  iapply (LUpd_mono κ γt γf) $$ [Hpi Hwand] Hreorg
  iintro ⟨Hown', #Haddr⟩
  iexists pSize, pAlign, dq
  isplitr [Hown' Hpi Hwand]; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hwand $$ Haddr Hown' Hpi'

theorem lval_addrOf_shr_subborrow_cofinite (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo) (L : List Loan)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ q ℓ p_root pty v_root hole t_sub v_sub pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          (ℓ ↦addr p_root) ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) p_root v_root hole t_sub p_sub v_sub ∗
          loanShrTok κ γt q ℓ pty v_root ∗
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ ℓ' : Loan, ⌜ℓ' ∉ L⌝ -∗
            (ℓ' ↦addr p_sub) -∗
            loanShrAppTok κ γt q ℓ' t_sub v_sub -∗
            (loanShrAppTok κ γt q ℓ' t_sub v_sub -∗ loanShrTok κ γt q ℓ pty v_root) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_safe κ γt γf SpawnOblig TermPost tid self target (.Ref .Immutable pointee) pointee rfl Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_lupd_r κ γt γf SpawnOblig NoErrPost tid) $$ H1
  iintro %p_sub %_ ⟨%q, %ℓ, %p_root, %pty, %v_root, %hole, %t_sub, %v_sub, %pSize, %pAlign, %dq,
    %hpure, #Hroot, #Hhole, Htok, Hpi, Hwand⟩
  rw [loanShrTok_eq_app]
  ihave Hreorg := reorg_subborrow_shr_cofinite κ γt γf (E := E) (F := F₂) L $$ Hroot Hhole Htok
  iapply (LUpd_mono κ γt γf) $$ [Hpi Hwand] Hreorg
  iintro ⟨%ℓ', %hnot, #Hsub, HsubTok, Hclose⟩
  iexists pSize, pAlign, dq
  isplitr [HsubTok Hclose Hpi Hwand]; · ipureintro; exact hpure
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  iapply Hwand $$ %ℓ' %hnot Hsub HsubTok Hclose Hpi'

theorem lval_addrOf_shr_subborrow (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pointee : PointeeInfo)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self target
        (fun p_sub _ => iprop(∃ q ℓ p_root pty v_root hole t_sub v_sub pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pointee.layout.metaKind, p_sub.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p_sub.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p_sub.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p_sub.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p_sub.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          (ℓ ↦addr p_root) ∗
          HasHolePlace κ (TyApp.ofPoly κ pty) p_root v_root hole t_sub p_sub v_sub ∗
          loanShrTok κ γt q ℓ pty v_root ∗
          ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq ∗
          (∀ ℓ' : Loan,
            (ℓ' ↦addr p_sub) -∗
            loanShrAppTok κ γt q ℓ' t_sub v_sub -∗
            (loanShrAppTok κ γt q ℓ' t_sub v_sub -∗ loanShrTok κ γt q ℓ pty v_root) -∗
            ptr_inbounds_alive T p_sub.ptr.thin_pointer pSize.bytes dq -∗
            Φ (.Ptr p_sub.ptr) (.Ptr (.Ref .Immutable pointee)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self
        (.AddrOf target (.Ref .Immutable pointee)) Φ := by
  refine lval_addrOf_shr_subborrow_cofinite κ γt γf SpawnOblig TermPost tid self target pointee [] Φ P ?_
  iintro HP
  ihave H1 := hplace $$ HP
  iapply (LPlaceWP_wand κ γt γf SpawnOblig NoErrPost tid) $$ [] H1
  iintro %p_sub %_ ⟨%q, %ℓ, %p_root, %pty, %v_root, %hole, %t_sub, %v_sub, %pSize, %pAlign, %dq,
    %hpure, #Hroot, #Hhole, Htok, Hpi, Hwand⟩
  iexists q, ℓ, p_root, pty, v_root, hole, t_sub, v_sub, pSize, pAlign, dq
  isplitr [Htok Hpi Hwand]; · ipureintro; exact hpure
  isplitr [Htok Hpi Hwand]; · iexact Hroot
  isplitr [Htok Hpi Hwand]; · iexact Hhole
  iframe Htok Hpi
  iintro %ℓ' _ Hsub HsubTok Hclose Hpi'
  iapply Hwand $$ %ℓ' Hsub HsubTok Hclose Hpi'

end LoadAndAddrOf

end LLBC
