/-
  Layer-2 High-Level Resourceful Refinement Interface (`Aeneas.HiRel.HiTyRelDefs`).

  Defines the frozen Wave-0 Layer-2 contract over untouched Layer-3 `SemCtx.empty`:
  - Section 1: `HiTyRel`, `HiTyRel.ownHiPlace`, `HiTyRel.shrHiPlace`, `shrHiPlace_fractional`,
      and basic Layer 2+3 structural corollaries (`hi_share_hiPlace`, `hi_unshare_hiPlace`,
      `hi_load_val_hiPlace`, `hi_store_val_hiPlace`, `ownHiPlace_wf`, `shrHiPlace_wf`).
  - Section 2: Marker typeclasses `HiCopy`, `HiPureDrop`, `HiSend`, `HiSync` (including
      `HiSync.shrHiPlace_split_timeless`), and `HiAgree`, with derived instances and transport
      lemmas.
  - Section 3: `HiTraitClauseSpec` and `HiInstCtx` with `HiInstCtx.toInstCtx : InstCtx T GF pc SemCtx.empty`,
      projection `@[simp]` lemmas, and `MonoEnv`/`ResolvedTy` well-formedness bridges.
-/
import Proofs.LLBC.InstCtx
import Proofs.LLBC.ValOwn
import Proofs.LLBC.ValSendSync
import Proofs.LLBC.CallCoreWP
import Proofs.MiniRust.Iris.ITreeBase
import Proofs.MiniRust.Iris.LangWP

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

/-! ## Section 1: Layer-2 `HiTyRel`, `ownHiPlace`, `shrHiPlace`, & Fractionality -/

section HiTyRelDefs

/-- Layer-2 Resourceful Refinement Interpretation linking `HiTy : Type 0` to `LLBCVal` &
    `MrValue` on top of Layer-3 structural `SemTyInterp` (`SemCtx.empty`, plus `ValOwnDst`
    for `[T]`).
    - `ownRel` and `hiOwnVal` are linear (persistent & timeless for `[HiCopy H]`).
    - `shrRel` is genuinely `Fractional` in `q : Qp` via explicit witness `w : ShrWit`.
    - `hiDerefTok` carves out a `Timeless` pointer-dereferenceability token from `hiOwnVal`
      so non-cancelling interior-mutable wrappers (`SpinMutex<T>`) can discharge
      `checkValueDerefLang` outside their lock invariant.
    - `deinitPlace` defaults to `live_place_pts_uninit` for sized types and can be overridden
      to `live_typed_slice_pts_uninit` for unsized `[T]` under `Box<[T]>`. -/
structure HiTyRel (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) where
  HiTy : Type
  ShrWit : Type := Unit
  inh : Inhabited HiTy
  semInterp : SemTyInterp T GF pc
  zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0
  /-- Linear, place-independent Layer-2 owned refinement (`γt → a → v → IProp GF`). -/
  ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF
  /-- Linear, place-independent decoded `MrValue` ownership for `Move`/`Assign`/`Call`/`Return`. -/
  hiOwnVal : LLBCThreadId → HiTy → MrValue → IProp GF
  /-- Fractional, place-independent Layer-2 shared refinement indexed by `w : ShrWit`. -/
  shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF
  ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
    ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧ v.hasNoOuterAdt = true⌝
  shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
    ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝
  /-- Genuine fractionality of `shrRel` at fixed `(a, w, u)`. -/
  shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u)
  hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset
  hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN
  /-- 0-step combined Layer 2+3 sharing (`&T` creation; `↑syncN ⊆ E` allows `SpinMutex<T>.hi_share`
      to open `libSyncN .@ γ_mtx` and check `hiDerefTok` + `pcellFrag` back in). -/
  hi_share : ∀ γt p a v E F,
    ↑syncN ⊆ E →
    ownRel γt a v ∗ semInterp.ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : ShrWit) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        shrRel γt 1 a w u ∗ semInterp.shrPlace γt 1 p u ∗ NaPool γt F
  /-- 0-step combined Layer 2+3 unsharing (`&T` expiration, restoring the exact `a : HiTy`). -/
  hi_unshare : ∀ γt p a w u E F,
    hiUnshareMask a w u ⊆ E →
    shrRel γt 1 a w u ∗ semInterp.shrPlace γt 1 p u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        ownRel γt a v' ∗ semInterp.ownPlace γt p v' ∗ NaPool γt F
  /-- Typed `decode` extraction from `p` for `Move` / `ByValue` arg / `Return`. -/
  hi_load_val : ∀ γt p a v,
    semInterp.resolvedTy.pointee.layout.isSized = true →
    ownRel γt a v ∗ semInterp.ownPlace γt p v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv semInterp.resolvedTy.ty ∗
        hiOwnVal γt a mv
  /-- `Timeless` pointer-dereferenceability token (`alloc_alive` / `ptr_inbounds_alive`) carved
      out of `hiOwnVal`. -/
  hiDerefTok : MrValue → IProp GF
  hiDerefTok_timeless : ∀ mv, Timeless (PROP := IProp GF) (hiDerefTok mv)
  hiOwnVal_acc_deref : ∀ γt a mv,
    hiOwnVal γt a mv ⊢@{IProp GF} hiDerefTok mv ∗ (hiDerefTok mv -∗ hiOwnVal γt a mv)
  hi_check_deref : ∀ [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    SpawnOblig (Ms : CoPset) tid mv,
    hiDerefTok mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => hiDerefTok mv }}
  /-- Typed `encode` materialization at `p'`. -/
  hi_store_val : ∀ γt p' a mv E,
    semInterp.resolvedTy.pointee.layout.isSized = true →
    ↑syncN ⊆ E →
    live_place_pts T pc.env p' (.own 1) mv semInterp.resolvedTy.ty ∗
      hiOwnVal γt a mv ⊢@{IProp GF}
      |={E}=> ∃ v', ownRel γt a v' ∗ semInterp.ownPlace γt p' v'
  /-- High-level destructor model executed by `<Ty as Destruct>::drop_glue`. -/
  dropItree : HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := fun _ => pure ()
  /-- Deinitialized place ownership returned by `drop_glue` (`live_place_pts_uninit` for
      sized types; `live_typed_slice_pts_uninit` for `[T]` under `Box<[T]>`). -/
  deinitPlace : MrPlace → IProp GF :=
    fun p => live_place_pts_uninit T pc.env p (.own 1) semInterp.resolvedTy.ty

attribute [instance] HiTyRel.inh HiTyRel.hiDerefTok_timeless

namespace HiTyRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Combined Layer 2+3 owned place ownership (`ownRel ∗ semInterp.ownPlace`). -/
def ownHiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) : IProp GF :=
  iprop(H.ownRel γt a v ∗ H.semInterp.ownPlace γt p v)

/-- Combined Layer 2+3 fractional shared place ownership (`shrRel ∗ semInterp.shrPlace`). -/
def shrHiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) : IProp GF :=
  iprop(H.shrRel γt q a w u ∗ H.semInterp.shrPlace γt q p u)

instance instFractionalShrRel (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => H.shrRel γt q a w u) :=
  H.shrRel_fractional γt a w u

instance instAsFractionalShrRel {ioΦ ioq} (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    AsFractional (PROP := IProp GF) (H.shrRel γt q a w u) ioΦ
      (fun r => H.shrRel γt r a w u) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := H.shrRel_fractional γt a w u

instance shrHiPlace_fractional (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => H.shrHiPlace γt q p a w u) := by
  letI := H.shrRel_fractional γt a w u
  letI := H.semInterp.shrPlace_fractional γt p u
  change Fractional (PROP := IProp GF) (fun q => iprop(H.shrRel γt q a w u ∗ H.semInterp.shrPlace γt q p u))
  infer_instance

instance instAsFractionalShrHiPlace {ioΦ ioq} (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    AsFractional (PROP := IProp GF) (H.shrHiPlace γt q p a w u) ioΦ
      (fun r => H.shrHiPlace γt r p a w u) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := H.shrHiPlace_fractional γt p a w u

theorem shareSteps_eq_zero (H : HiTyRel T GF Eff pc) (v : LLBCVal) :
    H.semInterp.shareSteps v = 0 :=
  (H.zeroShareSteps v).1

theorem unshareSteps_eq_zero (H : HiTyRel T GF Eff pc) (v : LLBCVal) :
    H.semInterp.unshareSteps v = 0 :=
  (H.zeroShareSteps v).2

theorem shrRel_split (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt (q₁ + q₂) a w u ⊣⊢@{IProp GF}
      H.shrRel γt q₁ a w u ∗ H.shrRel γt q₂ a w u :=
  (H.shrRel_fractional γt a w u).fractional q₁ q₂

theorem shrRel_half (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt q a w u ⊣⊢@{IProp GF}
      H.shrRel γt q.half a w u ∗ H.shrRel γt q.half a w u := by
  have h := H.shrRel_split γt q.half q.half a w u
  rw [Qp.half_add_half] at h
  exact h

theorem shrHiPlace_split (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt (q₁ + q₂) p a w u ⊣⊢@{IProp GF}
      H.shrHiPlace γt q₁ p a w u ∗ H.shrHiPlace γt q₂ p a w u :=
  (H.shrHiPlace_fractional γt p a w u).fractional q₁ q₂

theorem shrHiPlace_half (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q p a w u ⊣⊢@{IProp GF}
      H.shrHiPlace γt q.half p a w u ∗ H.shrHiPlace γt q.half p a w u := by
  have h := H.shrHiPlace_split γt q.half q.half p a w u
  rw [Qp.half_add_half] at h
  exact h

theorem ownRel_isUnshared (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜v.isUnshared = true⌝ := by
  iintro Hown
  icases H.ownRel_wf γt a v $$ Hown with %hwf
  ipureintro; exact hwf.1

theorem ownRel_hasNoLoans (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜v.hasNoLoans = true⌝ := by
  iintro Hown
  icases H.ownRel_wf γt a v $$ Hown with %hwf
  ipureintro; exact hwf.2.1

theorem ownRel_hasNoBot (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜v.hasNoBot = true⌝ := by
  iintro Hown
  icases H.ownRel_wf γt a v $$ Hown with %hwf
  ipureintro; exact hwf.2.2.1

theorem ownRel_hasNoOuterAdt (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜v.hasNoOuterAdt = true⌝ := by
  iintro Hown
  icases H.ownRel_wf γt a v $$ Hown with %hwf
  ipureintro; exact hwf.2.2.2

theorem ownRel_hasOuterLoan_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜v.hasOuterLoan = false⌝ := by
  iintro Hown
  icases H.ownRel_hasNoLoans γt a v $$ Hown with %hloans
  ipureintro; exact LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hloans

theorem shrRel_hasNoLoans (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt q a w u ⊢@{IProp GF} ⌜u.hasNoLoans = true⌝ := by
  iintro Hshr
  icases H.shrRel_wf γt q a w u $$ Hshr with %hwf
  ipureintro; exact hwf.1

theorem shrRel_hasNoBot (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt q a w u ⊢@{IProp GF} ⌜u.hasNoBot = true⌝ := by
  iintro Hshr
  icases H.shrRel_wf γt q a w u $$ Hshr with %hwf
  ipureintro; exact hwf.2.1

theorem shrRel_hasNoOuterAdt (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt q a w u ⊢@{IProp GF} ⌜u.hasNoOuterAdt = true⌝ := by
  iintro Hshr
  icases H.shrRel_wf γt q a w u $$ Hshr with %hwf
  ipureintro; exact hwf.2.2

theorem shrRel_hasOuterLoan_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt q a w u ⊢@{IProp GF} ⌜u.hasOuterLoan = false⌝ := by
  iintro Hshr
  icases H.shrRel_hasNoLoans γt q a w u $$ Hshr with %hloans
  ipureintro; exact LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hloans

theorem ownHiPlace_wf (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧ v.hasNoOuterAdt = true⌝ := by
  unfold ownHiPlace
  iintro ⟨Hown, _⟩
  iapply H.ownRel_wf γt a v $$ Hown

theorem shrHiPlace_wf (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q p a w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝ := by
  unfold shrHiPlace
  iintro ⟨Hshr, _⟩
  iapply H.shrRel_wf γt q a w u $$ Hshr

theorem ownHiPlace_bot_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) :
    H.ownHiPlace γt p a .bot ⊢@{IProp GF} False := by
  iintro Hown
  icases H.ownHiPlace_wf γt p a .bot $$ Hown with %hwf
  simp at hwf

theorem ownHiPlace_loanMut_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (ℓ : Loan) :
    H.ownHiPlace γt p a (.loanMut ℓ) ⊢@{IProp GF} False := by
  iintro Hown
  icases H.ownHiPlace_wf γt p a (.loanMut ℓ) $$ Hown with %hwf
  simp at hwf

theorem ownHiPlace_loanShr_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (ℓ : Loan) (snap : LLBCVal) :
    H.ownHiPlace γt p a (.loanShr ℓ snap) ⊢@{IProp GF} False := by
  iintro Hown
  icases H.ownHiPlace_wf γt p a (.loanShr ℓ snap) $$ Hown with %hwf
  simp at hwf

theorem hi_share_hiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) (E F : CoPset) (hsub : ↑syncN ⊆ E) :
    H.ownHiPlace γt p a v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : H.ShrWit) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        H.shrHiPlace γt 1 p a w u ∗ NaPool γt F := by
  unfold ownHiPlace shrHiPlace
  iintro ⟨⟨Hown, Hpl⟩, Hpool⟩
  imod (H.hi_share γt p a v E F hsub) $$ [Hown Hpl Hpool] with ⟨%w, %u, %hsh, Hshr, Hspl, Hpool'⟩
  · iframe Hown Hpl Hpool
  imodintro
  iexists w, u
  isplitr; · ipureintro; exact hsh
  iframe Hshr Hspl Hpool'

theorem hi_unshare_hiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (E F : CoPset)
    (hsub : H.hiUnshareMask a w u ⊆ E) :
    H.shrHiPlace γt 1 p a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        H.ownHiPlace γt p a v' ∗ NaPool γt F := by
  unfold ownHiPlace shrHiPlace
  iintro ⟨⟨Hshr, Hspl⟩, Hpool⟩
  imod (H.hi_unshare γt p a w u E F hsub) $$ [Hshr Hspl Hpool] with ⟨%v', %hsh, Hown, Hpl, Hpool'⟩
  · iframe Hshr Hspl Hpool
  imodintro
  iexists v'
  isplitr; · ipureintro; exact hsh
  iframe Hown Hpl Hpool'

theorem hi_unshare_hiPlace_syncN (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (E F : CoPset) (hsub : ↑syncN ⊆ E) :
    H.shrHiPlace γt 1 p a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        H.ownHiPlace γt p a v' ∗ NaPool γt F :=
  H.hi_unshare_hiPlace γt p a w u E F (CoPset.subseteq_trans (H.hiUnshareMask_sub a w u) hsub)

theorem hi_load_val_hiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    H.ownHiPlace γt p a v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv H.semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv H.semInterp.resolvedTy.ty ∗
        H.hiOwnVal γt a mv := by
  unfold ownHiPlace
  exact H.hi_load_val γt p a v hsized

theorem hi_store_val_hiPlace (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p' : MrPlace)
    (a : H.HiTy) (mv : MrValue) (E : CoPset)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hsub : ↑syncN ⊆ E) :
    live_place_pts T pc.env p' (.own 1) mv H.semInterp.resolvedTy.ty ∗
      H.hiOwnVal γt a mv ⊢@{IProp GF}
      |={E}=> ∃ v', H.ownHiPlace γt p' a v' := by
  unfold ownHiPlace
  exact H.hi_store_val γt p' a mv E hsized hsub

theorem hi_share_top (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) (F : CoPset) :
    H.ownRel γt a v ∗ H.semInterp.ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> ∃ (w : H.ShrWit) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        H.shrRel γt 1 a w u ∗ H.semInterp.shrPlace γt 1 p u ∗ NaPool γt F :=
  H.hi_share γt p a v ⊤ F CoPset.subseteq_top

theorem hi_unshare_top (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (F : CoPset) :
    H.shrRel γt 1 a w u ∗ H.semInterp.shrPlace γt 1 p u ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        H.ownRel γt a v' ∗ H.semInterp.ownPlace γt p v' ∗ NaPool γt F :=
  H.hi_unshare γt p a w u ⊤ F (CoPset.subseteq_trans (H.hiUnshareMask_sub a w u) CoPset.subseteq_top)

theorem hi_share_hiPlace_top (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (v : LLBCVal) (F : CoPset) :
    H.ownHiPlace γt p a v ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> ∃ (w : H.ShrWit) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        H.shrHiPlace γt 1 p a w u ∗ NaPool γt F :=
  H.hi_share_hiPlace γt p a v ⊤ F CoPset.subseteq_top

theorem hi_unshare_hiPlace_top (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (F : CoPset) :
    H.shrHiPlace γt 1 p a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        H.ownHiPlace γt p a v' ∗ NaPool γt F :=
  H.hi_unshare_hiPlace_syncN γt p a w u ⊤ F CoPset.subseteq_top

/-- Frame `H.hiOwnVal γt a mv` across `checkValueDerefLang` via `hiOwnVal_acc_deref`. -/
theorem hiOwnVal_check_deref (H : HiTyRel T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (Ms : CoPset) (tid : ThreadId) (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt a mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv H.semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => H.hiOwnVal γt a mv }} := by
  iintro Hmv
  icases H.hiOwnVal_acc_deref γt a mv $$ Hmv with ⟨Htok, Hback⟩
  ihave Hwp := H.hi_check_deref SpawnOblig Ms tid mv $$ Htok
  iapply wpi_wand $$ Hwp
  iintro %u Htok'
  cases u
  iapply Hback $$ Htok'

end HiTyRel

end HiTyRelDefs

/-! ## Section 2: Marker Typeclasses (`HiCopy`, `HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`) -/

section MarkerClasses

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Region-free (`'static`) `Copy` types ONLY (`u32`, `bool`, `char`, `()`, `*const T`, `fn()`,
    and tuples/ADTs/arrays thereof): includes `Timeless` so `Cell<T>.hi_unshare` (`[HiCopy H_T]`)
    strips `NaCInv.cancel`'s `▷` in 0 steps. -/
class HiCopy (H : HiTyRel T GF Eff pc) : Prop where
  ownRel_persistent   : ∀ γt a v, Persistent (PROP := IProp GF) (H.ownRel γt a v)
  ownRel_timeless     : ∀ γt a v, Timeless (PROP := IProp GF) (H.ownRel γt a v)
  hiOwnVal_persistent : ∀ γt a mv, Persistent (PROP := IProp GF) (H.hiOwnVal γt a mv)
  hiOwnVal_timeless   : ∀ γt a mv, Timeless (PROP := IProp GF) (H.hiOwnVal γt a mv)
  ownRel_deepFreeze   : ∀ γt a v, H.ownRel γt a v ⊢@{IProp GF} ⌜v.isDeepFreezeVal = true⌝

/-- Pure destructor marker: `H.dropItree a = pure ()` for all `a : H.HiTy`. -/
class HiPureDrop (H : HiTyRel T GF Eff pc) : Prop where
  dropItree_eq : ∀ a, H.dropItree a = pure ()

/-- Layer-2 `Send` marker: both Layer-3 `semInterp` and Layer-2 `ownRel`/`hiOwnVal` are
    invariant across threads `γt₁`, `γt₂`. -/
class HiSend (H : HiTyRel T GF Eff pc) : Prop where
  sem_send      : IsSemSend H.semInterp
  ownRel_send   : ∀ γt₁ γt₂ a v, H.ownRel γt₁ a v ⊢@{IProp GF} H.ownRel γt₂ a v
  hiOwnVal_send : ∀ γt₁ γt₂ a mv, H.hiOwnVal γt₁ a mv ⊢@{IProp GF} H.hiOwnVal γt₂ a mv

/-- Layer-2 `Sync` (`&T : Send`): includes persistent-spine + `Timeless`-fractional-core
    splitting separately on `shrRel` and `shrPlace` (deriving `shrHiPlace_split_timeless`
    and supporting `'static` globals like `static LOCK: SpinMutex<u32>`). -/
class HiSync (H : HiTyRel T GF Eff pc) : Prop where
  sem_sync    : IsSemSync H.semInterp
  shrRel_sync : ∀ γt₁ γt₂ q a w u, H.shrRel γt₁ q a w u ⊢@{IProp GF} H.shrRel γt₂ q a w u
  shrRel_split_timeless : ∀ a w u,
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, H.shrRel γt q a w u ⊣⊢@{IProp GF} Spine ∗ Core q)
  shrPlace_split_timeless : ∀ p u,
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, H.semInterp.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q)

/-- Injectivity / agreement of `ownRel` and `shrRel` on the Layer-1 carrier `a : H.HiTy`
    for a fixed `LLBCVal`. -/
class HiAgree (H : HiTyRel T GF Eff pc) : Prop where
  ownRel_agree : ∀ γt a₁ a₂ v,
    H.ownRel γt a₁ v -∗ H.ownRel γt a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF)
  shrRel_agree : ∀ γt q₁ q₂ a₁ a₂ w₁ w₂ u,
    H.shrRel γt q₁ a₁ w₁ u -∗ H.shrRel γt q₂ a₂ w₂ u -∗ (⌜a₁ = a₂⌝ : IProp GF)

section MarkerCorollaries

instance HiCopy.instPersistentOwnRel (H : HiTyRel T GF Eff pc) [hc : HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    Persistent (PROP := IProp GF) (H.ownRel γt a v) :=
  hc.ownRel_persistent γt a v

instance HiCopy.instTimelessOwnRel (H : HiTyRel T GF Eff pc) [hc : HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    Timeless (PROP := IProp GF) (H.ownRel γt a v) :=
  hc.ownRel_timeless γt a v

instance HiCopy.instPersistentHiOwnVal (H : HiTyRel T GF Eff pc) [hc : HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    Persistent (PROP := IProp GF) (H.hiOwnVal γt a mv) :=
  hc.hiOwnVal_persistent γt a mv

instance HiCopy.instTimelessHiOwnVal (H : HiTyRel T GF Eff pc) [hc : HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    Timeless (PROP := IProp GF) (H.hiOwnVal γt a mv) :=
  hc.hiOwnVal_timeless γt a mv

theorem HiCopy.ownRel_dup {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} H.ownRel γt a v ∗ H.ownRel γt a v := by
  iintro #Hown
  isplitl [] <;> iexact Hown

theorem HiCopy.hiOwnVal_dup {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt a mv ⊢@{IProp GF} H.hiOwnVal γt a mv ∗ H.hiOwnVal γt a mv := by
  iintro #Hmv
  isplitl [] <;> iexact Hmv

theorem HiCopy.shareRel_eq_of_ownRel {H : HiTyRel T GF Eff pc} [hc : HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜∀ u, ShareRel v u → u = v⌝ := by
  iintro Hown
  icases hc.ownRel_deepFreeze γt a v $$ Hown with %hdf
  ipureintro
  intro u hsh
  exact ShareRel.eq_of_isDeepFreezeVal_left hsh hdf

theorem HiCopy.ownRel_shareRel_self {H : HiTyRel T GF Eff pc} [hc : HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} ⌜ShareRel v v⌝ := by
  iintro Hown
  icases H.ownRel_wf γt a v $$ Hown with %hwf
  icases hc.ownRel_deepFreeze γt a v $$ Hown with %hdf
  ipureintro
  exact ShareRel.refl_of_isDeepFreezeVal hwf.2.1 hwf.2.2.1 hdf

theorem HiSend.ownRel_iff {H : HiTyRel T GF Eff pc} [hs : HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt₁ a v ⊣⊢@{IProp GF} H.ownRel γt₂ a v :=
  ⟨hs.ownRel_send γt₁ γt₂ a v, hs.ownRel_send γt₂ γt₁ a v⟩

theorem HiSend.hiOwnVal_iff {H : HiTyRel T GF Eff pc} [hs : HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt₁ a mv ⊣⊢@{IProp GF} H.hiOwnVal γt₂ a mv :=
  ⟨hs.hiOwnVal_send γt₁ γt₂ a mv, hs.hiOwnVal_send γt₂ γt₁ a mv⟩

theorem HiSend.ownHiPlace {H : HiTyRel T GF Eff pc} [hs : HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt₁ p a v ⊢@{IProp GF} H.ownHiPlace γt₂ p a v := by
  unfold HiTyRel.ownHiPlace
  iintro ⟨Hown, Hpl⟩
  isplitl [Hown]
  · iapply hs.ownRel_send γt₁ γt₂ a v $$ Hown
  · iapply hs.sem_send.1 γt₁ γt₂ p v $$ Hpl

theorem HiSend.ownHiPlace_iff {H : HiTyRel T GF Eff pc} [hs : HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt₁ p a v ⊣⊢@{IProp GF} H.ownHiPlace γt₂ p a v :=
  ⟨hs.ownHiPlace γt₁ γt₂ p a v, hs.ownHiPlace γt₂ γt₁ p a v⟩

theorem HiSync.shrRel_iff {H : HiTyRel T GF Eff pc} [hs : HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt₁ q a w u ⊣⊢@{IProp GF} H.shrRel γt₂ q a w u :=
  ⟨hs.shrRel_sync γt₁ γt₂ q a w u, hs.shrRel_sync γt₂ γt₁ q a w u⟩

theorem HiSync.shrHiPlace {H : HiTyRel T GF Eff pc} [hs : HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H.HiTy)
    (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt₁ q p a w u ⊢@{IProp GF} H.shrHiPlace γt₂ q p a w u := by
  unfold HiTyRel.shrHiPlace
  iintro ⟨Hshr, Hpl⟩
  isplitl [Hshr]
  · iapply hs.shrRel_sync γt₁ γt₂ q a w u $$ Hshr
  · iapply hs.sem_sync γt₁ γt₂ q p u $$ Hpl

theorem HiSync.shrHiPlace_iff {H : HiTyRel T GF Eff pc} [hs : HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H.HiTy)
    (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt₁ q p a w u ⊣⊢@{IProp GF} H.shrHiPlace γt₂ q p a w u :=
  ⟨hs.shrHiPlace γt₁ γt₂ q p a w u, hs.shrHiPlace γt₂ γt₁ q p a w u⟩

/-- Combined persistent-spine + `Timeless`-fractional-core decomposition for `H.shrHiPlace`. -/
theorem HiSync.shrHiPlace_split_timeless {H : HiTyRel T GF Eff pc} [hs : HiSync H]
    (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, H.shrHiPlace γt q p a w u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  obtain ⟨S₁, C₁, hP₁, hF₁, hT₁, hEq₁⟩ := hs.shrRel_split_timeless a w u
  obtain ⟨S₂, C₂, hP₂, hF₂, hT₂, hEq₂⟩ := hs.shrPlace_split_timeless p u
  refine ⟨iprop(S₁ ∗ S₂), fun q => iprop(C₁ q ∗ C₂ q), inferInstance, inferInstance,
    fun q => inferInstance, fun γt q => ?_⟩
  unfold HiTyRel.shrHiPlace
  isplit
  · iintro ⟨Hshr, Hpl⟩
    icases (hEq₁ γt q).mp $$ Hshr with ⟨HS₁, HC₁⟩
    icases (hEq₂ γt q).mp $$ Hpl with ⟨HS₂, HC₂⟩
    isplitl [HS₁ HS₂]
    · iframe HS₁ HS₂
    · dsimp only; iframe HC₁ HC₂
  · iintro ⟨⟨HS₁, HS₂⟩, ⟨HC₁, HC₂⟩⟩
    isplitl [HS₁ HC₁]
    · iapply (hEq₁ γt q).mpr; iframe HS₁ HC₁
    · iapply (hEq₂ γt q).mpr; iframe HS₂ HC₂

theorem HiAgree.ownHiPlace_agree {H : HiTyRel T GF Eff pc} [ha : HiAgree H]
    (γt : LLBCThreadId) (p₁ p₂ : MrPlace) (a₁ a₂ : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p₁ a₁ v -∗ H.ownHiPlace γt p₂ a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF) := by
  unfold HiTyRel.ownHiPlace
  iintro ⟨H1, _⟩ ⟨H2, _⟩
  iapply ha.ownRel_agree γt a₁ a₂ v $$ H1 H2

theorem HiAgree.shrHiPlace_agree {H : HiTyRel T GF Eff pc} [ha : HiAgree H]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (p₁ p₂ : MrPlace) (a₁ a₂ : H.HiTy)
    (w₁ w₂ : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q₁ p₁ a₁ w₁ u -∗ H.shrHiPlace γt q₂ p₂ a₂ w₂ u -∗
      (⌜a₁ = a₂⌝ : IProp GF) := by
  unfold HiTyRel.shrHiPlace
  iintro ⟨H1, _⟩ ⟨H2, _⟩
  iapply ha.shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u $$ H1 H2

end MarkerCorollaries

end MarkerClasses

/-! ## Section 3: `HiTraitClauseSpec` & `HiInstCtx` -/

section HiTraitAndInstCtx

mutual
  /-- Indexed Layer-2 trait-clause witness keyed by `clauseSpec : TraitClauseSpec T GF pc`,
      mirroring `LLBC.TraitClauseSpecFor` so `parentSpecs_coherent` directly constrains
      the supertrait list `parentClauses`. -/
  inductive HiTraitClauseSpecFor (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) :
      TraitClauseSpec T GF pc → Type 2 where
    | mk
        {clauseSpec : TraitClauseSpec T GF pc}
        (DictTy : Type 1)
        (dict : DictTy)
        (assocHi : Nat → Option (HiTyRel T GF Eff pc))
        (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
        {parentClauses : List (TraitClauseSpec T GF pc)}
        (parentSpecs : HiTraitClauseSpecList T GF Eff pc parentClauses)
        (parentSpecs_coherent : parentClauses = clauseSpec.parentSpecs) :
        HiTraitClauseSpecFor T GF Eff pc clauseSpec

  /-- Heterogeneous list of indexed `HiTraitClauseSpecFor` witnesses tracked by `parentClauses`. -/
  inductive HiTraitClauseSpecList (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) :
      List (TraitClauseSpec T GF pc) → Type 2 where
    | nil : HiTraitClauseSpecList T GF Eff pc []
    | cons {c : TraitClauseSpec T GF pc} {cs : List (TraitClauseSpec T GF pc)}
        (head : HiTraitClauseSpecFor T GF Eff pc c)
        (tail : HiTraitClauseSpecList T GF Eff pc cs) :
        HiTraitClauseSpecList T GF Eff pc (c :: cs)
end

/-- Layer-2 trait-clause specification bundling a Layer-3 `clauseSpec : TraitClauseSpec T GF pc`
    with its Layer-1 dictionary carrier (`DictTy`, `dict`), associated `HiTyRel`s (`assocHi`),
    and coherent supertrait parent clauses (`parentSpecs`). -/
structure HiTraitClauseSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  clauseSpec : TraitClauseSpec T GF pc
  core : HiTraitClauseSpecFor T GF Eff pc clauseSpec

namespace HiTraitClauseSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Convert an indexed `HiTraitClauseSpecList` to a plain list of `HiTraitClauseSpec`s. -/
def listToSpecs : ∀ {cs : List (TraitClauseSpec T GF pc)},
    HiTraitClauseSpecList T GF Eff pc cs → List (HiTraitClauseSpec T GF Eff pc)
  | _, .nil => []
  | _, .cons h t => ⟨_, h⟩ :: listToSpecs t

theorem map_clauseSpec_listToSpecs : ∀ {cs : List (TraitClauseSpec T GF pc)}
    (ps : HiTraitClauseSpecList T GF Eff pc cs),
    (listToSpecs ps).map (·.clauseSpec) = cs
  | _, .nil => rfl
  | _, .cons _ t => congrArg (_ :: ·) (map_clauseSpec_listToSpecs t)

/-- Convert a plain list of `HiTraitClauseSpec`s to an indexed `HiTraitClauseSpecList`. -/
def listOfSpecs : (ps : List (HiTraitClauseSpec T GF Eff pc)) →
    HiTraitClauseSpecList T GF Eff pc (ps.map (·.clauseSpec))
  | [] => .nil
  | p :: ps => .cons p.core (listOfSpecs ps)

@[simp] theorem listToSpecs_listOfSpecs :
    ∀ (ps : List (HiTraitClauseSpec T GF Eff pc)), listToSpecs (listOfSpecs ps) = ps
  | [] => rfl
  | ⟨_, _⟩ :: ps => congrArg (_ :: ·) (listToSpecs_listOfSpecs ps)

def DictTy (s : HiTraitClauseSpec T GF Eff pc) : Type 1 :=
  match s.core with
  | .mk D _ _ _ _ _ => D

def dict (s : HiTraitClauseSpec T GF Eff pc) : s.DictTy :=
  match s with
  | ⟨_, .mk _ d _ _ _ _⟩ => d

def assocHi (s : HiTraitClauseSpec T GF Eff pc) : Nat → Option (HiTyRel T GF Eff pc) :=
  match s.core with
  | .mk _ _ f _ _ _ => f

theorem assocHi_coherent (s : HiTraitClauseSpec T GF Eff pc) (aid : Nat) :
    (s.assocHi aid).map (·.semInterp) = s.clauseSpec.assocSem aid := by
  rcases s with ⟨_, ⟨_, _, _, hcoh, _, _⟩⟩
  exact hcoh aid

def parentSpecs (s : HiTraitClauseSpec T GF Eff pc) : List (HiTraitClauseSpec T GF Eff pc) :=
  match s.core with
  | .mk _ _ _ _ ps _ => listToSpecs ps

theorem parentSpecs_coherent (s : HiTraitClauseSpec T GF Eff pc) :
    s.parentSpecs.map (·.clauseSpec) = s.clauseSpec.parentSpecs := by
  rcases s with ⟨_, ⟨_, _, _, _, ps, hpcoh⟩⟩
  simpa [parentSpecs, map_clauseSpec_listToSpecs] using hpcoh

/-- Underlying resolved trait reference from Layer 3 `clauseSpec`. -/
def resolvedRef (s : HiTraitClauseSpec T GF Eff pc) : MiniRust.Poly.ResolvedTraitRef :=
  s.clauseSpec.resolvedRef

theorem refWf (s : HiTraitClauseSpec T GF Eff pc) :
    LLBC.Poly.ResolvedTraitRefWf T pc.env.prog s.resolvedRef :=
  s.clauseSpec.refWf

theorem noCycleStubs (s : HiTraitClauseSpec T GF Eff pc) :
    LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) s.resolvedRef :=
  s.clauseSpec.noCycleStubs

def assocSem (s : HiTraitClauseSpec T GF Eff pc) : Nat → Option (SemTyInterp T GF pc) :=
  s.clauseSpec.assocSem

theorem assocSem_coherent (s : HiTraitClauseSpec T GF Eff pc) :
    TraitAssocCoherent pc s.resolvedRef s.assocSem :=
  s.clauseSpec.assocSem_coherent

theorem parentSpecs_map_resolvedRef (s : HiTraitClauseSpec T GF Eff pc) :
    s.parentSpecs.map (·.resolvedRef) = s.clauseSpec.parentSpecs.map (·.resolvedRef) := by
  have h := congrArg (List.map (·.resolvedRef)) s.parentSpecs_coherent
  simpa [resolvedRef, List.map_map, Function.comp_def] using h

theorem parentSpecs_coherent_refs (s : HiTraitClauseSpec T GF Eff pc) :
    TraitParentCoherent pc s.resolvedRef (s.parentSpecs.map (·.resolvedRef)) := by
  rw [s.parentSpecs_map_resolvedRef]
  exact s.clauseSpec.parentSpecs_coherent

theorem assocHi_some {s : HiTraitClauseSpec T GF Eff pc} {aid : Nat} {H : HiTyRel T GF Eff pc}
    (h : s.assocHi aid = some H) :
    s.clauseSpec.assocSem aid = some H.semInterp := by
  have hcoh := s.assocHi_coherent aid
  rw [h] at hcoh
  exact hcoh.symm

theorem assocSem_some {s : HiTraitClauseSpec T GF Eff pc} {aid : Nat} {I : SemTyInterp T GF pc}
    (h : s.clauseSpec.assocSem aid = some I) :
    ∃ H, s.assocHi aid = some H ∧ H.semInterp = I := by
  have hcoh := s.assocHi_coherent aid
  cases ha : s.assocHi aid with
  | none => rw [ha, h] at hcoh; cases hcoh
  | some H =>
    rw [ha, h] at hcoh
    simp only [Option.map_some, Option.some.injEq] at hcoh
    exact ⟨H, rfl, hcoh⟩

/-- Construct a `HiTraitClauseSpec` directly from its unpacked fields and parent witnesses. -/
def build
    (clauseSpec : TraitClauseSpec T GF pc)
    (DictTy : Type 1)
    (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    HiTraitClauseSpec T GF Eff pc where
  clauseSpec := clauseSpec
  core := .mk DictTy dict assocHi assocHi_coherent (listOfSpecs parentSpecs) parentSpecs_coherent

@[simp] theorem build_clauseSpec
    (clauseSpec : TraitClauseSpec T GF pc) (DictTy : Type 1) (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    (build clauseSpec DictTy dict assocHi assocHi_coherent parentSpecs parentSpecs_coherent).clauseSpec =
      clauseSpec := rfl

@[simp] theorem build_resolvedRef
    (clauseSpec : TraitClauseSpec T GF pc) (DictTy : Type 1) (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    (build clauseSpec DictTy dict assocHi assocHi_coherent parentSpecs parentSpecs_coherent).resolvedRef =
      clauseSpec.resolvedRef := rfl

@[simp] theorem build_DictTy
    (clauseSpec : TraitClauseSpec T GF pc) (DictTy : Type 1) (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    (build clauseSpec DictTy dict assocHi assocHi_coherent parentSpecs parentSpecs_coherent).DictTy =
      DictTy := rfl

@[simp] theorem build_dict
    (clauseSpec : TraitClauseSpec T GF pc) (DictTy : Type 1) (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    (build clauseSpec DictTy dict assocHi assocHi_coherent parentSpecs parentSpecs_coherent).dict =
      dict := rfl

@[simp] theorem build_assocHi
    (clauseSpec : TraitClauseSpec T GF pc) (DictTy : Type 1) (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    (build clauseSpec DictTy dict assocHi assocHi_coherent parentSpecs parentSpecs_coherent).assocHi =
      assocHi := rfl

@[simp] theorem build_parentSpecs
    (clauseSpec : TraitClauseSpec T GF pc) (DictTy : Type 1) (dict : DictTy)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc))
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc))
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    (build clauseSpec DictTy dict assocHi assocHi_coherent parentSpecs parentSpecs_coherent).parentSpecs =
      parentSpecs := by
  simp [build, HiTraitClauseSpec.parentSpecs]

/-- Lift a `TraitClauseSpec` with no associated types or parent clauses into `HiTraitClauseSpec`. -/
def ofClauseSpec (clauseSpec : TraitClauseSpec T GF pc)
    (hnoAssoc : ∀ aid, clauseSpec.assocSem aid = none)
    (hnoParents : clauseSpec.parentSpecs = []) :
    HiTraitClauseSpec T GF Eff pc :=
  build clauseSpec PUnit.{2} PUnit.unit (fun _ => none)
    (fun aid => by simp [hnoAssoc aid]) [] (by simp [hnoParents])

@[simp] theorem ofClauseSpec_clauseSpec (clauseSpec : TraitClauseSpec T GF pc)
    (hnoAssoc : ∀ aid, clauseSpec.assocSem aid = none)
    (hnoParents : clauseSpec.parentSpecs = []) :
    (ofClauseSpec (Eff := Eff) clauseSpec hnoAssoc hnoParents).clauseSpec = clauseSpec := rfl

@[simp] theorem ofClauseSpec_assocHi (clauseSpec : TraitClauseSpec T GF pc)
    (hnoAssoc : ∀ aid, clauseSpec.assocSem aid = none)
    (hnoParents : clauseSpec.parentSpecs = []) (aid : Nat) :
    (ofClauseSpec (Eff := Eff) clauseSpec hnoAssoc hnoParents).assocHi aid = none := rfl

@[simp] theorem ofClauseSpec_parentSpecs (clauseSpec : TraitClauseSpec T GF pc)
    (hnoAssoc : ∀ aid, clauseSpec.assocSem aid = none)
    (hnoParents : clauseSpec.parentSpecs = []) :
    (ofClauseSpec (Eff := Eff) clauseSpec hnoAssoc hnoParents).parentSpecs = [] := by
  simp [ofClauseSpec]

/-- Wrap a `Type 0` dictionary `d : D` into a `HiTraitClauseSpec` via `ULift.{1} D`. -/
def ofType0Dict (clauseSpec : TraitClauseSpec T GF pc) (D : Type) (d : D)
    (assocHi : Nat → Option (HiTyRel T GF Eff pc) := fun _ => none)
    (assocHi_coherent : ∀ aid, (assocHi aid).map (·.semInterp) = clauseSpec.assocSem aid)
    (parentSpecs : List (HiTraitClauseSpec T GF Eff pc) := [])
    (parentSpecs_coherent : parentSpecs.map (·.clauseSpec) = clauseSpec.parentSpecs) :
    HiTraitClauseSpec T GF Eff pc :=
  build clauseSpec (ULift.{1} D) (ULift.up d) assocHi assocHi_coherent parentSpecs parentSpecs_coherent

/-- Construct a `HiTraitClauseSpec` directly from a `ResolvedTraitRef` with no associated types
    or parent specs. -/
def ofRef (r : MiniRust.Poly.ResolvedTraitRef)
    (hwf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hns : LLBC.Poly.TraitRefAllTy (fun ty => ty.isCycleStub = false) r) :
    HiTraitClauseSpec T GF Eff pc :=
  ofClauseSpec (TraitClauseSpec.ofRef r hwf hns) (fun _ => rfl) rfl

@[simp] theorem ofRef_clauseSpec (r : MiniRust.Poly.ResolvedTraitRef)
    (hwf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hns : LLBC.Poly.TraitRefAllTy (fun ty => ty.isCycleStub = false) r) :
    (ofRef (T := T) (GF := GF) (Eff := Eff) (pc := pc) r hwf hns).clauseSpec =
      TraitClauseSpec.ofRef r hwf hns := rfl

@[simp] theorem ofRef_resolvedRef (r : MiniRust.Poly.ResolvedTraitRef)
    (hwf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hns : LLBC.Poly.TraitRefAllTy (fun ty => ty.isCycleStub = false) r) :
    (ofRef (T := T) (GF := GF) (Eff := Eff) (pc := pc) r hwf hns).resolvedRef = r := rfl

@[simp] theorem ofRef_assocHi (r : MiniRust.Poly.ResolvedTraitRef)
    (hwf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hns : LLBC.Poly.TraitRefAllTy (fun ty => ty.isCycleStub = false) r) (aid : Nat) :
    (ofRef (T := T) (GF := GF) (Eff := Eff) (pc := pc) r hwf hns).assocHi aid = none := rfl

@[simp] theorem ofRef_parentSpecs (r : MiniRust.Poly.ResolvedTraitRef)
    (hwf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hns : LLBC.Poly.TraitRefAllTy (fun ty => ty.isCycleStub = false) r) :
    (ofRef (T := T) (GF := GF) (Eff := Eff) (pc := pc) r hwf hns).parentSpecs = [] := rfl

/-- Canonical `HiTraitClauseSpec` for `.NoopDestruct`. -/
def noopDestruct : HiTraitClauseSpec T GF Eff pc :=
  ofClauseSpec TraitClauseSpec.noopDestruct (fun _ => rfl) rfl

@[simp] theorem noopDestruct_clauseSpec :
    (noopDestruct (T := T) (GF := GF) (Eff := Eff) (pc := pc)).clauseSpec =
      TraitClauseSpec.noopDestruct := rfl

@[simp] theorem noopDestruct_resolvedRef :
    (noopDestruct (T := T) (GF := GF) (Eff := Eff) (pc := pc)).resolvedRef =
      .NoopDestruct := rfl

@[simp] theorem noopDestruct_assocHi (aid : Nat) :
    (noopDestruct (T := T) (GF := GF) (Eff := Eff) (pc := pc)).assocHi aid = none := rfl

@[simp] theorem noopDestruct_parentSpecs :
    (noopDestruct (T := T) (GF := GF) (Eff := Eff) (pc := pc)).parentSpecs = [] := rfl

end HiTraitClauseSpec

/-- Layer-2 instantiation context carrying `HiTyRel` interpretations for type parameters
    (`hiTyArgs`), const generic arguments (`constArgs`), and Layer-2 trait clause witnesses
    (`traitArgs`), lowering cleanly to Layer-3 `InstCtx T GF pc SemCtx.empty`. -/
structure HiInstCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  hiTyArgs  : List (HiTyRel T GF Eff pc)
  constArgs : List Int
  traitArgs : List (HiTraitClauseSpec T GF Eff pc)

namespace HiInstCtx

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lower a Layer-2 `HiInstCtx` to a Layer-3 `InstCtx` over `SemCtx.empty`. -/
def toInstCtx (hκ : HiInstCtx T GF Eff pc) : InstCtx T GF pc SemCtx.empty where
  tyArgs    := hκ.hiTyArgs.map (·.semInterp)
  constArgs := hκ.constArgs
  traitArgs := hκ.traitArgs.map (·.clauseSpec)

/-- Empty Layer-2 instantiation context. -/
def empty : HiInstCtx T GF Eff pc where
  hiTyArgs  := []
  constArgs := []
  traitArgs := []

/-- Replace the instantiation arguments of `hκ` (at generic call / ADT instantiation sites). -/
def instantiate (_hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc))
    (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    HiInstCtx T GF Eff pc where
  hiTyArgs  := hiTyArgs'
  constArgs := constArgs'
  traitArgs := traitArgs'

/-- Look up a type parameter's `HiTyRel` interpretation by index. -/
def getTy? (hκ : HiInstCtx T GF Eff pc) (i : Nat) : Option (HiTyRel T GF Eff pc) :=
  hκ.hiTyArgs[i]?

/-- Look up a trait clause's `HiTraitClauseSpec` by index. -/
def getTrait? (hκ : HiInstCtx T GF Eff pc) (c : Nat) : Option (HiTraitClauseSpec T GF Eff pc) :=
  hκ.traitArgs[c]?

/-- Look up an associated type's `HiTyRel` interpretation by clause and associated-type index. -/
def getAssoc? (hκ : HiInstCtx T GF Eff pc) (c aid : Nat) : Option (HiTyRel T GF Eff pc) :=
  hκ.traitArgs[c]?.bind (·.assocHi aid)

/-- Erase `hκ` down to MiniRust's `MonoEnv`. -/
def monoEnv (hκ : HiInstCtx T GF Eff pc) : MiniRust.Poly.MonoEnv :=
  hκ.toInstCtx.monoEnv

/-- Resolve a polymorphic type ID under `hκ.monoEnv`. -/
def resolvePoly? (hκ : HiInstCtx T GF Eff pc) (pty : PolyTyId)
    (allowPo : Bool := false) (fuel : Nat := 64) : Except String ResolvedTy :=
  hκ.toInstCtx.resolvePoly? pty allowPo fuel

/-- Resolve a polymorphic pointee info under `hκ.monoEnv`. -/
def resolvePointee? (hκ : HiInstCtx T GF Eff pc) (pty : PolyTyId)
    (fuel : Nat := 64) : Except String PointeeInfo :=
  hκ.toInstCtx.resolvePointee? pty fuel

/-- Resolve a trait reference ID under `hκ.monoEnv`. -/
def resolveTraitRef? (hκ : HiInstCtx T GF Eff pc) (id : TraitRefId)
    (fuel : Nat := 64) : Except String ResolvedTraitRef :=
  hκ.toInstCtx.resolveTraitRef? id fuel

/-! ### Projection `@[simp]` Lemmas & Well-Formedness Bridges -/

@[simp] theorem toInstCtx_tyArgs (hκ : HiInstCtx T GF Eff pc) :
    hκ.toInstCtx.tyArgs = hκ.hiTyArgs.map (·.semInterp) := rfl

@[simp] theorem toInstCtx_constArgs (hκ : HiInstCtx T GF Eff pc) :
    hκ.toInstCtx.constArgs = hκ.constArgs := rfl

@[simp] theorem toInstCtx_traitArgs (hκ : HiInstCtx T GF Eff pc) :
    hκ.toInstCtx.traitArgs = hκ.traitArgs.map (·.clauseSpec) := rfl

@[simp] theorem toInstCtx_empty :
    (empty : HiInstCtx T GF Eff pc).toInstCtx = InstCtx.empty := rfl

@[simp] theorem empty_hiTyArgs :
    (empty : HiInstCtx T GF Eff pc).hiTyArgs = [] := rfl

@[simp] theorem empty_constArgs :
    (empty : HiInstCtx T GF Eff pc).constArgs = [] := rfl

@[simp] theorem empty_traitArgs :
    (empty : HiInstCtx T GF Eff pc).traitArgs = [] := rfl

@[simp] theorem instantiate_hiTyArgs (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instantiate hiTyArgs' constArgs' traitArgs').hiTyArgs = hiTyArgs' := rfl

@[simp] theorem instantiate_constArgs (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instantiate hiTyArgs' constArgs' traitArgs').constArgs = constArgs' := rfl

@[simp] theorem instantiate_traitArgs (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instantiate hiTyArgs' constArgs' traitArgs').traitArgs = traitArgs' := rfl

@[simp] theorem toInstCtx_instantiate (hκ : HiInstCtx T GF Eff pc)
    (hiTyArgs' : List (HiTyRel T GF Eff pc)) (constArgs' : List Int)
    (traitArgs' : List (HiTraitClauseSpec T GF Eff pc)) :
    (hκ.instantiate hiTyArgs' constArgs' traitArgs').toInstCtx =
      hκ.toInstCtx.instantiate (hiTyArgs'.map (·.semInterp)) constArgs'
        (traitArgs'.map (·.clauseSpec)) := rfl

@[simp] theorem toInstCtx_tyArgs_length (hκ : HiInstCtx T GF Eff pc) :
    hκ.toInstCtx.tyArgs.length = hκ.hiTyArgs.length := by
  simp [toInstCtx]

@[simp] theorem toInstCtx_traitArgs_length (hκ : HiInstCtx T GF Eff pc) :
    hκ.toInstCtx.traitArgs.length = hκ.traitArgs.length := by
  simp [toInstCtx]

@[simp] theorem getTy?_eq (hκ : HiInstCtx T GF Eff pc) (i : Nat) :
    hκ.getTy? i = hκ.hiTyArgs[i]? := rfl

@[simp] theorem getTrait?_eq (hκ : HiInstCtx T GF Eff pc) (c : Nat) :
    hκ.getTrait? c = hκ.traitArgs[c]? := rfl

@[simp] theorem getAssoc?_eq (hκ : HiInstCtx T GF Eff pc) (c aid : Nat) :
    hκ.getAssoc? c aid = hκ.traitArgs[c]?.bind (·.assocHi aid) := rfl

@[simp] theorem toInstCtx_tyArgs_getElem? (hκ : HiInstCtx T GF Eff pc) (i : Nat) :
    hκ.toInstCtx.tyArgs[i]? = (hκ.hiTyArgs[i]?).map (·.semInterp) := by
  simp [toInstCtx]

@[simp] theorem toInstCtx_traitArgs_getElem? (hκ : HiInstCtx T GF Eff pc) (c : Nat) :
    hκ.toInstCtx.traitArgs[c]? = (hκ.traitArgs[c]?).map (·.clauseSpec) := by
  simp [toInstCtx]

@[simp] theorem toInstCtx_assocSem_getElem? (hκ : HiInstCtx T GF Eff pc) (c aid : Nat) :
    (hκ.toInstCtx.traitArgs[c]?.bind (·.assocSem aid)) =
      (hκ.traitArgs[c]?.bind (·.assocHi aid)).map (·.semInterp) := by
  cases hc : hκ.traitArgs[c]? with
  | none => simp [hc]
  | some s =>
    simp [hc]
    exact (s.assocHi_coherent aid).symm

@[simp] theorem monoEnv_tyArgs (hκ : HiInstCtx T GF Eff pc) :
    hκ.monoEnv.tyArgs = hκ.hiTyArgs.map (fun H => H.semInterp.resolvedTy) := by
  simp [monoEnv, InstCtx.monoEnv, Function.comp_def]

@[simp] theorem monoEnv_constArgs (hκ : HiInstCtx T GF Eff pc) :
    hκ.monoEnv.constArgs = hκ.constArgs := rfl

@[simp] theorem monoEnv_traitArgs (hκ : HiInstCtx T GF Eff pc) :
    hκ.monoEnv.traitArgs = hκ.traitArgs.map (fun s => s.clauseSpec.resolvedRef) := by
  simp [monoEnv, InstCtx.monoEnv, Function.comp_def]

theorem monoEnvWf (hκ : HiInstCtx T GF Eff pc) :
    LLBC.Poly.MonoEnvWf T pc.env.prog hκ.monoEnv :=
  hκ.toInstCtx.monoEnvWf

theorem monoEnv_noCycleStubs (hκ : HiInstCtx T GF Eff pc) :
    LLBC.Poly.EnvNoCycleStubs hκ.monoEnv ∧
    LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) hκ.monoEnv :=
  hκ.toInstCtx.monoEnv_noCycleStubs

theorem resolvePoly?_wf (hκ : HiInstCtx T GF Eff pc) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : hκ.resolvePoly? pty allowPo fuel = Except.ok r) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog r :=
  hκ.toInstCtx.resolvePoly?_wf h

theorem resolvePoly?_ty_wf (hκ : HiInstCtx T GF Eff pc) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : hκ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.ty.Wf T pc.env.prog :=
  hκ.toInstCtx.resolvePoly?_ty_wf h

theorem resolvePoly?_layout (hκ : HiInstCtx T GF Eff pc) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : hκ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.ty.layout? T = some r.pointee.layout :=
  hκ.toInstCtx.resolvePoly?_layout h

theorem resolvePoly?_pointee_wf (hκ : HiInstCtx T GF Eff pc) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : hκ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.pointee.checkWf T pc.env.prog = Except.ok () :=
  hκ.toInstCtx.resolvePoly?_pointee_wf h

theorem resolvePointee?_wf (hκ : HiInstCtx T GF Eff pc) {pty : PolyTyId}
    {fuel : Nat} {pi : PointeeInfo}
    (h : hκ.resolvePointee? pty fuel = Except.ok pi) :
    pi.checkWf T pc.env.prog = Except.ok () ∧
      ∃ ty : Ty, ty.Wf T pc.env.prog ∧ ty.layout? T = some pi.layout :=
  hκ.toInstCtx.resolvePointee?_wf h

theorem resolveTraitRef?_wf (hκ : HiInstCtx T GF Eff pc) {id : TraitRefId}
    {fuel : Nat} {tr : ResolvedTraitRef}
    (h : hκ.resolveTraitRef? id fuel = Except.ok tr) :
    LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr :=
  hκ.toInstCtx.resolveTraitRef?_wf h

theorem resolvePoly?_isCycleStub_false (hκ : HiInstCtx T GF Eff pc) {pty : PolyTyId}
    {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : hκ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.isCycleStub = false :=
  hκ.toInstCtx.resolvePoly?_isCycleStub_false h

theorem resolveTraitRef?_noCycleStubs (hκ : HiInstCtx T GF Eff pc) {id : TraitRefId}
    {fuel : Nat} {tr : ResolvedTraitRef}
    (h : hκ.resolveTraitRef? id fuel = Except.ok tr) :
    LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) tr :=
  hκ.toInstCtx.resolveTraitRef?_noCycleStubs h

end HiInstCtx

end HiTraitAndInstCtx

end Aeneas.HiRel
