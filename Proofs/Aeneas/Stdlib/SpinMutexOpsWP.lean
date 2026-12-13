/-
  High-Level `aeneasPolyFnSpec`, `aeneasMode2FnSpec`, `ExternFunCharon`, & `dropGlueFnSpec`
  Bridges for `#![no_std]` `SpinMutex<T>` (`Aeneas.Stdlib.SpinMutexOpsWP`, Milestone `M73`).

  Wave-4A module connecting `SpinMutexOpsWPCore` (`M73a1`) + `SpinMutexGuardWPCore` (`M73a2`)
  to `OwnStateSpecs` (`M47`):
  - **Section 1**: `SpinMutexReleaseStep` (producing-polarity `.release` for `get_mut` `MainBackClosureSpec`),
      `ParamTuple`/`ReturnAndBackTuple`/`PlaceInboundsFor`, `SpinMutexBridgeRel`/`SpinMutexEraseCompat`,
      `SpinMutexInstResolved` (strictly projection-only on `ValidHiInst`), and `OwnCallArgs`/`OwnCallRet` helpers.
  - **Section 2**: `SpinMutex<T>::new(val) -> SpinMutex<T>` (`aeneasPolyFnSpec` + `mkSpinMutexNewExternFunCharon`).
  - **Section 3**: `SpinMutex<T>::get_mut(&'0 mut self) -> &'0 mut T` (`aeneasPolyFnSpec` +
      `mkSpinMutexGetMutExternFunCharon`, backward closure via `SpinMutexReleaseStep`).
  - **Section 4**: `SpinMutex<T>::into_inner(self) -> T` (`aeneasPolyFnSpec` +
      `mkSpinMutexIntoInnerExternFunCharon`) & `SpinMutex<T>` `drop_glue` (`dropGlueFnSpec` / `CrateDropGlueEntry`).
  - **Section 5**: Mode-2 `'static` (`ρ = .erased`, `aeneasMode2FnSpec`) bridges & `CrateMode2FnEntry` soundness
      for `SpinMutex<T>::lock(&'static self)` and `SpinMutex<T>::try_lock(&'static self)` (`M83`).
  - **Section 6**: Silent kernel sanity canaries (`0` banned tokens, projection-only on `ValidHiInst`).
-/
import Proofs.Aeneas.Stdlib.SpinMutexGuardWPCore
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `SpinMutexReleaseStep`, `OwnStateSpecs` Helpers, & `SpinMutexInstResolved` -/

section SpinMutexOpsWPHelpers

/-- Effect dispatcher mapping a Layer-1 element carrier `α : Type` to `(Val, α = Val, SpinMutexE Val -< Eff)`.
    Avoids fixing `{Val : Type}` across `∀ tc cv lay d` on polymorphic `SpinMutex<T>` signatures (`[P1-1]`). -/
abbrev SpinMutexEffDispatch (Eff : _root_.ITree.Effect.{0}) :=
  ∀ α : Type, Option (Σ Val : Type, PLift (α = Val) × (SpinMutexE Val -< Eff))

/-- Invariant-threading consuming-polarity coupling (`[P1-2]`) for `[SpinMutexE α -< Eff]` with
    arbitrary payload invariant `Inv : α → IProp GF`:
    - `.new x` / `.release mid x'` (entering mutex): consumes `MSpecs.run` to yield `Inv x` (`Inv x'`);
    - `.acquire mid` / `.tryAcquire mid (some x)` (exiting mutex): transfers `Inv x` into `MSpecs.run` to produce `Ψ`. -/
structure SpinMutexInvMagicSub (GF : BundledGFunctors) {hlc : HasLC} [InvGS_gen hlc GF]
    (Eff : _root_.ITree.Effect.{0}) (α : Type) [sub : SpinMutexE α -< Eff]
    (Inv : α → IProp GF) (MSpecs : MagicSpecs GF Eff) where
  new_consume : ∀ (M : CoPset) (x : α) (Ψ : MutexId → IProp GF),
    MSpecs.run (sub.map (.new x)).1 M (fun o => Ψ ((sub.map (.new x)).2 o)) ⊢@{IProp GF}
      |={M}=> ∃ mid : MutexId, Inv x ∗ Ψ mid
  acquire_consume : ∀ (M : CoPset) (mid : MutexId) (x : α) (Ψ : α → IProp GF),
    Inv x ∗ MSpecs.run (sub.map (.acquire mid)).1 M (fun o => Ψ ((sub.map (.acquire mid)).2 o)) ⊢@{IProp GF}
      |={M}=> Ψ x
  tryAcquire_consume : ∀ (M : CoPset) (mid : MutexId) (res : Option α) (Ψ : Option α → IProp GF),
    (match res with | some x => Inv x | none => iprop(emp)) ∗
      MSpecs.run (sub.map (.tryAcquire mid)).1 M (fun o => Ψ ((sub.map (.tryAcquire mid)).2 o)) ⊢@{IProp GF}
      |={M}=> Ψ res
  release_consume : ∀ (M : CoPset) (mid : MutexId) (x' : α) (Ψ : Unit → IProp GF),
    MSpecs.run (sub.map (.release mid x')).1 M (fun o => Ψ ((sub.map (.release mid x')).2 o)) ⊢@{IProp GF}
      |={M}=> Inv x' ∗ Ψ ()

theorem SpinMutexInvMagicSub.ofHoare {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    (α : Type) (Inv : α → IProp GF) :
    SpinMutexInvMagicSub GF (SpinMutexE α) α Inv
      (spinMutexMagicSpecs Inv (fun _ => iprop(emp)) (fun _ => iprop(emp))) where
  new_consume M x Ψ := by
    dsimp only [spinMutexMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexHoareSpec]
    iintro H; imod H with ⟨%_, %_, Hinv, Hk⟩; imod Hk $$ %(0 : MutexId) [] with HΨ; { itrivial }
    imodintro; iexists (0 : MutexId); iframe Hinv HΨ
  acquire_consume M mid x Ψ := by
    dsimp only [spinMutexMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexHoareSpec]
    iintro ⟨Hinv, H⟩; imod H with ⟨%_, %_, _, Hk⟩; iapply Hk $$ %x [Hinv]; isplitr; { itrivial }; iexact Hinv
  tryAcquire_consume M mid res Ψ := by
    dsimp only [spinMutexMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexHoareSpec]
    iintro ⟨Hinv, H⟩; imod H with ⟨%_, %_, _, Hk⟩
    cases res
    · iapply Hk $$ %none []; itrivial
    · iapply Hk $$ %(some _) [Hinv]; isplitr; { itrivial }; iexact Hinv
  release_consume M mid x' Ψ := by
    dsimp only [spinMutexMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexHoareSpec]
    iintro H; imod H with ⟨%_, %_, ⟨_, _, Hinv⟩, Hk⟩; imod Hk $$ %() [] with HΨ; { itrivial }
    imodintro; iframe Hinv HΨ

theorem SpinMutexInvMagicSub.sumInl {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type} [SpinMutexE α -< E₁] {Inv : α → IProp GF}
    {ms₁ : MagicSpecs GF E₁} (ms₂ : MagicSpecs GF E₂) (c : SpinMutexInvMagicSub GF E₁ α Inv ms₁) :
    SpinMutexInvMagicSub GF (E₁ ⊕ₑ E₂) α Inv (ms₁.sum ms₂) where
  new_consume := c.new_consume; acquire_consume := c.acquire_consume
  tryAcquire_consume := c.tryAcquire_consume; release_consume := c.release_consume

theorem SpinMutexInvMagicSub.sumInr {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type} [SpinMutexE α -< E₂] {Inv : α → IProp GF}
    (ms₁ : MagicSpecs GF E₁) {ms₂ : MagicSpecs GF E₂} (c : SpinMutexInvMagicSub GF E₂ α Inv ms₂) :
    SpinMutexInvMagicSub GF (E₁ ⊕ₑ E₂) α Inv (ms₁.sum ms₂) where
  new_consume := c.new_consume; acquire_consume := c.acquire_consume
  tryAcquire_consume := c.tryAcquire_consume; release_consume := c.release_consume

theorem SpinMutexInvMagicSub.ofCoupledInv {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {α : Type} [SpinMutexE α -< Eff] {Inv : α → IProp GF}
    {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs)
    (hInv : ∀ x : α, ⊢@{IProp GF} Inv x) :
    SpinMutexInvMagicSub GF Eff α Inv MSpecs where
  new_consume M x Ψ := by
    iintro H; imod (ms.new_consume M x Ψ) $$ H with ⟨%mid, HΨ⟩
    ihave Hinv := hInv x; imodintro; iexists mid; iframe Hinv HΨ
  acquire_consume M mid x Ψ := by
    iintro ⟨_, H⟩; iapply (ms.acquire_consume M mid x Ψ); iexact H
  tryAcquire_consume M mid res Ψ := by
    iintro ⟨_, H⟩; iapply (ms.tryAcquire_consume M mid res Ψ); iexact H
  release_consume M mid x' Ψ := by
    iintro H; imod (ms.release_consume M mid x' Ψ) $$ H with HΨ
    ihave Hinv := hInv x'; imodintro; iframe Hinv HΨ

section SpinMutexInvWpRules
variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {Eff : _root_.ITree.Effect.{0}}
  {α : Type} [sub : SpinMutexE α -< Eff] {Inv : α → IProp GF} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

private theorem wpWith_spinMutex_trigger_inv_consume {MSpecs : MagicSpecs GF Eff} (q : (SpinMutexE α).I)
    (Φ : (SpinMutexE α).O q → IProp GF) :
    wpWith MSpecs M TermPost (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) q) Φ ⊢@{IProp GF}
      MSpecs.run (sub.map q).1 M (fun o => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret ((sub.map q).2 o)) Φ) := by
  have ht : (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) q : _root_.ITree.ITree (termE ⊕ₑ Eff) ((SpinMutexE α).O q)) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map q).1) (fun o => _root_.ITree.ITree.ret ((sub.map q).2 o)) := rfl
  have heq := wpWith_vis_eff (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost)
    (sub.map q).1 (fun o => _root_.ITree.ITree.ret ((sub.map q).2 o)) Φ
  iintro H; irevert H; rw [ht, heq]; iintro H; iexact H

theorem wpWith_spin_mutex_new_inv_consume {MSpecs : MagicSpecs GF Eff} (ims : SpinMutexInvMagicSub GF Eff α Inv MSpecs)
    (x : α) (Φ : MutexId → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_new_itree (Eff := Eff) x) Φ ⊢@{IProp GF} |={M}=> ∃ mid : MutexId, Inv x ∗ Φ mid := by
  unfold spin_mutex_new_itree SpinMutexE.new
  refine (wpWith_spinMutex_trigger_inv_consume (Eff := Eff) (.new x) Φ).trans ?_
  iintro H; imod (ims.new_consume M x (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ H with ⟨%mid, Hinv, Hw⟩
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) mid Φ
  irevert Hw; rw [hret]; iintro Hw; imod Hw with HΦ; imodintro; iexists mid; iframe Hinv HΦ

theorem wpWith_spin_mutex_acquire_inv_consume {MSpecs : MagicSpecs GF Eff} (ims : SpinMutexInvMagicSub GF Eff α Inv MSpecs)
    (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    Inv x ∗ wpWith MSpecs M TermPost (SpinMutexE.acquire (Eff := termE ⊕ₑ Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ x := by
  unfold SpinMutexE.acquire
  iintro ⟨Hinv, H⟩; ihave Ht := wpWith_spinMutex_trigger_inv_consume (Eff := Eff) (.acquire mid) Φ $$ H
  imod (ims.acquire_consume M mid x (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ [Hinv Ht] with Hw
  · iframe Hinv Ht
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) x Φ
  irevert Hw; rw [hret]; iintro Hw; iexact Hw

theorem wpWith_spin_mutex_release_inv_consume {MSpecs : MagicSpecs GF Eff} (ims : SpinMutexInvMagicSub GF Eff α Inv MSpecs)
    (mid : MutexId) (x' : α) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (SpinMutexE.release (Eff := termE ⊕ₑ Eff) mid x') Φ ⊢@{IProp GF} |={M}=> Inv x' ∗ Φ () := by
  unfold SpinMutexE.release
  refine (wpWith_spinMutex_trigger_inv_consume (Eff := Eff) (.release mid x') Φ).trans ?_
  iintro H; imod (ims.release_consume M mid x' (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ H with ⟨Hinv, Hw⟩
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) () Φ
  irevert Hw; rw [hret]; iintro Hw; imod Hw with HΦ; imodintro; iframe Hinv HΦ

theorem wpWith_spin_mutex_into_inner_inv_consume {MSpecs : MagicSpecs GF Eff} (ims : SpinMutexInvMagicSub GF Eff α Inv MSpecs)
    (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    Inv x ∗ wpWith MSpecs M TermPost (spin_mutex_into_inner_itree (Eff := Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ x :=
  wpWith_spin_mutex_acquire_inv_consume ims mid x Φ

theorem wpWith_spin_mutex_get_mut_back_closure_inv_consume {MSpecs : MagicSpecs GF Eff} (ims : SpinMutexInvMagicSub GF Eff α Inv MSpecs)
    (mid : MutexId) (x_old : α) (Φ : α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) → IProp GF) :
    Inv x_old ∗ wpWith MSpecs M TermPost (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid) Φ ⊢@{IProp GF}
      |={M}=> Φ (x_old, fun x_new => spin_mutex_get_mut_back_itree (Eff := Eff) mid x_new) := by
  unfold spin_mutex_get_mut_back_closure_itree spin_mutex_get_mut_back_itree SpinMutexE.acquire SpinMutexE.release
  rw [wpWith_bind_eq]; iintro ⟨Hinv, H⟩
  imod (wpWith_spin_mutex_acquire_inv_consume ims mid x_old _) $$ [Hinv H] with Hw; · iframe Hinv H
  have hpure := wpWith_pure (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost)
    (x_old, fun x_new : α => _root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) (.release mid x_new)) Φ
  irevert Hw; rw [hpure]; iintro Hw; iexact Hw

end SpinMutexInvWpRules

/-- Producing-polarity coupling for singleton-output `SpinMutexE.release` (`o : Unit`) in
    region-ending `MainBackClosureSpec` (`SpinMutex::get_mut` backward closure). -/
structure SpinMutexReleaseStep (GF : BundledGFunctors) {hlc : HasLC} [InvGS_gen hlc GF]
    (Eff : _root_.ITree.Effect.{0}) (α : Type) [sub : SpinMutexE α -< Eff]
    (MSpecs : MagicSpecs GF Eff) where
  release_step : ∀ (M : CoPset) (mid : MutexId) (x' : α) (Ψ : Unit → IProp GF),
    Ψ () ⊢@{IProp GF}
      MSpecs.run (sub.map (.release mid x')).1 M (fun o => Ψ ((sub.map (.release mid x')).2 o))

theorem SpinMutexReleaseStep.ofCoupled {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] (α : Type) :
    SpinMutexReleaseStep GF (SpinMutexE α) α (spinMutexCoupledMagicSpecs α) where
  release_step M mid x' Ψ := by
    dsimp only [spinMutexCoupledMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexCoupledHoareSpec]
    iintro HΨ; imodintro; isplitr; · ipureintro; exact LawfulSet.empty_subset
    iexists (); isplitr; · itrivial
    iintro %o _; cases o; imodintro; iexact HΨ

theorem SpinMutexReleaseStep.sumInl {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type} [sub : SpinMutexE α -< E₁]
    {ms₁ : MagicSpecs GF E₁} (ms₂ : MagicSpecs GF E₂) (c : SpinMutexReleaseStep GF E₁ α ms₁) :
    SpinMutexReleaseStep GF (E₁ ⊕ₑ E₂) α (ms₁.sum ms₂) := ⟨c.release_step⟩

theorem SpinMutexReleaseStep.sumInr {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type} [sub : SpinMutexE α -< E₂]
    (ms₁ : MagicSpecs GF E₁) {ms₂ : MagicSpecs GF E₂} (c : SpinMutexReleaseStep GF E₂ α ms₂) :
    SpinMutexReleaseStep GF (E₁ ⊕ₑ E₂) α (ms₁.sum ms₂) := ⟨c.release_step⟩

theorem wpWith_spin_mutex_release_step {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {α : Type} [sub : SpinMutexE α -< Eff] {MSpecs : MagicSpecs GF Eff}
    (rs : SpinMutexReleaseStep GF Eff α MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (mid : MutexId) (x' : α) (Ψ : Unit → IProp GF) :
    Ψ () ⊢@{IProp GF} wpWith MSpecs M TermPost (SpinMutexE.release (Eff := termE ⊕ₑ Eff) mid x') Ψ := by
  unfold SpinMutexE.release
  have ht : (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) (.release mid x') : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map (.release mid x')).1) (fun o => _root_.ITree.ITree.ret ((sub.map (.release mid x')).2 o)) := rfl
  rw [ht, wpWith_vis_eff]; iintro HΨ; ihave Hrun := rs.release_step M mid x' Ψ $$ HΨ
  iapply (MSpecs.wand (sub.map (.release mid x')).1 M) $$ [] Hrun; iintro %o Ho; rw [wpWith_ret]; imodintro; iexact Ho

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem sm_carrier_adtMap_eq {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel} (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) = hvalid.ctx.carrier := by
  funext x; unfold PolyTyCtx.carrier; rw [hadt]

theorem sm_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel} (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info) (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel = rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple; rw [hinf]; dsimp only; exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (sm_carrier_adtMap_eq hvalid hadt)

theorem sm_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel} (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info) (hadt : hvalid.ctx.adtMap = adtMap) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel) =
    _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
  unfold ReturnAndBackTuple; rw [hinf]; dsimp only
  have hc := congrFun (sm_carrier_adtMap_eq hvalid hadt) info.sig.output; unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]

omit [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_wpWith_cast_eq {α β : Type} {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (h_it : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h_ty : α = β) (it : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h_it it) Ψ =
      wpWith MSpecs M TermPost it (fun a => Ψ (cast h_ty a)) := by
  subst h_ty; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_cast_itree_bind_m {α β γ : Type}
    (h_it : _root_.ITree.ITree (termE ⊕ₑ Eff) β = _root_.ITree.ITree (termE ⊕ₑ Eff) γ)
    (h_ty : β = γ) (it : _root_.ITree.ITree (termE ⊕ₑ Eff) α)
    (k : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) :
    cast h_it (it >>= k) = it >>= (fun x => (cast h_it (k x) : _root_.ITree.ITree (termE ⊕ₑ Eff) γ)) := by
  subst h_ty; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_evalHiCarrier_ref_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
@[instance_reducible] def sm_cast_subeff {α β : Type} (h : α = β) (s : SpinMutexE β -< Eff) : SpinMutexE α -< Eff := by
  subst h; exact s

theorem placeInboundsFor_spinMutex {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (p_mtx : MrPlace) :
    PlaceInboundsFor (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) p_mtx =
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 := by
  have hlay : (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).semInterp.resolvedTy.ty.layout? T =
      some (.Sized cfg.head.headSizeAndAlign.1 cfg.head.align) := by
    dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]; exact cfg.tuple_layout?
  exact PlaceInboundsFor_sized hlay

theorem placeInboundsFor_sized_spinMutex_T (H_T : HiTyRel T GF Eff pc) {sz : Size} {al : Align}
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)) (p : MrPlace) :
    PlaceInboundsFor H_T p = live_place_inbounds T p sz :=
  PlaceInboundsFor_sized hlay

/-- `HiCarrierBridge` compatibility for `SpinMutex<T>`: relates Layer-1 `MutexId` with `SpinMutexId.mutexId`. -/
def SpinMutexBridgeRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (mtxTy : SymTy) (H_mtx : HiTyRel T GF Eff pc) (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (hcar_mtx : ctx.carrier mtxTy = MutexId) (hHi_mtx : H_mtx.HiTy = SpinMutexId) : Prop :=
  ∀ (a_l1 : ctx.carrier mtxTy) (a_hi : H_mtx.HiTy),
    bridge.rel mtxTy H_mtx hres_mtx a_l1 a_hi ↔ (cast hHi_mtx a_hi).mutexId = cast hcar_mtx a_l1

/-- `eraseSlotTy`-invariance of `HiCarrierBridge` / `env.resolve?` at `mtxTy`. -/
def SpinMutexEraseCompat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (mtxTy : SymTy) (H_mtx : HiTyRel T GF Eff pc) : Prop :=
  ∀ (τ' : SymTy) (H' : HiTyRel T GF Eff pc)
    (her : τ'.eraseSlotTy = mtxTy.eraseSlotTy) (hres' : env.resolve? τ' = some H'),
    ∃ hH : H' = H_mtx,
      ∀ (a : ctx.carrier mtxTy) (b : H_mtx.HiTy),
        (∃ hres_m, bridge.rel mtxTy H_mtx hres_m a b) →
        bridge.rel τ' H' hres' (cast (ctx.carrier_eq_of_eraseSlotTy_eq her.symm) a) (hH ▸ b)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_unpackRightProd_singleton {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀]) (a : rightProdType (xs.map ctx.carrier)) :
    unpackRightProd ctx xs a = [⟨τ₀, cast (by rw [h_in]; rfl) a⟩] := by subst h_in; rfl

theorem sm_popCallValListBinds_singleton_eq {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBinds false xs cur₀ = popCallValBinds false τ₀ cur₀ := by
  subst h_in; rw [popCallValListBinds.eq_def]; dsimp only; rw [popCallValListBinds.eq_def]
  cases popCallValBinds false τ₀ cur₀; simp

theorem sm_ownCallValListCore_singleton_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (τ₀ : SymTy) {xs : List SymTy} (h_in : xs = [τ₀])
    (a₀ : ctx.carrier τ₀) (args : SpecList (MrValue × _root_.MiniRust.Ty)) (cur₀ : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false false xs [⟨τ₀, a₀⟩] args cur₀ =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false false [τ₀] [⟨τ₀, a₀⟩] args cur₀ := by
  subst h_in; rfl

theorem sm_ownCallValCore_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut inProjAdt : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut inProjAdt τ a_l1 mv ty_mr cur =
      OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr := by
  rw [ownCallValCore.eq_def]; simp [hnb]

theorem sm_popCallValBinds_borrowFree {underMut : Bool} (τ : SymTy) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    popCallValBinds underMut τ cur = (true, cur) := by
  rw [popCallValBinds.eq_def]; simp [hnb]

theorem sm_ownBorrowFreeArg_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) :
    OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr ⊢@{IProp GF}
      iprop(∃ a_hi : H.HiTy, ⌜ty_mr = H.semInterp.resolvedTy.ty ∧ bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.hiOwnVal γt a_hi mv) := by
  unfold OwnBorrowFreeArg; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

theorem sm_ownBorrowFreeArg_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) (a_hi : H.HiTy)
    (hrel : bridge.rel τ H hres a_l1 a_hi) :
    H.hiOwnVal γt a_hi mv ⊢@{IProp GF} OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv H.semInterp.resolvedTy.ty := by
  unfold OwnBorrowFreeArg; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; iintro Hval; iexists a_hi; isplitr; · { ipureintro; exact ⟨rfl, hrel⟩ }; iexact Hval

theorem sm_ownCallArgs_1 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀]) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv0 : MrValue) (ty0 : _root_.MiniRust.Ty),
        ⌜args = [(mv0, ty0)]⌝ ∗
        (let (ok, cur_rem) := popCallValBinds false τ₀ binds.toCursor
         iprop(⌜ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧ cur_rem.shrBinds ρ = []⌝ ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₀
             (cast (by rw [h_in]; rfl) binds.a_args) mv0 ty0 binds.toCursor)) := by
  unfold OwnCallArgs; dsimp only
  rw [sm_unpackRightProd_singleton ctx h_in binds.a_args, sm_popCallValListBinds_singleton_eq h_in binds.toCursor,
      sm_ownCallValListCore_singleton_eq env ctx bridge opaqueSpec γt τ₀ h_in]
  cases popCallValBinds false τ₀ binds.toCursor with
  | mk ok cur_rem =>
    dsimp only; iintro ⟨%hrem, Hcore⟩
    cases args with
    | nil => irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
    | cons p0 rest =>
      cases rest with
      | cons _ _ =>
        rcases p0 with ⟨mv, ty_mr⟩; irevert Hcore
        rw [ownCallValListCore.eq_def]; dsimp only; rw [ownCallValListCore.eq_def]; dsimp only
        split
        · iintro ⟨_, %hf⟩; exact False.elim hf
        · iintro %hf; exact False.elim hf
      | nil =>
        rcases p0 with ⟨mv, ty_mr⟩; irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only
        split
        · rw [ownCallValListCore.eq_def]; dsimp only; rw [cast_eq]
          iintro ⟨Hc, _⟩; iexists mv, ty_mr; isplitr; { ipureintro; rfl }; isplitr; { ipureintro; exact hrem }; iexact Hc
        · iintro %hf; exact False.elim hf

theorem sm_ownCallRet_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (τ_out : SymTy) (h_out : info.sig.output = τ_out) (hnb : τ_out.hasBorrows = false)
    {H_out : HiTyRel T GF Eff pc} (hres : env.resolve? τ_out = some H_out)
    (a_hi : H_out.HiTy)
    (hrel : bridge.rel τ_out H_out hres (cast (by rw [h_out]) a_ret) a_hi) :
    H_out.hiOwnVal γt a_hi rv ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec {} γt a_ret rv := by
  unfold OwnCallRet; iintro Hval; iexists H_out.semInterp.resolvedTy.ty
  have hpop : popCallValBinds false info.sig.output ({} : CallBindCursor T GF Eff pc) = (true, {}) := by
    rw [h_out, sm_popCallValBinds_borrowFree τ_out {} hnb]
  have hcore_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₁ a₁ rv H_out.semInterp.resolvedTy.ty {} =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₂ a₂ rv H_out.semInterp.resolvedTy.ty {} := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  rw [hpop, hcore_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      sm_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false false τ_out _ rv _ {} hnb]
  dsimp only; isplitr; { ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ }
  iapply (sm_ownBorrowFreeArg_intro env ctx bridge γt τ_out _ rv hres a_hi hrel); iexact Hval

theorem sm_ownCallValCore_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar)
    (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut false (.ref ρ inner .Mut) a_l1 mv ty_mr cur =
      let (ob, _) := popCallMutBind underMut cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
            ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.H_in = H_in ∧ bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
            (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place) := by
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [ownCallValCore.eq_def]; simp [h_mut, hne_er, hnb]; cases popCallMutBind underMut cur ρ; rfl

theorem sm_ownCallValCore_ref_mut_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : MutPlaceBind T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) (hpop : popCallMutBind false cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.H_in = H_in ∧ bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place) := by
  rw [sm_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]
  dsimp only; split; · { rename_i hnone; rw [hres] at hnone; cases hnone }; · { rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl }

theorem sm_ownCallValCore_ref_mut_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) (hpop : popCallMutBind false cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [sm_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]

theorem sm_popCallValBinds_ref_mut_borrowFree {underMut : Bool} {ρ : RegionVar} {inner : SymTy}
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    popCallValBinds underMut (.ref ρ inner .Mut) cur =
      let (ob, cur₁) := popCallMutBind underMut cur ρ; match ob with | none => (false, cur₁) | some _ => (true, cur₁) := by
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [popCallValBinds.eq_def]; simp [h_mut, hne_er, hnb]; cases popCallMutBind underMut cur ρ; rfl

theorem sm_ownCallValCore_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar)
    (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut false (.ref ρ inner .Shared) a_l1 mv ty_mr cur =
      let (ob, _) := popCallShrBind cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ hH : b.H_in = H_in,
            ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
            (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  have h_sh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]; simp [h_sh, hnb]; cases popCallShrBind cur ρ; rfl

theorem sm_ownCallValCore_ref_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : ShrPlaceBind T GF Eff pc)
    (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ hH : b.H_in = H_in,
        ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  rw [sm_ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]
  dsimp only; split; · { rename_i hnone; rw [hres] at hnone; cases hnone }; · { rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl }

theorem sm_ownCallValCore_ref_shr_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [sm_ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]

theorem sm_popCallValBinds_ref_shr_borrowFree {underMut : Bool} {ρ : RegionVar} {inner : SymTy}
    (cur : CallBindCursor T GF Eff pc) (_hnb : inner.hasBorrows = false) :
    popCallValBinds underMut (.ref ρ inner .Shared) cur = let (ob, cur₁) := popCallShrBind cur ρ; (ob.isSome, cur₁) := by
  have h_sh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBinds.eq_def]; simp [h_sh]

theorem sm_ownCallRet_ref_mut_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots) (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (b_ret : MutPlaceBind T GF Eff pc) (elemTy : SymTy) (helem_nb : elemTy.hasBorrows = false)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? elemTy = some H_T)
    (ρ : RegionVar) (hne : ρ ≠ .erased) (h_out : info.sig.output = .ref ρ elemTy .Mut)
    (h_b_in : b_ret.innerTy = elemTy) (h_b_H : b_ret.H_in = H_T)
    (v_in : LLBCVal) (a_hi : H_T.HiTy)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel elemTy H_T hres_T (cast (by rw [h_out]; exact ctx.carrier_ref ρ elemTy .Mut) a_ret) a_hi) :
    (b_ret.loan ↦addr b_ret.place) ∗ H_T.ownHiPlace γt b_ret.place a_hi v_in ∗ PlaceInboundsFor H_T b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec { mutBinds := fun r => if r == ρ then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet; iintro ⟨#Haddr, Hown, #Hinb⟩; iexists (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))
  have hpop_ret : popCallMutBind false retCur ρ = (some b_ret, { mutBinds := fun _ => [] }) := by
    unfold popCallMutBind retCur; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r; split <;> simp_all
  have h_pop_eq : popCallValBinds false info.sig.output retCur = (true, ({ mutBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [h_out, sm_popCallValBinds_ref_mut_borrowFree _ hne helem_nb, hpop_ret]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₁ a₁ rv (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₂ a₂ rv (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      sm_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ elemTy _ rv _ retCur hne helem_nb, hpop_ret]
  dsimp only; split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'; rw [hres_T] at h'; cases h'
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    iexists v_in, a_hi; isplitr; · ipureintro; refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], h_b_H, by simpa using hp.2.2⟩
    isplitr; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iexact Hinb

private theorem sm_list_map_attach_eq {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l <;> simp_all

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem sm_eraseSlotRegions_idem : ∀ tr : SymTraitRef, tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions
    | .clause _ | .selfId => by simp [SymTraitRef.eraseSlotRegions]
    | .parentClause b _ | .itemClause b _ _ => by simp [SymTraitRef.eraseSlotRegions, sm_eraseSlotRegions_idem b]
    | .traitImpl id rs ts cs trs => by
      simp only [SymTraitRef.eraseSlotRegions]
      rw [sm_list_map_attach_eq ts SymTy.eraseSlotTy, sm_list_map_attach_eq trs SymTraitRef.eraseSlotRegions,
          sm_list_map_attach_eq, sm_list_map_attach_eq, List.map_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; sm_eraseSlotTy_idem t
      · exact List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; sm_eraseSlotRegions_idem r
    | .builtinOrAuto tid assocTys => by
      simp only [SymTraitRef.eraseSlotRegions]
      rw [sm_list_map_attach_eq assocTys (fun p => (p.1, p.2.eraseSlotTy)),
          sm_list_map_attach_eq (assocTys.map (fun p => (p.1, p.2.eraseSlotTy))) (fun p => (p.1, p.2.eraseSlotTy)),
          List.map_map]
      congr 1
      exact List.map_congr_left fun ⟨a, t⟩ ht =>
        have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
        Prod.ext rfl (sm_eraseSlotTy_idem t)
  termination_by tr => sizeOf tr

  theorem sm_eraseSlotTy_idem : ∀ t : SymTy, t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy
    | .scalar _ | .typeVar _ | .fnDef _ _ | .never => by simp [SymTy.eraseSlotTy]
    | .tuple elems => by
      simp only [SymTy.eraseSlotTy]
      rw [sm_list_map_attach_eq elems SymTy.eraseSlotTy, sm_list_map_attach_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; sm_eraseSlotTy_idem e
    | .array e _ | .slice e | .box e | .pattern e _ | .rawPtr e _ => by
      rw [SymTy.eraseSlotTy.eq_def, SymTy.eraseSlotTy.eq_def]; simp [sm_eraseSlotTy_idem e]
    | .ref _ e _ => by
      have h1 : ∀ r' e' k', (SymTy.ref r' e' k').eraseSlotTy = e'.eraseSlotTy := fun _ _ _ => by
        rw [SymTy.eraseSlotTy.eq_def]
      rw [h1]; exact sm_eraseSlotTy_idem e
    | .fnPtr inputs output => by
      simp only [SymTy.eraseSlotTy]
      rw [sm_list_map_attach_eq inputs SymTy.eraseSlotTy, sm_list_map_attach_eq, List.map_map]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; sm_eraseSlotTy_idem e))
        (sm_eraseSlotTy_idem output)
    | .adt id rs ts cs trs => by
      simp only [SymTy.eraseSlotTy]
      rw [sm_list_map_attach_eq ts SymTy.eraseSlotTy, sm_list_map_attach_eq trs SymTraitRef.eraseSlotRegions,
          sm_list_map_attach_eq, sm_list_map_attach_eq, List.map_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; sm_eraseSlotTy_idem e
      · exact List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; sm_eraseSlotRegions_idem r
    | .traitType tr _ => by simp [SymTy.eraseSlotTy, sm_eraseSlotRegions_idem tr]
  termination_by t => sizeOf t
end

theorem sm_ownMutBindPlace_erase_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (mtxTy : SymTy)
    (H_mtx : HiTyRel T GF Eff pc) (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (hsized : H_mtx.semInterp.resolvedTy.pointee.layout.isSized = true)
    (her_mtx : SpinMutexEraseCompat env ctx bridge mtxTy H_mtx)
    (her_b : b.innerTy.eraseSlotTy = mtxTy.eraseSlotTy)
    (hH_b : b.H_in = H_mtx) (hal_b : b.place.aligned = true)
    (v_in : LLBCVal) (a_hi : H_mtx.HiTy) (a_slot : ctx.carrier mtxTy.eraseSlotTy)
    (hrel : bridge.rel mtxTy H_mtx hres_mtx (cast (ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy)) a_slot) a_hi) :
    (b.loan ↦addr b.place) ∗ H_mtx.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_mtx b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b mtxTy.eraseSlotTy a_slot := by
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i hres_b
    iintro ⟨#Haddr, Hown, #Hinb⟩
    icases H_mtx.hi_load_val_hiPlace γt b.place a_hi v_in hsized $$ Hown with ⟨%mv_in, Hpts, _, _⟩
    iexists mv_in, H_mtx.semInterp.resolvedTy.ty
    isplitr; · ipureintro; exact hal_b
    isplitr; · iexact Haddr
    isplitl [Hpts]; · iexact Hpts
    rw [hH_b]; iexact Hinb
  · rename_i H' hres_b
    obtain ⟨hH, hrel'⟩ := her_mtx b.innerTy H' her_b hres_b
    subst hH
    have he_er : mtxTy.eraseSlotTy.eraseSlotTy = b.innerTy.eraseSlotTy := by rw [sm_eraseSlotTy_idem, her_b]
    rw [dite_eq_left he_er]
    iintro ⟨#Haddr, Hown, #Hinb⟩; iexists v_in, a_hi
    isplitr
    · ipureintro; refine ⟨hal_b, ?_⟩
      have hc_eq : cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_slot =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq her_b.symm)
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy)) a_slot) := by
        rw [cast_cast]
      rw [hc_eq]; exact hrel' _ a_hi ⟨hres_mtx, hrel⟩
    isplitr; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iexact Hinb

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sm_evalHiCarrier_eraseSlotTy_eq {Eff : _root_.ITree.Effect.{0}}
    (krate : Crate) (fd : FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) (adtMap : AdtCarrierMap)
    (t : SymTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts t.eraseSlotTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts t adtMap 64 := by
  let l1 : CrateL1Env Eff krate fd adtMap 64 := {}
  let ctx0 : PolyTyCtx Eff krate fd :=
    { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts, dicts := dicts,
      adtMap := adtMap, aliasFuel := 64,
      adtCodec := l1.adtCodecOf tyCarriers constVals layouts dicts,
      copyOracle := l1.copyOracleOf tyCarriers constVals layouts dicts }
  exact ctx0.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem t)

theorem sm_popCallMutBind_false_nested {cur cur' : CallBindCursor T GF Eff pc}
    {ρ : RegionVar} {b : MutPlaceBind T GF Eff pc} (h : popCallMutBind false cur ρ = (some b, cur')) :
    cur'.nestedMutBinds = cur.nestedMutBinds := by
  unfold popCallMutBind at h; cases hlist : cur.mutBinds ρ <;> rw [hlist] at h <;> cases h; rfl

theorem sm_ownMainSlotTuple_direct_singleton_mpr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (dirLen projLen nestLen : Nat) (hd1 : dirLen = 1) (hp0 : projLen = 0) (hn0 : nestLen = 0)
    (b : MutPlaceBind T GF Eff pc) (τ : SymTy) (x : ctx.carrier τ) :
    OwnMutBindPlace env ctx bridge γt b τ x ⊢@{IProp GF}
      OwnMainSlotTuple env ctx bridge γt dirLen projLen nestLen [b] [] (fun _ _ => iprop(emp)) [⟨τ, x⟩] := by
  subst hd1; subst hp0; subst hn0
  simp only [OwnMainSlotTuple, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
  iintro H; isplitl [H]; · isplitl [H]; { iexact H }; itrivial
  · isplitr <;> (try isplitr) <;> itrivial

theorem sm_backTupleSpecAux_single {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) {ρ : RegionVar} (regs : List RegionVar) (hdag : regs = [ρ])
    (hni : info.sig.nestedInnerRegions.contains ρ = false)
    (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))) :
    BackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur wirePreds γt regs backs =
      MainBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni, Bool.false_eq_true, ↓reduceIte]) backs) := by
  subst hdag; rw [BackTupleSpecAux.eq_def]; dsimp only; simp only [hni, Bool.false_eq_true]; rfl

omit [LLBCBaseGS GF] in
theorem sm_extract_ptr_meta_nz_of_frame_args1
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 : LocalName)
    (ap0 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [a0] [ap0] [(.Ptr p0.ptr, .Ptr (.Ref rk pi))] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0] [ap0] [(.Ptr p0.ptr, .Ptr (.Ref rk pi))] := by
  unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩; iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_meta_nz : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.safePointee; dsimp only [PtrType.metaKind]; rw [hmk]
    iintro ⟨_, %hnone, %sz', %al', %⟨_, _, _, hnz, _, _⟩⟩
    rcases hme : p0.ptr.metadata with _ | _
    · ipureintro; exact ⟨rfl, hnz⟩
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_nz $$ Hv with %hm; isplitr; · ipureintro; exact hm
  isplitl [Htok Hpts']; · iunfold live_frame_arg_pts; iexists id, sz, al, cty; isplitr; { ipureintro; exact hp }; iframe Htok Hpts'
  iexact Hnil

theorem sm_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hno : info.sig.hasNonStaticMutSignature = false)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (by simp [hno]) a_ret) rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        ShrReturnWands binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · rename_i ht; rw [hno] at ht; cases ht
  · simp [cast_cast]

end SpinMutexOpsWPHelpers

/-! ## Section 2: `SpinMutex<T>::new(val : T) -> SpinMutex<T>` (`SpinMutexInvMagicSub` & `SpinMutexEffDispatch`) -/

section SpinMutexNewSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Consuming-polarity `Inv`-free `wpWith` `LFnSpec` for `SpinMutex::new(val)` (`[P1-2]`):
    `Inv x` is supplied by the caller's `SpinMutexInvMagicSub` rather than `⊢ Inv x`. -/
noncomputable def spinMutexNewInvWpSpec {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff'] (MSpecs : MagicSpecs GF Eff')
    (TermPost : TerminationInfo → IProp GF) (Φ : MutexId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_new_itree (Eff := Eff') x) Φ))
    (fun γt rv => iprop(∃ a : SpinMutexId, (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a rv ∗ Φ a.mutexId))

theorem spinMutexNewInvWp_lfn_wp_of_auth {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff'] (MSpecs : MagicSpecs GF Eff')
    (ims : SpinMutexInvMagicSub GF Eff' H_T.HiTy Inv MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : MutexId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue) :
    (∀ mid : MutexId, lfn_wp pc TermPost func (spinMutexNewAuthSpec cfg Inv γt_canon mtxSem br x mv_in mid)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexNewInvWpSpec cfg Inv γt_canon mtxSem br MSpecs TermPost Φ x mv_in) := by
  unfold lfn_wp live_fn_wp; dsimp only [spinMutexNewInvWpSpec, spinMutexNewAuthSpec, spinMutexUnsyncSpec]
  iintro Hauth %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    %hp ⟨⟨⟨%ha, Hhi, Hwp⟩, Hpu⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (wpWith_spin_mutex_new_inv_consume ims x Φ) $$ Hwp with ⟨%mid, Hinv, HΦ⟩; imodintro
  ihave Hauth_mid := Hauth $$ %mid
  iapply Hauth_mid $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    [] [Hhi Hinv Hpu Hpool] Hret Hargs Hdst [HΦ Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]; { isplitl [Hhi Hinv]; { isplitr; { ipureintro; exact ha }; iframe Hhi Hinv }; iexact Hpu }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨⟨⟨%a, %ha_id, Hhi'⟩, Hpu'⟩, Hpool'⟩ Hpts
    iapply Hcont $$ [] [Hhi' HΦ Hpu' Hpool'] Hpts; { ipureintro; exact hjmp }
    isplitr [Hpool']; { isplitr [Hpu']; { iexists a; rw [ha_id]; iframe Hhi' HΦ }; iexact Hpu' }; iexact Hpool'

/-- Lift `spinMutexNewAuthSpec` into `aeneasSigFnSpec` via `SpinMutexInvMagicSub` for arbitrary `Inv` (`[P1-2]`). -/
theorem spinMutexNew_aeneasSigFnSpec_of_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = mtxTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_mtx : ctx.carrier mtxTy = MutexId)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hs_T : HiSend H_T)
    (hres_T : env.resolve? elemTy = some H_T) (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi → cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (x : H_T.HiTy) (mv_in : MrValue) (mid : MutexId),
      lfn_wp pc TermPost func (spinMutexNewAuthSpec cfg Inv γt_canon mtxSem br x mv_in mid)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let x_val : Val := cast hcar_el (cast (by rw [hsigIn]; rfl) a_args)
            cast (by rw [hnoMut, hsigOut, hcar_mtx]; rfl) (spin_mutex_new_itree (Eff := Eff) x_val))
          binds opaqueSpec) := by
  let _ := hs_T; unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args elemTy hsigIn) $$ HownArgs with ⟨%mv_in, %ty_in, %hargs_eq, _, Harg_hd⟩
  subst hargs_eq; irevert Harg_hd
  rw [sm_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false false elemTy _ mv_in ty_in binds.toCursor helem_nb]
  iintro Harg_hd; icases (sm_ownBorrowFreeArg_elim env ctx bridge γt elemTy _ mv_in ty_in hres_T) $$ Harg_hd with ⟨%a_x, %⟨hty_in, hrel_x⟩, Hval_x⟩
  subst hty_in; have hval_eq : cast hHi_T a_x = cast hcar_el (cast (by rw [hsigIn]; rfl) binds.a_args) := hbr_T _ a_x hrel_x
  have h_it_cast :
      cast (by rw [hnoMut, hsigOut, hcar_mtx]; rfl :
          _root_.ITree.ITree (termE ⊕ₑ Eff) MutexId = _root_.ITree.ITree (termE ⊕ₑ Eff)
            (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output))
        (spin_mutex_new_itree (Eff := Eff) (cast hcar_el (cast (by rw [hsigIn]; rfl) binds.a_args))) =
      cast (by rw [hnoMut, hsigOut, hcar_mtx]; rfl) (spin_mutex_new_itree (Eff := Eff) (cast hHi_T a_x)) := by rw [hval_eq]
  let Φ_mid : MutexId → IProp GF := fun mid =>
    binds.Ψ (cast (by rw [hnoMut, hsigOut, hcar_mtx]; rfl :
      MutexId = if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) mid)
  have hwp_cast :
      wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hnoMut, hsigOut, hcar_mtx]; rfl) (spin_mutex_new_itree (Eff := Eff) (cast hHi_T a_x))) binds.Ψ =
        wpWith (MSpecs γt) ⊤ TermPost (spin_mutex_new_itree (Eff := Eff) (cast hHi_T a_x)) Φ_mid := sm_wpWith_cast_eq _ _ _ binds.Ψ
  irevert Hwp; dsimp only; rw [h_it_cast, hwp_cast]; iintro Hwp
  iapply threadWP_fupd
  imod (wpWith_spin_mutex_new_inv_consume (ims γt) (cast hHi_T a_x) Φ_mid) $$ Hwp with ⟨%mid, Hinv_v, HΦ⟩
  imodintro
  have hinv_eq : Inv (cast hHi_T.symm (cast hHi_T a_x)) = Inv a_x := by rw [cast_cast, cast_eq]
  irevert Hinv_v; rw [hinv_eq]; iintro Hinv_x
  ihave Hnew := Hcore $$ %a_x %mv_in %mid
  iapply Hnew $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv_in, H_T.semInterp.resolvedTy.ty)])
    %callee_ret_ty [] [Hval_x Hinv_x Hpool_u Hpool] Hret Hargs Hdst [HΦ Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexNewAuthSpec spinMutexUnsyncSpec
      isplitr [Hpool_u]
      · isplitr; · { ipureintro; rfl }
        isplitl [Hval_x]; · { iexact Hval_x }
        iexact Hinv_x
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold spinMutexNewAuthSpec at Hpost; iunfold spinMutexUnsyncSpec at Hpost
    icases Hpost with ⟨⟨%a, %ha_id, Hhi_mtx⟩, Hpool_u'⟩
    let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut, hcar_mtx]) a.mutexId
    let res_val : (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out
    have hΦ_eq : Φ_mid mid = binds.Ψ res_val := by
      rw [← ha_id]; dsimp only [Φ_mid, res_val, a_out]; congr 1; apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    irevert HΦ; rw [hΦ_eq]; iintro HΦ
    iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_mtx Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        iexists res_val, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; · { iexact HΦ }
        isplitl [Hpool_u']; · { iexact Hpool_u' }
        dsimp only [res_val]; rw [sm_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hhi_mtx]
        · subst hH_mtx
          have hrel_m : bridge.rel mtxTy (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) hres_mtx (cast (by rw [hsigOut]) a_out) a := by
            apply (hbr_mtx _ a).mpr; dsimp only [a_out]; symm; exact eq_of_heq (((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _))
          iapply (sm_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info _ rv mtxTy hsigOut hmtx_nb hres_mtx a hrel_m)
          iexact Hhi_mtx
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `SpinMutex<T>::new(val : T) -> SpinMutex<T>` via `SpinMutexEffDispatch` (`[P1-1]`). -/
noncomputable def spinMutexNewPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : SpinMutexEffDispatch Eff) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy mtxTy : SymTy) (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = mtxTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    match dispatch (evalHiCarrier krate fd tc cv d elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported SpinMutex<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : SpinMutexE Val -< Eff := subVal
      let x_val : Val := cast hEq (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param)
      cast (by
        simp only [ReturnAndBackTuple, hinf]
        have hc : evalHiCarrier krate fd tc cv d info.sig.output adtMap = MutexId := by
          rw [hsigOut]; exact hmtx_car tc cv lay d
        simp [hnoMut, hc]) (spin_mutex_new_itree (Eff := Eff) x_val)

/-- Lift `spinMutexNewAuthSpec` into `aeneasPolyFnSpec` via `SpinMutexEffDispatch` (`[P1-1]`)
    and `SpinMutexInvMagicSub` (`[P1-2]`, arbitrary `Inv`). -/
theorem spinMutexNew_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = mtxTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    {Val : Type} (subVal : SpinMutexE Val -< Eff) (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hs_T : HiSend H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi → cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (x : H_T.HiTy) (mv_in : MrValue) (mid : MutexId),
      lfn_wp pc TermPost func (spinMutexNewAuthSpec cfg Inv γt_canon mtxSem br x mv_in mid)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (spinMutexNewPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car)
          binds hadt opaqueSpec) := by
  letI : SpinMutexE Val -< Eff := subVal
  let hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId := by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _
  have hSig := spinMutexNew_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info elemTy mtxTy hsigIn hsigOut hnoMut hact helem_nb hmtx_nb hcar_el hcar_mtx
    hs_T hres_T hres_mtx cfg Inv hHi_T ims γt_canon mtxSem br hH_mtx hbr_T hbr_mtx binds func opaqueSpec
  have heq :
      aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
        (fun a_args =>
          let x_val : Val := cast hcar_el (cast (by rw [hsigIn]; rfl) a_args)
          cast (by rw [hnoMut, hsigOut, hcar_mtx]; rfl) (spin_mutex_new_itree (Eff := Eff) x_val))
        binds opaqueSpec =
      aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (spinMutexNewPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car)
        binds hadt opaqueSpec := by
    unfold aeneasPolyFnSpec spinMutexNewPolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have hx : cast ((congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_el (cast (by rw [hsigIn]; rfl) a_args) := by
      apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    rw [hx]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [← heq]; exact hSig

/-- Per-instantiation `ValidHiInst` resolution bundle for `SpinMutex<T>::new` (`[P1-1]`, `[P1-2]`). -/
structure SpinMutexNewConcreteResolved {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (dispatch : SpinMutexEffDispatch Eff) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (elemTy mtxTy : SymTy)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  Val      : Type
  subVal   : SpinMutexE Val -< Eff
  hcar_el  : hvalid.ctx.carrier elemTy = Val
  hdisp    : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
    some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩
  H_T      : HiTyRel T GF Eff pc
  hs_T     : HiSend H_T
  H_mtx    : HiTyRel T GF Eff pc
  hres_T   : hvalid.env.resolve? elemTy = some H_T
  hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx
  cfg      : SpinMutexLayoutCfg T pc H_T
  Inv      : H_T.HiTy → IProp GF
  hHi_T    : H_T.HiTy = Val
  ims      : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt)
  γt_canon : LLBCThreadId
  mtxSem   : SemTyInterp T GF pc
  br       : SpinMutexSemBridge cfg mtxSem
  hH_mtx   : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br
  hbr_T    : ∀ a b, hvalid.bridge.rel elemTy H_T hres_T a b → cast hHi_T b = cast hcar_el a
  hbr_mtx  : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
    (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl)

/-- Package polymorphic `SpinMutex<T>::new(val) -> SpinMutex<T>` as an `ExternFunCharon`
    via `SpinMutexEffDispatch` (`[P1-1]`), `SpinMutexInvMagicSub` (`[P1-2]`), and guarded `hResolved`. -/
noncomputable def mkSpinMutexNewExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = mtxTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexNewConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn⌝ -∗
        ∀ (x : rw.H_T.HiTy) (mv_in : MrValue) (mid : MutexId),
          lfn_wp pc TermPost mfn (spinMutexNewAuthSpec rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br x mv_in mid))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn → SpinMutexNewConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  { funId := funId, fd := fd, hfind := hfind, adtMap := adtMap, aliasFuel := aliasFuel, l1Env := l1Env,
    info := info, hinf := hinf, pureShrOk := true,
    fModel := spinMutexNewPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car,
    hSound := by
      iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
      let rw := hResolved hvalid hadt fnName mfn hkey hfn
      iapply (spinMutexNew_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf dispatch elemTy mtxTy
        hsigIn hsigOut hnoMut hact helem_nb hmtx_nb hadt hmtx_car rw.subVal rw.hcar_el rw.hdisp
        rw.hs_T rw.hres_T rw.hres_mtx rw.cfg rw.Inv rw.hHi_T rw.ims rw.γt_canon rw.mtxSem rw.br rw.hH_mtx rw.hbr_T rw.hbr_mtx binds mfn fnEnv.opaqueSpec)
      iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
      · isplitr; · { iexact Hsglob }; iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn⟩ }

end SpinMutexNewSection

/-! ## Section 3: `SpinMutex<T>::get_mut(&'0 mut self) -> &'0 mut T` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section SpinMutexGetMutSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_cast4_eq {A B C D E : Type}
    (hAB : A = B) (hBC : B = C) (hCD : C = D) (hDE : D = E) (hAE : A = E) (x : A) :
    cast hDE (cast hCD (cast hBC (cast hAB x))) = cast hAE x := by
  subst hAB; subst hBC; subst hCD; subst hDE; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sm_cast_bind_pure_heq {A₁ A₂ B₁ B₂ Val Mid : Type}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (h₁ : A₁ = Val) (h₂ : Mid = B₁) (h₃ : A₂ = Val) (h₄ : Mid = B₂)
    (k : Val → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) (m : Mid) :
    HEq
      (fun a : A₁ => (k (cast h₁ a) >>= fun () => pure (cast h₂ m)))
      (fun a : A₂ => (k (cast h₃ a) >>= fun () => pure (cast h₄ m))) := by
  subst hA; subst hB; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sm_get_mut_itree_cast {El Val O_l O_r B_l B_r A_l A_r C_l C_r R : Type}
    (hEl : El = Val) (hO : O_l = O_r) (hB : B_l = B_r) (hA : A_l = A_r) (hC : C_l = C_r)
    (subL : SpinMutexE El -< Eff) (subR : SpinMutexE Val -< Eff) (hSub : HEq subL subR)
    (mid_l mid_r : MutexId) (hmid : mid_l = mid_r)
    (hR_l : _root_.ITree.ITree (termE ⊕ₑ Eff) (O_l × B_l) = R) (hR_r : _root_.ITree.ITree (termE ⊕ₑ Eff) (O_r × B_r) = R)
    (ho_l : El = O_l) (ho_r : Val = O_r) (hi_l : A_l = El) (hco_l : MutexId = C_l) (hi_r : A_r = Val) (hco_r : MutexId = C_r)
    (hB_l : (A_l → _root_.ITree.ITree (termE ⊕ₑ Eff) C_l) = B_l)
    (hB_r : (A_r → _root_.ITree.ITree (termE ⊕ₑ Eff) C_r) = B_r) :
    cast hR_l (@spin_mutex_get_mut_back_closure_itree Eff El subL mid_l >>= fun (x_old, k_unit) =>
      pure (cast ho_l x_old, cast hB_l (fun a_in => k_unit (cast hi_l a_in) >>= fun () => pure (cast hco_l mid_l)))) =
    cast hR_r (@spin_mutex_get_mut_back_closure_itree Eff Val subR mid_r >>= fun (x_old, k_unit) =>
      pure (cast ho_r x_old, cast hB_r (fun a_in => k_unit (cast hi_r a_in) >>= fun () => pure (cast hco_r mid_r)))) := by
  subst hEl; subst hO; subst hB; subst hA; subst hC; subst hmid; cases hSub; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sm_prod_heq_right {A B₁ B₂ : Type} (hB : B₁ = B₂) (a : A) (b₁ : B₁) (b₂ : B₂)
    (hb : HEq b₁ b₂) : HEq (a, b₁) (a, b₂) := by
  subst hB; cases hb; rfl

/-- Post-`B3a` Item-6 consuming-`wpWith` `MainBackClosureSpec` (`naPool`, `OwnMainSlotTuple`,
    `wpWith ... (cl a_in) Ψ_back -∗ |={⊤}=> ∃ a_out, naPool ∗ OwnMainSlotTuple ∗ Ψ_back a_out`). -/
noncomputable def SmOpsMainBackClosureSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (_opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : CallBindCursor T GF Eff pc)
    (wirePreds : DagWirePreds T GF Eff pc ctx) (γt : LLBCThreadId) (ρ : RegionVar)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap) : IProp GF :=
  let inDirLen := (info.sig.output.directMutSlotTysAt ρ).length
  let inProjLen := (info.sig.output.projMutSlotTysAt ρ).length
  let inNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
  let outDirLen := (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
  let outProjLen := (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
  let outNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
  iprop(∀ (a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier)) (Ψ_back : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
    NaPool γt (↑unsyncN) -∗
    OwnMainSlotTuple env ctx bridge γt inDirLen inProjLen inNestLen
      (retCur.mutBinds ρ) (retCur.nestedMutBinds ρ) (fun τ a => wirePreds.mainInWire ρ τ a) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in) -∗
    wpWith (MSpecs γt) ⊤ TermPost (cl a_in) Ψ_back -∗
    |={⊤}=> ∃ a_out, NaPool γt (↑unsyncN) ∗
      OwnMainSlotTuple env ctx bridge γt outDirLen outProjLen outNestLen
        (binds.mutBinds ρ) (binds.nestedMutBinds ρ) (fun τ a => wirePreds.mainOutWire ρ τ a) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out) ∗
      Ψ_back a_out)

/-- Post-`B3a` Item-6 consuming-`wpWith` `aeneasSigFnSpec` (arbitrary `Inv`, zero `hInv_emp`). -/
noncomputable def smOpsB3aSigFnSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar)
    (f : rightProdType (info.sig.inputs.map ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) : LFnSpec GF where
  Pre γt args := iprop(OwnCallArgs env ctx bridge opaqueSpec binds γt args ∗ NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (f binds.a_args) binds.Ψ)
  Post γt rv := iprop(∃ (res : if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
      (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
      (a_ret : ctx.carrier info.sig.output)
      (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap),
    ⌜HEq res (a_ret, cl)⌝ ∗ binds.Ψ res ∗ NaPool γt (↑unsyncN) ∗
    OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
    SmOpsMainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl ∗
    ShrReturnWands binds retCur γt)

/-- Lift `spinMutexGetMutAuthSpec` via `SpinMutexInvMagicSub` into pre-`B3a` `aeneasSigFnSpec`:
    acquisition (`SpinMutexE.acquire`) consumes `Inv x` via `ims.acquire_consume`;
    `hInv_back` is scoped solely to pre-`B3a` introducing `MainBackClosureSpec` (`spinMutexGetMut_postB3a_sig_wp`
    eliminates it completely via `ims.release_consume`). -/
theorem spinMutexGetMut_aeneasSigFnSpec_of_auth {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (rs : ∀ γt, SpinMutexReleaseStep GF Eff Val (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut])
    (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ])
    (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_mtx : ctx.carrier mtxTy = MutexId)
    {H_T H_mtx : HiTyRel T GF Eff pc}
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (hInv_back : ∀ y : H_T.HiTy, ⊢@{IProp GF} Inv y)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (her_mtx : SpinMutexEraseCompat env ctx bridge mtxTy H_mtx)
    (_hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal),
      lfn_wp pc TermPost func
        (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
            let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
                (ctx.carrier info.sig.output ×
                  BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :=
              (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid >>= fun (x_old, k_unit) =>
                let x_ret : ctx.carrier info.sig.output :=
                  cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
                let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
                    (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
                  fun a_in =>
                    let x_new : Val := cast (by
                      have hc : ctx.carrier elemTy.eraseSlotTy = ctx.carrier elemTy :=
                        ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
                      rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                    (k_unit x_new >>= fun () =>
                      pure (cast (by
                        have hc : ctx.carrier mtxTy.eraseSlotTy = ctx.carrier mtxTy :=
                          ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy)
                        rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid))
                let bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
                  cast (by
                    unfold BackClosureTuple; rw [hdag]
                    dsimp only [List.map, rightProdType, BackRegionClosure]
                    exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl
                pure (x_ret, bk))
            cast (by rw [hmut_true]; rfl) it_raw)
          binds opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args (.ref ρ mtxTy .Mut) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (sm_ownCallValCore_ref_mut_none_false env ctx bridge opaqueSpec γt ρ mtxTy _ mv_arg ty_arg
          binds.toCursor cur₁ hne hmtx_nb hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      icases (sm_ownCallValCore_ref_mut_elim env ctx bridge opaqueSpec γt ρ mtxTy _ mv_arg ty_arg
          binds.toCursor cur₁ b hne hmtx_nb hpop hres_mtx) $$ Harg_hd with
        ⟨%v_mtx, %a_mtx, %⟨hmv, hty_mr, hal_b, her_b, hH_b, hrel_mtx⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = [] := by
        rw [sm_popCallValBinds_ref_mut_borrowFree _ hne hmtx_nb, hpop] at hrem_pop; exact hrem_pop.2
      have hmut_eq : binds.mutBinds ρ = [b] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem' ρ).1; rw [← hcur₁] at this
          have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hnest_eq : binds.nestedMutBinds ρ = [] := by
        have h0 := (hrem' ρ).2.1; rw [sm_popCallMutBind_false_nested hpop] at h0; exact h0
      have hshr_eq : binds.shrBinds ρ = [] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons _ _ =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with _ hcur₁
          have := (hrem' ρ).2.2; rw [← hcur₁] at this; exact this
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hsized_mtx : H_mtx.semInterp.resolvedTy.pointee.layout.isSized = true := by
        rw [hH_mtx]; dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
        have hpt := Option.some.inj (cfg.hrty_wf.layout_eq.symm.trans cfg.tuple_layout?)
        rw [hpt]; rfl
      have hmk_mtx : H_mtx.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_mtx]; dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
        have hpt := Option.some.inj (cfg.hrty_wf.layout_eq.symm.trans cfg.tuple_layout?)
        rw [hpt]; rfl
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      icases (sm_extract_ptr_meta_nz_of_frame_args1 .Mutable H_mtx.semInterp.resolvedTy.pointee hmk_mtx
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      let a_mtx_id : SpinMutexId := cast (by rw [hH_mtx]; rfl) a_mtx
      have hmid_eq : a_mtx_id.mutexId = cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) binds.a_args)) := by
        exact (hbr_mtx _ a_mtx).mp hrel_mtx
      irevert Hargs; rw [← hfloc_eq, hpt_mtx]; iintro Hargs
      have hown_conv : H_mtx.ownHiPlace γt b.place a_mtx v_mtx ⊢@{IProp GF}
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt b.place a_mtx_id v_mtx := by
        subst hH_mtx; exact .rfl
      have hinb_conv : PlaceInboundsFor H_mtx b.place ⊢@{IProp GF} live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 := by
        rw [hH_mtx, placeInboundsFor_spinMutex]
      icases hown_conv $$ Hown_b with Hown_b'
      icases hinb_conv $$ Hinb_b with #Hinb_b'
      iapply Hcore $$ %b.place %a_mtx_id %v_mtx %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable gcfg.mtxPointee))]) %callee_ret_ty
        [] [Hown_b' Hpool_u Hpool] Hret Hargs Hdst [Hcont Hwp]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold spinMutexGetMutAuthSpec spinMutexUnsyncSpec
          isplitl [Hown_b']; { isplitr; { ipureintro; rfl }; iframe Hown_b' Hinb_b' }; iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost_gm, Hpool'⟩ Hpts_ret
        irevert Hpost_gm; unfold spinMutexGetMutAuthSpec spinMutexUnsyncSpec
        iintro ⟨⟨%x, %v_dt, %hrv, Hown_dt, #Hinb_dt, HInv, Hclose⟩, Hpu'⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc (placeOffset b.place cfg.off_dt)) with ⟨%ℓ_ret, #Haddr_ret⟩
        let x_val : Val := cast hHi_T x
        let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) binds.a_args))
        let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_val
        let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
          fun a_in =>
            let x_new : Val := cast (by
              have hc : ctx.carrier elemTy.eraseSlotTy = ctx.carrier elemTy :=
                ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
              rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
            (spin_mutex_get_mut_back_itree (Eff := Eff) mid x_new >>= fun () =>
              pure (cast (by
                have hc : ctx.carrier mtxTy.eraseSlotTy = ctx.carrier mtxTy :=
                  ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy)
                rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid))
        let bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
          cast (by
            unfold BackClosureTuple; rw [hdag]
            dsimp only [List.map, rightProdType, BackRegionClosure]
            exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
            else ctx.carrier info.sig.output) :=
          cast (by rw [hmut_true]; rfl) (x_ret, bk)
        irevert Hwp
        rw [sm_wpWith_cast_eq (by rw [hmut_true]; rfl) (by rw [hmut_true]; rfl)]
        dsimp only
        rw [wpWith_bind_eq]
        iintro Hwp
        have hinv_x : Inv (cast hHi_T.symm x_val) = Inv x := by dsimp only [x_val]; rw [cast_cast, cast_eq]
        irevert HInv; rw [← hinv_x]; iintro HInv_v
        imod (wpWith_spin_mutex_get_mut_back_closure_inv_consume (ims γt) mid x_val _) $$ [HInv_v Hwp] with Hwp
        · iframe HInv_v Hwp
        dsimp only
        rw [wpWith_pure]
        imod Hwp with HΨ
        imodintro
        let p_dt := placeOffset b.place cfg.off_dt
        let b_ret : MutPlaceBind T GF Eff pc := { innerTy := elemTy, H_in := H_T, place := p_dt, loan := ℓ_ret }
        let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ then [b_ret] else [] }
        iapply Hcont $$ %rv %cth [] [HΨ Hpu' Hown_dt Hclose Hpool'] Hpts_ret
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΨ]; { iexact HΨ }
            isplitl [Hpu']; { iexact Hpu' }
            have h_pair_eq :
                cast (by simp [hmut_true]) res_val = (x_ret, bk) := by
              dsimp only [res_val]; rw [cast_cast, cast_eq]
            unfold OwnCallRetAndBacks; split
            · dsimp only; rw [h_pair_eq]; dsimp only
              isplitl [Hown_dt]
              · have hp_dt_al : p_dt.aligned = true := by simpa [p_dt, placeOffset_aligned] using hal_b
                have hrel_out : bridge.rel elemTy H_T hres_T
                    (cast (by rw [hsigOut]; exact ctx.carrier_ref ρ elemTy .Mut) x_ret) x := by
                  refine (hbr_T _ x).mpr ?_
                  dsimp only [x_ret, x_val]
                  exact (sm_cast4_eq hHi_T _ _ hcar_el hHi_T x).symm
                iapply (sm_ownCallRet_ref_mut_intro env ctx bridge opaqueSpec γt info x_ret rv b_ret elemTy helem_nb H_T hres_T ρ hne hsigOut rfl rfl v_dt x ⟨hrv, hp_dt_al, hrel_out⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hown_dt]; · iexact Hown_dt
                rw [placeInboundsFor_sized_spinMutex_T H_T cfg.hT_lay p_dt]; iexact Hinb_dt
              isplitl [Hclose]
              · unfold BackTupleSpec
                rw [sm_backTupleSpecAux_single env ctx bridge MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt info.outlivesDagOrder hdag hno_ni bk]
                unfold MainBackClosureSpec
                iintro %a_in %Ψ_back Hpool_b Hown_in Hk_back
                have hret_mut : retCur.mutBinds ρ = [b_ret] := by simp [retCur]
                have hret_nest : retCur.nestedMutBinds ρ = [] := rfl
                have hin_dir1 : (info.sig.output.directMutSlotTysAt ρ).length = 1 := by
                  rw [hsigOut, SymTy.directMutSlotTysAt.eq_def]; simp
                have hin_proj0 : (info.sig.output.projMutSlotTysAt ρ).length = 0 := by
                  rw [hsigOut, SymTy.projMutSlotTysAt.eq_def]; rfl
                have hin_nest0 : (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length = 0 := by
                  rw [hno_ni]; rfl
                irevert Hown_in
                rw [hret_mut, hret_nest]
                have ha_in_unpack :
                    unpackRightProd ctx (mainInSlotTysAt info ρ) a_in =
                      [⟨elemTy.eraseSlotTy, cast (by rw [hmi_eq]; rfl) a_in⟩] :=
                  sm_unpackRightProd_singleton ctx hmi_eq a_in
                rw [ha_in_unpack]
                simp only [OwnMainSlotTuple, hin_dir1, hin_proj0, hin_nest0, List.take_succ_cons,
                  List.take_zero, List.drop_succ_cons, List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
                iintro ⟨⟨Hslot_in, _⟩, _, _, _⟩
                have hown_slot_in : OwnMutBindPlace env ctx bridge γt b_ret elemTy.eraseSlotTy (cast (by rw [hmi_eq]; rfl) a_in) ⊢@{IProp GF}
                    ∃ (v_dt_new : LLBCVal) (x_new : H_T.HiTy), H_T.ownHiPlace γt p_dt x_new v_dt_new := by
                  unfold OwnMutBindPlace; dsimp only; split
                  · rename_i hnone; change env.resolve? elemTy = none at hnone; rw [hres_T] at hnone; cases hnone
                  · rename_i H' h'; change env.resolve? elemTy = some H' at h'; rw [hres_T] at h'; cases h'
                    rw [dite_eq_left (sm_eraseSlotTy_idem elemTy)]
                    iintro ⟨%v_dt_new, %x_new, _, _, Hown', _⟩; iexists v_dt_new, x_new; iexact Hown'
                icases hown_slot_in $$ Hslot_in with ⟨%v_dt_new, %x_new, Hown_dt'⟩
                rw [← fupd_wpWith (MSpecs := MSpecs γt) (M := ⊤) (TermPost := TermPost)]
                ihave Hinv_new := hInv_back x_new
                ihave Hcm := Hclose $$ %x_new %v_dt_new Hown_dt' Hinv_new
                imod Hcm with ⟨%v_mtx_new, Hown_mtx_new⟩
                imodintro
                let a_out : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) :=
                  cast (by
                    have hc : ctx.carrier mtxTy.eraseSlotTy = ctx.carrier mtxTy :=
                      ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy)
                    rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid
                have Hmain_out : (b.loan ↦addr b.place) ∗
                    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt b.place a_mtx_id v_mtx_new ∗
                    live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 ⊢@{IProp GF}
                    OwnMainSlotTuple env ctx bridge γt
                      (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
                      (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
                      (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
                      (binds.mutBinds ρ) (binds.nestedMutBinds ρ) (({} : DagWirePreds T GF Eff pc ctx).mainOutWire ρ)
                      (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out) := by
                  rw [hmut_eq, hnest_eq]
                  have ha_out_unpack :
                      unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out =
                        [⟨mtxTy.eraseSlotTy, cast (by rw [hmo_eq]; rfl) a_out⟩] :=
                    sm_unpackRightProd_singleton ctx hmo_eq a_out
                  rw [ha_out_unpack]
                  have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length = 1 := by
                    rw [hsigIn]; simp [SymTy.directMutSlotTysAt.eq_def]
                  have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0 := by
                    rw [hsigIn]; rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [SymTy.projMutSlotTysAt.eq_def]; rfl
                  have hn0 : (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length = 0 := by
                    rw [hno_ni]; rfl
                  refine .trans ?_ (sm_ownMainSlotTuple_direct_singleton_mpr env ctx bridge γt _ _ _ hd1 hp0 hn0 b mtxTy.eraseSlotTy _)
                  iintro ⟨#Haddr_m, Hown_m, #Hinb_m⟩
                  have hown_back : (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt b.place a_mtx_id v_mtx_new ⊢@{IProp GF}
                      H_mtx.ownHiPlace γt b.place a_mtx v_mtx_new := by
                    subst hH_mtx; exact .rfl
                  have hinb_back : live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 ⊢@{IProp GF}
                      PlaceInboundsFor H_mtx b.place := by
                    rw [hH_mtx, placeInboundsFor_spinMutex]
                  iapply (sm_ownMutBindPlace_erase_intro env ctx bridge γt b mtxTy H_mtx hres_mtx hsized_mtx her_mtx her_b hH_b hal_b v_mtx_new a_mtx _ ?_)
                  · refine (hbr_mtx _ a_mtx).mpr ?_
                    change a_mtx_id.mutexId = _
                    rw [hmid_eq]
                    dsimp only [a_out, mid]
                    exact (sm_cast4_eq _ _ _ hcar_mtx rfl _).symm
                  · isplitr; { iexact Haddr_m }; isplitl [Hown_m]; { iapply hown_back; iexact Hown_m }; iapply hinb_back; iexact Hinb_m
                ihave Hout_m := Hmain_out $$ [Hown_mtx_new]; · isplitr; { iexact Haddr_b }; isplitl [Hown_mtx_new]; { iexact Hown_mtx_new }; iexact Hinb_b'
                irevert Hout_m; unfold OwnMainSlotTuple; dsimp only [DagWirePreds.mainOutWire]; iintro Hout_m
                ihave HΨ_back := Hk_back $$ %a_out Hpool_b Hout_m
                have hcast_bk :
                    ∀ (h_eq : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap =
                      BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
                        (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap),
                      (cast h_eq bk) a_in = cl a_in := by
                  intro h_eq; dsimp only [bk]; rw [cast_cast, cast_eq]
                rw [hcast_bk _]
                dsimp only [cl, spin_mutex_get_mut_back_itree]
                rw [wpWith_bind_eq]
                iapply (wpWith_spin_mutex_release_step (rs γt) mid _ _)
                rw [wpWith_pure]; imodintro; iexact HΨ_back
              · unfold ShrReturnWands
                rw [hact]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · rename_i hff; rw [hmut_true] at hff; cases hff
          · iexact Hpool'

/-- Post-`B3a` Item-6 consuming-`wpWith` lifting of `spinMutexGetMutAuthSpec` via `SpinMutexInvMagicSub`
    for **arbitrary non-trivial `Inv`** (`0` `hInv_emp`, `0` `SpinMutexReleaseStep`). -/
theorem spinMutexGetMut_postB3a_sig_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_mtx : ctx.carrier mtxTy = MutexId)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_T : env.resolve? elemTy = some H_T) (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (her_mtx : SpinMutexEraseCompat env ctx bridge mtxTy H_mtx)
    (_hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal),
      lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smOpsB3aSigFnSpec env ctx bridge MSpecs TermPost info ρ
          (fun a_args =>
            let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
            let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
                (ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :=
              (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid >>= fun (x_old, k_unit) =>
                let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
                let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
                  fun a_in =>
                    let x_new : Val := cast (by
                      have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy)
                      rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                    (k_unit x_new >>= fun () =>
                      pure (cast (by
                        have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy)
                        rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid))
                let bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
                  cast (by unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl
                pure (x_ret, bk))
            cast (by rw [hmut_true]; rfl) it_raw)
          binds opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold smOpsB3aSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args (.ref ρ mtxTy .Mut) hsigIn) $$ HownArgs with ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (sm_ownCallValCore_ref_mut_none_false env ctx bridge opaqueSpec γt ρ mtxTy _ mv_arg ty_arg binds.toCursor cur₁ hne hmtx_nb hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      icases (sm_ownCallValCore_ref_mut_elim env ctx bridge opaqueSpec γt ρ mtxTy _ mv_arg ty_arg binds.toCursor cur₁ b hne hmtx_nb hpop hres_mtx) $$ Harg_hd with
        ⟨%v_mtx, %a_mtx, %⟨hmv, hty_mr, hal_b, her_b, hH_b, hrel_mtx⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = [] := by
        rw [sm_popCallValBinds_ref_mut_borrowFree _ hne hmtx_nb, hpop] at hrem_pop; exact hrem_pop.2
      have hmut_eq : binds.mutBinds ρ = [b] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem' ρ).1; rw [← hcur₁] at this; have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hnest_eq : binds.nestedMutBinds ρ = [] := by have h0 := (hrem' ρ).2.1; rw [sm_popCallMutBind_false_nested hpop] at h0; exact h0
      have hshr_eq : binds.shrBinds ρ = [] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons _ _ => rw [hlist] at hpop; dsimp only at hpop; injection hpop with _ hcur₁; have := (hrem' ρ).2.2; rw [← hcur₁] at this; exact this
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hsized_mtx : H_mtx.semInterp.resolvedTy.pointee.layout.isSized = true := by
        rw [hH_mtx]; dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
        have hpt := Option.some.inj (cfg.hrty_wf.layout_eq.symm.trans cfg.tuple_layout?); rw [hpt]; rfl
      have hmk_mtx : H_mtx.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_mtx]; dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
        have hpt := Option.some.inj (cfg.hrty_wf.layout_eq.symm.trans cfg.tuple_layout?); rw [hpt]; rfl
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩; irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      icases (sm_extract_ptr_meta_nz_of_frame_args1 .Mutable H_mtx.semInterp.resolvedTy.pointee hmk_mtx callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨_, _⟩, Hargs⟩
      let a_mtx_id : SpinMutexId := cast (by rw [hH_mtx]; rfl) a_mtx
      have hmid_eq : a_mtx_id.mutexId = cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) binds.a_args)) :=
        (hbr_mtx _ a_mtx).mp hrel_mtx
      irevert Hargs; rw [← hfloc_eq, hpt_mtx]; iintro Hargs
      have hown_conv : H_mtx.ownHiPlace γt b.place a_mtx v_mtx ⊢@{IProp GF}
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt b.place a_mtx_id v_mtx := by subst hH_mtx; exact .rfl
      have hinb_conv : PlaceInboundsFor H_mtx b.place ⊢@{IProp GF} live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 := by
        rw [hH_mtx, placeInboundsFor_spinMutex]
      icases hown_conv $$ Hown_b with Hown_b'; icases hinb_conv $$ Hinb_b with #Hinb_b'
      iapply Hcore $$ %b.place %a_mtx_id %v_mtx %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable gcfg.mtxPointee))]) %callee_ret_ty
        [] [Hown_b' Hpool_u Hpool] Hret Hargs Hdst [Hcont Hwp]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold spinMutexGetMutAuthSpec spinMutexUnsyncSpec; isplitl [Hown_b']; { isplitr; { ipureintro; rfl }; iframe Hown_b' Hinb_b' }; iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost_gm, Hpool'⟩ Hpts_ret
        irevert Hpost_gm; unfold spinMutexGetMutAuthSpec spinMutexUnsyncSpec
        iintro ⟨⟨%x, %v_dt, %hrv, Hown_dt, #Hinb_dt, HInv, Hclose⟩, Hpu'⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc (placeOffset b.place cfg.off_dt)) with ⟨%ℓ_ret, #Haddr_ret⟩
        let x_val : Val := cast hHi_T x
        let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) binds.a_args))
        let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_val
        let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
          fun a_in =>
            let x_new : Val := cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
            (spin_mutex_get_mut_back_itree (Eff := Eff) mid x_new >>= fun () =>
              pure (cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid))
        let bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
          cast (by unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl
        let res_val : (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
          else ctx.carrier info.sig.output) := cast (by rw [hmut_true]; rfl) (x_ret, bk)
        irevert Hwp; rw [sm_wpWith_cast_eq (by rw [hmut_true]; rfl) (by rw [hmut_true]; rfl)]; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
        have hinv_x : Inv (cast hHi_T.symm x_val) = Inv x := by dsimp only [x_val]; rw [cast_cast, cast_eq]
        irevert HInv; rw [← hinv_x]; iintro HInv_v
        imod (wpWith_spin_mutex_get_mut_back_closure_inv_consume (ims γt) mid x_val _) $$ [HInv_v Hwp] with Hwp; · iframe HInv_v Hwp
        dsimp only; rw [wpWith_pure]; imod Hwp with HΨ; imodintro
        let p_dt := placeOffset b.place cfg.off_dt
        let b_ret : MutPlaceBind T GF Eff pc := { innerTy := elemTy, H_in := H_T, place := p_dt, loan := ℓ_ret }
        let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ then [b_ret] else [] }
        have hbk_eq :
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap =
              BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
                (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap := by
          unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
          have hnm : ¬ (ρ ∈ info.sig.nestedInnerRegions) := by simpa using hno_ni
          simp [hnm]
        iapply Hcont $$ %rv %cth [] [HΨ Hpu' Hown_dt Hclose Hpool'] Hpts_ret
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold smOpsB3aSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc ctx), x_ret, cl
            isplitr
            · ipureintro
              exact (cast_heq (by rw [hmut_true]; rfl :
                  (ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) =
                    (if info.sig.hasNonStaticMutSignature then
                      ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
                    else ctx.carrier info.sig.output)) (x_ret, bk)).trans
                (sm_prod_heq_right hbk_eq x_ret bk cl (cast_heq _ cl))
            isplitl [HΨ]; { iexact HΨ }
            isplitl [Hpu']; { iexact Hpu' }
            isplitl [Hown_dt]
            · have hp_dt_al : p_dt.aligned = true := by simpa [p_dt, placeOffset_aligned] using hal_b
              have hrel_out : bridge.rel elemTy H_T hres_T (cast (by rw [hsigOut]; exact ctx.carrier_ref ρ elemTy .Mut) x_ret) x := by
                refine (hbr_T _ x).mpr ?_; dsimp only [x_ret, x_val]; exact (sm_cast4_eq hHi_T _ _ hcar_el hHi_T x).symm
              iapply (sm_ownCallRet_ref_mut_intro env ctx bridge opaqueSpec γt info x_ret rv b_ret elemTy helem_nb H_T hres_T ρ hne hsigOut rfl rfl v_dt x ⟨hrv, hp_dt_al, hrel_out⟩)
              isplitr; · iexact Haddr_ret
              isplitl [Hown_dt]; · iexact Hown_dt
              rw [placeInboundsFor_sized_spinMutex_T H_T cfg.hT_lay p_dt]; iexact Hinb_dt
            isplitl [Hclose]
            · unfold SmOpsMainBackClosureSpec
              iintro %a_in %Ψ_back Hpool_b Hown_in Hwp_b
              have hret_mut : retCur.mutBinds ρ = [b_ret] := by simp [retCur]
              have hret_nest : retCur.nestedMutBinds ρ = [] := rfl
              have hin_dir1 : (info.sig.output.directMutSlotTysAt ρ).length = 1 := by rw [hsigOut, SymTy.directMutSlotTysAt.eq_def]; simp
              have hin_proj0 : (info.sig.output.projMutSlotTysAt ρ).length = 0 := by rw [hsigOut, SymTy.projMutSlotTysAt.eq_def]; rfl
              have hin_nest0 : (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length = 0 := by rw [hno_ni]; rfl
              irevert Hown_in; rw [hret_mut, hret_nest, sm_unpackRightProd_singleton ctx hmi_eq a_in]
              simp only [OwnMainSlotTuple, hin_dir1, hin_proj0, hin_nest0, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
              iintro ⟨⟨Hslot_in, _⟩, _, _, _⟩
              have hown_slot_in : OwnMutBindPlace env ctx bridge γt b_ret elemTy.eraseSlotTy (cast (by rw [hmi_eq]; rfl) a_in) ⊢@{IProp GF}
                  ∃ (v_dt_new : LLBCVal) (x_new : H_T.HiTy),
                    ⌜cast hHi_T x_new = cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in⌝ ∗
                    H_T.ownHiPlace γt p_dt x_new v_dt_new := by
                unfold OwnMutBindPlace; dsimp only; split
                · rename_i hnone; change env.resolve? elemTy = none at hnone; rw [hres_T] at hnone; cases hnone
                · rename_i H' h'; change env.resolve? elemTy = some H' at h'; rw [hres_T] at h'; cases h'
                  rw [dite_eq_left (sm_eraseSlotTy_idem elemTy)]
                  iintro ⟨%v_dt_new, %x_new, %⟨_, hrel'⟩, _, Hown', _⟩
                  iexists v_dt_new, x_new; isplitr
                  · ipureintro; refine ((hbr_T _ x_new).mp hrel').trans ?_
                    apply eq_of_heq; exact ((cast_heq hcar_el _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans (cast_heq _ _).symm
                  · iexact Hown'
              icases hown_slot_in $$ Hslot_in with ⟨%v_dt_new, %x_new, %hx_new_eq, Hown_dt'⟩
              irevert Hwp_b; dsimp only [cl, spin_mutex_get_mut_back_itree]; rw [← hx_new_eq, wpWith_bind_eq]; iintro Hwp_b
              imod (wpWith_spin_mutex_release_inv_consume (ims γt) mid (cast hHi_T x_new) _) $$ Hwp_b with ⟨HInv_new_v, Hwp_p⟩
              rw [wpWith_pure]; imod Hwp_p with HΨ_back
              have hinv_new_eq : Inv (cast hHi_T.symm (cast hHi_T x_new)) = Inv x_new := by rw [cast_cast, cast_eq]
              irevert HInv_new_v; rw [hinv_new_eq]; iintro HInv_new
              imod Hclose $$ %x_new %v_dt_new Hown_dt' HInv_new with ⟨%v_mtx_new, Hown_mtx_new⟩
              imodintro
              let a_out : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) :=
                cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid
              have Hmain_out : (b.loan ↦addr b.place) ∗
                  (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt b.place a_mtx_id v_mtx_new ∗
                  live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 ⊢@{IProp GF}
                  OwnMainSlotTuple env ctx bridge γt
                    (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
                    (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
                    (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
                    (binds.mutBinds ρ) (binds.nestedMutBinds ρ) (({} : DagWirePreds T GF Eff pc ctx).mainOutWire ρ)
                    (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out) := by
                rw [hmut_eq, hnest_eq, sm_unpackRightProd_singleton ctx hmo_eq a_out]
                have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length = 1 := by rw [hsigIn]; simp [SymTy.directMutSlotTysAt.eq_def]
                have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0 := by rw [hsigIn]; rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [SymTy.projMutSlotTysAt.eq_def]; rfl
                have hn0 : (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length = 0 := by rw [hno_ni]; rfl
                refine .trans ?_ (sm_ownMainSlotTuple_direct_singleton_mpr env ctx bridge γt _ _ _ hd1 hp0 hn0 b mtxTy.eraseSlotTy _)
                iintro ⟨#Haddr_m, Hown_m, #Hinb_m⟩
                have hown_back : (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt b.place a_mtx_id v_mtx_new ⊢@{IProp GF}
                    H_mtx.ownHiPlace γt b.place a_mtx v_mtx_new := by subst hH_mtx; exact .rfl
                have hinb_back : live_place_inbounds T b.place cfg.head.headSizeAndAlign.1 ⊢@{IProp GF} PlaceInboundsFor H_mtx b.place := by rw [hH_mtx, placeInboundsFor_spinMutex]
                iapply (sm_ownMutBindPlace_erase_intro env ctx bridge γt b mtxTy H_mtx hres_mtx hsized_mtx her_mtx her_b hH_b hal_b v_mtx_new a_mtx _ ?_)
                · refine (hbr_mtx _ a_mtx).mpr ?_; change a_mtx_id.mutexId = _; rw [hmid_eq]; dsimp only [a_out, mid]; exact (sm_cast4_eq _ _ _ hcar_mtx rfl _).symm
                · isplitr; { iexact Haddr_m }; isplitl [Hown_m]; { iapply hown_back; iexact Hown_m }; iapply hinb_back; iexact Hinb_m
              ihave Hout_m := Hmain_out $$ [Hown_mtx_new]; · isplitr; { iexact Haddr_b }; isplitl [Hown_mtx_new]; { iexact Hown_mtx_new }; iexact Hinb_b'
              irevert Hout_m; unfold OwnMainSlotTuple; dsimp only [DagWirePreds.mainOutWire]; iintro Hout_m
              iexists a_out; iframe Hpool_b Hout_m HΨ_back
            · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `SpinMutex<T>::get_mut(&'0 mut self) -> &'0 mut T`
    via `SpinMutexEffDispatch` (`[P1-1]`). -/
noncomputable def spinMutexGetMutPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : SpinMutexEffDispatch Eff) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hdag : info.outlivesDagOrder = [ρ])
    (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    match dispatch (evalHiCarrier krate fd tc cv d elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported SpinMutex<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : SpinMutexE Val -< Eff := subVal
      let mid : MutexId := cast (hmtx_car tc cv lay d)
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) param)
      let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
          (evalHiCarrier krate fd tc cv d info.sig.output adtMap 64 × BackClosureTuple Eff krate fd tc cv d info adtMap) :=
        (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid >>= fun (x_old, k_unit) =>
          let cl : BackSlotClosure Eff krate fd tc cv d (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) adtMap :=
            fun a_in =>
              let x_new : Val := cast (by
                have hc := sm_evalHiCarrier_eraseSlotTy_eq krate fd tc cv lay d adtMap elemTy
                rw [hmi_eq]; simp [rightProdType]; exact hc.trans hEq) a_in
              (k_unit x_new >>= fun () =>
                pure (cast (by
                  have hc := sm_evalHiCarrier_eraseSlotTy_eq krate fd tc cv lay d adtMap mtxTy
                  rw [hmo_eq]; simp [rightProdType]; exact (hc.trans (hmtx_car tc cv lay d)).symm) mid))
          pure (cast (by rw [hsigOut, sm_evalHiCarrier_ref_adt, hEq]) x_old,
            cast (by unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl))
      cast (by simp only [ReturnAndBackTuple, hinf]; change _root_.ITree.ITree (termE ⊕ₑ Eff) _ = _root_.ITree.ITree (termE ⊕ₑ Eff) _; rw [hmut_true]; rfl) it_raw

/-- Lift `spinMutexGetMutAuthSpec` into pre-`B3a` `OwnStateSpecs.aeneasPolyFnSpec` via `SpinMutexEffDispatch` (`[P1-1]`). -/
theorem spinMutexGetMut_aeneasPolyFnSpec_of_auth
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    {Val : Type} (subVal : SpinMutexE Val -< Eff) (rs : ∀ γt, SpinMutexReleaseStep GF Eff Val (MSpecs γt))
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (hInv_back : ∀ y : H_T.HiTy, ⊢@{IProp GF} Inv y)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (her_mtx : SpinMutexEraseCompat hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal),
      lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (spinMutexGetMutPolyITreeModel dispatch info hinf ρ elemTy mtxTy hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq hmtx_car)
          binds hadt opaqueSpec) := by
  letI : SpinMutexE Val -< Eff := subVal
  have hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId := by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _
  have h_it_fn :
      (fun a_args =>
        cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (spinMutexGetMutPolyITreeModel dispatch info hinf ρ elemTy mtxTy hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq hmtx_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) =
      (fun a_args =>
        let mid : MutexId := cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
        let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
            (hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap) :=
          (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid >>= fun (x_old, k_unit) =>
            let cl : BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) hvalid.ctx.adtMap :=
              fun a_in =>
                let x_new : Val := cast (by have hc := hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                (k_unit x_new >>= fun () =>
                  pure (cast (by have hc := hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid))
            pure (cast (by rw [hsigOut, hvalid.ctx.carrier_ref, hcar_el]) x_old,
              cast (by unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl))
        cast (by rw [hmut_true]; rfl) it_raw) := by
    funext a_args; unfold spinMutexGetMutPolyITreeModel; dsimp only; rw [hdisp]; dsimp only; rw [cast_cast]
    have hmid_eq :
        cast (hmtx_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) a_args)) :=
      eq_of_heq (((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm)
    have hO : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output adtMap 64 = hvalid.ctx.carrier info.sig.output := by
      unfold PolyTyCtx.carrier; rw [hadt]
    have hB : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap =
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by rw [hadt]
    have hA : rightProdType ((mainInSlotTysAt info ρ).map (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
        rightProdType ((mainInSlotTysAt info ρ).map hvalid.ctx.carrier) := by unfold PolyTyCtx.carrier; rw [hadt]
    have hC : rightProdType ((mainOutSlotTysAt info ρ).map (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
        rightProdType ((mainOutSlotTysAt info ρ).map hvalid.ctx.carrier) := by unfold PolyTyCtx.carrier; rw [hadt]
    exact sm_get_mut_itree_cast rfl hO hB hA hC subVal subVal HEq.rfl _ _ hmid_eq _ _ _ _ _ _ _ _ _ _
  unfold aeneasPolyFnSpec; rw [h_it_fn]
  exact spinMutexGetMut_aeneasSigFnSpec_of_auth hvalid.env hvalid.ctx hvalid.bridge MSpecs rs TermPost
    info ρ hne elemTy mtxTy hsigIn hsigOut hmut_true hact hdag hno_ni hmi_eq hmo_eq helem_nb hmtx_nb
    hcar_el hcar_mtx hres_T hres_mtx cfg gcfg hpt_mtx Inv hHi_T ims hInv_back γt_canon mtxSem br hH_mtx hbr_T hbr_mtx
    her_mtx hfit_dt binds func hargs_fn opaqueSpec

/-- Polymorphic post-`B3a` Item-6 consuming-`wpWith` lifting of `spinMutexGetMutAuthSpec` (`[P1-1]`, `[P1-2]`,
    **zero `hInv_emp`**, **arbitrary `Inv`**). -/
theorem spinMutexGetMut_postB3a_poly_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    {Val : Type} (subVal : SpinMutexE Val -< Eff) (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (her_mtx : SpinMutexEraseCompat hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal),
      lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (smOpsB3aSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info ρ
          (fun a_args =>
            cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (spinMutexGetMutPolyITreeModel dispatch info hinf ρ elemTy mtxTy hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq hmtx_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)))
          binds opaqueSpec) := by
  letI : SpinMutexE Val -< Eff := subVal
  have hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId := by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _
  have h_it_fn :
      (fun a_args =>
        cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (spinMutexGetMutPolyITreeModel dispatch info hinf ρ elemTy mtxTy hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq hmtx_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) =
      (fun a_args =>
        let mid : MutexId := cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
        let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
            (hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap) :=
          (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid >>= fun (x_old, k_unit) =>
            let cl : BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) hvalid.ctx.adtMap :=
              fun a_in =>
                let x_new : Val := cast (by have hc := hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem elemTy); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                (k_unit x_new >>= fun () =>
                  pure (cast (by have hc := hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sm_eraseSlotTy_idem mtxTy); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_mtx).symm) mid))
            pure (cast (by rw [hsigOut, hvalid.ctx.carrier_ref, hcar_el]) x_old,
              cast (by unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]; exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl))
        cast (by rw [hmut_true]; rfl) it_raw) := by
    funext a_args; unfold spinMutexGetMutPolyITreeModel; dsimp only; rw [hdisp]; dsimp only; rw [cast_cast]
    have hmid_eq :
        cast (hmtx_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, sm_evalHiCarrier_ref_adt]) (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_mtx (cast (hvalid.ctx.carrier_ref ρ mtxTy .Mut) (cast (by rw [hsigIn]; rfl) a_args)) :=
      eq_of_heq (((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm)
    have hO : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output adtMap 64 = hvalid.ctx.carrier info.sig.output := by
      unfold PolyTyCtx.carrier; rw [hadt]
    have hB : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap =
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by rw [hadt]
    have hA : rightProdType ((mainInSlotTysAt info ρ).map (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
        rightProdType ((mainInSlotTysAt info ρ).map hvalid.ctx.carrier) := by unfold PolyTyCtx.carrier; rw [hadt]
    have hC : rightProdType ((mainOutSlotTysAt info ρ).map (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
        rightProdType ((mainOutSlotTysAt info ρ).map hvalid.ctx.carrier) := by unfold PolyTyCtx.carrier; rw [hadt]
    exact sm_get_mut_itree_cast rfl hO hB hA hC subVal subVal HEq.rfl _ _ hmid_eq _ _ _ _ _ _ _ _ _ _
  rw [h_it_fn]
  exact spinMutexGetMut_postB3a_sig_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ hne elemTy mtxTy hsigIn hsigOut hmut_true hact hdag hno_ni hmi_eq hmo_eq helem_nb hmtx_nb
    hcar_el hcar_mtx hres_T hres_mtx cfg gcfg hpt_mtx Inv hHi_T ims γt_canon mtxSem br hH_mtx hbr_T hbr_mtx
    her_mtx hfit_dt binds func hargs_fn opaqueSpec

/-- Per-instantiation `ValidHiInst` resolution bundle for `SpinMutex<T>::get_mut` (`[P1-1]`, `[P1-2]`). -/
structure SpinMutexGetMutConcreteResolved {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (dispatch : SpinMutexEffDispatch Eff) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (elemTy mtxTy : SymTy)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  Val      : Type
  subVal   : SpinMutexE Val -< Eff
  rs       : ∀ γt, SpinMutexReleaseStep GF Eff Val (MSpecs γt)
  hcar_el  : hvalid.ctx.carrier elemTy = Val
  hdisp    : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
    some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩
  H_T      : HiTyRel T GF Eff pc
  hs_T     : HiSend H_T
  H_mtx    : HiTyRel T GF Eff pc
  hres_T   : hvalid.env.resolve? elemTy = some H_T
  hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx
  cfg      : SpinMutexLayoutCfg T pc H_T
  gcfg     : SpinMutexGuardLayoutCfg T cfg
  hpt_mtx  : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee
  Inv      : H_T.HiTy → IProp GF
  hHi_T    : H_T.HiTy = Val
  ims      : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt)
  hInv_back : ∀ y : H_T.HiTy, ⊢@{IProp GF} Inv y
  γt_canon : LLBCThreadId
  mtxSem   : SemTyInterp T GF pc
  br       : SpinMutexSemBridge cfg mtxSem
  hH_mtx   : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br
  hbr_T    : ∀ a b, hvalid.bridge.rel elemTy H_T hres_T a b ↔ cast hHi_T b = cast hcar_el a
  hbr_mtx  : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
    (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl)
  her_mtx  : SpinMutexEraseCompat hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx
  hfit_dt  : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw
  argLoc   : LocalName
  hargs_fn : ∀ (fnName : FnName) (mfn : MiniRust.Function), pc.env.prog.functions.get fnName = some mfn → mfn.args = [argLoc]

/-- Package polymorphic `SpinMutex<T>::get_mut(&'0 mut self) -> &'0 mut T` as an `ExternFunCharon`
    via `SpinMutexEffDispatch` (`[P1-1]`), `SpinMutexInvMagicSub` (`[P1-2]`), and guarded `hResolved`. -/
noncomputable def mkSpinMutexGetMutExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGetMutConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn⌝ -∗
        ∀ (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal),
          lfn_wp pc TermPost mfn (spinMutexGetMutAuthSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br p_mtx a v_mtx))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn → SpinMutexGetMutConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  { funId := funId, fd := fd, hfind := hfind, adtMap := adtMap, aliasFuel := aliasFuel, l1Env := l1Env,
    info := info, hinf := hinf, pureShrOk := true,
    fModel := spinMutexGetMutPolyITreeModel dispatch info hinf ρ elemTy mtxTy hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq hmtx_car,
    hSound := by
      iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
      let rw := hResolved hvalid hadt fnName mfn hkey hfn
      iapply (spinMutexGetMut_aeneasPolyFnSpec_of_auth MSpecs TermPost hvalid info hinf dispatch ρ hne elemTy mtxTy
        hsigIn hsigOut hmut_true hact hdag hno_ni hmi_eq hmo_eq helem_nb hmtx_nb hadt hmtx_car
        rw.subVal rw.rs rw.hcar_el rw.hdisp rw.hres_T rw.hres_mtx rw.cfg rw.gcfg rw.hpt_mtx rw.Inv rw.hHi_T rw.ims rw.hInv_back
        rw.γt_canon rw.mtxSem rw.br rw.hH_mtx rw.hbr_T rw.hbr_mtx rw.her_mtx rw.hfit_dt binds mfn ⟨rw.argLoc, rw.hargs_fn fnName mfn hfn⟩ fnEnv.opaqueSpec)
      iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
      · isplitr; · { iexact Hsglob }; iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn⟩ }

end SpinMutexGetMutSection

/-! ## Section 4: `SpinMutex<T>::into_inner(self) -> T` & `SpinMutex<T>` `drop_glue` -/

section SpinMutexIntoInnerAndDropSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sm_cast_subeff_into_inner_itree {α β : Type} (h : α = β) (s : SpinMutexE β -< Eff)
    (hT : _root_.ITree.ITree (termE ⊕ₑ Eff) β = _root_.ITree.ITree (termE ⊕ₑ Eff) α) (mid : MutexId) :
    cast hT (@spin_mutex_into_inner_itree Eff β s mid) =
      @spin_mutex_into_inner_itree Eff α (sm_cast_subeff h s) mid := by
  subst h; rfl

/-- `Inv`-free consuming-`wpWith` `LFnSpec` for `SpinMutex::into_inner(self) -> T` (`[P1-2]`, arbitrary `Inv`). -/
noncomputable def spinMutexIntoInnerInvWpSpec {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff'] (MSpecs : MagicSpecs GF Eff')
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF) (a : SpinMutexId) (mv_mtx : MrValue) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(mv_mtx, cfg.rty.ty)]⌝ ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a mv_mtx ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_into_inner_itree (Eff := Eff') a.mutexId) Φ))
    (fun γt rv => iprop(∃ x : H_T.HiTy, H_T.hiOwnVal γt x rv ∗ Φ x))

theorem spinMutexIntoInnerInvWp_lfn_wp_of_auth {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff'] (MSpecs : MagicSpecs GF Eff')
    (ims : SpinMutexInvMagicSub GF Eff' H_T.HiTy Inv MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : H_T.HiTy → IProp GF) (a : SpinMutexId) (mv_mtx : MrValue) :
    lfn_wp pc TermPost func (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexIntoInnerInvWpSpec cfg Inv γt_canon mtxSem br MSpecs TermPost Φ a mv_mtx) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _
      (fun _ => wpWith MSpecs ⊤ TermPost (spin_mutex_into_inner_itree (Eff := Eff') a.mutexId) Φ) ?_ ?_
  · intro γt args; dsimp only [spinMutexIntoInnerInvWpSpec, spinMutexIntoInnerAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Ho, Hwp⟩, Hpu⟩; imodintro; isplitr [Hwp]; { isplitl [Ho]; { isplitr; { ipureintro; exact ha }; iexact Ho }; iexact Hpu }; iexact Hwp
  · intro γt rv; dsimp only [spinMutexIntoInnerInvWpSpec, spinMutexIntoInnerAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%x, Hx, HInv⟩, Hpu⟩, Hwp⟩
    imod (wpWith_spin_mutex_into_inner_inv_consume ims a.mutexId x Φ) $$ [HInv Hwp] with HΦ; · iframe HInv Hwp
    imodintro; isplitr [Hpu]; { iexists x; iframe Hx HΦ }; iexact Hpu

/-- Lift `spinMutexIntoInnerAuthSpec` into `aeneasSigFnSpec` via `SpinMutexInvMagicSub` (`[P1-2]`, arbitrary `Inv`). -/
theorem spinMutexIntoInner_aeneasSigFnSpec_of_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [mtxTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_mtx : ctx.carrier mtxTy = MutexId)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_T : env.resolve? elemTy = some H_T) (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (a : SpinMutexId) (mv_mtx : MrValue),
      lfn_wp pc TermPost func (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let mid : MutexId := cast hcar_mtx (cast (by rw [hsigIn]; rfl) a_args)
            cast (by simp [hnoMut, hsigOut, hcar_el]) (@spin_mutex_into_inner_itree Eff Val subVal mid))
          binds opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args mtxTy hsigIn) $$ HownArgs with ⟨%mv0, %ty0, %hargs_eq, _, Harg_hd⟩
  subst hargs_eq; irevert Harg_hd
  rw [sm_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false false mtxTy _ mv0 ty0 binds.toCursor hmtx_nb]
  iintro Harg_hd
  icases (sm_ownBorrowFreeArg_elim env ctx bridge γt mtxTy _ mv0 ty0 hres_mtx) $$ Harg_hd with ⟨%a_mtx, %⟨hty_eq, hrel_mtx⟩, Hval_mtx⟩
  subst hty_eq
  let a_mtx_id : SpinMutexId := cast (by rw [hH_mtx]; rfl) a_mtx
  have hmid_eq : a_mtx_id.mutexId = cast hcar_mtx (cast (by rw [hsigIn]; rfl) binds.a_args) := (hbr_mtx _ a_mtx).mp hrel_mtx
  have hty_rty : H_mtx.semInterp.resolvedTy.ty = cfg.rty.ty := by
    rw [hH_mtx]; dsimp only [spinMutexHiTyRelWithSem]; exact congrArg ResolvedTy.ty br.resolvedTy_eq
  have hval_conv : H_mtx.hiOwnVal γt a_mtx mv0 ⊢@{IProp GF} (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a_mtx_id mv0 := by
    subst hH_mtx; exact .rfl
  icases hval_conv $$ Hval_mtx with Hval_mtx'
  let h_ty_res : Val = (if info.sig.hasNonStaticMutSignature then
      ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by
    simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_el]
  let h_cast_res : _root_.ITree.ITree (termE ⊕ₑ Eff) Val = _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then
      ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) :=
    congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res
  let Φ_val : Val → IProp GF := fun v => binds.Ψ (cast h_ty_res v)
  have hwp_cast :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_el])
          (@spin_mutex_into_inner_itree Eff Val subVal (cast hcar_mtx (cast (by rw [hsigIn]; rfl) binds.a_args)))) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost (@spin_mutex_into_inner_itree Eff Val subVal a_mtx_id.mutexId) Φ_val := by
    rw [sm_wpWith_cast_eq h_cast_res h_ty_res, ← hmid_eq]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  irevert Hargs; rw [hty_rty]; iintro Hargs
  iapply Hcore $$ %a_mtx_id %mv0 %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv0, cfg.rty.ty)]) %callee_ret_ty [] [Hval_mtx' Hpool_u Hpool] Hret Hargs Hdst [Hwp Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexIntoInnerAuthSpec spinMutexUnsyncSpec
      isplitl [Hval_mtx']; { isplitr; { ipureintro; rfl }; iexact Hval_mtx' }; iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    irevert Hpost; unfold spinMutexIntoInnerAuthSpec spinMutexUnsyncSpec
    iintro ⟨⟨%x, Hval_x, HInv⟩, Hpu'⟩
    iapply threadWP_fupd
    have hinv_x : Inv (cast hHi_T.symm (cast hHi_T x)) = Inv x := by rw [cast_cast, cast_eq]
    irevert HInv; rw [← hinv_x]; iintro HInv_v
    imod (wpWith_spin_mutex_into_inner_inv_consume (ims γt) a_mtx_id.mutexId (cast hHi_T x) Φ_val) $$ [HInv_v Hwp] with HΦ; · iframe HInv_v Hwp
    imodintro
    iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hval_x Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        let h_no : ctx.carrier info.sig.output = (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by simp [hnoMut]
        let h_out_el : Val = ctx.carrier info.sig.output := by rw [hsigOut, hcar_el]
        let x_out : ctx.carrier info.sig.output := cast h_out_el (cast hHi_T x)
        let res_out := cast h_no x_out
        iexists res_out, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res (cast hHi_T x) = res_out := by
            dsimp only [res_out, x_out]; apply eq_of_heq
            exact (cast_heq h_ty_res (cast hHi_T x)).trans ((cast_heq h_no (cast h_out_el (cast hHi_T x))).trans (cast_heq h_out_el (cast hHi_T x))).symm
          irevert HΦ; dsimp only [Φ_val]; rw [hfx]; iintro HΦ; iexact HΦ }
        isplitl [Hpu']; { iexact Hpu' }
        rw [sm_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hval_x]
        · have hrel_out : bridge.rel elemTy H_T hres_T (cast (by rw [hsigOut]) x_out) x := by
            refine (hbr_T _ x).mpr ?_; dsimp only [x_out]
            exact (sm_cast4_eq hHi_T (by rw [hsigOut, hcar_el]) (by rw [hsigOut]) hcar_el hHi_T x).symm
          exact sm_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info x_out rv elemTy hsigOut helem_nb hres_T x hrel_out
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `SpinMutex<T>::into_inner(self) -> T` via `SpinMutexEffDispatch` (`[P1-1]`). -/
noncomputable def spinMutexIntoInnerPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : SpinMutexEffDispatch Eff) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy mtxTy : SymTy) (hsigIn : info.sig.inputs = [mtxTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    match dispatch (evalHiCarrier krate fd tc cv d elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported SpinMutex<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : SpinMutexE Val -< Eff := subVal
      let mid : MutexId := cast (hmtx_car tc cv lay d) (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param)
      cast (by simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte]; rw [hsigOut, hEq])
        (@spin_mutex_into_inner_itree Eff Val subVal mid)

/-- Lift `spinMutexIntoInnerAuthSpec` into `OwnStateSpecs.aeneasPolyFnSpec` via `SpinMutexEffDispatch` (`[P1-1]`)
    and `SpinMutexInvMagicSub` (`[P1-2]`, arbitrary `Inv`). -/
theorem spinMutexIntoInner_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [mtxTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    {Val : Type} (subVal : SpinMutexE Val -< Eff) (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (hHi_T : H_T.HiTy = Val)
    (ims : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt))
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (a : SpinMutexId) (mv_mtx : MrValue),
      lfn_wp pc TermPost func (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (spinMutexIntoInnerPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car)
          binds hadt opaqueSpec) := by
  letI : SpinMutexE Val -< Eff := subVal
  have hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId := by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _
  have h_it_fn :
      (fun a_args =>
        cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (spinMutexIntoInnerPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) =
      (fun a_args =>
        let mid : MutexId := cast hcar_mtx (cast (by rw [hsigIn]; rfl) a_args)
        cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_el]) (@spin_mutex_into_inner_itree Eff Val subVal mid)) := by
    funext a_args; unfold spinMutexIntoInnerPolyITreeModel; dsimp only; rw [hdisp]; dsimp only
    have hmid :
        cast (hmtx_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_mtx (cast (by rw [hsigIn]; rfl) a_args) := by
      apply eq_of_heq; exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
    rw [cast_cast, hmid]
  unfold aeneasPolyFnSpec; rw [h_it_fn]
  exact spinMutexIntoInner_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info elemTy mtxTy hsigIn hsigOut hnoMut hact helem_nb hmtx_nb hcar_el hcar_mtx
    hres_T hres_mtx cfg Inv hHi_T ims γt_canon mtxSem br hH_mtx hbr_T hbr_mtx binds func opaqueSpec

/-- Per-instantiation `ValidHiInst` resolution bundle for `SpinMutex<T>::into_inner` (`[P1-1]`, `[P1-2]`). -/
structure SpinMutexIntoInnerConcreteResolved {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (dispatch : SpinMutexEffDispatch Eff) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (elemTy mtxTy : SymTy)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  Val      : Type
  subVal   : SpinMutexE Val -< Eff
  hcar_el  : hvalid.ctx.carrier elemTy = Val
  hdisp    : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
    some ⟨Val, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩
  H_T      : HiTyRel T GF Eff pc
  H_mtx    : HiTyRel T GF Eff pc
  hres_T   : hvalid.env.resolve? elemTy = some H_T
  hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx
  cfg      : SpinMutexLayoutCfg T pc H_T
  Inv      : H_T.HiTy → IProp GF
  hHi_T    : H_T.HiTy = Val
  ims      : ∀ γt, SpinMutexInvMagicSub GF Eff Val (fun v => Inv (cast hHi_T.symm v)) (MSpecs γt)
  γt_canon : LLBCThreadId
  mtxSem   : SemTyInterp T GF pc
  br       : SpinMutexSemBridge cfg mtxSem
  hH_mtx   : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br
  hbr_T    : ∀ a b, hvalid.bridge.rel elemTy H_T hres_T a b ↔ cast hHi_T b = cast hcar_el a
  hbr_mtx  : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
    (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl)

/-- Package polymorphic `SpinMutex<T>::into_inner(self) -> T` as an `ExternFunCharon`
    via `SpinMutexEffDispatch` (`[P1-1]`), `SpinMutexInvMagicSub` (`[P1-2]`), and guarded `hResolved`. -/
noncomputable def mkSpinMutexIntoInnerExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [mtxTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexIntoInnerConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn⌝ -∗
        ∀ (a : SpinMutexId) (mv_mtx : MrValue),
          lfn_wp pc TermPost mfn (spinMutexIntoInnerAuthSpec rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br a mv_mtx))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn → SpinMutexIntoInnerConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  { funId := funId, fd := fd, hfind := hfind, adtMap := adtMap, aliasFuel := aliasFuel, l1Env := l1Env,
    info := info, hinf := hinf, pureShrOk := true,
    fModel := spinMutexIntoInnerPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car,
    hSound := by
      iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
      let rw := hResolved hvalid hadt fnName mfn hkey hfn
      iapply (spinMutexIntoInner_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf dispatch elemTy mtxTy
        hsigIn hsigOut hnoMut hact helem_nb hmtx_nb hadt hmtx_car rw.subVal rw.hcar_el rw.hdisp
        rw.hres_T rw.hres_mtx rw.cfg rw.Inv rw.hHi_T rw.ims rw.γt_canon rw.mtxSem rw.br rw.hH_mtx rw.hbr_T rw.hbr_mtx binds mfn fnEnv.opaqueSpec)
      iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
      · isplitr; · { iexact Hsglob }; iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn⟩ }

/-! ### `SpinMutex<T>` `drop_glue` (`dropGlueFnSpec` / `CrateDropGlueEntry`) -/

private theorem sm_unit_assign_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [] MiniRust.unitTy)))
    (hfdst : fr.func.locals.get dst = some MiniRust.unitTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_dst : MiniRust.unitTy.Wf T pc.env.prog) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let P_ass : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗
    LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Tuple [] MiniRust.unitTy) P_ass hblk hne hstmt ?_)
  · iintro ⟨Hdst, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr MiniRust.unitTy dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_tuple (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env [] MiniRust.unitTy _ P_ass)
    · iintro ⟨Hdst, Hk, Hfr, Hpo⟩
      ihave Hnil := iwp_evalValueList_nil (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env $$ []; · itrivial
      iapply wpi_wand $$ Hnil; iintro %r0 %hr0; subst hr0; dsimp only
      isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
      isplitr; { unfold MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }
      iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      irevert Hk; unfold unitValue; iintro Hk
      ihave Hk' := Hk $$ [Hdst']; · iexact Hdst'
      irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
    · dsimp only [P_ass]; iframe Hdst Hk Hfr Hpo
  · inext; dsimp only [P_ass]; iframe Hdst Hk Hfr Hpo

/-- Direct `lfn_wp` verification of no-op `SpinMutex<T>` `drop_glue(*mut self)` into
    `OwnStateSpecs.dropGlueFnSpec` (`HiPureDrop` + `hi_load_val_hiPlace` → `deinitPlace`). -/
theorem spinMutexDropGlue_noop_lfn_wp (hwide : Target.WidePtrWf T)
    {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 : LocalName) (b0 : BbName) (valA0 : Bool)
    (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hbb0 : func.blocks.get b0 = some ⟨(if valA0 then [.Validate (.Local a0) true] else []) ++
      [.Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func
      (dropGlueFnSpec pc MSpecs TermPost (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) .None p_mtx a Ψ) := by
  let H_mtx := spinMutexHiTyRelWithSem (Eff := Eff) cfg Inv γt_canon mtxSem br
  have hwf_ret := (Function.wf_locals_get hwf hfret).1
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hlay_a0 : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_u : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  have hno_u : MiniRust.unitTy.hasNoSafePtrs = true := by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by
    simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hsized_mtx : H_mtx.semInterp.resolvedTy.pointee.layout.isSized = true := by
    dsimp only [H_mtx, spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
    have hpt := Option.some.inj (cfg.hrty_wf.layout_eq.symm.trans cfg.tuple_layout?)
    rw [hpt]; rfl
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Raw .None)) MiniRust.unitTy
    (Target.ptrSize T) Size.ZERO (Target.ptrAlign T) Align.ONE (.Ptr p_mtx.ptr)
    (dropGlueFnSpec pc MSpecs TermPost H_mtx .None p_mtx a Ψ)
    (fun γt => iprop(∃ v : LLBCVal,
      H_mtx.ownHiPlace γt p_mtx a v ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost (H_mtx.dropItree a) Ψ))
    hargs hret hstart hfret hfa0 hlay_a0 hlay_u
    (fun γt args => by
      dsimp only [dropGlueFnSpec]
      iintro ⟨%v, %⟨ha, _⟩, Ho, _, Hpu, Hwp⟩
      isplitr; { ipureintro; exact ha }; iexists v; iframe Ho Hpu Hwp) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨%v, Hown_mtx, Hpu, Hwp⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) $$ Hp0 with ⟨Hp0, #Hv_raw⟩
  icases (show val_valid T pc.env (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ p_mtx.ptr.metadata = none⌝ from by
    unfold val_valid ptr_valid PtrType.safePointee; dsimp only [PtrType.metaKind]
    iintro ⟨%hi, %hm, _⟩; ipureintro; cases hpm : p_mtx.ptr.metadata
    · exact ⟨hi, rfl⟩
    · rw [hpm] at hm; exact False.elim hm) $$ Hv_raw with %hraw_v
  have hd_raw : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Raw .None))).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) pc.env (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) hno_raw)
    unfold val_valid ptr_valid PtrType.safePointee; dsimp only [PtrType.metaKind]
    isplitr; { ipureintro; exact hraw_v.1 }; isplitr; { ipureintro; simp [hraw_v.2] }; itrivial
  let frAss : StackFrame (BasicMem T) := { fr0 with next_stmt := if valA0 then 1 else 0 }
  have hstep_ass :
      live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) ∗
      (live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) -∗
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++ [frAss], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++ [fr0], state := .Enabled, unwind_payloads := up } := by
    cases valA0
    · dsimp only [frAss]; simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hp, Hk⟩; iapply Hk $$ Hp
    · dsimp only [frAss]; simp only [↓reduceIte]
      iintro ⟨Hp, Hk⟩
      iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Raw .None)) p0 (.Ptr p_mtx.ptr) iprop(emp)
        (by simpa [fr0] using hbb0) rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_raw)
      inext; isplitl [Hp]; { iexact Hp }; isplitr; { itrivial }; iintro Hp _
      rw [show fr0.next_stmt + 1 = 1 from rfl]; iapply Hk $$ Hp
  iapply hstep_ass; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (sm_unit_assign_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frAss up _ ret ret_ptr
    hbb0 (by cases valA0 <;> rfl) (by cases valA0 <;> rfl) hfret (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_ret)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
  let frEnd : StackFrame (BasicMem T) := { frAss with next_stmt := frAss.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm0
  have hd_u : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @> langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_u)
    unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr MiniRust.unitTy unitValue
    id_ret Size.ZERO Align.ONE [(a0, p0)] emp hbb0 (by cases valA0 <;> rfl) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted hperm_end hprov_ret hlay_u hwf_ret hd_u)
  isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
  iapply threadWP_fupd
  icases (H_mtx.hi_load_val_hiPlace γt p_mtx a v hsized_mtx) $$ Hown_mtx with ⟨%mv_m, Hpts_m, _, _⟩
  have hde_eq : H_mtx.deinitPlace p_mtx = live_place_pts_uninit T pc.env p_mtx (.own 1) H_mtx.semInterp.resolvedTy.ty := rfl
  ihave Hun_m := live_place_pts_to_uninit pc.env p_mtx (.own 1) mv_m H_mtx.semInterp.resolvedTy.ty $$ Hpts_m
  irevert Hun_m; rw [← hde_eq]; iintro Hun_m
  have hdrop_eq : H_mtx.dropItree a = pure () := (instHiPureDropSpinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).dropItree_eq a
  irevert Hwp; rw [hdrop_eq, wpWith_pure]; iintro Hwp; imod Hwp with HΨ; imodintro
  iapply Hcont $$ [] [Hun_m Hpu HΨ] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · unfold dropGlueFnSpec; isplitr; { ipureintro; rfl }; iframe Hun_m Hpu HΨ

theorem spinMutexDropGlue_crate_lfn_wp (hwide : Target.WidePtrWf T)
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 : LocalName) (b0 : BbName) (valA0 : Bool)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hbb0 : func.blocks.get b0 = some ⟨(if valA0 then [.Validate (.Local a0) true] else []) ++
      [.Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩) :
    ∀ (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) .None p_mtx a Ψ) := by
  intro p_mtx a Ψ; iintro #_
  iapply (spinMutexDropGlue_noop_lfn_wp hwide cfg Inv γt_canon mtxSem br MSpecs TermPost func ret a0 b0 valA0 p_mtx a Ψ hwf hargs hret hstart hfret hfa0 hbb0)

/-- Core `LFnSpec` for `SpinMutex<T>` `drop_glue` matching `OwnStateSpecs.dropGlueFnSpec` (`[P2-1]`). -/
noncomputable abbrev spinMutexDropGlueNoopCoreSpec {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF) : LFnSpec GF :=
  dropGlueFnSpec pc MSpecs TermPost (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) .None p_mtx a Ψ

/-- Bridge from `spinMutexDropGlueNoopCoreSpec` to `OwnStateSpecs.dropGlueFnSpec` (`[P2-1]`). -/
theorem spinMutexDropGlue_dropGlueFnSpec_of_core {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF) :
    lfn_wp pc TermPost func (spinMutexDropGlueNoopCoreSpec cfg Inv γt_canon mtxSem br MSpecs TermPost p_mtx a Ψ) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) .None p_mtx a Ψ) :=
  .rfl

/-- `OwnStateSpecs.CrateDropGlueEntry` builder for `SpinMutex<T>` `drop_glue` at arbitrary `Inv` (`[P2-1]`). -/
noncomputable def mkSpinMutexDropGlueCrateEntry (fnName : FnName) {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) : CrateDropGlueEntry T GF Eff pc where
  fnName := fnName
  H := spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br
  metaKind := .None

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem sm_live_pts_ptr_inbounds_vs {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (p_mtx : MrPlace) (v_tup : MrValue) :
    iprop(live_place_pts T pc.env p_mtx (.own 1) v_tup cfg.rty.ty ∗
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1) ⊢@{IProp GF}
      ∃ dq : DFrac, ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq ∗
        (ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq -∗
          live_place_pts T pc.env p_mtx (.own 1) v_tup cfg.rty.ty ∗
          live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1) := by
  iintro ⟨Hpts, #Hinb⟩
  ihave Hacc := live_place_pts_to_ptr_inbounds_acc pc.env p_mtx (.own 1) v_tup cfg.rty.ty
    cfg.head.headSizeAndAlign.1 cfg.head.align cfg.tuple_layout? $$ [Hpts]
  · isplitl [Hpts]; { iexact Hpts }; iexact Hinb
  icases Hacc with ⟨%dq, Hraw, Hpi, Hback⟩
  iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; isplitl [Hback Hraw Hpi']; { iapply Hback $$ Hraw Hpi' }; iexact Hinb

/-- Field-delegating `SpinMutex<T>` `drop_glue(*mut self)` `lfn_wp` into `OwnStateSpecs.dropGlueFnSpec`
    at **arbitrary `Inv`** (`[P2-1]`, `[P1-2]`): cancels `a.γ_mtx`, derives `&mut (*a0)` -> `&raw mut (*t_ref).1`,
    calls `dtDropFn` (`dropGlueFnSpec ... H_T .None`), and reassembles `live_place_pts_uninit` for `SpinMutex<T>`. -/
theorem spinMutexDropGlue_field_lfn_wp (hwide : Target.WidePtrWf T)
    {H_T : HiTyRel T GF Eff pc} [hs_T : HiSend H_T] [hpure_T : HiPureDrop H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func dtDropFn : Function) (dtDropName : FnName) (dtDropPtr : ThinPointer (BasicProvenance Unit))
    (ret a0 t_ref t_dt_ptr c0 : LocalName) (b0 b1 : BbName) (ub : Option BbName) (valA0 : Bool)
    (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hend_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.head.headSizeAndAlign.1.bytes) .Unsigned (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_ref ≠ ret ∧ t_ref ≠ a0 ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Mutable gcfg.mtxPointee)))
    (hfdtp : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hbb0 : func.blocks.get b0 = some ⟨(if valA0 then [.Validate (.Local a0) true] else []) ++
        [.StorageLive t_ref, .Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) cfg.rty.ty) (.Ref .Mutable gcfg.mtxPointee)),
         .StorageLive t_dt_ptr, .Assign (.Local t_dt_ptr) (.AddrOf (.Field (.Deref (.Load (.Local t_ref)) cfg.rty.ty) 1) (.Raw .None))],
        .Call (.Constant (.FnPointer dtDropName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ptr)] (.Local ret) (some b1) ub, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t_dt_ptr, .StorageDead t_ref], .Return, .Regular⟩)
    (hcptr : pc.env.fn_ptrs.get dtDropName = some dtDropPtr)
    (hfrom : (pc.env.fnFromPtr (.Ptr (dtDropPtr.widen none))).run = .ret (.ok dtDropFn))
    (hwf_c : Function.Wf T dtDropFn pc.env.prog) (hloc_c : dtDropFn.localsValidSize T = true)
    (hconv : func.calling_convention = dtDropFn.calling_convention)
    (hcret : dtDropFn.locals.get dtDropFn.ret = some MiniRust.unitTy)
    (hcargs : dtDropFn.args = [c0]) (hca0 : dtDropFn.locals.get c0 = some (.Ptr (.Raw .None)))
    (hde_dt : ∀ p_dt : MrPlace, H_T.deinitPlace p_dt ⊢@{IProp GF} live_place_pts_uninit T pc.env p_dt (.own 1) cfg.dtTy) :
    (∀ (p_dt : MrPlace) (x : H_T.HiTy) (Ψ_dt : Unit → IProp GF),
      ▷ lfn_spec pc TermPost dtDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_dt x Ψ_dt)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) .None p_mtx a Ψ) := by
  let H_mtx := spinMutexHiTyRelWithSem (Eff := Eff) cfg Inv γt_canon mtxSem br
  have hwf_ret := (Function.wf_locals_get hwf hfret).1
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_ref := (Function.wf_locals_get hwf hfref).1
  have hwf_dtp := (Function.wf_locals_get hwf hfdtp).1
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hmk_ref : (PtrType.Ref .Mutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_ref : (Ty.Ptr (.Ref .Mutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_ref]
  have hlay_u : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_ptr := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Raw .None)) _ _ hwf_a0 hlay_raw
  have hno_u : MiniRust.unitTy.hasNoSafePtrs = true := by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true := by
    unfold checkAbiCompatibility; rfl
  have hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true := by
    rw [checkAbiCompatibility.eq_def]; simp [MiniRust.unitTy, checkFieldsAbi.eq_def, assertM, Pure.pure]; rfl
  have hsized_mtx : H_mtx.semInterp.resolvedTy.pointee.layout.isSized = true := by
    dsimp only [H_mtx, spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
    have hpt := Option.some.inj (cfg.hrty_wf.layout_eq.symm.trans cfg.tuple_layout?)
    rw [hpt]; rfl
  let p_dt := placeOffset p_mtx cfg.off_dt
  have hmeta_dt : p_dt.ptr.metadata = none := rfl
  refine lfn_wp_of_LCfgWP_ctx (InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)) TermPost func
    (dropGlueFnSpec pc MSpecs TermPost H_mtx .None p_mtx a Ψ)
    (iprop(∀ (p_dt : MrPlace) (x : H_T.HiTy) (Ψ_dt : Unit → IProp GF),
      ▷ lfn_spec pc TermPost dtDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_dt x Ψ_dt))) ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub' caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro #HdtDrop ⟨%hst, %hret_ty, %hfn, %hspa, %hnb, %hns, %hex, %hperm, %_, %hlen2, %hsorted⟩ Hpre Hret_fr Hargs_fr HdstU Hcont
  subst st; rw [hret, hfret] at hret_ty; cases hret_ty
  irevert Hpre; dsimp only [dropGlueFnSpec]; rw [placeInboundsFor_spinMutex]; iintro Hpre
  icases Hpre with ⟨%v, %⟨ha_eq, hmeta, hal_m, _hnz_m⟩, Hown_mtx, #Hinb_m, Hpu, Hwp⟩; subst ha_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩ <;> simp at hlen2
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr MiniRust.unitTy Size.ZERO Align.ONE hlay_u $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
  irevert Hargs_fr; rw [← hfn]; iintro Hargs_fr
  icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] (by rw [hfn]; exact hargs) p0 [] (.Ptr p_mtx.ptr, .Ptr (.Raw .None)) [] $$ Hargs_fr with ⟨Harg0, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) (by rw [hfn]; exact hfa0) hlay_raw $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  have hfr_eq : callee_fr = ⟨func, callee_fr.locals, .BackToCaller (some nb) ub' caller_ret_ptr, b0, 0, ()⟩ := by
    cases callee_fr; dsimp only at hfn hspa hnb hns hex ⊢; rw [hfn, hspa, hnb, hstart, hns, hex]
  rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc], hfr_eq]
  let fr_locals := callee_fr.locals; have hperm0 : List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] := by simpa [hret, hargs] using hperm
  have hmeta_m : p_mtx.ptr.metadata = none := (placeMetaOkFor_none_iff p_mtx).mp hmeta
  have hal_dt : p_dt.aligned = true := hal_m
  have hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hpos_m) (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hend_inb
  have hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le (Int.add_nonneg (Int.le_of_lt hpos_m) (Int.natCast_nonneg _))
      (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_add_right _ _) hfit_dt)) _) hend_inb
  have hnz_dt : p_dt.ptr.thin_pointer.addr ≠ 0 := by
    have h1 : 0 ≤ cfg.off_dt.bytes := Int.natCast_nonneg _
    simp only [p_dt, placeOffset_addr]; exact Int.ne_of_gt (Int.lt_of_lt_of_le hpos_m (Int.le_add_of_nonneg_right h1))
  ihave #Hinb_dt := (live_place_inbounds_offset p_mtx cfg.head.headSizeAndAlign.1 cfg.off_dt cfg.dtSz hfit_dt) $$ Hinb_m
  iapply LCfgWP_fupd
  have hdrop_eq : H_mtx.dropItree a = pure () := (instHiPureDropSpinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).dropItree_eq a
  irevert Hwp; rw [hdrop_eq, wpWith_pure]; iintro Hwp; imod Hwp with HΨ
  icases (H_mtx.hi_load_val_hiPlace γt p_mtx a v hsized_mtx) $$ Hown_mtx with ⟨%mv_m, Hpts_m, _, Hhi_mtx⟩
  imod (spinMutex_into_inner_hiOwnVal_elim cfg Inv γt_canon mtxSem br γt a mv_m ⊤
      (CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) CoPset.subseteq_top)) $$ Hhi_mtx with
    ⟨%b, %mv_dt, %inner_mv, %⟨hmv_m, hmv_dt⟩, Hlater_x⟩
  imodintro
  have hty_mtx : H_mtx.semInterp.resolvedTy.ty = cfg.rty.ty := by dsimp only [H_mtx, spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
  irevert Hpts_m; rw [hmv_m, hmv_dt, hty_mtx]; iintro Hpts_m
  icases live_place_pts_extract_layout pc.env p_mtx (.own 1) (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) cfg.rty.ty $$ Hpts_m with
    ⟨%szp, %alp, ⟨%hlp, _, %hal_addr_p, _⟩, Hpts_m⟩
  have hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true := by
    have h1 := cfg.tuple_layout?; rw [hlp] at h1; cases h1; exact hal_addr_p
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub' caller_ret_ptr, b0, 0, ()⟩
  have hd_raw : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Raw .None))).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) pc.env (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) hno_raw)
    unfold val_valid ptr_valid PtrType.safePointee; isplitr; { ipureintro; exact hinb_m }; isplitr; { ipureintro; simp [PtrType.metaKind, hmeta_m] }; itrivial
  have hd_u : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_u)
    unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
  have hd_dt_raw : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Raw .None))).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤) pc.env (.Ptr p_dt.ptr) (.Ptr (.Raw .None)) hno_raw)
    unfold val_valid ptr_valid PtrType.safePointee; isplitr; { ipureintro; simpa [p_dt, placeOffset_addr] using hf_dt_inb }; isplitr; { ipureintro; simp [PtrType.metaKind, hmeta_dt] }; itrivial
  let fr1 : StackFrame (BasicMem T) := { fr0 with next_stmt := if valA0 then 1 else 0 }
  have hstep_val :
      live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) ∗
      (live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) -∗
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++ [fr1], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
        LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++ [fr0], state := .Enabled, unwind_payloads := up } := by
    cases valA0
    · dsimp only [fr1]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hp, Hk⟩; iapply Hk $$ Hp
    · dsimp only [fr1]; simp only [↓reduceIte]; iintro ⟨Hp, Hk⟩
      iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Raw .None)) p0 (.Ptr p_mtx.ptr) iprop(emp)
        (by simpa [fr0] using hbb0) rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_raw)
      inext; isplitl [Hp]; { iexact Hp }; isplitr; { itrivial }; iintro Hp _; rw [show fr0.next_stmt + 1 = 1 from rfl]; iapply Hk $$ Hp
  iapply hstep_val; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  -- 1. StorageLive t_ref; t_ref := &mut (*a0)
  have hnone1 : fr1.locals.get t_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _ t_ref (.Ptr (.Ref .Mutable gcfg.mtxPointee)) (Target.ptrSize T) (Target.ptrAlign T)
    hbb0 (by cases valA0 <;> rfl) (by cases valA0 <;> rfl) hfref hlay_ref hnone1 hsz_ptr hsorted)
  inext; iintro %id_rf %addr_rf %⟨_, _, _, hsorted1, hperm1⟩ Htok_rf Hun_rf
  icases Hlater_x with ⟨%x, Hx, _HInv⟩
  let p_rf : ThinPointer (BasicProvenance Unit) := { addr := addr_rf, provenance := some (id_rf, ()) }
  let locs1 := fr1.locals.insertOnly t_ref p_rf
  have hperm1' : locs1.entries.Perm [(t_ref, p_rf), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  let D_mtx : IProp GF := iprop(live_place_pts T pc.env p_mtx (.own 1) (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) cfg.rty.ty ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1)
  iapply (sm_lcfg_assign_addrOf_deref_raw_to_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr1 with locals := locs1, next_stmt := fr1.next_stmt + 1 } up _
    t_ref a0 cfg.rty.ty .Mutable gcfg.mtxPointee cfg.head.headSizeAndAlign.1 cfg.head.align p_rf p0 p_mtx D_mtx
    hbb0 (by cases valA0 <;> rfl) (by cases valA0 <;> rfl) hfref (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp))
    hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_ref hwf_a0
    cfg.tuple_layout? gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh hsz_inb_m hmeta_m hal_m hpos_m hal_addr_m hinb_m
    (sm_live_pts_ptr_inbounds_vs cfg p_mtx _))
  inext; isplitl [Hun_rf]; { iexact Hun_rf }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpts_m]; { dsimp only [D_mtx]; iframe Hpts_m Hinb_m }
  iintro Hpt_rf Hp0 ⟨Hpts_m, _⟩; rw [show fr1.next_stmt + 1 + 1 = fr1.next_stmt + 2 from by omega]
  -- 2. StorageLive t_dt_ptr; t_dt_ptr := &raw mut (*t_ref).1
  have hnone2 : locs1.get t_dt_ptr = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr1 with locals := locs1, next_stmt := fr1.next_stmt + 2 } up _
    t_dt_ptr (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T)
    hbb0 (by cases valA0 <;> rfl) (by cases valA0 <;> rfl) hfdtp hlay_raw hnone2 hsz_ptr hsorted1)
  inext; iintro %id_dp %addr_dp %⟨_, _, _, hsorted2, hperm2⟩ Htok_dp Hun_dp
  rw [show fr1.next_stmt + 2 + 1 = fr1.next_stmt + 3 from by omega]
  let p_dp : ThinPointer (BasicProvenance Unit) := { addr := addr_dp, provenance := some (id_dp, ()) }
  let locs2 := locs1.insertOnly t_dt_ptr p_dp
  have hperm2' : locs2.entries.Perm [(t_dt_ptr, p_dp), (t_ref, p_rf), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  iapply (sm_lcfg_assign_addrOf_field_deref_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr1 with locals := locs2, next_stmt := fr1.next_stmt + 3 } up _
    t_dt_ptr t_ref .Mutable gcfg.mtxPointee cfg.rty.ty [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head 1 cfg.off_dt cfg.dtTy (.Raw .None)
    cfg.head.headSizeAndAlign.1 cfg.dtSz cfg.head.align cfg.dtAl p_dp p_rf p_mtx D_mtx
    hbb0 (by cases valA0 <;> rfl) (by cases valA0 <;> rfl) hfdtp (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp))
    hfref (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_dtp hwf_ref
    cfg.hrty_ty cfg.tuple_layout? gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh (by omega) (by simp [SpecList.len]) rfl cfg.hdt_lay
    hfit_dt hinb_off_dt hal_m hmeta_m hpos_m hal_addr_m hinb_m hf_dt_inb hsz_inb_m (sm_live_pts_ptr_inbounds_vs cfg p_mtx _) (Or.inl rfl))
  inext; isplitl [Hun_dp]; { iexact Hun_dp }; isplitl [Hpt_rf]; { iexact Hpt_rf }; isplitl [Hpts_m]; { dsimp only [D_mtx]; iframe Hpts_m Hinb_m }
  iintro Hpt_dp Hpt_rf ⟨Hpts_m, _⟩; rw [show fr1.next_stmt + 3 + 1 = fr1.next_stmt + 4 from by omega]
  -- 3. Split `Hpts_m`, materialize `H_T.ownHiPlace γt p_dt x v_dt`, call `dtDropFn`
  iapply LCfgWP_fupd
  irevert Hpts_m; rw [cfg.hrty_ty]; iintro Hpts_m
  icases (live_place_pts_tuple_split pc.env p_mtx (.own 1) [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p_mtx hal_addr_m)).mp $$ Hpts_m with
    ⟨%id_m, %off_m, #Hm_m, _, Hfields, Hgaps⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hpts_lk, Hfields2⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields2 with ⟨Hpts_dt_wrap, _⟩
  ihave Hpts_dt := (cfg.hdt_live_pts_iff p_dt (.own 1) inner_mv).mp $$ Hpts_dt_wrap
  imod (spinMutex_ownHiPlace_of_pts cfg γt p_dt x inner_mv) $$ [Hpts_dt Hx] with ⟨%v_dt, Hown_dt⟩; · iframe Hpts_dt Hx
  imodintro
  let D_rem : IProp GF := iprop(live_place_pts T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) (cfg.lkValOfBool b) cfg.lkTy ∗
    ([∗list] g ∈ tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)],
      ∃ pad_bs : List _root_.LLBC.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id_m ⟨off_m.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs))
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr1 with locals := locs2, next_stmt := fr1.next_stmt + 4 } up _
    dtDropName dtDropFn dtDropPtr t_dt_ptr ret c0 (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) MiniRust.unitTy MiniRust.unitTy p_dp ret_ptr (.Ptr p_dt.ptr) b1 ub
    (dropGlueFnSpec pc MSpecs TermPost H_T .None p_dt x (fun _ => iprop(emp)))
    iprop(emp) iprop(H_T.ownHiPlace γt p_dt x v_dt ∗ live_place_inbounds T p_dt cfg.dtSz ∗ NaPool γt (↑unsyncN) ∗ D_rem) D_rem
    hbb0 (by cases valA0 <;> rfl) (by cases valA0 <;> rfl)
    hfdtp (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_dtp
    hfret (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp))
    hcptr hfrom hwf_c hloc_c hconv hcret hcompat_u hcargs hca0 hcompat_raw hd_dt_raw
    (by iintro ⟨_, Ho_dt, #Hinb_d, Hpu_dt, Hrem⟩; dsimp only [dropGlueFnSpec]; isplitr [Hrem]
        · iexists v_dt; isplitr; { ipureintro; exact ⟨rfl, (placeMetaOkFor_none_iff p_dt).mpr rfl, hal_dt, hnz_dt⟩ }
          isplitl [Ho_dt]; { iexact Ho_dt }; isplitr; { rw [placeInboundsFor_sized_spinMutex_T H_T cfg.hT_lay p_dt]; iexact Hinb_d }
          isplitl [Hpu_dt]; { iexact Hpu_dt }; iapply (dropGlueFnSpec_pureDrop_wpWith MSpecs TermPost H_T γt x (fun _ => iprop(emp))); itrivial
        · iexact Hrem))
  ihave #Hdt_call := HdtDrop $$ %p_dt %x %(fun _ => iprop(emp))
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_dp]; { iexact Hpt_dp }; isplitr; { itrivial }
  isplitr; · { dsimp only [dropGlueFnSpec]; iexact Hdt_call }
  isplitl [Hown_dt Hpu Hpts_lk Hgaps]; { isplitl [Hown_dt]; { iexact Hown_dt }; isplitr; { iexact Hinb_dt }; isplitl [Hpu]; { iexact Hpu }; dsimp only [D_rem]; iframe Hpts_lk Hgaps }
  iintro %rv_d Hpost_d Hun_dp ⟨Hpts_lk, Hgaps⟩ Hpt_ret
  irevert Hpost_d; dsimp only [dropGlueFnSpec]; iintro ⟨%hrv_d, Hde_T, Hpu', _⟩; subst rv_d
  -- 4. b1: StorageDead t_dt_ptr, StorageDead t_ref, reassemble `H_mtx.deinitPlace p_mtx`, Return
  let frB1 := ({ fr1 with locals := locs2, next_stmt := fr1.next_stmt + 4 } : StackFrame (BasicMem T)).jumpToBlock b1
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up _ t_dt_ptr (.Ptr (.Raw .None))
    (Target.ptrSize T) (Target.ptrAlign T) p_dp id_dp hbb1 rfl rfl hfdtp hlay_raw hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) rfl)
  inext; isplitl [Htok_dp]; { iexact Htok_dp }; isplitl [Hun_dp]; { iexact Hun_dp }; iintro %locs3 %⟨hsorted3, hperm3_raw⟩; rw [show frB1.next_stmt + 1 = 1 from rfl]
  have hperm3 : locs3.entries.Perm [(t_ref, p_rf), (ret, ret_ptr), (a0, p0)] := (hperm3_raw.symm.trans hperm2').cons_inv
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frB1 with locals := locs3, next_stmt := 1 } up _ t_ref (.Ptr (.Ref .Mutable gcfg.mtxPointee))
    (Target.ptrSize T) (Target.ptrAlign T) p_rf id_rf (.Ptr p_mtx.ptr) hbb1 rfl rfl hfref hlay_ref hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) rfl)
  inext; isplitl [Htok_rf]; { iexact Htok_rf }; isplitl [Hpt_rf]; { iexact Hpt_rf }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩
  rw [show ({ frB1 with locals := locs3, next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3).cons_inv
  let frEnd : StackFrame (BasicMem T) := { frB1 with locals := locs4, next_stmt := 2 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm4
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub' caller_ret_ptr ret_ptr MiniRust.unitTy unitValue
    id_ret Size.ZERO Align.ONE [(a0, p0)] emp hbb1 rfl rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted4 hperm_end hprov_ret hlay_u hwf_ret hd_u)
  have hun_ret_u : (.Tuple [] : MrValue) = unitValue := rfl
  irevert Hpt_ret; rw [hun_ret_u]; iintro Hpt_ret
  isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpt_ret]; { iexact Hpt_ret }
  isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_mtx.ptr) (.Ptr (.Raw .None)) hfa0 hlay_raw hprov0); iframe Htok0 Hp0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
  ihave Hun_lk := live_place_pts_to_uninit pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) (cfg.lkValOfBool b) cfg.lkTy $$ Hpts_lk
  ihave Hun_dt := (hde_dt p_dt) $$ Hde_T
  have h_un_eq : live_place_pts_uninit T pc.env p_mtx (.own 1) cfg.rty.ty = H_mtx.deinitPlace p_mtx := by
    change _ = live_place_pts_uninit T pc.env p_mtx (.own 1) H_mtx.semInterp.resolvedTy.ty
    dsimp only [H_mtx, spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]
  have h_un_build :
      place_meta T p_mtx (Ty.Tuple [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head none) id_m off_m ∗
      live_place_pts_uninit T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) cfg.lkTy ∗
      live_place_pts_uninit T pc.env p_dt (.own 1) cfg.dtTy ∗
      ([∗list] g ∈ tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)],
        ∃ pad_bs : List _root_.LLBC.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id_m ⟨off_m.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p_mtx (.own 1) cfg.rty.ty := by
    iintro ⟨#Hm, Hun_l, Hun_d, Hg⟩; rw [cfg.hrty_ty]
    iapply (live_place_pts_uninit_tuple_split (GF := GF) pc.env p_mtx (.own 1) [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p_mtx hal_addr_m)).mpr
    iexists id_m, off_m; isplitr; { iexact Hm }
    isplitl [Hun_l Hun_d]; { rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]; isplitl [Hun_l]; { iexact Hun_l }; isplitl [Hun_d]; { iexact Hun_d }; itrivial }
    iexact Hg
  ihave Hun_m := h_un_build $$ [Hun_lk Hun_dt Hgaps]; · { isplitr; { iexact Hm_m }; iframe Hun_lk Hun_dt Hgaps }
  irevert Hun_m; rw [h_un_eq]; iintro Hun_m
  iapply Hcont $$ [] [Hun_m Hpu' HΨ] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · isplitr; { ipureintro; rfl }; iframe Hun_m Hpu' HΨ

/-- `CrateFnSpecsCharon`-integrated field-delegating `SpinMutex<T>` `drop_glue` wrapper
    looking up `e_dt ∈ fnEnv.dropGlues` (`e_dt.H = H_T`) under `□ ▷ CrateFnSpecsCharon` (`[P2-1]`). -/
theorem spinMutexDropGlue_field_crate_lfn_wp (hwide : Target.WidePtrWf T)
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    {H_T : HiTyRel T GF Eff pc} [HiSend H_T] [HiPureDrop H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func dtDropFn : Function) {e_dt : CrateDropGlueEntry T GF Eff pc} (he_dt : e_dt ∈ fnEnv.dropGlues)
    (hH_dt : e_dt.H = H_T) (hmk_dt : e_dt.metaKind = .None) (hfn_dt : pc.env.prog.functions.get e_dt.fnName = some dtDropFn)
    (dtDropPtr : ThinPointer (BasicProvenance Unit))
    (ret a0 t_ref t_dt_ptr c0 : LocalName) (b0 b1 : BbName) (ub : Option BbName) (valA0 : Bool)
    (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hend_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.head.headSizeAndAlign.1.bytes) .Unsigned (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_ref ≠ ret ∧ t_ref ≠ a0 ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Mutable gcfg.mtxPointee)))
    (hfdtp : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hbb0 : func.blocks.get b0 = some ⟨(if valA0 then [.Validate (.Local a0) true] else []) ++
        [.StorageLive t_ref, .Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) cfg.rty.ty) (.Ref .Mutable gcfg.mtxPointee)),
         .StorageLive t_dt_ptr, .Assign (.Local t_dt_ptr) (.AddrOf (.Field (.Deref (.Load (.Local t_ref)) cfg.rty.ty) 1) (.Raw .None))],
        .Call (.Constant (.FnPointer e_dt.fnName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ptr)] (.Local ret) (some b1) ub, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t_dt_ptr, .StorageDead t_ref], .Return, .Regular⟩)
    (hcptr : pc.env.fn_ptrs.get e_dt.fnName = some dtDropPtr)
    (hfrom : (pc.env.fnFromPtr (.Ptr (dtDropPtr.widen none))).run = .ret (.ok dtDropFn))
    (hwf_c : Function.Wf T dtDropFn pc.env.prog) (hloc_c : dtDropFn.localsValidSize T = true)
    (hconv : func.calling_convention = dtDropFn.calling_convention)
    (hcret : dtDropFn.locals.get dtDropFn.ret = some MiniRust.unitTy)
    (hcargs : dtDropFn.args = [c0]) (hca0 : dtDropFn.locals.get c0 = some (.Ptr (.Raw .None)))
    (hde_dt : ∀ p_dt : MrPlace, H_T.deinitPlace p_dt ⊢@{IProp GF} live_place_pts_uninit T pc.env p_dt (.own 1) cfg.dtTy) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) .None p_mtx a Ψ) := by
  iintro #Hspecs
  iapply (spinMutexDropGlue_field_lfn_wp hwide cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost func dtDropFn e_dt.fnName dtDropPtr
    ret a0 t_ref t_dt_ptr c0 b0 b1 ub valA0 p_mtx a Ψ hfit_dt hinb_off_dt hsz_inb_m hpos_m hend_inb
    hwf hargs hret hstart hdist hfret hfa0 hfref hfdtp hbb0 hbb1 hcptr hfrom hwf_c hloc_c hconv hcret hcargs hca0 hde_dt)
  iintro %p_dt %x %Ψ_dt; inext
  have hlook := CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv he_dt p_dt (hH_dt ▸ x) Ψ_dt hfn_dt
  rcases e_dt with ⟨fn_e, H_e, mk_e⟩; dsimp only at hH_dt hmk_dt hlook ⊢; subst hH_dt hmk_dt
  iapply hlook; iexact Hspecs

end SpinMutexIntoInnerAndDropSection

/-! ## Section 5: Mode-2 `'static` (`ρ = .erased`) `SpinMutex::{lock, try_lock}` (`M83`) -/

section SpinMutexStaticMode2Section

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sm_cast_subeff_lock_itree {α β : Type} (h : α = β) (s : SpinMutexE β -< Eff)
    (hT : _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal β) = _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal α))
    (mid : MutexId) :
    cast hT (@spin_mutex_lock_itree Eff β s mid) = @spin_mutex_lock_itree Eff α (sm_cast_subeff h s) mid := by
  subst h; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sm_cast_subeff_try_lock_itree {α β : Type} (h : α = β) (s : SpinMutexE β -< Eff)
    (hT : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal β)) =
      _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal α)))
    (mid : MutexId) :
    cast hT (@spin_mutex_try_lock_itree Eff β s mid) = @spin_mutex_try_lock_itree Eff α (sm_cast_subeff h s) mid := by
  subst h; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem sm_extract_shr_static_arg {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (mtxTy : SymTy) (hsigIn : info.sig.inputs = [.ref .erased mtxTy .Shared])
    (hmtx_nb : mtxTy.hasBorrows = false) (hcar_mtx : ctx.carrier mtxTy = MutexId)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty)) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (q : Qp) (p_mtx : MrPlace) (a_id : SpinMutexId) (u : LLBCVal),
        ⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))] ∧
          a_id.mutexId = cast hcar_mtx (cast (ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args))⌝ ∗
        (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a_id () u ∗
        live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 := by
  iintro HownArgs
  icases (sm_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args (.ref .erased mtxTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, _, Harg_hd⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor .erased with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (sm_ownCallValCore_ref_shr_none_false env ctx bridge opaqueSpec γt .erased mtxTy _ mv0 ty0
          binds.toCursor cur₁ hmtx_nb hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      icases (sm_ownCallValCore_ref_shr_elim env ctx bridge opaqueSpec γt .erased mtxTy _ mv0 ty0
          binds.toCursor cur₁ b hmtx_nb hpop hres_mtx) $$ Harg_hd with
        ⟨%hH, %⟨hmv0, hty0, _, _, hrel⟩, _, Hshr, #Hinb⟩
      subst hmv0; subst hty0
      rcases b with ⟨b_in, b_H, b_pl, b_ln, b_q, b_ahi, b_w, b_u⟩
      dsimp only at hH hrel ⊢
      let a_mtx : H_mtx.HiTy := hH ▸ b_ahi
      let a_id : SpinMutexId := cast (by rw [hH_mtx]; rfl) a_mtx
      have hmid_eq : a_id.mutexId = cast hcar_mtx (cast (ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)) :=
        (hbr_mtx _ a_mtx).mp hrel
      have hshr_conv : b_H.shrHiPlace γt b_q b_pl b_ahi b_w b_u ⊢@{IProp GF}
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt b_q b_pl a_id () b_u := by
        subst hH; dsimp only [a_id, a_mtx]; subst hH_mtx; cases b_w; exact .rfl
      have hinb_conv : PlaceInboundsFor b_H b_pl ⊢@{IProp GF} live_place_inbounds T b_pl cfg.head.headSizeAndAlign.1 := by
        subst hH; rw [hH_mtx, placeInboundsFor_spinMutex]
      iexists b_q, b_pl, a_id, b_u
      isplitr; · ipureintro; exact ⟨by rw [hpt_mtx], hmid_eq⟩
      isplitl [Hshr]; · iapply hshr_conv; iexact Hshr
      iapply hinb_conv; iexact Hinb

/-- Mode-2 `'static` (`ρ = .erased`) lifting of `spinMutexLockWpSpec` into `aeneasSigFnSpec`. -/
theorem spinMutexLock_staticMode2_aeneasSigFnSpec_of_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (_ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (mtxTy guardSymTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref .erased mtxTy .Shared])
    (hsigOut : info.sig.output = guardSymTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_mtx : ctx.carrier mtxTy = MutexId) (hcar_gd : ctx.carrier guardSymTy = SpinMutexGuardVal Val)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (hRetGuard : ∀ (γt : LLBCThreadId) (a_gd : ctx.carrier guardSymTy) (rv : MrValue)
        (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
      cast hcar_gd a_gd = ⟨a.mutexId, cast hHi_T x⟩ → rv = .Tuple [.Ptr p_mtx.ptr] →
      (▷ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) ⊢@{IProp GF}
        OwnCallRet env ctx bridge opaqueSpec {} γt (cast (by rw [hsigOut]) a_gd) rv) :
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId)
        (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (spinMutexLockWpSpec cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
            cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd])
              (@spin_mutex_lock_itree Eff Val subVal mid))
          binds opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_extract_shr_static_arg env ctx bridge opaqueSpec info mtxTy hsigIn hmtx_nb hcar_mtx hres_mtx cfg gcfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hbr_mtx binds γt args) $$ HownArgs with
    ⟨%q, %p_mtx, %a_id, %u, %⟨hargs_eq, hmid_eq⟩, Hshr, #Hinb⟩
  subst hargs_eq
  let h_ty_res : SpinMutexGuardVal Val =
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) := by
    simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd]
  let h_cast_hi : _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal Val) =
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy) :=
    congrArg (fun X => _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal X)) hHi_T.symm
  let Φ_hi : SpinMutexGuardVal H_T.HiTy → IProp GF := fun g_hi =>
    binds.Ψ (cast h_ty_res ⟨g_hi.mutexId, cast hHi_T g_hi.val⟩)
  letI subHi : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
  have hwp_cast :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res)
          (@spin_mutex_lock_itree Eff Val subVal (cast hcar_mtx (cast (ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)))))
        binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (@spin_mutex_lock_itree Eff H_T.HiTy subHi a_id.mutexId) Φ_hi := by
    rw [sm_wpWith_cast_eq (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res) h_ty_res, ← hmid_eq]
    rw [← sm_cast_subeff_lock_itree hHi_T subVal h_cast_hi a_id.mutexId]
    have h_sym := (sm_wpWith_cast_eq (MSpecs := MSpecs γt) (M := ⊤) (TermPost := TermPost)
      h_cast_hi (congrArg SpinMutexGuardVal hHi_T.symm) (@spin_mutex_lock_itree Eff Val subVal a_id.mutexId) Φ_hi).symm
    refine Eq.trans ?_ h_sym
    congr 1; funext ⟨m, v⟩; dsimp only [Φ_hi]
    have hg_eq : (⟨m, v⟩ : SpinMutexGuardVal Val) =
        ⟨(cast (congrArg SpinMutexGuardVal hHi_T.symm) ⟨m, v⟩).mutexId,
         cast hHi_T (cast (congrArg SpinMutexGuardVal hHi_T.symm) ⟨m, v⟩).val⟩ := by
      cases hHi_T; rfl
    rw [← hg_eq]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  iapply Hcore $$ %q %p_mtx %a_id %u %γt %Φ_hi %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]) %callee_ret_ty
    [] [Hshr Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexLockWpSpec spinMutexUnsyncSpec
      isplitl [Hshr Hwp]; { isplitr; { ipureintro; rfl }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; iexact Hwp }; iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    irevert Hpost; unfold spinMutexLockWpSpec spinMutexUnsyncSpec
    iintro ⟨⟨%hrv, %x, Hgd, HΦ⟩, Hpu'⟩
    iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hgd Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        let h_no : ctx.carrier info.sig.output =
            (if info.sig.hasNonStaticMutSignature then
              ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
            else ctx.carrier info.sig.output) := by simp [hnoMut]
        let a_gd : ctx.carrier guardSymTy := cast hcar_gd.symm ⟨a_id.mutexId, cast hHi_T x⟩
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut]) a_gd
        let res_out := cast h_no a_out
        iexists res_out, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res ⟨a_id.mutexId, cast hHi_T x⟩ = res_out := by
            dsimp only [res_out, a_out, a_gd]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_gd.symm _))).symm
          irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ
        }
        isplitl [Hpu']; { iexact Hpu' }
        rw [sm_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hgd]
        · have ha_gd_eq : cast hcar_gd a_gd = ⟨a_id.mutexId, cast hHi_T x⟩ := by
            dsimp only [a_gd]; rw [cast_cast, cast_eq]
          iapply (hRetGuard γt a_gd rv q p_mtx a_id u x ha_gd_eq hrv); iexact Hgd
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Mode-2 `'static` (`ρ = .erased`) soundness bridge into `OwnStateSpecs.aeneasMode2FnSpec` (`SpinMutex::lock`). -/
theorem spinMutexLock_staticMode2_entry_sound {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF) (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar)) (mtxTy guardSymTy : SymTy)
    (hsigIn : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.inputs = [.ref .erased mtxTy .Shared])
    (hsigOut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.output = guardSymTy)
    (hnoMut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.hasNonStaticMutSignature = false)
    (hact : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.activeRegions = [])
    (hmtx_nb : mtxTy.hasBorrows = false) (hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId) (hcar_gd : hvalid.ctx.carrier guardSymTy = SpinMutexGuardVal Val)
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives))
    (func : Function) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (hRetGuard : ∀ (γt : LLBCThreadId) (a_gd : hvalid.ctx.carrier guardSymTy) (rv : MrValue) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
      cast hcar_gd a_gd = ⟨a.mutexId, cast hHi_T x⟩ → rv = .Tuple [.Ptr p_mtx.ptr] →
      (▷ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) ⊢@{IProp GF} OwnCallRet hvalid.env hvalid.ctx hvalid.bridge opaqueSpec {} γt (cast (by rw [hsigOut]) a_gd) rv) :
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func (spinMutexLockWpSpec cfg gcfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasMode2FnSpec MSpecs TermPost hvalid sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
        (fun a_args =>
          let mid : MutexId := cast hcar_mtx (cast (hvalid.ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
          cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd]) (@spin_mutex_lock_itree Eff Val subVal mid)) binds opaqueSpec) :=
  spinMutexLock_staticMode2_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs ms TermPost
    (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives) mtxTy guardSymTy
    hsigIn hsigOut hnoMut hact hmtx_nb hcar_mtx hcar_gd hres_mtx cfg gcfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hHi_T hbr_mtx binds func opaqueSpec hRetGuard

/-- Mode-2 `'static` (`ρ = .erased`) lifting of `spinMutexTryLockWpSpec` into `aeneasSigFnSpec`. -/
theorem spinMutexTryLock_staticMode2_aeneasSigFnSpec_of_wp {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd : FunDecl} (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (_ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt)) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (mtxTy optGuardSymTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref .erased mtxTy .Shared]) (hsigOut : info.sig.output = optGuardSymTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = []) (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_mtx : ctx.carrier mtxTy = MutexId) (hcar_opt : ctx.carrier optGuardSymTy = Option (SpinMutexGuardVal Val))
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel env ctx bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (hRetOptGuard : ∀ (γt : LLBCThreadId) (a_opt : ctx.carrier optGuardSymTy) (acquired : Bool)
        (rv : MrValue) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal),
      (if acquired then ∃ x : H_T.HiTy, ⌜cast hcar_opt a_opt = some ⟨a.mutexId, cast hHi_T x⟩ ∧ rv = .Variant ocfg.someDisc (.Tuple [.Ptr p_mtx.ptr])⌝ ∗
          ▷ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])
       else ⌜cast hcar_opt a_opt = none ∧ rv = .Variant ocfg.noneDisc unitValue⌝ ∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u) ⊢@{IProp GF}
        OwnCallRet env ctx bridge opaqueSpec {} γt (cast (by rw [hsigOut]) a_opt) rv) :
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func (spinMutexTryLockWpSpec cfg gcfg ocfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
        (fun a_args =>
          let mid : MutexId := cast hcar_mtx (cast (ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
          cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_opt]) (@spin_mutex_try_lock_itree Eff Val subVal mid))
        binds opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre; icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_extract_shr_static_arg env ctx bridge opaqueSpec info mtxTy hsigIn hmtx_nb hcar_mtx hres_mtx cfg gcfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hbr_mtx binds γt args) $$ HownArgs with
    ⟨%q, %p_mtx, %a_id, %u, %⟨hargs_eq, hmid_eq⟩, Hshr, #Hinb⟩; subst hargs_eq
  let h_ty_res : Option (SpinMutexGuardVal Val) = (if info.sig.hasNonStaticMutSignature then
      ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by
    simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_opt]
  let h_cast_hi : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal Val)) = _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal H_T.HiTy)) :=
    congrArg (fun X => _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal X))) hHi_T.symm
  let Φ_hi : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF := fun og_hi => binds.Ψ (cast h_ty_res (og_hi.map fun g => ⟨g.mutexId, cast hHi_T g.val⟩))
  letI subHi : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
  have hwp_cast : wpWith (MSpecs γt) ⊤ TermPost (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res)
      (@spin_mutex_try_lock_itree Eff Val subVal (cast hcar_mtx (cast (ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args))))) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost (@spin_mutex_try_lock_itree Eff H_T.HiTy subHi a_id.mutexId) Φ_hi := by
    rw [sm_wpWith_cast_eq (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res) h_ty_res, ← hmid_eq]
    rw [← sm_cast_subeff_try_lock_itree hHi_T subVal h_cast_hi a_id.mutexId]
    have h_sym := (sm_wpWith_cast_eq (MSpecs := MSpecs γt) (M := ⊤) (TermPost := TermPost)
      h_cast_hi (congrArg (fun X => Option (SpinMutexGuardVal X)) hHi_T.symm) (@spin_mutex_try_lock_itree Eff Val subVal a_id.mutexId) Φ_hi).symm
    refine Eq.trans ?_ h_sym; congr 1; funext og; dsimp only [Φ_hi]
    have hog_eq : og = (cast (congrArg (fun X => Option (SpinMutexGuardVal X)) hHi_T.symm) og).map (fun g => ⟨g.mutexId, cast hHi_T g.val⟩) := by
      cases hHi_T; cases og <;> rfl
    rw [← hog_eq]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  iapply Hcore $$ %q %p_mtx %a_id %u %γt %Φ_hi %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]) %callee_ret_ty [] [Hshr Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold spinMutexTryLockWpSpec spinMutexUnsyncSpec
      isplitl [Hshr Hwp]; { isplitr; { ipureintro; rfl }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; iexact Hwp }; iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts; irevert Hpost; unfold spinMutexTryLockWpSpec spinMutexUnsyncSpec
    iintro ⟨⟨%acq, %hrv, Hbranch⟩, Hpu'⟩
    cases acq
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrv; irevert Hbranch; simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨Hshr_out, HΦ⟩
      iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hshr_out Hpool'] Hpts; { ipureintro; exact hjmp }; isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        let h_no : ctx.carrier info.sig.output = (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by simp [hnoMut]
        let a_opt : ctx.carrier optGuardSymTy := cast hcar_opt.symm none
        let res_out := cast h_no (cast (by rw [hsigOut]) a_opt)
        iexists res_out, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res (Option.map (fun g : SpinMutexGuardVal H_T.HiTy => (⟨g.mutexId, cast hHi_T g.val⟩ : SpinMutexGuardVal Val)) none) = res_out := by
            dsimp only [res_out, a_opt, Option.map]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_opt.symm _))).symm
          irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ }
        isplitl [Hpu']; { iexact Hpu' }; rw [sm_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; isplitl [Hshr_out]
        · iapply (hRetOptGuard γt a_opt false rv q p_mtx a_id u); simp only [Bool.false_eq_true, ↓reduceIte]; isplitr
          · ipureintro; refine ⟨?_, hrv⟩; dsimp only [a_opt]; rw [cast_cast, cast_eq]
          iexact Hshr_out
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'
    · simp only [↓reduceIte] at hrv; irevert Hbranch; simp only [↓reduceIte]; iintro ⟨%x, Hgd, HΦ⟩
      iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hgd Hpool'] Hpts; { ipureintro; exact hjmp }; isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        let h_no : ctx.carrier info.sig.output = (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := by simp [hnoMut]
        let a_opt : ctx.carrier optGuardSymTy := cast hcar_opt.symm (some ⟨a_id.mutexId, cast hHi_T x⟩)
        let res_out := cast h_no (cast (by rw [hsigOut]) a_opt)
        iexists res_out, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; {
          have hfx : cast h_ty_res (Option.map (fun g : SpinMutexGuardVal H_T.HiTy => (⟨g.mutexId, cast hHi_T g.val⟩ : SpinMutexGuardVal Val)) (some ⟨a_id.mutexId, x⟩)) = res_out := by
            dsimp only [res_out, a_opt, Option.map]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_opt.symm _))).symm
          irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ }
        isplitl [Hpu']; { iexact Hpu' }; rw [sm_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; isplitl [Hgd]
        · iapply (hRetOptGuard γt a_opt true rv q p_mtx a_id u); simp only [↓reduceIte]; iexists x; isplitr
          · ipureintro; refine ⟨?_, hrv⟩; dsimp only [a_opt]; rw [cast_cast, cast_eq]
          iexact Hgd
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Mode-2 `'static` (`ρ = .erased`) soundness bridge into `OwnStateSpecs.aeneasMode2FnSpec` (`SpinMutex::try_lock`). -/
theorem spinMutexTryLock_staticMode2_entry_sound {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (TermPost : TerminationInfo → IProp GF) (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar)) (mtxTy optGuardSymTy : SymTy)
    (hsigIn : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.inputs = [.ref .erased mtxTy .Shared])
    (hsigOut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.output = optGuardSymTy)
    (hnoMut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.hasNonStaticMutSignature = false)
    (hact : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.activeRegions = [])
    (hmtx_nb : mtxTy.hasBorrows = false) (hcar_mtx : hvalid.ctx.carrier mtxTy = MutexId) (hcar_opt : hvalid.ctx.carrier optGuardSymTy = Option (SpinMutexGuardVal Val))
    {H_T H_mtx : HiTyRel T GF Eff pc} (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (hHi_T : H_T.HiTy = Val)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx hcar_mtx (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives))
    (func : Function) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (hRetOptGuard : ∀ (γt : LLBCThreadId) (a_opt : hvalid.ctx.carrier optGuardSymTy) (acquired : Bool) (rv : MrValue) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal),
      (if acquired then ∃ x : H_T.HiTy, ⌜cast hcar_opt a_opt = some ⟨a.mutexId, cast hHi_T x⟩ ∧ rv = .Variant ocfg.someDisc (.Tuple [.Ptr p_mtx.ptr])⌝ ∗
          ▷ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])
       else ⌜cast hcar_opt a_opt = none ∧ rv = .Variant ocfg.noneDisc unitValue⌝ ∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u) ⊢@{IProp GF}
        OwnCallRet hvalid.env hvalid.ctx hvalid.bridge opaqueSpec {} γt (cast (by rw [hsigOut]) a_opt) rv) :
    (∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF),
      letI : SpinMutexE H_T.HiTy -< Eff := sm_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func (spinMutexTryLockWpSpec cfg gcfg ocfg Inv γt_canon mtxSem br (MSpecs γt_call) TermPost Φ q p_mtx a u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasMode2FnSpec MSpecs TermPost hvalid sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
        (fun a_args =>
          let mid : MutexId := cast hcar_mtx (cast (hvalid.ctx.carrier_ref .erased mtxTy .Shared) (cast (by rw [hsigIn]; rfl) a_args))
          cast (by simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_opt]) (@spin_mutex_try_lock_itree Eff Val subVal mid)) binds opaqueSpec) :=
  spinMutexTryLock_staticMode2_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs ms TermPost
    (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives) mtxTy optGuardSymTy
    hsigIn hsigOut hnoMut hact hmtx_nb hcar_mtx hcar_opt hres_mtx cfg gcfg ocfg hpt_mtx Inv γt_canon mtxSem br hH_mtx hHi_T hbr_mtx binds func opaqueSpec hRetOptGuard

end SpinMutexStaticMode2Section

/-! ## Section 6: Silent Kernel Sanity Canaries (`0` Banned Tokens, Projection-Only `ValidHiInst`) -/

section SpinMutexOpsWPCanaries

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] (α : Type) :
    SpinMutexReleaseStep GF (SpinMutexE α) α (spinMutexCoupledMagicSpecs α) :=
  SpinMutexReleaseStep.ofCoupled α

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {H_T : HiTyRel T GF Eff pc} (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) :
    HiPureDrop (spinMutexHiTyRelWithSem (Eff := Eff) cfg Inv γt_canon mtxSem br) :=
  instHiPureDropSpinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br

private theorem spinMutex_uint32_ne_bool : UInt32 ≠ Bool := fun h => by
  have hc : ∀ (A B : Type) (hAB : A = B) {x y : A}, cast hAB x = cast hAB y → x = y := by rintro _ _ rfl _ _ heq; exact heq
  have h01 : (0 : UInt32) ≠ 1 := by decide
  have h02 : (0 : UInt32) ≠ 2 := by decide
  have h12 : (1 : UInt32) ≠ 2 := by decide
  cases h0 : cast h (0 : UInt32) <;> cases h1 : cast h (1 : UInt32) <;> cases h2 : cast h (2 : UInt32)
  all_goals first
    | exact h01 (hc _ _ h (h0.trans h1.symm))
    | exact h02 (hc _ _ h (h0.trans h2.symm))
    | exact h12 (hc _ _ h (h1.trans h2.symm))

private noncomputable def spinMutexTwoCarrierDispatch (Eff : _root_.ITree.Effect.{0})
    (subU32 : SpinMutexE UInt32 -< Eff) (subBool : SpinMutexE Bool -< Eff) :
    SpinMutexEffDispatch Eff := fun α =>
  letI := Classical.propDecidable
  if h1 : α = UInt32 then some ⟨UInt32, ⟨h1⟩, subU32⟩
  else if h2 : α = Bool then some ⟨Bool, ⟨h2⟩, subBool⟩
  else none

/-- `[P1-1]` Polymorphic `.typeVar 0` non-vacuity canary: one `SpinMutexEffDispatch` dispatches
    the same polymorphic `elemTy = .typeVar 0` to two genuinely distinct concrete carriers (`UInt32` and `Bool`). -/
private example {Eff : _root_.ITree.Effect.{0}}
    (subU32 : SpinMutexE UInt32 -< Eff) (subBool : SpinMutexE Bool -< Eff)
    (krate : Crate) (fd : FunDecl) (hnt : 0 < fd.generics.numTypes)
    (cv : Fin fd.generics.numConsts → Int) (l : Fin fd.generics.numTypes → RustLayout)
    (d1 : TraitDictTuple Eff krate fd (fun _ => UInt32) cv l)
    (d2 : TraitDictTuple Eff krate fd (fun _ => Bool) cv l) :
    spinMutexTwoCarrierDispatch Eff subU32 subBool
        (evalHiCarrier krate fd (fun _ => UInt32) cv d1 (.typeVar 0) (fun _ _ _ => none) 64) =
      some ⟨UInt32, ⟨by simp [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]⟩, subU32⟩ ∧
    spinMutexTwoCarrierDispatch Eff subU32 subBool
        (evalHiCarrier krate fd (fun _ => Bool) cv d2 (.typeVar 0) (fun _ _ _ => none) 64) =
      some ⟨Bool, ⟨by simp [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]⟩, subBool⟩ := by
  have h1 : ∀ (α : Type) (h : α = UInt32), spinMutexTwoCarrierDispatch Eff subU32 subBool α = some ⟨UInt32, ⟨h⟩, subU32⟩ := by
    rintro _ rfl; simp [spinMutexTwoCarrierDispatch]
  have h2 : ∀ (α : Type) (h : α = Bool), spinMutexTwoCarrierDispatch Eff subU32 subBool α = some ⟨Bool, ⟨h⟩, subBool⟩ := by
    rintro _ rfl; simp [spinMutexTwoCarrierDispatch, dite_eq_right spinMutex_uint32_ne_bool.symm]
  exact ⟨h1 _ _, h2 _ _⟩

/-- `[P1-1]` `mkSpinMutexNewExternFunCharon` canary with polymorphic `SpinMutexEffDispatch Eff` and `0` `hInv_emp`. -/
private noncomputable def spinMutexNewCharonSanity {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (info : InferredSigSlots) (hinf : inferSigSlots? krate 64 fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = mtxTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ tc cv _lay d, evalHiCarrier krate fd tc cv d mtxTy (fun _ _ _ => none) 64 = MutexId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
          (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : SpinMutexNewConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (x : rw.H_T.HiTy) (mv_in : MrValue) (mid : MutexId),
            lfn_wp pc TermPost mfn (spinMutexNewAuthSpec rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br x mv_in mid))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
        (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        SpinMutexNewConcreteResolved dispatch MSpecs elemTy mtxTy hmtx_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkSpinMutexNewExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind (fun _ _ _ => none) 64 {}
    info hinf dispatch elemTy mtxTy hsigIn hsigOut hnoMut hact helem_nb hmtx_nb hmtx_car hCore hResolved

/-- Non-trivial invariant predicate (`[P1-2]`, NOT satisfied by `⊢ evenU32Inv n` for odd `n`). -/
private def evenU32Inv {GF : BundledGFunctors} (n : UInt32) : IProp GF := iprop(⌜n.toNat % 2 = 0⌝)

private theorem spinMutex_evenInv_sub {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {α : Type} (hEq : α = UInt32) :
    SpinMutexInvMagicSub GF (SpinMutexE UInt32) UInt32
      (fun v => evenU32Inv (cast hEq (cast hEq.symm v)))
      (spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp))) := by
  have heq : (fun v : UInt32 => evenU32Inv (GF := GF) (cast hEq (cast hEq.symm v))) = evenU32Inv := by
    funext v; simp [cast_cast, cast_eq]
  rw [heq]; exact SpinMutexInvMagicSub.ofHoare UInt32 evenU32Inv

/-- `[P1-2]` & `[P2-1]` Non-trivial `evenU32Inv` canary for `SpinMutex::new`, `into_inner`, and `dropGlueFnSpec`. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env (SpinMutexE UInt32) krate fd adtMap aliasFuel}
    (TermPost : TerminationInfo → IProp GF) (hvalid : ValidHiInst T GF (SpinMutexE UInt32) pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch (SpinMutexE UInt32)) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = mtxTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ tc cv lay d, evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hcar_el : hvalid.ctx.carrier elemTy = UInt32)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨UInt32, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, inferInstance⟩)
    {H_T H_mtx : HiTyRel T GF (SpinMutexE UInt32) pc} (hs_T : HiSend H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (hHi_T : H_T.HiTy = UInt32)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br)
    (hbr_T : ∀ a b, hvalid.bridge.rel elemTy H_T hres_T a b → cast hHi_T b = cast hcar_el a)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (binds : AeneasCallBinds T GF (SpinMutexE UInt32) pc hvalid.ctx info) (func dgFunc : Function)
    (p_mtx : MrPlace) (a : SpinMutexId) (Ψ : Unit → IProp GF) :
    ((∀ (x : H_T.HiTy) (mv_in : MrValue) (mid : MutexId),
      lfn_wp pc TermPost func (spinMutexNewAuthSpec cfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br x mv_in mid)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec (fun _ => spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp)))
          TermPost hvalid info hinf (spinMutexNewPolyITreeModel dispatch info hinf elemTy mtxTy hsigIn hsigOut hnoMut hmtx_car) binds hadt)) ∧
    (lfn_wp pc TermPost dgFunc (spinMutexDropGlueNoopCoreSpec cfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br
        (fun _ => spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp))) TermPost p_mtx a Ψ) ⊢@{IProp GF}
      lfn_wp pc TermPost dgFunc (dropGlueFnSpec pc (fun _ => spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp)))
        TermPost (spinMutexHiTyRelWithSem cfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br) .None p_mtx a Ψ)) := by
  refine ⟨?_, spinMutexDropGlue_dropGlueFnSpec_of_core cfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br _ TermPost dgFunc p_mtx a Ψ⟩
  exact spinMutexNew_aeneasPolyFnSpec_of_wp (fun _ => spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp)))
    TermPost hvalid info hinf dispatch elemTy mtxTy hsigIn hsigOut hnoMut hact helem_nb hmtx_nb hadt hmtx_car
    inferInstance hcar_el hdisp hs_T hres_T hres_mtx cfg (fun v => evenU32Inv (cast hHi_T v)) hHi_T
    (fun _ => spinMutex_evenInv_sub hHi_T) γt_canon mtxSem br hH_mtx hbr_T hbr_mtx binds func

/-- `[P1-2]` Non-trivial `evenU32Inv` canary for post-`B3a` `SpinMutex::get_mut` (`0` `hInv_emp`, `0` `SpinMutexReleaseStep`). -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env (SpinMutexE UInt32) krate fd adtMap aliasFuel}
    (TermPost : TerminationInfo → IProp GF) (hvalid : ValidHiInst T GF (SpinMutexE UInt32) pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch (SpinMutexE UInt32)) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy mtxTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [mtxTy.eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false) (hmtx_nb : mtxTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (hmtx_car : ∀ tc cv lay d, evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hcar_el : hvalid.ctx.carrier elemTy = UInt32)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨UInt32, ⟨(congrFun (sm_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, inferInstance⟩)
    {H_T H_mtx : HiTyRel T GF (SpinMutexE UInt32) pc}
    (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (hpt_mtx : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee)
    (hHi_T : H_T.HiTy = UInt32) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hH_mtx : H_mtx = spinMutexHiTyRelWithSem cfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br)
    (hbr_T : ∀ a b, hvalid.bridge.rel elemTy H_T hres_T a b ↔ cast hHi_T b = cast hcar_el a)
    (hbr_mtx : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hmtx_car _ _ _ _) (by rw [hH_mtx]; rfl))
    (her_mtx : SpinMutexEraseCompat hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (binds : AeneasCallBinds T GF (SpinMutexE UInt32) pc hvalid.ctx info) (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc]) :
    (∀ (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal),
      lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg (fun v => evenU32Inv (cast hHi_T v)) γt_canon mtxSem br p_mtx a v_mtx)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (smOpsB3aSigFnSpec hvalid.env hvalid.ctx hvalid.bridge
        (fun _ => spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp))) TermPost info ρ
        (fun a_args => cast (sm_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (spinMutexGetMutPolyITreeModel dispatch info hinf ρ elemTy mtxTy hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq hmtx_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts (cast (sm_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)))
        binds .empty) :=
  spinMutexGetMut_postB3a_poly_wp (fun _ => spinMutexMagicSpecs evenU32Inv (fun _ => iprop(emp)) (fun _ => iprop(emp)))
    TermPost hvalid info hinf dispatch ρ hne elemTy mtxTy hsigIn hsigOut hmut_true hact hdag hno_ni hmi_eq hmo_eq
    helem_nb hmtx_nb hadt hmtx_car inferInstance hcar_el hdisp hres_T hres_mtx cfg gcfg hpt_mtx
    (fun v => evenU32Inv (cast hHi_T v)) hHi_T (fun _ => spinMutex_evenInv_sub hHi_T)
    γt_canon mtxSem br hH_mtx hbr_T hbr_mtx her_mtx hfit_dt binds func hargs_fn

end SpinMutexOpsWPCanaries

end Aeneas.Stdlib
