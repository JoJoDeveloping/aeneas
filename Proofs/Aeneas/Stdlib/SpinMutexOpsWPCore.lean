/-
  Wave-4A Core Verification for `#![no_std]` `SpinMutex<T>` & `SpinMutexGuard<'a, T>`
  (`Aeneas.Stdlib.SpinMutexOpsWPCore`, `M73a`).

  Built strictly over frozen Wave 0/1/2/3A modules (zero `OwnVal*`/`OwnState*` imports so `M73`
  `SpinMutexOpsWP.lean` can layer thin `ExternFunCharon` wrappers once `M47` locks):
  - **Section 1**: Layer-1 `SpinMutexE` (`MutexE`) `MagicSpecs`, `ITree` models (`spin_mutex_new_itree`,
    `spin_mutex_lock_itree`, `spin_mutex_try_lock_itree`, `spin_mutex_guard_deref_itree`,
    `spin_mutex_guard_deref_mut_itree`, `spin_mutex_guard_drop_itree`, `spin_mutex_get_mut_itree`,
    `spin_mutex_into_inner_itree`), and `wpWith` coupling/Hoare rules.
  - **Section 2**: `SpinMutexAtomicMode` (`AtomicU32` / `AtomicBool`), `SpinMutexGuardLayoutCfg`,
    `place_pts` transparent wrapper equivalence, `spinMutexGuardRel`, 0-step `ptr_inbounds_alive`
    & atomic lock-word accessors, and `checkout`/`checkin`/`deref`/`deref_mut`/`get_mut`/`into_inner`
    resource bridges.
  - **Section 3**: `NaPool γt (↑unsyncN)`-absorbing `SpinMutex::new` `LFnSpec` & `lfn_wp`, plus
    `const`-initialized `static LOCK: SpinMutex<T> = SpinMutex::new(...)` `StaticGlobals` decoding.
  - **Section 4**: `NaPool γt (↑unsyncN)`-absorbing `SpinMutex::try_lock` & `SpinMutex::lock`
    (CAS spin-loop via `LCfgWP_loop` / `iLöb` + `spin_loop`).
  (Sections 5 & 6 — `SpinMutexGuard::{deref, deref_mut, drop, drop_glue}`, `SpinMutex::{get_mut, into_inner}`,
   and kernel sanity canaries — layer on top in `SpinMutexGuardWPCore.lean`.)
-/
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.Stdlib.SpinMutexHiRel
import Proofs.Aeneas.ITree.Effects
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.Showcases.StdCoreAtomicWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.Lib _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.ITree _root_.Aeneas.IrisWP

local notation "CellId" => _root_.LLBC.CellId
local notation "ByteVal" => _root_.LLBC.ByteVal
local notation "NoErrPost" => _root_.MiniRust.Iris.NoErrPost

/-! ## Section 1: Layer-1 4-Constructor `SpinMutexE`, `SpinMutexMagicSub`, `ITree` Models, & `wpWith` Laws -/

section Layer1SpinMutexITree

/-- Layer-1 request type for `SpinMutex<Val>` with 4 distinct constructors matching Rust's
    `new`, blocking `lock`, non-blocking `try_lock`, and `Guard::drop` / `get_mut` release (`[P1-8]`). -/
inductive SpinMutexReq (Val : Type) : Type where
  | new (v : Val)
  | acquire (id : MutexId)
  | tryAcquire (id : MutexId)
  | release (id : MutexId) (v : Val)
  deriving DecidableEq, Repr, BEq

/-- Layer-1 response type family for `SpinMutexReq Val`. -/
@[reducible] def SpinMutexResp (Val : Type) : SpinMutexReq Val → Type
  | .new _ => MutexId
  | .acquire _ => Val
  | .tryAcquire _ => Option Val
  | .release _ _ => Unit

/-- Canonical 4-constructor Layer-1 effect for `SpinMutex<Val>` operations. -/
@[implicit_reducible] def SpinMutexE (Val : Type) : _root_.ITree.Effect.{0} :=
  ⟨SpinMutexReq Val, SpinMutexResp Val⟩

namespace SpinMutexE

@[reducible] def new {Eff : _root_.ITree.Effect.{0}} {Val : Type} [SpinMutexE Val -< Eff] (v : Val) :
    _root_.ITree.ITree Eff MutexId :=
  _root_.ITree.Effect.trigger (E₁ := SpinMutexE Val) (.new v)

@[reducible] def acquire {Eff : _root_.ITree.Effect.{0}} {Val : Type} [SpinMutexE Val -< Eff] (id : MutexId) :
    _root_.ITree.ITree Eff Val :=
  _root_.ITree.Effect.trigger (E₁ := SpinMutexE Val) (.acquire id)

@[reducible] def tryAcquire {Eff : _root_.ITree.Effect.{0}} {Val : Type} [SpinMutexE Val -< Eff] (id : MutexId) :
    _root_.ITree.ITree Eff (Option Val) :=
  _root_.ITree.Effect.trigger (E₁ := SpinMutexE Val) (.tryAcquire id)

@[reducible] def release {Eff : _root_.ITree.Effect.{0}} {Val : Type} [SpinMutexE Val -< Eff] (id : MutexId) (v : Val) :
    _root_.ITree.ITree Eff Unit :=
  _root_.ITree.Effect.trigger (E₁ := SpinMutexE Val) (.release id v)

end SpinMutexE

/-- Layer-1 carrier for `SpinMutexGuard<'a, T>`, pairing the logical `MutexId` with the
    checked-out payload value `val : α`. -/
structure SpinMutexGuardVal (α : Type) where
  mutexId : MutexId
  val     : α
  deriving DecidableEq, Repr, Inhabited

/-- Functional update helper for `SpinMutexGuardVal` on `DerefMut` borrow expiration. -/
def SpinMutexGuardVal.setVal {α : Type} (g : SpinMutexGuardVal α) (x' : α) :
    SpinMutexGuardVal α :=
  { g with val := x' }

/-- Consuming-polarity coupling contract (`[P1-7]`) for `[SpinMutexE α -< Eff]` (`MSpecs ⊢ spinMutexCoupledMagicSpecs`):
    unpacks `MSpecs.run` triggers in `wpWith` preconditions into stepped `|={M}=>` continuations. -/
structure SpinMutexMagicSub (GF : BundledGFunctors) {hlc : HasLC} [InvGS_gen hlc GF]
    (Eff : _root_.ITree.Effect.{0}) (α : Type) [sub : SpinMutexE α -< Eff]
    (MSpecs : MagicSpecs GF Eff) where
  new_consume : ∀ (M : CoPset) (x : α) (Ψ : MutexId → IProp GF),
    MSpecs.run (sub.map (.new x)).1 M (fun o => Ψ ((sub.map (.new x)).2 o)) ⊢@{IProp GF} |={M}=> ∃ mid : MutexId, Ψ mid
  acquire_consume : ∀ (M : CoPset) (mid : MutexId) (x : α) (Ψ : α → IProp GF),
    MSpecs.run (sub.map (.acquire mid)).1 M (fun o => Ψ ((sub.map (.acquire mid)).2 o)) ⊢@{IProp GF} |={M}=> Ψ x
  tryAcquire_consume : ∀ (M : CoPset) (mid : MutexId) (res : Option α) (Ψ : Option α → IProp GF),
    MSpecs.run (sub.map (.tryAcquire mid)).1 M (fun o => Ψ ((sub.map (.tryAcquire mid)).2 o)) ⊢@{IProp GF} |={M}=> Ψ res
  release_consume : ∀ (M : CoPset) (mid : MutexId) (x' : α) (Ψ : Unit → IProp GF),
    MSpecs.run (sub.map (.release mid x')).1 M (fun o => Ψ ((sub.map (.release mid x')).2 o)) ⊢@{IProp GF} |={M}=> Ψ ()

/-- Producing-polarity coupling contract retained for explicit forward `wpWith` derivations. -/
structure SpinMutexEffCoupling (GF : BundledGFunctors) {hlc : HasLC} [InvGS_gen hlc GF]
    (Eff : _root_.ITree.Effect.{0}) (α : Type) [sub : SpinMutexE α -< Eff]
    (MSpecs : MagicSpecs GF Eff) where
  new_step : ∀ (M : CoPset) (x : α) (Ψ : MutexId → IProp GF),
    (∀ mid : MutexId, Ψ mid) ⊢@{IProp GF}
      MSpecs.run (sub.map (.new x)).1 M (fun o => Ψ ((sub.map (.new x)).2 o))
  acquire_step : ∀ (M : CoPset) (mid : MutexId) (x : α) (Ψ : α → IProp GF),
    Ψ x ⊢@{IProp GF}
      MSpecs.run (sub.map (.acquire mid)).1 M (fun o => Ψ ((sub.map (.acquire mid)).2 o))
  tryAcquire_step : ∀ (M : CoPset) (mid : MutexId) (res : Option α) (Ψ : Option α → IProp GF),
    Ψ res ⊢@{IProp GF}
      MSpecs.run (sub.map (.tryAcquire mid)).1 M (fun o => Ψ ((sub.map (.tryAcquire mid)).2 o))
  release_step : ∀ (M : CoPset) (mid : MutexId) (x' : α) (Ψ : Unit → IProp GF),
    Ψ () ⊢@{IProp GF}
      MSpecs.run (sub.map (.release mid x')).1 M (fun o => Ψ ((sub.map (.release mid x')).2 o))

/-- Coupled `HoareMagicSpec` table for `SpinMutexE α` (`Inv` tracked physically/logically inside `SpinMutexHiRel`). -/
def spinMutexCoupledHoareSpec {GF : BundledGFunctors} (α : Type) : ∀ q : (SpinMutexE α).I, HoareMagicSpec GF (SpinMutexE α) q
  | .new _ => { Idx := MutexId, Pre := fun _ => iprop(emp), Post := fun mid o => iprop(⌜o = mid⌝), mask := ∅ }
  | .acquire _ => { Idx := Unit, Pre := fun _ => iprop(emp), Post := fun _ _ => iprop(emp), mask := ∅ }
  | .tryAcquire _ => { Idx := Unit, Pre := fun _ => iprop(emp), Post := fun _ _ => iprop(emp), mask := ∅ }
  | .release _ _ => { Idx := Unit, Pre := fun _ => iprop(emp), Post := fun _ _ => iprop(emp), mask := ∅ }

/-- Default coupled `MagicSpecs` for `SpinMutexE α`. -/
def spinMutexCoupledMagicSpecs {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] (α : Type) : MagicSpecs GF (SpinMutexE α) :=
  MagicSpecs.ofHoareAll (spinMutexCoupledHoareSpec α)

theorem SpinMutexMagicSub.ofCoupled {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] (α : Type) :
    SpinMutexMagicSub GF (SpinMutexE α) α (spinMutexCoupledMagicSpecs α) where
  new_consume M x Ψ := by
    dsimp only [spinMutexCoupledMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexCoupledHoareSpec]
    iintro H; imod H with ⟨%_, %mid, _, Hk⟩; imod Hk $$ %mid [] with HΨ; { ipureintro; rfl }; imodintro; iexists mid; iexact HΨ
  acquire_consume M mid x Ψ := by
    dsimp only [spinMutexCoupledMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexCoupledHoareSpec]
    iintro H; imod H with ⟨%_, %_, _, Hk⟩; iapply Hk $$ %x []; itrivial
  tryAcquire_consume M mid res Ψ := by
    dsimp only [spinMutexCoupledMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexCoupledHoareSpec]
    iintro H; imod H with ⟨%_, %_, _, Hk⟩; iapply Hk $$ %res []; itrivial
  release_consume M mid x' Ψ := by
    dsimp only [spinMutexCoupledMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, _root_.ITree.Subeffect.map, spinMutexCoupledHoareSpec]
    iintro H; imod H with ⟨%_, %_, _, Hk⟩; iapply Hk $$ %() []; itrivial

/-- Lift `SpinMutexMagicSub` into the left summand of an effect stack `E₁ ⊕ₑ E₂`. -/
theorem SpinMutexMagicSub.sumInl {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type}
    [sub : SpinMutexE α -< E₁] {ms₁ : MagicSpecs GF E₁} (ms₂ : MagicSpecs GF E₂) (c : SpinMutexMagicSub GF E₁ α ms₁) :
    SpinMutexMagicSub GF (E₁ ⊕ₑ E₂) α (ms₁.sum ms₂) where
  new_consume := c.new_consume; acquire_consume := c.acquire_consume; tryAcquire_consume := c.tryAcquire_consume; release_consume := c.release_consume

/-- Lift `SpinMutexMagicSub` into the right summand of an effect stack `E₁ ⊕ₑ E₂`. -/
theorem SpinMutexMagicSub.sumInr {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type}
    [sub : SpinMutexE α -< E₂] (ms₁ : MagicSpecs GF E₁) {ms₂ : MagicSpecs GF E₂} (c : SpinMutexMagicSub GF E₂ α ms₂) :
    SpinMutexMagicSub GF (E₁ ⊕ₑ E₂) α (ms₁.sum ms₂) where
  new_consume := c.new_consume; acquire_consume := c.acquire_consume; tryAcquire_consume := c.tryAcquire_consume; release_consume := c.release_consume

/-- Lift a `SpinMutexEffCoupling` into the left summand of an effect stack `E₁ ⊕ₑ E₂`. -/
theorem SpinMutexEffCoupling.sumInl {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type}
    [sub : SpinMutexE α -< E₁] {ms₁ : MagicSpecs GF E₁} (ms₂ : MagicSpecs GF E₂) (c : SpinMutexEffCoupling GF E₁ α ms₁) :
    SpinMutexEffCoupling GF (E₁ ⊕ₑ E₂) α (ms₁.sum ms₂) where
  new_step := c.new_step; acquire_step := c.acquire_step; tryAcquire_step := c.tryAcquire_step; release_step := c.release_step

/-- Lift a `SpinMutexEffCoupling` into the right summand of an effect stack `E₁ ⊕ₑ E₂`. -/
theorem SpinMutexEffCoupling.sumInr {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {E₁ E₂ : _root_.ITree.Effect.{0}} {α : Type}
    [sub : SpinMutexE α -< E₂] (ms₁ : MagicSpecs GF E₁) {ms₂ : MagicSpecs GF E₂} (c : SpinMutexEffCoupling GF E₂ α ms₂) :
    SpinMutexEffCoupling GF (E₁ ⊕ₑ E₂) α (ms₁.sum ms₂) where
  new_step := c.new_step; acquire_step := c.acquire_step; tryAcquire_step := c.tryAcquire_step; release_step := c.release_step

/-- Standalone Layer-1 `HoareMagicSpec` table for `SpinMutexE α`. -/
def spinMutexHoareSpec {GF : BundledGFunctors} {α : Type} (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) :
    ∀ q : (SpinMutexE α).I, HoareMagicSpec GF (SpinMutexE α) q
  | .new x => { Idx := Unit, Pre := fun _ => Inv x, Post := fun _ mid => IsMutex mid, mask := ∅ }
  | .acquire mid => { Idx := Unit, Pre := fun _ => IsMutex mid, Post := fun _ x => iprop(Locked mid ∗ Inv x), mask := ∅ }
  | .tryAcquire mid => { Idx := Unit, Pre := fun _ => IsMutex mid, mask := ∅, Post := fun _ ox => match ox with | some x => iprop(Locked mid ∗ Inv x) | none => iprop(emp) }
  | .release mid x' => { Idx := Unit, Pre := fun _ => iprop(IsMutex mid ∗ Locked mid ∗ Inv x'), Post := fun _ _ => iprop(emp), mask := ∅ }

/-- Standalone Layer-1 `MagicSpecs` for `SpinMutexE α`. -/
def spinMutexMagicSpecs {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {α : Type}
    (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) : MagicSpecs GF (SpinMutexE α) :=
  MagicSpecs.ofHoareAll (spinMutexHoareSpec Inv IsMutex Locked)

section Layer1ITreeDefs
variable {Eff : _root_.ITree.Effect.{0}} {α : Type} [SpinMutexE α -< Eff]
def spin_mutex_new_itree (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) MutexId := SpinMutexE.new x
def spin_mutex_lock_itree (mid : MutexId) : _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal α) := do let x ← SpinMutexE.acquire mid; pure ⟨mid, x⟩
/-- Non-blocking `try_lock` `ITree` taking only `mid : MutexId` (matching Rust `SpinMutex::try_lock(&self)`, `[P1-8]`). -/
def spin_mutex_try_lock_itree (mid : MutexId) : _root_.ITree.ITree (termE ⊕ₑ Eff) (Option (SpinMutexGuardVal α)) := do
  match ← SpinMutexE.tryAcquire mid with
  | some x => pure (some ⟨mid, x⟩)
  | none => pure none
def spin_mutex_guard_deref_itree (g : SpinMutexGuardVal α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := pure g.val
def spin_mutex_guard_deref_mut_itree (g : SpinMutexGuardVal α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := pure g.val
def spin_mutex_guard_drop_itree (g : SpinMutexGuardVal α) : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := SpinMutexE.release g.mutexId g.val
def spin_mutex_get_mut_itree (mid : MutexId) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := SpinMutexE.acquire mid
def spin_mutex_get_mut_back_itree (mid : MutexId) (x' : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := SpinMutexE.release mid x'
def spin_mutex_into_inner_itree (mid : MutexId) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := SpinMutexE.acquire mid
end Layer1ITreeDefs

section Layer1WpRules
variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {Eff : _root_.ITree.Effect.{0}} {α : Type} [sub : SpinMutexE α -< Eff] {M : CoPset} {TermPost : TerminationInfo → IProp GF}

private theorem wpWith_mutexTrigger {MSpecs : MagicSpecs GF Eff} (q : (SpinMutexE α).I) (Φ : (SpinMutexE α).O q → IProp GF) :
    MSpecs.run (sub.map q).1 M (fun o => Φ ((sub.map q).2 o)) ⊢@{IProp GF} wpWith MSpecs M TermPost (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) q) Φ := by
  have ht : (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) q : _root_.ITree.ITree (termE ⊕ₑ Eff) ((SpinMutexE α).O q)) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map q).1) (fun o => _root_.ITree.ITree.ret ((sub.map q).2 o)) := rfl
  rw [ht, wpWith_vis_eff]; iintro H; iapply (MSpecs.wand (sub.map q).1 M) $$ [] H; iintro %o Ho; rw [wpWith_ret]; imodintro; iexact Ho

private theorem wpWith_mutexTrigger_consume {MSpecs : MagicSpecs GF Eff} (q : (SpinMutexE α).I) (Φ : (SpinMutexE α).O q → IProp GF) :
    wpWith MSpecs M TermPost (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) q) Φ ⊢@{IProp GF}
      MSpecs.run (sub.map q).1 M (fun o => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret ((sub.map q).2 o)) Φ) := by
  have ht : (_root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) q : _root_.ITree.ITree (termE ⊕ₑ Eff) ((SpinMutexE α).O q)) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map q).1) (fun o => _root_.ITree.ITree.ret ((sub.map q).2 o)) := rfl
  have heq := wpWith_vis_eff (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost)
    (sub.map q).1 (fun o => _root_.ITree.ITree.ret ((sub.map q).2 o)) Φ
  iintro H; irevert H; rw [ht, heq]; iintro H; iexact H

theorem wpWith_spin_mutex_new_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (x : α) (Φ : MutexId → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_new_itree (Eff := Eff) x) Φ ⊢@{IProp GF} |={M}=> ∃ mid : MutexId, Φ mid := by
  unfold spin_mutex_new_itree SpinMutexE.new
  refine (wpWith_mutexTrigger_consume (Eff := Eff) (.new x) Φ).trans ?_
  iintro H; imod (ms.new_consume M x (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ H with ⟨%mid, Hw⟩
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) mid Φ
  irevert Hw; rw [hret]; iintro Hw; imod Hw with HΦ; imodintro; iexists mid; iexact HΦ

theorem wpWith_spin_mutex_acquire_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (SpinMutexE.acquire (Eff := termE ⊕ₑ Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ x := by
  unfold SpinMutexE.acquire; refine (wpWith_mutexTrigger_consume (Eff := Eff) (.acquire mid) Φ).trans ?_
  iintro H; imod (ms.acquire_consume M mid x (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ H with Hw
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) x Φ
  irevert Hw; rw [hret]; iintro Hw; iexact Hw

theorem wpWith_spin_mutex_tryAcquire_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (res : Option α) (Φ : Option α → IProp GF) :
    wpWith MSpecs M TermPost (SpinMutexE.tryAcquire (Eff := termE ⊕ₑ Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ res := by
  unfold SpinMutexE.tryAcquire; refine (wpWith_mutexTrigger_consume (Eff := Eff) (.tryAcquire mid) Φ).trans ?_
  iintro H; imod (ms.tryAcquire_consume M mid res (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ H with Hw
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) res Φ
  irevert Hw; rw [hret]; iintro Hw; iexact Hw

theorem wpWith_spin_mutex_release_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x' : α) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (SpinMutexE.release (Eff := termE ⊕ₑ Eff) mid x') Φ ⊢@{IProp GF} |={M}=> Φ () := by
  unfold SpinMutexE.release; refine (wpWith_mutexTrigger_consume (Eff := Eff) (.release mid x') Φ).trans ?_
  iintro H; imod (ms.release_consume M mid x' (fun u => wpWith MSpecs M TermPost (_root_.ITree.ITree.ret u) Φ)) $$ H with Hw
  have hret := wpWith_ret (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) () Φ
  irevert Hw; rw [hret]; iintro Hw; iexact Hw

theorem wpWith_spin_mutex_lock_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : SpinMutexGuardVal α → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_lock_itree (Eff := Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ ⟨mid, x⟩ := by
  unfold spin_mutex_lock_itree; rw [wpWith_bind_eq]; iintro H
  imod (wpWith_spin_mutex_acquire_consume ms mid x _) $$ H with Hw
  have hpure := wpWith_pure (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) (⟨mid, x⟩ : SpinMutexGuardVal α) Φ
  irevert Hw; rw [hpure]; iintro Hw; iexact Hw

theorem wpWith_spin_mutex_try_lock_some_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : Option (SpinMutexGuardVal α) → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_try_lock_itree (Eff := Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ (some ⟨mid, x⟩) := by
  unfold spin_mutex_try_lock_itree; rw [wpWith_bind_eq]; iintro H
  imod (wpWith_spin_mutex_tryAcquire_consume ms mid (some x) _) $$ H with Hw; dsimp only
  have hpure := wpWith_pure (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) (some ⟨mid, x⟩ : Option (SpinMutexGuardVal α)) Φ
  irevert Hw; rw [hpure]; iintro Hw; iexact Hw

theorem wpWith_spin_mutex_try_lock_none_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (Φ : Option (SpinMutexGuardVal α) → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_try_lock_itree (Eff := Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ none := by
  unfold spin_mutex_try_lock_itree; rw [wpWith_bind_eq]; iintro H
  imod (wpWith_spin_mutex_tryAcquire_consume ms mid none _) $$ H with Hw; dsimp only
  have hpure := wpWith_pure (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost) (none : Option (SpinMutexGuardVal α)) Φ
  irevert Hw; rw [hpure]; iintro Hw; iexact Hw

omit sub in theorem wpWith_spin_mutex_guard_deref_consume (MSpecs : MagicSpecs GF Eff) (g : SpinMutexGuardVal α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_guard_deref_itree (Eff := Eff) g) Φ ⊢@{IProp GF} |={M}=> Φ g.val := by
  unfold spin_mutex_guard_deref_itree; rw [wpWith_pure]

omit sub in theorem wpWith_spin_mutex_guard_deref_mut_consume (MSpecs : MagicSpecs GF Eff) (g : SpinMutexGuardVal α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_guard_deref_mut_itree (Eff := Eff) g) Φ ⊢@{IProp GF} |={M}=> Φ g.val := by
  unfold spin_mutex_guard_deref_mut_itree; rw [wpWith_pure]

theorem wpWith_spin_mutex_guard_drop_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (g : SpinMutexGuardVal α) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_guard_drop_itree (Eff := Eff) g) Φ ⊢@{IProp GF} |={M}=> Φ () :=
  wpWith_spin_mutex_release_consume ms g.mutexId g.val Φ

theorem wpWith_spin_mutex_get_mut_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_get_mut_itree (Eff := Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ x :=
  wpWith_spin_mutex_acquire_consume ms mid x Φ

theorem wpWith_spin_mutex_get_mut_back_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x' : α) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_get_mut_back_itree (Eff := Eff) mid x') Φ ⊢@{IProp GF} |={M}=> Φ () :=
  wpWith_spin_mutex_release_consume ms mid x' Φ

theorem wpWith_spin_mutex_into_inner_consume {MSpecs : MagicSpecs GF Eff} (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_into_inner_itree (Eff := Eff) mid) Φ ⊢@{IProp GF} |={M}=> Φ x :=
  wpWith_spin_mutex_acquire_consume ms mid x Φ

theorem wpWith_spin_mutex_new_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (x : α) (Φ : MutexId → IProp GF) :
    (∀ mid : MutexId, Φ mid) ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_new_itree (Eff := Eff) x) Φ := (c.new_step M x Φ).trans (wpWith_mutexTrigger (.new x) Φ)
theorem wpWith_spin_mutex_lock_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : SpinMutexGuardVal α → IProp GF) :
    Φ ⟨mid, x⟩ ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_lock_itree (Eff := Eff) mid) Φ := by
  unfold spin_mutex_lock_itree SpinMutexE.acquire; rw [wpWith_bind_eq]; iintro HΦ; iapply wpWith_mutexTrigger
  iapply (c.acquire_step M mid x (fun r => wpWith MSpecs M TermPost (pure ⟨mid, r⟩) Φ)); rw [wpWith_pure]; imodintro; iexact HΦ
theorem wpWith_spin_mutex_try_lock_true_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : Option (SpinMutexGuardVal α) → IProp GF) :
    Φ (some ⟨mid, x⟩) ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_try_lock_itree (Eff := Eff) mid) Φ := by
  unfold spin_mutex_try_lock_itree SpinMutexE.tryAcquire; rw [wpWith_bind_eq]; iintro HΦ; iapply wpWith_mutexTrigger
  iapply (c.tryAcquire_step M mid (some x) (fun o => wpWith MSpecs M TermPost (match o with | some x => pure (some ⟨mid, x⟩) | none => pure none) Φ))
  dsimp only; rw [wpWith_pure]; imodintro; iexact HΦ
theorem wpWith_spin_mutex_try_lock_false_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (mid : MutexId) (Φ : Option (SpinMutexGuardVal α) → IProp GF) :
    Φ none ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_try_lock_itree (Eff := Eff) mid) Φ := by
  unfold spin_mutex_try_lock_itree SpinMutexE.tryAcquire; rw [wpWith_bind_eq]; iintro HΦ; iapply wpWith_mutexTrigger
  iapply (c.tryAcquire_step M mid none (fun o => wpWith MSpecs M TermPost (match o with | some x => pure (some ⟨mid, x⟩) | none => pure none) Φ))
  dsimp only; rw [wpWith_pure]; imodintro; iexact HΦ
omit sub in theorem wpWith_spin_mutex_guard_deref_coupled (MSpecs : MagicSpecs GF Eff) (g : SpinMutexGuardVal α) (Φ : α → IProp GF) :
    Φ g.val ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_guard_deref_itree (Eff := Eff) g) Φ := by
  unfold spin_mutex_guard_deref_itree; rw [wpWith_pure]; exact fupd_intro
omit sub in theorem wpWith_spin_mutex_guard_deref_mut_coupled (MSpecs : MagicSpecs GF Eff) (g : SpinMutexGuardVal α) (Φ : α → IProp GF) :
    Φ g.val ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_guard_deref_mut_itree (Eff := Eff) g) Φ := by
  unfold spin_mutex_guard_deref_mut_itree; rw [wpWith_pure]; exact fupd_intro
theorem wpWith_spin_mutex_guard_drop_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (g : SpinMutexGuardVal α) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_guard_drop_itree (Eff := Eff) g) Φ := (c.release_step M g.mutexId g.val Φ).trans (wpWith_mutexTrigger (.release g.mutexId g.val) Φ)
theorem wpWith_spin_mutex_get_mut_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_get_mut_itree (Eff := Eff) mid) Φ := (c.acquire_step M mid x Φ).trans (wpWith_mutexTrigger (.acquire mid) Φ)
theorem wpWith_spin_mutex_get_mut_back_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (mid : MutexId) (x' : α) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_get_mut_back_itree (Eff := Eff) mid x') Φ := (c.release_step M mid x' Φ).trans (wpWith_mutexTrigger (.release mid x') Φ)
theorem wpWith_spin_mutex_into_inner_coupled {MSpecs : MagicSpecs GF Eff} (c : SpinMutexEffCoupling GF Eff α MSpecs) (mid : MutexId) (x : α) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (spin_mutex_into_inner_itree (Eff := Eff) mid) Φ := (c.acquire_step M mid x Φ).trans (wpWith_mutexTrigger (.acquire mid) Φ)

theorem wpWith_spin_mutex_new_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (x : α) (Φ : MutexId → IProp GF) :
    Inv x ∗ (∀ mid : MutexId, IsMutex mid ={M}=∗ Φ mid) ⊢@{IProp GF} wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_new_itree (Eff := SpinMutexE α) x) Φ := by
  unfold spinMutexMagicSpecs spin_mutex_new_itree SpinMutexE.new; iintro ⟨Hinv, Hk⟩
  iapply (wpWith_hoareAll_trigger (spinMutexHoareSpec Inv IsMutex Locked) (.new x) LawfulSet.empty_subset ()); dsimp only [spinMutexHoareSpec]
  isplitl [Hinv]; { iexact Hinv }; iintro %mid Hm; iapply Hk $$ %mid Hm
theorem wpWith_spin_mutex_lock_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (mid : MutexId) (Φ : SpinMutexGuardVal α → IProp GF) :
    IsMutex mid ∗ (∀ g : SpinMutexGuardVal α, ⌜g.mutexId = mid⌝ ∗ Locked mid ∗ Inv g.val ={M}=∗ Φ g) ⊢@{IProp GF}
      wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_lock_itree (Eff := SpinMutexE α) mid) Φ := by
  unfold spinMutexMagicSpecs spin_mutex_lock_itree SpinMutexE.acquire; rw [wpWith_bind_eq]; iintro ⟨Hm, Hk⟩
  iapply (wpWith_hoareAll_trigger (spinMutexHoareSpec Inv IsMutex Locked) (.acquire mid) LawfulSet.empty_subset ()); dsimp only [spinMutexHoareSpec]
  isplitl [Hm]; { iexact Hm }; iintro %x ⟨Hlk, Hinv⟩; rw [wpWith_pure]; iapply Hk $$ %⟨mid, x⟩ [Hlk Hinv]; isplitr; { ipureintro; rfl }; iframe Hlk Hinv
theorem wpWith_spin_mutex_try_lock_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (mid : MutexId) (Φ : Option (SpinMutexGuardVal α) → IProp GF) :
    IsMutex mid ∗ ((∀ g : SpinMutexGuardVal α, ⌜g.mutexId = mid⌝ ∗ Locked mid ∗ Inv g.val ={M}=∗ Φ (some g)) ∧ (|={M}=> Φ none)) ⊢@{IProp GF}
      wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_try_lock_itree (Eff := SpinMutexE α) mid) Φ := by
  unfold spinMutexMagicSpecs spin_mutex_try_lock_itree SpinMutexE.tryAcquire; rw [wpWith_bind_eq]; iintro ⟨Hm, Hk⟩
  iapply (wpWith_hoareAll_trigger (spinMutexHoareSpec Inv IsMutex Locked) (.tryAcquire mid) LawfulSet.empty_subset ()); dsimp only [spinMutexHoareSpec]
  isplitl [Hm]; { iexact Hm }; iintro %ox Hpost
  cases ox with
  | none => rw [wpWith_pure]; imodintro; iapply BI.and_elim_r; iexact Hk
  | some x => rw [wpWith_pure]; irevert Hpost; dsimp only; iintro Hpost; ihave Hsome := BI.and_elim_l $$ Hk; iapply Hsome $$ %⟨mid, x⟩ [Hpost]; isplitr; { ipureintro; rfl }; iexact Hpost
theorem wpWith_spin_mutex_guard_deref_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (g : SpinMutexGuardVal α) (Φ : α → IProp GF) :
    Φ g.val ⊢@{IProp GF} wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_guard_deref_itree (Eff := SpinMutexE α) g) Φ :=
  wpWith_spin_mutex_guard_deref_coupled _ g Φ
theorem wpWith_spin_mutex_guard_deref_mut_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (g : SpinMutexGuardVal α) (Φ : α → IProp GF) :
    Φ g.val ⊢@{IProp GF} wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_guard_deref_mut_itree (Eff := SpinMutexE α) g) Φ :=
  wpWith_spin_mutex_guard_deref_mut_coupled _ g Φ
theorem wpWith_spin_mutex_guard_drop_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (g : SpinMutexGuardVal α) (Φ : Unit → IProp GF) :
    IsMutex g.mutexId ∗ Locked g.mutexId ∗ Inv g.val ∗ Φ () ⊢@{IProp GF} wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_guard_drop_itree (Eff := SpinMutexE α) g) Φ := by
  unfold spinMutexMagicSpecs spin_mutex_guard_drop_itree SpinMutexE.release; iintro ⟨Hm, Hlk, Hinv, HΦ⟩
  iapply (wpWith_hoareAll_trigger (spinMutexHoareSpec Inv IsMutex Locked) (.release g.mutexId g.val) LawfulSet.empty_subset ()); dsimp only [spinMutexHoareSpec]
  isplitl [Hm Hlk Hinv]; { iframe Hm Hlk Hinv }; iintro %u _; cases u; imodintro; iexact HΦ
theorem wpWith_spin_mutex_get_mut_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (mid : MutexId) (Φ : α → IProp GF) :
    IsMutex mid ∗ (∀ x : α, Locked mid ∗ Inv x ={M}=∗ Φ x) ⊢@{IProp GF} wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_get_mut_itree (Eff := SpinMutexE α) mid) Φ := by
  unfold spinMutexMagicSpecs spin_mutex_get_mut_itree SpinMutexE.acquire; iintro ⟨Hm, Hk⟩
  iapply (wpWith_hoareAll_trigger (spinMutexHoareSpec Inv IsMutex Locked) (.acquire mid) LawfulSet.empty_subset ()); dsimp only [spinMutexHoareSpec]
  isplitl [Hm]; { iexact Hm }; iintro %x ⟨Hlk, Hinv⟩; iapply Hk $$ %x [Hlk Hinv]; iframe Hlk Hinv
theorem wpWith_spin_mutex_into_inner_hoare (Inv : α → IProp GF) (IsMutex Locked : MutexId → IProp GF) (mid : MutexId) (Φ : α → IProp GF) :
    IsMutex mid ∗ (∀ x : α, Locked mid ∗ Inv x ={M}=∗ Φ x) ⊢@{IProp GF} wpWith (spinMutexMagicSpecs Inv IsMutex Locked) M TermPost (spin_mutex_into_inner_itree (Eff := SpinMutexE α) mid) Φ :=
  wpWith_spin_mutex_get_mut_hoare Inv IsMutex Locked mid Φ
end Layer1WpRules

end Layer1SpinMutexITree

/-! ## Section 2: `SpinMutexAtomicMode`, `SpinMutexGuard` Rel, & 0-Step Resource Accessors -/

section SpinMutexOpsAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}

/-! ### Target Ptr-Size & `place_pts` Transparent `UnsafeCell` Bridge -/

omit [LLBCBaseGS GF] in
theorem ptr_inbounds_alive_of_inbounds_and_alloc_alive_nat
    (p : MrPlace) (szQuery szAlive : Size) (id : AllocId) (kind : AllocationKind)
    (ba : Address) (asz : Size) (aal : Align) (dq : DFrac)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hpos_alive : szAlive.bytesNat > 0) (hpos_asz : asz.bytesNat > 0) :
    live_place_inbounds (T := T) p szQuery -∗ alloc_info (T := T) id kind ba asz aal -∗
      alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hpos_asz) szAlive.bytesNat -∗
      ∃ dq_al : DFrac, ptr_inbounds_alive T p.ptr.thin_pointer szQuery.bytes dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer szQuery.bytes dq_al -∗
          alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hpos_asz) szAlive.bytesNat) := by
  iintro Hinb #Hinfo Hal
  by_cases hz : szQuery.bytesNat = 0
  · have hzb : szQuery.bytes = 0 := by simp [Size.bytes]; exact hz
    iexists .discard; isplitr [Hal]; { unfold ptr_inbounds_alive; simp only [hzb, ↓reduceIte]; itrivial }; iintro _; iexact Hal
  · have hpos_q : szQuery.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : szQuery.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hgt : szQuery.bytes > 0 := by change (szQuery.raw : Int) > 0; simp [Size.bytesNat] at hpos_q; omega
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) p szQuery =
        iprop(∃ id0 kind0 ba0 asz0 aal0, ⌜p.ptr.thin_pointer.provenance = some (id0, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - ba0 ∧ (p.ptr.thin_pointer.addr - ba0) + szQuery.bytes ≤ asz0.bytes⌝ ∗
          alloc_info (T := T) id0 kind0 ba0 asz0 aal0) := by unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    rw [hinb_eq]; icases Hinb with ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩
    have hid : id = id0 := by rw [hprov] at hprov0; cases hprov0; rfl
    subst hid; ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; irevert Hal
    rw [(alloc_alive_nat_pos (T := T) id kind asz dq (qp_nat_inv asz.bytesNat hpos_asz) szAlive.bytesNat hpos_alive).to_eq]; iintro Hal
    let dq_al := scaleDFrac dq (qpMulNat szAlive.bytesNat hpos_alive (qp_nat_inv asz.bytesNat hpos_asz)); iexists dq_al
    have hlen_nat : (szQuery.bytes.natAbs : Int) = szQuery.bytes := by simp [Size.bytes]
    have hpi_eq : (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer szQuery.bytes dq_al : IProp GF) =
        iprop(∃ id' kind' base_addr' alloc_sz' alloc_al', ⌜p.ptr.thin_pointer.provenance = some (id', ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - base_addr' ∧ (p.ptr.thin_pointer.addr - base_addr') + (szQuery.bytes.natAbs : Int) ≤ alloc_sz'.bytes⌝ ∗
          alloc_info (T := T) id' kind' base_addr' alloc_sz' alloc_al' ∗ alloc_alive (T := T) id' kind' alloc_sz' dq_al) := by
      unfold ptr_inbounds_alive; simp only [hne, hgt, ↓reduceIte]
    isplitl [Hal]; · rw [hpi_eq]; iexists id, kind, ba, asz, aal; isplitr; { ipureintro; refine ⟨hprov, hge0, ?_⟩; rw [hlen_nat]; exact hle0 }; iframe Hinfo Hal
    · rw [hpi_eq]; iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by rw [hprov'] at hprov; cases hprov; rfl
      subst hid'; ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'; iexact Hal'

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_pts_raw_placeOffset_zero (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    place_pts_raw T env (placeOffset p Size.ZERO) dq bs ty ⊣⊢@{IProp GF} place_pts_raw T env p dq bs ty := by
  unfold place_pts_raw; simp only [placeOffset_aligned, placeOffset_provenance, placeOffset_addr, Size.ZERO, Size.bytes]
  rw [show p.ptr.thin_pointer.addr + Int.ofNat 0 = p.ptr.thin_pointer.addr from Int.add_zero _]; exact .rfl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_pts_raw_cast_layout_mp (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty₁ ty₂ : Ty) (sz : Size) (al : Align)
    (h1 : ty₁.layout? T = some (.Sized sz al)) (h2 : ty₂.layout? T = some (.Sized sz al)) :
    place_pts_raw T env p dq bs ty₁ ⊢@{IProp GF} place_pts_raw T env p dq bs ty₂ := by
  have hl2 := Ty.layout_eq_ret_of_layout? T ty₂ (.Sized sz al) h2; unfold place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
  have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; rw [h1] at h'; cases h'; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h; iexists id, kind, ba, asz, aal, off, sz', al'; isplitr; { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, h2, hl2, hp.2.2.2.2.2⟩ }; iframe Hi Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem place_pts_raw_cast_layout (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty₁ ty₂ : Ty) (sz : Size) (al : Align)
    (h1 : ty₁.layout? T = some (.Sized sz al)) (h2 : ty₂.layout? T = some (.Sized sz al)) :
    place_pts_raw T env p dq bs ty₁ ⊣⊢@{IProp GF} place_pts_raw T env p dq bs ty₂ :=
  ⟨place_pts_raw_cast_layout_mp env p dq bs ty₁ ty₂ sz al h1 h2, place_pts_raw_cast_layout_mp env p dq bs ty₂ ty₁ sz al h2 h1⟩

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_pts_raw_iff_slice_local (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) :
    place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF} iprop(∃ id off, place_meta T p ty id off ∗ ⌜bs.length = sz.bytesNat⌝ ∗ alloc_slice_pts (T := T) id off dq bs) := by
  unfold place_pts_raw place_meta; rw [hlay]; isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
    have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; cases h'; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h; iexists id, off; isplitr; · iexists kind, ba, asz, aal, sz', al'; isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ }; iexact Hi
    isplitr; · { ipureintro; exact hp.2.2.2.2.2.2 }; iexact Hsl
  · iintro ⟨%id, %off, ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩, %hlen, Hsl⟩
    have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; cases h'; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h; iexists id, kind, ba, asz, aal, off, sz', al'; isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩ }; iframe Hi Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_pts_placeOffset_zero (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue) (ty : Ty) :
    place_pts T env (placeOffset p Size.ZERO) dq mv ty ⊣⊢@{IProp GF} place_pts T env p dq mv ty := by
  unfold place_pts; isplit <;> iintro ⟨%bs, %hdec, Hraw, Hv⟩ <;> iexists bs <;> (isplitr; · ipureintro; exact hdec) <;> isplitl [Hraw]
  · iapply (place_pts_raw_placeOffset_zero env p dq bs ty).mp; iexact Hraw
  · iexact Hv
  · iapply (place_pts_raw_placeOffset_zero env p dq bs ty).mpr; iexact Hraw
  · iexact Hv

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem alloc_gaps_zero_emp (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ gs : List (Offset × Size), (∀ g ∈ gs, g.2.bytesNat = 0) →
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊣⊢@{IProp GF} emp
  | [], _ => BigSepL.bigSepL_nil (PROP := IProp GF)
  | g :: gs, hzero => by
    have ih := alloc_gaps_zero_emp id off dq gs (fun g' hg' => hzero g' (by simp [hg']))
    rw [BigSepL.bigSepL_cons.to_eq]; isplit; { iintro _; itrivial }
    · iintro _; isplitr; { iexists []; isplitr; { ipureintro; exact (hzero g (by simp)).symm }; unfold alloc_slice_pts; itrivial }; iapply ih.mpr; itrivial

private theorem ucTupleTy_gaps_zero' (innerTy : Ty) (sz : Size) (al : Align)
    (hlay : innerTy.layout? T = some (.Sized sz al)) (hmod : sz.bytes % al.bytes = 0) :
    ∀ g ∈ tuplePaddingGaps T { «end» := sz, align := al, packed_align := none } [(Size.ZERO, innerTy)], g.2.bytesNat = 0 := by
  have hl : ({ «end» := sz, align := al, packed_align := none } : TupleHeadLayout).headSizeAndAlign.1 = sz := by
    have h := ucTupleTy_layout? (T := T) innerTy sz al hmod; unfold ucTupleTy Ty.layout? at h
    exact congrArg (fun x => match x with | some (.Sized s _) => s | _ => Size.ZERO) h
  intro g hg; unfold tuplePaddingGaps tupleFieldIntervals at hg; rw [hl] at hg; simp only [List.map_cons, List.map_nil, hlay] at hg
  have hmem := complementGaps_mem_bounded sz [(Size.ZERO, sz)] (fun iv hiv => by simp at hiv; subst hiv; simp [Size.ZERO]) (List.pairwise_singleton _ _) g hg
  have h1 := hmem.2 (Size.ZERO, sz) (by simp); change g.1.raw + g.2.raw ≤ 0 ∨ 0 + sz.raw ≤ g.1.raw at h1; have hle : g.1.raw + g.2.raw ≤ sz.raw := hmem.1; change g.2.raw = 0; omega

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem ucTupleTy_place_pts_iff (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (mv : MrValue) (innerTy : Ty) (sz : Size) (al : Align)
    (hwf : innerTy.Wf T env.prog) (hlay : innerTy.layout? T = some (.Sized sz al)) :
    place_pts T env p dq (.Tuple [mv]) (ucTupleTy innerTy sz al) ⊣⊢@{IProp GF} place_pts T env p dq mv innerTy := by
  have hmod := Ty.wf_layout_sized_aligned T env.prog innerTy sz al hwf hlay
  have huc_wf := ucTupleTy_wf (T := T) innerTy sz al hwf hlay; have huc_lay := ucTupleTy_layout? (T := T) innerTy sz al hmod
  have hgaps_zero := ucTupleTy_gaps_zero' (T := T) innerTy sz al hlay hmod
  have haligned : al.isAligned p.ptr.thin_pointer.addr = true → ∀ f ∈ [(Size.ZERO, innerTy)], ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro hal f hf fsz fal hfl; simp only [List.mem_singleton] at hf; subst hf; rw [hlay] at hfl; cases hfl; simpa [Size.ZERO, Size.bytes] using hal
  have huc_def : ucTupleTy innerTy sz al = Ty.Tuple [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } none := rfl
  isplit
  · iintro Hpts; iunfold place_pts at Hpts; icases Hpts with ⟨%bs, %hdec, Hraw, Hv⟩
    icases (place_pts_raw_iff_slice_local env p dq bs _ sz al huc_lay).mp $$ Hraw with ⟨%id, %off, #Hm, %hlen, Hsl⟩
    ihave #Hm_copy := Hm; iunfold place_meta at Hm_copy; icases Hm_copy with ⟨%k, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
    have hal : al.isAligned p.ptr.thin_pointer.addr = true := by have h1 := hp.2.2.2.1; rw [huc_lay] at h1; cases h1; exact hp.2.2.2.2.2
    ihave Hraw' := (place_pts_raw_iff_slice_local env p dq bs _ sz al huc_lay).mpr $$ [Hsl]; { iexists id, off; isplitr; { iexact Hm }; isplitr; { ipureintro; exact hlen }; iexact Hsl }
    ihave Hpts_tup : place_pts T env p dq (.Tuple [mv]) (Ty.Tuple [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } none) $$ [Hraw' Hv]
    · rw [← huc_def]; unfold place_pts; iexists bs; isplitr; { ipureintro; exact hdec }; iframe Hraw' Hv
    icases (place_pts_tuple_split T env p dq [mv] [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } huc_wf (haligned hal)).mp $$ Hpts_tup with ⟨%_, %_, _, _, Hfields, _⟩
    icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hf0, _⟩; iapply (place_pts_placeOffset_zero env p dq mv innerTy).mp; iexact Hf0
  · iintro Hpts; rw [huc_def]; iunfold place_pts at Hpts; icases Hpts with ⟨%bs, %hdec, Hraw, #Hv⟩
    icases (place_pts_raw_iff_slice_local env p dq bs innerTy sz al hlay).mp $$ Hraw with ⟨%id, %off, #Hm_in, %hlen, Hsl⟩
    ihave #Hm_copy := Hm_in; iunfold place_meta at Hm_copy; icases Hm_copy with ⟨%k, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
    have hal : al.isAligned p.ptr.thin_pointer.addr = true := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; exact hp.2.2.2.2.2
    ihave #Hm_uc := (place_meta_cast_layout p innerTy (ucTupleTy innerTy sz al) id off sz al hlay huc_lay).mp $$ Hm_in; irevert Hm_uc; rw [huc_def]; iintro #Hm_uc
    iapply (place_pts_tuple_split T env p dq [mv] [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } huc_wf (haligned hal)).mpr
    iexists id, off; isplitr; { iexact Hm_uc }; isplitr; { ipureintro; rfl }; isplitl [Hsl]
    · rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]; isplitl [Hsl]
      · iapply (place_pts_placeOffset_zero env p dq mv innerTy).mpr; unfold place_pts; iexists bs; isplitr; { ipureintro; exact hdec }
        isplitl [Hsl]; { iapply (place_pts_raw_iff_slice_local env p dq bs innerTy sz al hlay).mpr; iexists id, off; isplitr; { iexact Hm_in }; isplitr; { ipureintro; exact hlen }; iexact Hsl }; iexact Hv
      · itrivial
    · iapply (alloc_gaps_zero_emp id off dq _ hgaps_zero).mpr; itrivial

private theorem subsliceWithLengthM_whole {α : Type} (bs : List α) (sz : Size) (hlen : bs.length = sz.bytesNat) :
    SpecList.subsliceWithLengthM bs Size.ZERO.bytes sz.bytes = Specr.ITree.ret bs := by
  rw [subsliceWithLengthM_eq_ret bs Size.ZERO.bytes sz.bytes (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, Size.bytesNat] at hlen ⊢; omega)]
  congr 1; change (List.drop 0 bs).take sz.bytes.toNat = bs; rw [List.drop_zero, List.take_of_length_le (by simp [Size.bytes, Size.bytesNat] at hlen ⊢; omega)]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ucTupleTy_decode_iff {Prov : Type} [BEq Prov] (innerTy : Ty) (sz : Size) (al : Align)
    (hwf : innerTy.Wf T pc.env.prog) (hlay : innerTy.layout? T = some (.Sized sz al))
    (bs : SpecList (AbstractByte Prov)) (mv : Value Prov) :
    bs.length = sz.bytesNat ∧ OptionT.run ((ucTupleTy innerTy sz al).decode T bs) = Specr.ITree.ret (some (.Tuple [mv])) ↔
    bs.length = sz.bytesNat ∧ OptionT.run (innerTy.decode T bs) = Specr.ITree.ret (some mv) := by
  have hmod := Ty.wf_layout_sized_aligned T pc.env.prog innerTy sz al hwf hlay; have huc_lay := ucTupleTy_layout? (T := T) innerTy sz al hmod
  have hhead : ({ «end» := sz, align := al, packed_align := none } : TupleHeadLayout).headSizeAndAlign.1 = sz := by
    unfold ucTupleTy Ty.layout? at huc_lay; exact congrArg (fun x => match x with | some (.Sized s _) => s | _ => Size.ZERO) huc_lay
  constructor
  · rintro ⟨hlen, hdec⟩; rw [ucTupleTy, Ty.decode_tuple_iff] at hdec; rcases hdec with ⟨_, vals, hveq, hfields⟩; injection hveq with hvs; subst hvs
    rw [Ty.decodeTupleFields_cons_iff bs Size.ZERO innerTy [] sz al hlay [mv]] at hfields; rcases hfields with ⟨sub, v, vs, hsub, hv, _, hcons⟩
    injection hcons with hv_eq _; subst hv_eq; rw [subsliceWithLengthM_whole bs sz hlen] at hsub; cases hsub; exact ⟨hlen, hv⟩
  · rintro ⟨hlen, hdec⟩; refine ⟨hlen, ?_⟩; rw [ucTupleTy, Ty.decode_tuple_iff]; refine ⟨by simpa [hhead, Size.bytesNat] using hlen, [mv], rfl, ?_⟩
    rw [Ty.decodeTupleFields_cons_iff bs Size.ZERO innerTy [] sz al hlay [mv]]
    exact ⟨bs, mv, [], subsliceWithLengthM_whole bs sz hlen, hdec, (Ty.decodeTupleFields_nil bs []).mpr rfl, rfl⟩

/-- Bridge converting `place_pts` between `cfg.dtTy` and `H_T.semInterp.resolvedTy.ty`. -/
structure SpinMutexDtPlaceBridge (cfg : SpinMutexLayoutCfg T pc H_T) : Prop where
  dt_place_pts_iff : ∀ p dq inner,
    place_pts T pc.env p dq (cfg.dtWrapMv inner) cfg.dtTy ⊣⊢@{IProp GF} place_pts T pc.env p dq inner H_T.semInterp.resolvedTy.ty

theorem SpinMutexDtPlaceBridge.of_std (cfg : SpinMutexLayoutCfg T pc H_T)
    (hdt_ty : cfg.dtTy = if cfg.dtWrapped then ucTupleTy H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl else H_T.semInterp.resolvedTy.ty)
    (hdt_wrap : ∀ inner, cfg.dtWrapMv inner = if cfg.dtWrapped then .Tuple [inner] else inner) : SpinMutexDtPlaceBridge cfg where
  dt_place_pts_iff p dq inner := by
    rw [hdt_ty, hdt_wrap inner]; cases cfg.dtWrapped
    · exact .rfl
    · exact ucTupleTy_place_pts_iff pc.env p dq inner _ cfg.dtSz cfg.dtAl H_T.semInterp.tyWf.ty_wf cfg.hT_lay

/-! ### `SpinMutexAtomicMode` (`AtomicU32` / `AtomicBool`) & `SpinMutexGuardLayoutCfg` -/

/-- Atomic lock-word mode supported by `SpinMutex<T>` (`AtomicU32` / integer OR `AtomicBool`). -/
inductive SpinMutexAtomicMode (T : Type) [Target T] where
  | int (intTy : IntType) (sz : Size) (al atomicAl : Align)
      (hlay : (Ty.Int intTy).layout T = .ret (.Sized sz al))
      (hab : Align.fromBytes sz.bytes = some atomicAl)
      (hmax : ¬ sz > Target.maxAtomicSize T)
      (hrep0 : intTy.canRepresent 0 = true)
      (hrep1 : intTy.canRepresent 1 = true)
  | bool (hmax : ¬ Size.fromBytesConst 1 > Target.maxAtomicSize T)

namespace SpinMutexAtomicMode

def innerTy {T : Type} [Target T] : SpinMutexAtomicMode T → Ty
  | .int intTy _ _ _ _ _ _ _ _ => .Int intTy
  | .bool _ => .Bool

def valOfBool {T : Type} [Target T] : SpinMutexAtomicMode T → Bool → MrValue
  | .int _ _ _ _ _ _ _ _ _, b => .Int (if b then 1 else 0)
  | .bool _, b => .Bool b

def sz {T : Type} [Target T] : SpinMutexAtomicMode T → Size
  | .int _ s _ _ _ _ _ _ _ => s
  | .bool _ => Size.fromBytesConst 1

def al {T : Type} [Target T] : SpinMutexAtomicMode T → Align
  | .int _ _ a _ _ _ _ _ _ => a
  | .bool _ => Align.ONE

def atomicAl {T : Type} [Target T] : SpinMutexAtomicMode T → Align
  | .int _ _ _ aa _ _ _ _ _ => aa
  | .bool _ => Align.ONE

theorem hlay_opt {T : Type} [Target T] (m : SpinMutexAtomicMode T) :
    m.innerTy.layout? T = some (.Sized m.sz m.al) := by
  cases m with
  | int intTy s a aa hl _ _ _ _ =>
    dsimp only [innerTy, sz, al]
    unfold Ty.layout? IntType.align?
    cases hab : Align.fromBytes intTy.size.bytes with
    | none =>
      unfold Ty.layout IntType.align at hl
      rw [hab] at hl
      cases hl
    | some nat_al =>
      have halign : intTy.align T = .ret (min nat_al (Target.intMaxAlign T)) :=
        IntType.align_eq_ret_of_align? T intTy (min nat_al (Target.intMaxAlign T)) (by
          unfold IntType.align?; rw [hab])
      unfold Ty.layout at hl
      rw [halign] at hl
      simp only [Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure] at hl
      injection hl with hs; injection hs with hs ha
      subst hs; subst ha; rfl
  | bool _ => rfl

theorem hval_inj {T : Type} [Target T] (m : SpinMutexAtomicMode T) {b₁ b₂ : Bool}
    (h : m.valOfBool b₁ = m.valOfBool b₂) : b₁ = b₂ := by
  cases m <;> cases b₁ <;> cases b₂ <;> simp [valOfBool] at h <;> rfl

theorem hval_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (m : SpinMutexAtomicMode T) (b : Bool) :
    ⊢@{IProp GF} val_valid T env (m.valOfBool b) m.innerTy := by
  cases m with
  | int intTy _ _ _ _ _ _ h0 h1 =>
    dsimp only [innerTy, valOfBool]
    unfold val_valid
    cases b <;> ipureintro <;> first | exact h0 | exact h1
  | bool _ =>
    dsimp only [innerTy, valOfBool]
    unfold val_valid
    itrivial

/-- Compatibility between a `SpinMutexAtomicMode` and a `SpinMutexLayoutCfg`. -/
structure MatchesCfg (m : SpinMutexAtomicMode T) (cfg : SpinMutexLayoutCfg T pc H_T) : Prop where
  innerTy_eq  : cfg.lkInnerTy = m.innerTy
  sz_eq       : cfg.lkSz = m.sz
  al_eq       : cfg.lkAl = m.al
  val_eq      : ∀ b, cfg.lkValOfBool b = if cfg.lkWrapped then .Tuple [m.valOfBool b] else m.valOfBool b
  dec_iff     : ∀ bs b,
    cfg.lkDecodesBool bs b ↔
      bs.length = m.sz.bytesNat ∧
      OptionT.run (m.innerTy.decode T bs) = Specr.ITree.ret (some (m.valOfBool b))
  place_iff   : ∀ p dq b,
    place_pts T pc.env p dq (cfg.lkValOfBool b) cfg.lkTy ⊣⊢@{IProp GF}
      place_pts T pc.env p dq (m.valOfBool b) m.innerTy

theorem MatchesCfg.of_std (m : SpinMutexAtomicMode T) (cfg : SpinMutexLayoutCfg T pc H_T)
    (hi : cfg.lkInnerTy = m.innerTy) (hs : cfg.lkSz = m.sz) (ha : cfg.lkAl = m.al)
    (hty : cfg.lkTy = if cfg.lkWrapped then ucTupleTy m.innerTy m.sz m.al else m.innerTy)
    (hv : ∀ b, cfg.lkValOfBool b = if cfg.lkWrapped then .Tuple [m.valOfBool b] else m.valOfBool b)
    (hwf_in : m.innerTy.Wf T pc.env.prog) :
    m.MatchesCfg cfg where
  innerTy_eq := hi
  sz_eq := hs
  al_eq := ha
  val_eq := hv
  dec_iff bs b := by
    unfold SpinMutexLayoutCfg.lkDecodesBool
    rw [hs, hty, hv b]
    cases cfg.lkWrapped
    · exact .rfl
    · have hdec := ucTupleTy_decode_iff (T := T) (pc := pc) (Prov := BasicProvenance Unit)
        m.innerTy m.sz m.al hwf_in m.hlay_opt bs (m.valOfBool b)
      exact hdec
  place_iff p dq b := by
    rw [hty, hv b]
    cases cfg.lkWrapped
    · exact .rfl
    · exact ucTupleTy_place_pts_iff pc.env p dq (m.valOfBool b) m.innerTy m.sz m.al hwf_in m.hlay_opt

end SpinMutexAtomicMode

/-- Physical layout configuration for `SpinMutexGuard<'a, T>` (`struct SpinMutexGuard<'a, T> { lock: &'a SpinMutex<T> }`). -/
structure SpinMutexGuardLayoutCfg (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) where
  mtxPointee  : PointeeInfo
  hmtx_pt_lay : mtxPointee.layout = .Sized cfg.head.headSizeAndAlign.1 cfg.head.align
  hmtx_pt_inh : mtxPointee.inhabited = true
  guardHead   : TupleHeadLayout
  guardTy     : Ty
  hguard_ty   : guardTy = .Tuple [(Size.ZERO, .Ptr (.Ref .Immutable mtxPointee))] guardHead none
  hguard_wf   : guardTy.Wf T pc.env.prog
  hguard_lay  : guardTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))

/-! ### 0-Step `ptr_inbounds_alive` & Atomic Lock-Word Accessors -/

private theorem ucFieldShrPlace_extract_meta_alive (wrapped : Bool) (wrapTy innerTy : Ty) (sz : Size) (q : Qp) (p : MrPlace) (cid : CellId) (γ_sh : GName) :
    ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy sz q p (wrapUcShr wrapped cid γ_sh) ⊢@{IProp GF}
      ∃ (id : AllocId) (off : Offset) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align),
        ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗ place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ∗
        alloc_info (T := T) id kind ba asz aal ∗ (if h : asz.bytesNat > 0 then alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) ∗
        (alloc_info (T := T) id kind ba asz aal -∗ (if h : asz.bytesNat > 0 then alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) -∗
          ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy sz q p (wrapUcShr wrapped cid γ_sh)) := by
  unfold ucFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]; cases wrapped
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos, #Hm, #Hi, Hal, #Hinv, Hown⟩
    iexists id, off, kind, ba, asz, aal; isplitr; { ipureintro; exact hpos }; isplitr; { iexact Hm }; isplitr; { iexact Hi }; isplitl [Hal]; { iexact Hal }
    iintro #Hi' Hal'; iexists id, off, kind, ba, asz, aal; isplitr; { ipureintro; exact hpos }; iframe Hm Hi' Hal' Hinv Hown
  · simp only [↓reduceIte]; iintro ⟨%id₀, %off₀, #Hm₀, %id, %off, %kind, %ba, %asz, %aal, %hpos, #Hm, #Hi, Hal, #Hinv, Hown⟩
    iexists id, off, kind, ba, asz, aal; isplitr; { ipureintro; exact hpos }; isplitr; { iexact Hm }; isplitr; { iexact Hi }; isplitl [Hal]; { iexact Hal }
    iintro #Hi' Hal'; iexists id₀, off₀; isplitr; { iexact Hm₀ }; iexists id, off, kind, ba, asz, aal; isplitr; { ipureintro; exact hpos }; iframe Hm Hi' Hal' Hinv Hown

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_meta_extract_facts (p : MrPlace) (ty : Ty) (id : AllocId) (off : Offset) :
    place_meta (GF := GF) T p ty id off ⊢@{IProp GF} ∃ kind ba asz aal sz al,
      ⌜p.aligned = true ∧ p.ptr.thin_pointer.provenance = some (id, ()) ∧ off.bytes = p.ptr.thin_pointer.addr - ba ∧
        ty.layout? T = some (.Sized sz al) ∧ ty.layout T = .ret (.Sized sz al) ∧ al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
      alloc_info (T := T) id kind ba asz aal := by unfold place_meta; exact .rfl

private theorem ucFieldShrPlace_ptr_inbounds_vs (wrapped : Bool) (wrapTy innerTy : Ty)
    (szQuery szField : Size) (q : Qp) (p_query p_field : MrPlace) (cid : CellId) (γ_sh : GName)
    (hprov_same : p_query.ptr.thin_pointer.provenance = p_field.ptr.thin_pointer.provenance) (hpos_field : szField.bytesNat > 0) :
    live_place_inbounds (T := T) p_query szQuery -∗ ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy szField q p_field (wrapUcShr wrapped cid γ_sh) -∗
      ∃ dq_al : DFrac, ptr_inbounds_alive T p_query.ptr.thin_pointer szQuery.bytes dq_al ∗
        (ptr_inbounds_alive T p_query.ptr.thin_pointer szQuery.bytes dq_al -∗ ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy szField q p_field (wrapUcShr wrapped cid γ_sh)) := by
  iintro #Hinb Huc
  icases ucFieldShrPlace_extract_meta_alive wrapped wrapTy innerTy szField q p_field cid γ_sh $$ Huc with ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos_imp, #Hm, #Hi, Hal, Hback⟩
  have hasz : asz.bytesNat > 0 := hpos_imp hpos_field
  icases place_meta_extract_facts _ innerTy id off $$ Hm with ⟨%_, %_, %_, %_, %_, %_, %hp, _⟩
  have hprov_f : p_field.ptr.thin_pointer.provenance = some (id, ()) := by have h1 := hp.2.1; cases wrapped <;> simpa [placeOffset_provenance] using h1
  irevert Hal; rw [dite_eq_left_of_eq_true (eq_true hasz)]; iintro Hal
  icases ptr_inbounds_alive_of_inbounds_and_alloc_alive_nat p_query szQuery szField id kind ba asz aal (.own q) (hprov_same.trans hprov_f) hpos_field hasz $$ Hinb Hi Hal with ⟨%dq_al, Hpi, Hpi_back⟩
  iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; ihave Hal' := Hpi_back $$ Hpi'; iapply Hback $$ Hi [Hal']; iexact Hal'

private theorem spinMutex_shrHiPlace_inbounds_vs_gen (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx p_query : MrPlace) (szQuery : Size) (a : SpinMutexId) (u : LLBCVal)
    (hprov : p_query.ptr.thin_pointer.provenance = (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.provenance) (hlk_pos : cfg.lkSz.bytesNat > 0) :
    live_place_inbounds (T := T) p_query szQuery -∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗
      ∃ dq_al : DFrac, ptr_inbounds_alive T p_query.ptr.thin_pointer szQuery.bytes dq_al ∗
        (ptr_inbounds_alive T p_query.ptr.thin_pointer szQuery.bytes dq_al -∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u) := by
  unfold HiTyRel.shrHiPlace; dsimp only [spinMutexHiTyRelWithSem]
  iintro #Hinb ⟨Hshr, Hspl⟩; iunfold spinMutexShrRel at Hshr; icases Hshr with ⟨%g1, %g2, %hu, #Hinv, Ho, Hpark⟩; subst hu
  ihave Hsem := (br.shrPlace_iff γt q p_mtx (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk g1 a.cid_dt g2)).mp $$ Hspl
  irevert Hsem; rw [spinMutexSemShrPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_sh, Hdt_sh, Hgaps⟩
  icases ucFieldShrPlace_ptr_inbounds_vs cfg.lkWrapped cfg.lkTy cfg.lkInnerTy szQuery cfg.lkSz q p_query (placeOffset p_mtx cfg.off_lk) a.cid_lk g1 hprov hlk_pos $$ Hinb Hlk_sh with ⟨%dq_al, Hpi, Hlk_back⟩
  iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; ihave Hlk_sh' := Hlk_back $$ Hpi'
  isplitl [Ho Hpark]; { unfold spinMutexShrRel; iexists g1, g2; isplitr; { ipureintro; rfl }; iframe Hinv Ho Hpark }
  iapply (br.shrPlace_iff γt q p_mtx _).mpr; rw [spinMutexSemShrPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }; iframe Hlk_sh' Hdt_sh Hgaps

/-- 0-step `ptr_inbounds_alive` view-shift for `&SpinMutex<T>` (`p_mtx`) from `H_mtx.shrHiPlace`. -/
theorem spinMutex_shrHiPlace_ptr_inbounds_vs (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (hlk_pos : cfg.lkSz.bytesNat > 0) :
    live_place_inbounds (T := T) p_mtx cfg.head.headSizeAndAlign.1 -∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗
      ∃ dq_al : DFrac, ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq_al ∗
        (ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq_al -∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u) :=
  spinMutex_shrHiPlace_inbounds_vs_gen cfg Inv γt_canon mtxSem br γt q p_mtx p_mtx cfg.head.headSizeAndAlign.1 a u rfl hlk_pos

/-- 0-step `ptr_inbounds_alive` view-shift for `&self.lock` (`placeOffset p_mtx cfg.off_lk`) from `H_mtx.shrHiPlace`. -/
theorem spinMutex_shrHiPlace_lk_inbounds_vs (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (hlk_pos : cfg.lkSz.bytesNat > 0) :
    live_place_inbounds (T := T) (placeOffset p_mtx cfg.off_lk) cfg.lkSz -∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗
      ∃ dq_al : DFrac, ptr_inbounds_alive T (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer cfg.lkSz.bytes dq_al ∗
        (ptr_inbounds_alive T (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer cfg.lkSz.bytes dq_al -∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u) :=
  spinMutex_shrHiPlace_inbounds_vs_gen cfg Inv γt_canon mtxSem br γt q p_mtx (placeOffset p_mtx cfg.off_lk) cfg.lkSz a u rfl hlk_pos

private theorem pcell_atomic_acc_place_pts (wrapped : Bool) (wrapTy innerTy : Ty) (sz : Size) (al : Align)
    (hlay_in : innerTy.layout? T = some (.Sized sz al)) (q : Qp) (p : MrPlace) (cid : CellId) (γ_sh : GName) (bs : List ByteVal)
    (mv : MrValue) (hdec : OptionT.run (innerTy.decode T bs) = Specr.ITree.ret (some mv)) (E : CoPset) (hsub : ↑(pcellN .@ cid) ⊆ E) :
    val_valid T pc.env mv innerTy -∗ ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy sz q p (wrapUcShr wrapped cid γ_sh) -∗
      pcellFrag cid (some bs) ={E, E \ ↑(pcellN .@ cid)}=∗
      place_pts T pc.env p (.own 1) mv innerTy ∗ (∀ mv' : MrValue, place_pts T pc.env p (.own 1) mv' innerTy ={E \ ↑(pcellN .@ cid), E}=∗
        ∃ bs' : List ByteVal, ⌜bs'.length = sz.bytesNat ∧ OptionT.run (innerTy.decode T bs') = Specr.ITree.ret (some mv')⌝ ∗
          ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy sz q p (wrapUcShr wrapped cid γ_sh) ∗ pcellFrag cid (some bs')) := by
  iintro #Hval Huc Hfrag
  have hlay_ret := Ty.layout_eq_ret_of_layout? T innerTy (.Sized sz al) hlay_in
  have huc_core : ucFieldShrPlace (GF := GF) wrapped pc wrapTy innerTy sz q p (wrapUcShr wrapped cid γ_sh) ⊢@{IProp GF}
      iprop((if wrapped then ∃ id₀ off₀, place_meta T p wrapTy id₀ off₀ else emp) ∗
        ∃ id off kind ba asz aal, ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗ place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ∗
          alloc_info (T := T) id kind ba asz aal ∗ (if h : asz.bytesNat > 0 then alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) ∗
          pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗ CancelableInvariant.own γ_sh q) := by
    unfold ucFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]; cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]; iintro H; isplitr; { itrivial }; iexact H
    · simp only [↓reduceIte]; iintro ⟨%id₀, %off₀, #Hm₀, Hc⟩; isplitr [Hc]; { iexists id₀, off₀; iexact Hm₀ }; iexact Hc
  icases huc_core $$ Huc with ⟨Hwrap_m, %id, %off, %kind, %ba, %asz, %aal, %hpos, #Hm, #Hi, Hal, #Hinv, Hown⟩
  have hwrap_pers : Persistent (PROP := IProp GF) (if wrapped then ∃ id₀ off₀, place_meta T p wrapTy id₀ off₀ else emp) := by cases wrapped <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  icases Hwrap_m with #Hwrap_m_copy
  icases place_meta_extract_facts _ innerTy id off $$ Hm with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp, #Hi'⟩
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hsz_eq : sz = sz' := by have h1 := hp.2.2.2.1; rw [hlay_in] at h1; cases h1; rfl
  have hal_eq : al = al' := by have h1 := hp.2.2.2.1; rw [hlay_in] at h1; cases h1; rfl
  cases hsz_eq; cases hal_eq
  imod (pcell_atomic_acc (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat) (cid := cid) (γ_sh := γ_sh) (q := q) (bs := bs) hsub) $$ Hinv Hown Hfrag with ⟨%hlen, Hsl, Hclose⟩
  imodintro
  have hpm_p : place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ⊢@{IProp GF} place_meta T p innerTy id off := by
    cases wrapped
    · exact .rfl
    · exact (place_meta_placeOffset_zero p innerTy id off).mp
  ihave #Hm_p := hpm_p $$ Hm; icases place_meta_extract_facts p innerTy id off $$ Hm_p with ⟨%k_p, %ba_p, %asz_p, %aal_p, %sz_p, %al_p, %hp_p, #Hi_p⟩
  ihave %heq_p := alloc_info_agree (T := T) id kind k_p ba ba_p asz asz_p aal aal_p $$ Hi Hi_p; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_p
  have hsz_p : sz = sz_p := by have h1 := hp_p.2.2.2.1; rw [hlay_in] at h1; cases h1; rfl
  have hal_p : al = al_p := by have h1 := hp_p.2.2.2.1; rw [hlay_in] at h1; cases h1; rfl
  cases hsz_p; cases hal_p; isplitl [Hsl]
  · unfold place_pts place_pts_raw; iexists bs; isplitr; { ipureintro; exact hdec }
    isplitl [Hsl]; { iexists id, kind, ba, asz, aal, off, sz, al; isplitr; { ipureintro; exact ⟨hp_p.1, hp_p.2.1, hp_p.2.2.1, hlay_in, hlay_ret, hp_p.2.2.2.2.2, hlen⟩ }; iframe Hi Hsl }; iexact Hval
  · iintro %mv' Hpts'; icases place_pts_decode T pc.env p (.own 1) mv' innerTy $$ Hpts' with ⟨%bs', %hdec', Hraw', _⟩
    iunfold place_pts_raw at Hraw'; icases Hraw' with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hsl2⟩
    have hid2 : id = id2 := by have h1 := hp_p.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
    subst hid2; ihave %heq2 := alloc_info_agree (T := T) id kind k2 ba ba2 asz asz2 aal aal2 $$ Hi Hi2; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq2
    have hoff2 : off = off2 := by cases off with | mk r1 => cases off2 with | mk r2 =>
      have h1 : (r1 : Int) = p.ptr.thin_pointer.addr - ba := hp_p.2.2.1; have h2 : (r2 : Int) = p.ptr.thin_pointer.addr - ba := hp2.2.2.1; congr 1; omega
    subst hoff2; have hsz2 : sz = sz2 := by have h1 := hp2.2.2.2.1; rw [hlay_in] at h1; cases h1; rfl
    cases hsz2; have hlen' : bs'.length = sz.bytesNat := hp2.2.2.2.2.2.2
    imod Hclose $$ %bs' %hlen' Hsl2 with ⟨Hfrag2, Hown2⟩; imodintro; iexists bs'; isplitr; { ipureintro; exact ⟨hlen', hdec'⟩ }; isplitr [Hfrag2]
    · unfold ucFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]; cases wrapped
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexists id, off, kind, ba, asz, aal; isplitr; { ipureintro; exact hpos }; iframe Hm Hi Hal Hinv Hown2
      · simp only [↓reduceIte]; irevert Hwrap_m_copy; iintro ⟨%id₀, %off₀, #Hm₀⟩; iexists id₀, off₀; isplitr; { iexact Hm₀ }; iexists id, off, kind, ba, asz, aal; isplitr; { ipureintro; exact hpos }; iframe Hm Hi Hal Hinv Hown2
    · iexact Hfrag2

/-- 0-step physical CAS accessor combining `spinMutex_try_acquire_acc` and `pcell_atomic_acc`. -/
theorem spinMutex_try_acquire_place_acc (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ⊢@{IProp GF}
      |={E, E \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk))}=>
      ∃ locked_now : Bool, place_pts T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) (mode.valOfBool locked_now) mode.innerTy ∗
        (∀ locked_next : Bool, ⌜locked_now = true → locked_next = true⌝ -∗
          place_pts T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) (mode.valOfBool locked_next) mode.innerTy ={E \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk)), E}=∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
          (if !locked_now && locked_next then spinMutexGuardTok a else emp)) := by
  unfold HiTyRel.shrHiPlace; dsimp only [spinMutexHiTyRelWithSem]
  iintro ⟨Hshr, Hspl⟩; iunfold spinMutexShrRel at Hshr; icases Hshr with ⟨%g1, %g2, %hu, #Hinv, Ho, Hpark⟩
  have hsub_mtx : ↑(spinMutexN a.cid_lk) ⊆ E := CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) hsub
  have hsub_pc : ↑(pcellN .@ a.cid_lk) ⊆ E \ ↑(spinMutexN a.cid_lk) := fun x hx =>
    (LawfulSet.mem_diff).mpr ⟨hsub x (pcellN_cid_sub_syncN a.cid_lk x hx), fun hmx => spinMutexN_disj_pcellN a.cid_lk a.cid_lk x ⟨hmx, hx⟩⟩
  have he_eq : (E \ ↑(spinMutexN a.cid_lk)) \ ↑(pcellN .@ a.cid_lk) = E \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk)) := by
    ext x; simp only [LawfulSet.mem_diff, LawfulSet.mem_union, not_or]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  imod (spinMutex_try_acquire_acc cfg Inv γt_canon γt q a () u E hsub_mtx) $$ [Ho Hpark] with ⟨%bs_lk, %locked_now, %hlk_dec, Hfrag_lk, Hclose_mtx⟩
  · unfold spinMutexShrRel; iexists g1, g2; isplitr; { ipureintro; exact hu }; iframe Hinv Ho Hpark
  subst hu; ihave Hsem := (br.shrPlace_iff γt q p_mtx (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk g1 a.cid_dt g2)).mp $$ Hspl
  irevert Hsem; rw [spinMutexSemShrPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_sh, Hdt_sh, Hgaps⟩
  obtain ⟨_, hdec_in⟩ := (hm.dec_iff bs_lk locked_now).mp hlk_dec
  have hdec_cfg : OptionT.run (cfg.lkInnerTy.decode T bs_lk) = Specr.ITree.ret (some (mode.valOfBool locked_now)) := by rw [hm.innerTy_eq]; exact hdec_in
  have hv_in : ⊢@{IProp GF} val_valid T pc.env (mode.valOfBool locked_now) cfg.lkInnerTy := by rw [hm.innerTy_eq]; exact mode.hval_valid pc.env locked_now
  ihave #Hvv := hv_in
  imod (pcell_atomic_acc_place_pts cfg.lkWrapped cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_inner_lay q (placeOffset p_mtx cfg.off_lk) a.cid_lk g1 bs_lk (mode.valOfBool locked_now) hdec_cfg (E \ ↑(spinMutexN a.cid_lk)) hsub_pc) $$ Hvv Hlk_sh Hfrag_lk with ⟨Hpts_lk, Hclose_pc⟩
  rw [he_eq]; imodintro; iexists locked_now; isplitl [Hpts_lk]; { rw [← hm.innerTy_eq]; iexact Hpts_lk }
  iintro %locked_next %himp Hpts_lk'; rw [← he_eq]; irevert Hpts_lk'; rw [← hm.innerTy_eq]; iintro Hpts_lk'
  ihave Hclose_pc_step := Hclose_pc $$ %(mode.valOfBool locked_next) Hpts_lk'
  imod Hclose_pc_step with ⟨%bs_lk', %⟨hlen', hdec'⟩, Hlk_sh', Hfrag_lk'⟩
  have hlk_dec' : cfg.lkDecodesBool bs_lk' locked_next := (hm.dec_iff bs_lk' locked_next).mpr ⟨hm.sz_eq ▸ hlen', hm.innerTy_eq ▸ hdec'⟩
  ihave Hclose_mtx_step := Hclose_mtx $$ %bs_lk' %locked_next [] Hfrag_lk'; · (ipureintro; exact ⟨himp, hlk_dec'⟩)
  imod Hclose_mtx_step with ⟨Hshr', Hgtok⟩; imodintro; isplitr [Hgtok]
  · isplitl [Hshr']; { iexact Hshr' }; iapply (br.shrPlace_iff γt q p_mtx _).mpr; rw [spinMutexSemShrPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }; iframe Hlk_sh' Hdt_sh Hgaps
  · iexact Hgtok

/-- 0-step physical release accessor combining `spinMutex_release_acc` and `pcell_atomic_acc`. -/
theorem spinMutex_release_place_acc (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ spinMutexGuardTok a ⊢@{IProp GF}
      |={E, E \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk))}=>
      place_pts T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) (mode.valOfBool true) mode.innerTy ∗
      (place_pts T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) (mode.valOfBool false) mode.innerTy ={E \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk)), E}=∗
        (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u) := by
  unfold HiTyRel.shrHiPlace; dsimp only [spinMutexHiTyRelWithSem]
  iintro ⟨⟨Hshr, Hspl⟩, Hgtok⟩; iunfold spinMutexShrRel at Hshr; icases Hshr with ⟨%g1, %g2, %hu, #Hinv, Ho, Hpark⟩
  have hsub_mtx : ↑(spinMutexN a.cid_lk) ⊆ E := CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) hsub
  have hsub_pc : ↑(pcellN .@ a.cid_lk) ⊆ E \ ↑(spinMutexN a.cid_lk) := fun x hx =>
    (LawfulSet.mem_diff).mpr ⟨hsub x (pcellN_cid_sub_syncN a.cid_lk x hx), fun hmx => spinMutexN_disj_pcellN a.cid_lk a.cid_lk x ⟨hmx, hx⟩⟩
  have he_eq : (E \ ↑(spinMutexN a.cid_lk)) \ ↑(pcellN .@ a.cid_lk) = E \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk)) := by
    ext x; simp only [LawfulSet.mem_diff, LawfulSet.mem_union, not_or]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  imod (spinMutex_release_acc cfg Inv γt_canon γt q a () u E hsub_mtx) $$ [Ho Hpark Hgtok] with ⟨%bs_lk, %hlk_dec, Hfrag_lk, Hclose_mtx⟩
  · isplitl [Ho Hpark]; { unfold spinMutexShrRel; iexists g1, g2; isplitr; { ipureintro; exact hu }; iframe Hinv Ho Hpark }; iexact Hgtok
  subst hu; ihave Hsem := (br.shrPlace_iff γt q p_mtx (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk g1 a.cid_dt g2)).mp $$ Hspl
  irevert Hsem; rw [spinMutexSemShrPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_sh, Hdt_sh, Hgaps⟩
  obtain ⟨_, hdec_in⟩ := (hm.dec_iff bs_lk true).mp hlk_dec
  have hdec_cfg : OptionT.run (cfg.lkInnerTy.decode T bs_lk) = Specr.ITree.ret (some (mode.valOfBool true)) := by rw [hm.innerTy_eq]; exact hdec_in
  have hv_in : ⊢@{IProp GF} val_valid T pc.env (mode.valOfBool true) cfg.lkInnerTy := by rw [hm.innerTy_eq]; exact mode.hval_valid pc.env true
  ihave #Hvv := hv_in
  imod (pcell_atomic_acc_place_pts cfg.lkWrapped cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_inner_lay q (placeOffset p_mtx cfg.off_lk) a.cid_lk g1 bs_lk (mode.valOfBool true) hdec_cfg (E \ ↑(spinMutexN a.cid_lk)) hsub_pc) $$ Hvv Hlk_sh Hfrag_lk with ⟨Hpts_lk, Hclose_pc⟩
  rw [he_eq]; imodintro; isplitl [Hpts_lk]; { rw [← hm.innerTy_eq]; iexact Hpts_lk }
  iintro Hpts_lk'; rw [← he_eq]; irevert Hpts_lk'; rw [← hm.innerTy_eq]; iintro Hpts_lk'
  ihave Hclose_pc_step := Hclose_pc $$ %(mode.valOfBool false) Hpts_lk'
  imod Hclose_pc_step with ⟨%bs_lk', %⟨hlen', hdec'⟩, Hlk_sh', Hfrag_lk'⟩
  have hlk_dec' : cfg.lkDecodesBool bs_lk' false := (hm.dec_iff bs_lk' false).mpr ⟨hm.sz_eq ▸ hlen', hm.innerTy_eq ▸ hdec'⟩
  ihave Hclose_mtx_step := Hclose_mtx $$ %bs_lk' [] Hfrag_lk'; · (ipureintro; exact hlk_dec')
  imod Hclose_mtx_step with Hshr'; imodintro; isplitl [Hshr']; { iexact Hshr' }
  iapply (br.shrPlace_iff γt q p_mtx _).mpr; rw [spinMutexSemShrPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }; iframe Hlk_sh' Hdt_sh Hgaps

/-! ### `SpinMutexGuard<'a, T>` Resource Representation (`spinMutexGuardRel`) & Checkout/Checkin -/

/-- Full active `SpinMutexGuard<'a, T>` invariant owned between `SpinMutex::lock`/`try_lock`
    and `SpinMutexGuard::drop` (`drop_glue`):
    - Retains `p_mtx` `place_meta`, `live_place_inbounds`, lock-word `ucFieldShrPlace`, and padding gaps
      (so `&'a SpinMutex<T>`'s `ptr_inbounds_alive` and `checkValueDerefLang` succeed at 0 steps).
    - Holds the checked-out `pcellCheckedOut a.cid_dt γ_sh_dt q` together with full `live_place_pts` on the
      data field (`placeOffset p_mtx cfg.off_dt`), `H_T.hiOwnVal γt x inner_mv`, `Inv x`, and
      `spinMutexCheckedOutTok a γ_co q bs_dt_orig`. -/
def spinMutexGuardRel (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (u : LLBCVal)
    (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue) : IProp GF :=
  iprop(∃ (γ_sh_lk γ_sh_dt : GName) (γ_co : CellId) (bs_dt_orig : List ByteVal) (inner_mv : MrValue)
      (id_mtx : AllocId) (off_mtx : Offset)
      (id_dt : AllocId) (off_dt : Offset),
    ⌜mv_g = .Tuple [.Ptr p_mtx.ptr] ∧
      u = mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt ∧
      p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none⌝ ∗
    live_place_inbounds (T := T) p_mtx cfg.head.headSizeAndAlign.1 ∗
    place_meta T p_mtx cfg.rty.ty id_mtx off_mtx ∗
    ucFieldShrPlace cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz q
      (placeOffset p_mtx cfg.off_lk) (wrapUcShr cfg.lkWrapped a.cid_lk γ_sh_lk) ∗
    gapListShrPts (T := T) id_mtx off_mtx (.own q)
      (tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)]) ∗
    (if cfg.dtWrapped then ∃ id₀ off₀, place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id₀ off₀ else emp) ∗
    place_meta T (if cfg.dtWrapped then placeOffset (placeOffset p_mtx cfg.off_dt) Size.ZERO else placeOffset p_mtx cfg.off_dt)
      cfg.dtInnerTy id_dt off_dt ∗
    pcellLiveInv (hlc := hlc) T id_dt off_dt cfg.dtSz.bytesNat a.cid_dt γ_sh_dt ∗
    pcellCheckedOut a.cid_dt γ_sh_dt q ∗
    live_place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy ∗
    H_T.hiOwnVal γt x inner_mv ∗
    Inv x ∗
    CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) ∗
    spinMutexCheckedOutTok a γ_co q bs_dt_orig)

/-- 0-step checkout transition from `H_mtx.shrHiPlace ∗ spinMutexGuardTok a` into
    `▷ ∃ x, spinMutexGuardRel ... x (.Tuple [.Ptr p_mtx.ptr])` (at `↑syncN ⊆ E`). -/
theorem spinMutexGuard_checkout_rel [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    live_place_inbounds (T := T) p_mtx cfg.head.headSizeAndAlign.1 -∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗
      spinMutexGuardTok a ={E}=∗ ▷ ∃ x : H_T.HiTy, spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) := by
  unfold HiTyRel.shrHiPlace; dsimp only [spinMutexHiTyRelWithSem]
  iintro #Hinb ⟨Hshr, Hspl⟩ Hgtok; iunfold spinMutexShrRel at Hshr; icases Hshr with ⟨%γ_sh_lk, %γ_sh_dt, %hu, #Hinv, Ho, Hpark⟩
  imod (spinMutexGuard_checkout cfg Inv γt_canon γt q a () u E (CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) hsub)) $$ [Ho Hpark Hgtok] with
    ⟨%γ_co, %bs_dt, %mv_dt, %inner_mv, %huc, _, Hfdt, #Hv_in, HxInv, Hco_tok⟩
  · isplitl [Ho Hpark]; { unfold spinMutexShrRel; iexists γ_sh_lk, γ_sh_dt; isplitr; { ipureintro; exact hu }; iframe Hinv Ho Hpark }; iexact Hgtok
  subst hu; ihave Hsem := (br.shrPlace_iff γt q p_mtx (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt)).mp $$ Hspl
  irevert Hsem; rw [spinMutexSemShrPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_sh, Hdt_sh, Hgaps⟩
  have hdt_core : ucLiveFieldShrPlace (GF := GF) cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz q (placeOffset p_mtx cfg.off_dt) (wrapUcShr cfg.dtWrapped a.cid_dt γ_sh_dt) ⊢@{IProp GF}
      iprop((if cfg.dtWrapped then ∃ id₀ off₀, place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id₀ off₀ else emp) ∗
        ∃ id off,
          place_meta T (if cfg.dtWrapped then placeOffset (placeOffset p_mtx cfg.off_dt) Size.ZERO else placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy id off ∗
          pcellLiveInv (hlc := hlc) T id off cfg.dtSz.bytesNat a.cid_dt γ_sh_dt ∗ CancelableInvariant.own γ_sh_dt q) := by
    unfold ucLiveFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]; cases cfg.dtWrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]; iintro H; isplitr; { itrivial }; iexact H
    · simp only [↓reduceIte]; iintro ⟨%id₀, %off₀, #Hm₀, Hc⟩; isplitr [Hc]; { iexists id₀, off₀; iexact Hm₀ }; iexact Hc
  icases hdt_core $$ Hdt_sh with ⟨Hdt_wrap_m, %id_dt, %off_dt, #Hm_dt, #Hinv_dt, Hown_dt⟩
  have hp_wrap : Persistent (PROP := IProp GF) (if cfg.dtWrapped then ∃ id₀ off₀, place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id₀ off₀ else emp) := by cases cfg.dtWrapped <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  icases Hdt_wrap_m with #Hdt_wrap_m_copy
  imod (pcellLive_checkout (T := T) (E := E) (id := id_dt) (off := off_dt) (len := cfg.dtSz.bytesNat) (cid := a.cid_dt) (γ_sh := γ_sh_dt) (q := q) (bs := bs_dt) (CoPset.subseteq_trans (pcellN_cid_sub_syncN a.cid_dt) hsub)) $$ Hinv_dt Hown_dt Hfdt with ⟨%hlen_dt, Hsl_dt, Hco_dt⟩
  have hpm_dt_mk : (if cfg.dtWrapped then ∃ id₀ off₀, place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id₀ off₀ else emp) ∗
      place_meta T (if cfg.dtWrapped then placeOffset (placeOffset p_mtx cfg.off_dt) Size.ZERO else placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy id_dt off_dt ⊢@{IProp GF} place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id_dt off_dt := by
    cases cfg.dtWrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨_, #Hm⟩; iapply (place_meta_cast_layout (placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy cfg.dtTy id_dt off_dt cfg.dtSz cfg.dtAl cfg.hdt_inner_lay cfg.hdt_lay).mp; iexact Hm
    · simp only [↓reduceIte]; iintro ⟨_, #Hm⟩; icases (place_meta_placeOffset_zero (placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy id_dt off_dt).mp $$ Hm with #Hm1; iapply (place_meta_cast_layout (placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy cfg.dtTy id_dt off_dt cfg.dtSz cfg.dtAl cfg.hdt_inner_lay cfg.hdt_lay).mp; iexact Hm1
  ihave #Hm_dt_ty := hpm_dt_mk $$ [Hdt_wrap_m_copy Hm_dt]; · iframe Hdt_wrap_m_copy Hm_dt
  have hdec_wrap : OptionT.run (cfg.dtTy.decode T bs_dt) = Specr.ITree.ret (some (cfg.dtWrapMv inner_mv)) := by rw [← cfg.hdt_unwrap_wrap mv_dt inner_mv huc.2.2]; exact huc.2.1
  ihave #Hv_dt := (cfg.hdt_val_valid_iff inner_mv).mpr $$ Hv_in
  ihave Hpts_dt : live_place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy $$ [Hsl_dt]
  · unfold live_place_pts; iexists bs_dt; isplitr; { ipureintro; exact hdec_wrap }
    isplitl [Hsl_dt]
    · iapply (live_place_pts_raw_iff_slice_local pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) bs_dt cfg.dtTy cfg.dtSz cfg.dtAl cfg.hdt_lay).mpr
      iexists id_dt, off_dt; isplitr; { iexact Hm_dt_ty }; isplitr; { ipureintro; exact hlen_dt }; iexact Hsl_dt
    · iexact Hv_dt
  imodintro; inext; icases HxInv with ⟨%x, Hx_c, HInv⟩; ihave Hx := (hs_T.hiOwnVal_iff γt_canon γt x inner_mv).mp $$ Hx_c; iexists x; unfold spinMutexGuardRel
  iexists γ_sh_lk, γ_sh_dt, γ_co, bs_dt, inner_mv, id_m, off_m, id_dt, off_dt
  isplitr; { ipureintro; exact ⟨rfl, rfl, hal_m, hmeta_m⟩ }; iframe Hinb Hm_m Hlk_sh Hgaps Hdt_wrap_m_copy Hm_dt Hinv_dt Hco_dt Hpts_dt Hx HInv Hinv Hco_tok

/-- 0-step checkin transition from `spinMutexGuardRel ... x' (.Tuple [.Ptr p_mtx.ptr])`
    back into `H_mtx.shrHiPlace γt q p_mtx a () u ∗ spinMutexGuardTok a` (at `↑syncN ⊆ E`). -/
theorem spinMutexGuard_checkin_rel [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x' : H_T.HiTy) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x' (.Tuple [.Ptr p_mtx.ptr]) ={E}=∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ spinMutexGuardTok a := by
  unfold spinMutexGuardRel
  iintro ⟨%γ_sh_lk, %γ_sh_dt, %γ_co, %bs_dt_orig, %inner_mv', %id_m, %off_m, %id_dt, %off_dt,
    %⟨_, hu, _, _⟩, #Hinb, #Hm_m, Hlk_sh, Hgaps, Hdt_wrap_m, #Hm_dt, #Hinv_dt, Hco_dt, Hpts_dt, Hx', HInv', #Hinv, Hco_tok⟩
  have hp_wrap : Persistent (PROP := IProp GF) (if cfg.dtWrapped then ∃ id₀ off₀, place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id₀ off₀ else emp) := by cases cfg.dtWrapped <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  icases Hdt_wrap_m with #Hdt_wrap_m_copy
  have hpm_dt_mk : (if cfg.dtWrapped then ∃ id₀ off₀, place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id₀ off₀ else emp) ∗
      place_meta T (if cfg.dtWrapped then placeOffset (placeOffset p_mtx cfg.off_dt) Size.ZERO else placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy id_dt off_dt ⊢@{IProp GF} place_meta T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id_dt off_dt := by
    cases cfg.dtWrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨_, #Hm⟩; iapply (place_meta_cast_layout (placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy cfg.dtTy id_dt off_dt cfg.dtSz cfg.dtAl cfg.hdt_inner_lay cfg.hdt_lay).mp; iexact Hm
    · simp only [↓reduceIte]; iintro ⟨_, #Hm⟩; icases (place_meta_placeOffset_zero (placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy id_dt off_dt).mp $$ Hm with #Hm1; iapply (place_meta_cast_layout (placeOffset p_mtx cfg.off_dt) cfg.dtInnerTy cfg.dtTy id_dt off_dt cfg.dtSz cfg.dtAl cfg.hdt_inner_lay cfg.hdt_lay).mp; iexact Hm1
  ihave #Hm_dt_ty := hpm_dt_mk $$ [Hdt_wrap_m_copy Hm_dt]; · iframe Hdt_wrap_m_copy Hm_dt
  icases live_place_pts_decode pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv') cfg.dtTy $$ Hpts_dt with ⟨%bs_dt', %hdec', Hraw_dt', #Hv_dt'⟩
  icases (live_place_pts_raw_iff_slice_local pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) bs_dt' cfg.dtTy cfg.dtSz cfg.dtAl cfg.hdt_lay).mp $$ Hraw_dt' with ⟨%id3, %off3, #Hm_dt3, %hlen_dt', Hsl_dt'⟩
  ihave %hmEq := place_meta_agree T (placeOffset p_mtx cfg.off_dt) cfg.dtTy id_dt id3 off_dt off3 $$ Hm_dt_ty Hm_dt3
  obtain ⟨rfl, rfl⟩ := hmEq
  imod (pcellLive_checkin (T := T) (E := E) (id := id_dt) (off := off_dt) (len := cfg.dtSz.bytesNat) (cid := a.cid_dt) (γ_sh := γ_sh_dt) (q := q) (bs' := bs_dt')
      (CoPset.subseteq_trans (pcellN_cid_sub_syncN a.cid_dt) hsub)) $$ Hinv_dt [] Hsl_dt' Hco_dt with ⟨Hfdt', Hown_dt'⟩; · ipureintro; exact hlen_dt'
  have huc' : cfg.ucDecodes bs_dt' (cfg.dtWrapMv inner_mv') inner_mv' := cfg.ucDecodes_of_wrap hlen_dt' hdec'
  ihave #Hv_in' := (cfg.hdt_val_valid_iff inner_mv').mp $$ Hv_dt'; ihave Hx_c := (hs_T.hiOwnVal_iff γt γt_canon x' inner_mv').mp $$ Hx'
  imod (spinMutexGuard_checkin cfg Inv γt_canon γt q a () u E γ_sh_lk γ_sh_dt hu (CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) hsub)
      γ_co bs_dt_orig bs_dt' (cfg.dtWrapMv inner_mv') inner_mv' x' huc') $$ Hinv Hco_tok Hfdt' Hv_in' Hx_c HInv' with ⟨Hshr', Hgtok⟩
  imodintro; isplitr [Hgtok]
  · unfold HiTyRel.shrHiPlace; dsimp only [spinMutexHiTyRelWithSem]; isplitl [Hshr']; { iexact Hshr' }
    iapply (br.shrPlace_iff γt q p_mtx u).mpr; subst hu; rw [spinMutexSemShrPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }; isplitl [Hlk_sh]; { iexact Hlk_sh }; isplitr [Hgaps]
    · unfold ucLiveFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]; cases cfg.dtWrapped
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexists id_dt, off_dt; iframe Hm_dt Hinv_dt Hown_dt'
      · simp only [↓reduceIte]
        icases Hdt_wrap_m_copy with ⟨%id₀, %off₀, #Hm₀⟩; iexists id₀, off₀; isplitr; { iexact Hm₀ }; iexists id_dt, off_dt; iframe Hm_dt Hinv_dt Hown_dt'
    · iexact Hgaps
  · iexact Hgtok

/-- 0-step `ptr_inbounds_alive` view-shift for `&SpinMutex<T>` (`p_mtx`) from `spinMutexGuardRel`. -/
theorem spinMutexGuardRel_ptr_inbounds_vs (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue)
    (hlk_pos : cfg.lkSz.bytesNat > 0) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      ∃ dq_al : DFrac, ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq_al ∗
        (ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq_al -∗ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g) := by
  unfold spinMutexGuardRel; iintro ⟨%γ_sh_lk, %γ_sh_dt, %γ_co, %bs_dt_orig, %inner_mv, %id_m, %off_m, %id_dt, %off_dt, %hpure, #Hinb, #Hm_m, Hlk_sh, Hrest⟩
  icases ucFieldShrPlace_ptr_inbounds_vs cfg.lkWrapped cfg.lkTy cfg.lkInnerTy cfg.head.headSizeAndAlign.1 cfg.lkSz q p_mtx (placeOffset p_mtx cfg.off_lk) a.cid_lk γ_sh_lk rfl hlk_pos $$ Hinb Hlk_sh with ⟨%dq_al, Hpi, Hlk_back⟩
  iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; ihave Hlk_sh' := Hlk_back $$ Hpi'
  iexists γ_sh_lk, γ_sh_dt, γ_co, bs_dt_orig, inner_mv, id_m, off_m, id_dt, off_dt; isplitr; { ipureintro; exact hpure }; iframe Hinb Hm_m Hlk_sh' Hrest

/-- 0-step `checkValueDerefLang` discharge for `SpinMutexGuard<'a, T>` (`mv_g = .Tuple [.Ptr p_mtx.ptr]`). -/
theorem spinMutexGuardRel_check_deref [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (Ms : CoPset) (tid : ThreadId)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId)
    (u : LLBCVal) (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue) (hlk_pos : cfg.lkSz.bytesNat > 0) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_g gcfg.guardTy).run) @> langH T SpawnOblig NoErrPost; Ms {{ fun () => spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g }} := by
  iintro Hg
  icases (show spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      ⌜mv_g = .Tuple [.Ptr p_mtx.ptr] ∧ p_mtx.ptr.metadata = none⌝ ∗ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g from by
    unfold spinMutexGuardRel; iintro ⟨%g1, %g2, %gc, %bs, %imv, %im, %om, %id, %od, %hp, Hrest⟩
    isplitr; { ipureintro; exact ⟨hp.1, hp.2.2.2⟩ }; iexists g1, g2, gc, bs, imv, im, om, id, od; isplitr; { ipureintro; exact hp }; iexact Hrest) $$ Hg with ⟨%⟨hmv, hmeta⟩, Hg⟩
  rw [hmv, gcfg.hguard_ty]
  have hsz_pt : pc.env.computeSize gcfg.mtxPointee.layout p_mtx.ptr.metadata = .ret cfg.head.headSizeAndAlign.1 := by rw [gcfg.hmtx_pt_lay, hmeta]; rfl
  iapply (iwp_checkValueDerefLang_tuple SpawnOblig NoErrPost tid pc.env [.Ptr p_mtx.ptr] [(Size.ZERO, .Ptr (.Ref .Immutable gcfg.mtxPointee))] gcfg.guardHead
    (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) (fun () => spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])))
  iapply (iwp_checkTupleFieldsDerefLang_cons SpawnOblig NoErrPost tid pc.env (.Ptr p_mtx.ptr) [] Size.ZERO (.Ptr (.Ref .Immutable gcfg.mtxPointee)) []
    (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])))
  · refine iwp_checkValueDerefLang_ptr_inbounds_vs SpawnOblig NoErrPost tid (Ms := Ms) (E := Ms) pc.env p_mtx.ptr (.Ref .Immutable gcfg.mtxPointee) gcfg.mtxPointee cfg.head.headSizeAndAlign.1
      (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) rfl hsz_pt ?_
    iintro Hg'; icases spinMutexGuardRel_ptr_inbounds_vs cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hlk_pos $$ Hg' with ⟨%dq, Hpi, Hback⟩
    imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hback $$ Hpi'
  · exact iwp_checkTupleFieldsDerefLang_nil SpawnOblig NoErrPost tid pc.env _
  · rw [← hmv]; iexact Hg

/-- 0-step data-field (`Deref` / `DerefMut`) checkout from `spinMutexGuardRel`. -/
theorem spinMutexGuardRel_acc_data (cfg : SpinMutexLayoutCfg T pc H_T) (_dtBr : SpinMutexDtPlaceBridge cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      ∃ (inner_mv : MrValue) (dq_dt : DFrac),
        ⌜mv_g = .Tuple [.Ptr p_mtx.ptr] ∧ p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none⌝ ∗
        place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
        ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt ∗
        H_T.hiOwnVal γt x inner_mv ∗ Inv x ∗
        (∀ (x' : H_T.HiTy) (inner_mv' : MrValue),
          place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty -∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt -∗
          H_T.hiOwnVal γt x' inner_mv' -∗ Inv x' -∗ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x' mv_g) := by
  let p_dt := placeOffset p_mtx cfg.off_dt
  unfold spinMutexGuardRel
  iintro ⟨%γ_sh_lk, %γ_sh_dt, %γ_co, %bs_dt_orig, %inner_mv, %id_m, %off_m, %id_dt, %off_dt,
    %hpure, #Hinb, #Hm_m, Hlk_sh, Hgaps, Hdt_wrap_m, #Hm_dt, #Hinv_dt, Hco_dt, Hpts_dt, Hx, HInv, #Hinv, Hco_tok⟩
  ihave #Hinb_dt := (live_place_inbounds_offset p_mtx cfg.head.headSizeAndAlign.1 cfg.off_dt cfg.dtSz hfit_dt) $$ Hinb
  ihave Hlive_in := (cfg.hdt_live_pts_iff p_dt (.own 1) inner_mv).mp $$ Hpts_dt
  by_cases hz : cfg.dtSz.bytesNat = 0
  · have hzb : cfg.dtSz.bytes = 0 := by simp [Size.bytes]; exact hz
    icases live_place_pts_decode pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ Hlive_in with ⟨%bs, %hdec, Hraw_l, #Hv⟩
    ihave Hpts_in : place_pts T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ [Hraw_l]
    · unfold place_pts; iexists bs; isplitr; { ipureintro; exact hdec }; isplitl [Hraw_l]; { iapply live_place_pts_raw_to_place_pts_raw; iexact Hraw_l }; iexact Hv
    iexists inner_mv, .discard; isplitr; { ipureintro; exact ⟨hpure.1, hpure.2.2.1, hpure.2.2.2⟩ }
    isplitl [Hpts_in]; { iexact Hpts_in }
    isplitr; { unfold ptr_inbounds_alive; simp only [hzb, ↓reduceIte]; itrivial }; isplitl [Hx]; { iexact Hx }; isplitl [HInv]; { iexact HInv }
    iintro %x' %inner_mv' Hpts' _ Hx' HInv'
    icases place_pts_decode T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ Hpts' with ⟨%bs', %hdec', Hraw', #Hv'⟩
    ihave Hlive' : live_place_pts T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ [Hraw']
    · unfold live_place_pts; iexists bs'; isplitr; { ipureintro; exact hdec' }; isplitl [Hraw']
      · iunfold place_pts_raw at Hraw'; unfold live_place_pts_raw
        icases Hraw' with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, _⟩
        have hsz' : cfg.dtSz = sz' := by have h := hp.2.2.2.1; rw [cfg.hT_lay] at h; cases h; rfl
        have hbs' : bs' = [] := List.length_eq_zero_iff.mp (hp.2.2.2.2.2.2.trans (hsz' ▸ hz))
        subst hbs'; iexists id, kind, ba, asz, aal, off, sz', al'; isplitr; { ipureintro; exact hp }; isplitr; { iexact Hi }; iapply (live_slice_pts_nil id off (.own 1)).mpr; itrivial
      · iexact Hv'
    ihave Hpts_wrap := (cfg.hdt_live_pts_iff p_dt (.own 1) inner_mv').mpr $$ Hlive'
    iexists γ_sh_lk, γ_sh_dt, γ_co, bs_dt_orig, inner_mv', id_m, off_m, id_dt, off_dt
    isplitr; { ipureintro; exact hpure }; iframe Hinb Hm_m Hlk_sh Hgaps Hdt_wrap_m Hm_dt Hinv_dt Hco_dt Hpts_wrap Hx' HInv' Hinv Hco_tok
  · have hpos_dt : cfg.dtSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    icases live_place_pts_decode pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ Hlive_in with ⟨%bs, %hdec, Hraw_l, #Hv⟩
    icases (live_place_pts_raw_to_raw_and_alive pc.env p_dt (.own 1) bs H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl cfg.hT_lay hpos_dt).mp $$ Hraw_l with
      ⟨%id2, %k2, %ba2, %asz2, %aal2, %⟨hprov2, hasz2⟩, #Hi2, Hraw_pl, Hal2⟩
    irevert Hal2
    rw [qp_nat_inv_default_pos asz2.bytesNat hasz2, ← (alloc_alive_nat_pos id2 k2 asz2 (.own 1) (qp_nat_inv asz2.bytesNat hasz2) cfg.dtSz.bytesNat hpos_dt).to_eq]
    iintro Hal2
    icases ptr_inbounds_alive_of_inbounds_and_alloc_alive_nat p_dt cfg.dtSz cfg.dtSz id2 k2 ba2 asz2 aal2 (.own 1) hprov2 hpos_dt hasz2 $$ Hinb_dt Hi2 Hal2 with ⟨%dq_dt, Hpi_dt, Hpi_back⟩
    ihave Hpts_in : place_pts T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ [Hraw_pl]
    · unfold place_pts; iexists bs; isplitr; { ipureintro; exact hdec }; isplitl [Hraw_pl]; { iexact Hraw_pl }; iexact Hv
    iexists inner_mv, dq_dt; isplitr; { ipureintro; exact ⟨hpure.1, hpure.2.2.1, hpure.2.2.2⟩ }
    isplitl [Hpts_in]; { iexact Hpts_in }; isplitl [Hpi_dt]; { iexact Hpi_dt }; isplitl [Hx]; { iexact Hx }; isplitl [HInv]; { iexact HInv }
    iintro %x' %inner_mv' Hpts' Hpi' Hx' HInv'
    ihave Hal2' := Hpi_back $$ Hpi'
    irevert Hal2'
    rw [(alloc_alive_nat_pos id2 k2 asz2 (.own 1) (qp_nat_inv asz2.bytesNat hasz2) cfg.dtSz.bytesNat hpos_dt).to_eq, ← qp_nat_inv_default_pos asz2.bytesNat hasz2]
    iintro Hal2'
    icases place_pts_decode T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ Hpts' with ⟨%bs', %hdec', Hraw_pl', #Hv'⟩
    ihave Hlive' : live_place_pts T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ [Hraw_pl' Hal2']
    · unfold live_place_pts; iexists bs'; isplitr; { ipureintro; exact hdec' }; isplitl [Hraw_pl' Hal2']
      · iapply (live_place_pts_raw_to_raw_and_alive pc.env p_dt (.own 1) bs' H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl cfg.hT_lay hpos_dt).mpr
        iexists id2, k2, ba2, asz2, aal2; isplitr; { ipureintro; exact ⟨hprov2, hasz2⟩ }; isplitr; { iexact Hi2 }; iframe Hraw_pl' Hal2'
      · iexact Hv'
    ihave Hpts_wrap := (cfg.hdt_live_pts_iff p_dt (.own 1) inner_mv').mpr $$ Hlive'
    iexists γ_sh_lk, γ_sh_dt, γ_co, bs_dt_orig, inner_mv', id_m, off_m, id_dt, off_dt
    isplitr; { ipureintro; exact hpure }; iframe Hinb Hm_m Hlk_sh Hgaps Hdt_wrap_m Hm_dt Hinv_dt Hco_dt Hpts_wrap Hx' HInv' Hinv Hco_tok

namespace SpinMutexAtomicMode

def casIntTy {T : Type} [Target T] : SpinMutexAtomicMode T → IntType
  | .int intTy _ _ _ _ _ _ _ _ => intTy
  | .bool _ => boolU8Ty

theorem cas_hmax {T : Type} [Target T] (m : SpinMutexAtomicMode T) :
    ¬ m.sz > Target.maxAtomicSize T := by
  cases m with
  | int _ _ _ _ _ _ hm _ _ => exact hm
  | bool hm => exact hm

def lkConst {T : Type} [Target T] : SpinMutexAtomicMode T → Constant
  | .bool _ => .Bool false
  | .int _ _ _ _ _ _ _ _ _ => .Int 0

theorem hlay_cas {T : Type} [Target T] (m : SpinMutexAtomicMode T) :
    (Ty.Int m.casIntTy).layout? T = some (.Sized m.sz m.al) := by
  cases m with
  | int intTy s a aa hl hab hm hr0 hr1 => exact hlay_opt (.int intTy s a aa hl hab hm hr0 hr1)
  | bool _ =>
    dsimp only [casIntTy, sz, al]; unfold Ty.layout? IntType.align? boolU8Ty
    have hab1 : Align.fromBytes (Size.fromBytesConst 1).bytes = some Align.ONE := by decide
    rw [hab1]; dsimp only
    have hle : Align.ONE ≤ Target.intMaxAlign T := Nat.zero_le _
    rw [show min Align.ONE (Target.intMaxAlign T) = Align.ONE from by
      change (if Align.ONE ≤ Target.intMaxAlign T then Align.ONE else Target.intMaxAlign T) = Align.ONE
      simp [hle]]

theorem hrep0_cas {T : Type} [Target T] (m : SpinMutexAtomicMode T) :
    m.casIntTy.canRepresent 0 = true := by
  cases m with | int _ _ _ _ _ _ _ h0 _ => exact h0 | bool _ => exact (by decide : boolU8Ty.canRepresent 0 = true)

theorem hrep1_cas {T : Type} [Target T] (m : SpinMutexAtomicMode T) :
    m.casIntTy.canRepresent 1 = true := by
  cases m with | int _ _ _ _ _ _ _ _ h1 => exact h1 | bool _ => exact (by decide : boolU8Ty.canRepresent 1 = true)

theorem cas_atomicAl_isAligned_of_al {T : Type} [Target T] (m : SpinMutexAtomicMode T)
    (hle : m.atomicAl ≤ m.al) (addr : Int) (hal : m.al.isAligned addr = true) :
    m.atomicAl.isAligned addr = true :=
  Align.isAligned_of_le hle hal

end SpinMutexAtomicMode

private theorem spinMutex_lk_isAligned_of_shr (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) :
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ⊢@{IProp GF}
      ⌜mode.al.isAligned (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.addr = true⌝ ∗
        (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u := by
  unfold HiTyRel.shrHiPlace; dsimp only [spinMutexHiTyRelWithSem]
  iintro ⟨Hshr, Hspl⟩; iunfold spinMutexShrRel at Hshr; icases Hshr with ⟨%g1, %g2, %hu, #Hinv, Ho, Hpark⟩; subst hu
  ihave Hsem := (br.shrPlace_iff γt q p_mtx (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk g1 a.cid_dt g2)).mp $$ Hspl
  irevert Hsem; rw [spinMutexSemShrPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_sh, Hdt_sh, Hgaps⟩
  icases ucFieldShrPlace_extract_meta_alive cfg.lkWrapped cfg.lkTy cfg.lkInnerTy cfg.lkSz q (placeOffset p_mtx cfg.off_lk) a.cid_lk g1 $$ Hlk_sh with
    ⟨%id_l, %off_l, %k_l, %ba_l, %asz_l, %aal_l, %hp_l, #Hm_l, #Hi_l, Hal_l, Hback_l⟩
  icases place_meta_extract_facts _ cfg.lkInnerTy id_l off_l $$ Hm_l with ⟨%_, %_, %_, %_, %sz_l, %al_l, %hm_l, _⟩
  have hal_eq : mode.al = al_l := by have h1 := hm_l.2.2.2.1; rw [cfg.hlk_inner_lay] at h1; cases h1; exact hm.al_eq.symm
  have hal_addr : mode.al.isAligned (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.addr = true := by
    rw [hal_eq]; have h2 := hm_l.2.2.2.2.2
    cases hlw : cfg.lkWrapped <;> simp only [hlw, ↓reduceIte, Bool.false_eq_true, placeOffset_addr, Size.ZERO, Size.bytes] at h2 ⊢
    · exact h2
    · simpa [Int.add_zero] using h2
  ihave Hlk_sh' := Hback_l $$ Hi_l Hal_l; isplitr; { ipureintro; exact hal_addr }
  isplitl [Ho Hpark]; { unfold spinMutexShrRel; iexists g1, g2; isplitr; { ipureintro; rfl }; iframe Hinv Ho Hpark }
  iapply (br.shrPlace_iff γt q p_mtx _).mpr; rw [spinMutexSemShrPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }; iframe Hlk_sh' Hdt_sh Hgaps

/-- 0-step `SpinMutex::get_mut(&mut self)` accessor on `H_mtx.ownHiPlace`. -/
theorem spinMutex_get_mut_hiPlace_acc [hs_T : HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (γt : LLBCThreadId) (p_mtx : MrPlace) (a : SpinMutexId) (v : LLBCVal) (E : CoPset) (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v ⊢@{IProp GF}
      |={E}=> ∃ inner_mv : MrValue, live_place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
        (▷ ∃ x : H_T.HiTy, H_T.hiOwnVal γt x inner_mv ∗ Inv x) ∗
        (∀ (x' : H_T.HiTy) (inner_mv' : MrValue), live_place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty -∗
          H_T.hiOwnVal γt x' inner_mv' -∗ Inv x' ={E}=∗ ∃ v', (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v') := by
  unfold HiTyRel.ownHiPlace; dsimp only [spinMutexHiTyRelWithSem]; iintro ⟨Hown, Hpl⟩
  icases (show spinMutexOwnRel cfg Inv γt_canon γt a v ⊢@{IProp GF} ∃ bs_lk0 bs_dt0 mv_dt0 inner_mv0,
      ⌜v = mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk0 a.cid_dt bs_dt0 ∧ cfg.ucDecodes bs_dt0 mv_dt0 inner_mv0⌝ ∗
      val_valid T pc.env inner_mv0 H_T.semInterp.resolvedTy.ty ∗ spinMutexOwnRel cfg Inv γt_canon γt a v from by
    unfold spinMutexOwnRel; iintro ⟨%b0, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hv0, %hlk0, %huc0⟩, #Hinv0, Ho0, Hflk0, Hfdt0, Hfmv0, Htok0, #Hv0⟩
    iexists bs_lk, bs_dt, mv_dt, inner_mv; isplitr; { ipureintro; exact ⟨hv0, huc0⟩ }; isplitr; { iexact Hv0 }
    iexists b0, bs_lk, bs_dt, mv_dt, inner_mv; isplitr; { ipureintro; exact ⟨hv0, hlk0, huc0⟩ }; iframe Hinv0 Ho0 Hflk0 Hfdt0 Hfmv0 Htok0 Hv0) $$ Hown with ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, %⟨hv0, huc0⟩, #Hv_in0, Hown⟩
  imod (spinMutex_get_mut_acc cfg Inv γt_canon γt a v E hsub) $$ Hown with ⟨%b, %bs_lk', %bs_dt', %mv_dt', %inner_mv', %⟨hv, hlk, huc⟩, Hfdt, HxInv, Hclose_mtx⟩
  have ⟨hbs_lk_eq, hbs_dt_eq⟩ : bs_lk' = bs_lk ∧ bs_dt' = bs_dt := by
    have h2 := congrArg (extractSpinMutexOwn? cfg.lkWrapped cfg.dtWrapped) (hv.symm.trans hv0); rw [extractSpinMutexOwn?_mk, extractSpinMutexOwn?_mk] at h2; cases h2; exact ⟨rfl, rfl⟩
  subst bs_lk'; subst bs_dt'; have hmv_eq : mv_dt' = mv_dt := by have h1 := huc.2.1; rw [huc0.2.1] at h1; cases h1; rfl
  subst mv_dt'; have hinner_eq : inner_mv' = inner_mv := by have h1 := huc.2.2; rw [huc0.2.2] at h1; cases h1; rfl
  subst inner_mv'; have hmw : mv_dt = cfg.dtWrapMv inner_mv := cfg.hdt_unwrap_wrap mv_dt inner_mv huc.2.2
  ihave Hsem := (br.ownPlace_iff γt p_mtx _).mp $$ Hpl; irevert Hsem; rw [hv, spinMutexSemOwnPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_own, Hdt_own, Hgaps⟩
  icases (ucFieldOwnPlace_iff_raw cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p_mtx cfg.off_dt) a.cid_dt bs_dt).mp $$ Hdt_own with ⟨%hlen_dt, Hraw_dt, Hda, Hdp⟩
  ihave #Hv_dt := (cfg.hdt_val_valid_iff inner_mv).mpr $$ Hv_in0
  ihave Hpts_dt_wrap := live_place_pts_of_decode (GF := GF) pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv) bs_dt cfg.dtTy (by rw [← hmw]; exact huc.2.1) $$ Hraw_dt Hv_dt
  ihave Hpts_in : live_place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ [Hpts_dt_wrap]
  · iapply (cfg.hdt_live_pts_iff (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv).mp; rw [← hmw]; iexact Hpts_dt_wrap
  imodintro; iexists inner_mv; isplitl [Hpts_in]; { iexact Hpts_in }
  isplitl [HxInv]; { inext; icases HxInv with ⟨%x, Hx_c, HInv⟩; iexists x; isplitl [Hx_c]; { iapply (hs_T.hiOwnVal_iff γt_canon γt x inner_mv).mp; iexact Hx_c }; iexact HInv }
  iintro %x' %inner_mv' Hpts_in' Hx' HInv'
  ihave Hpts_wrap' := (cfg.hdt_live_pts_iff (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv').mpr $$ Hpts_in'
  icases live_place_pts_decode pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv') cfg.dtTy $$ Hpts_wrap' with ⟨%bs_dt', %hdec', Hraw_dt', #Hv_dt'⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) bs_dt' cfg.dtTy $$ Hraw_dt' with ⟨%sz', %al', %hlay', Hraw_dt'⟩
  have hsz' : cfg.dtSz = sz' := by have h1 := hlay'.1; rw [cfg.hdt_lay] at h1; cases h1; rfl
  have hlen_dt' : bs_dt'.length = cfg.dtSz.bytesNat := hsz' ▸ hlay'.2.2.2.2
  have huc' : cfg.ucDecodes bs_dt' (cfg.dtWrapMv inner_mv') inner_mv' := cfg.ucDecodes_of_wrap hlen_dt' hdec'
  icases (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p_mtx cfg.off_lk) a.cid_lk bs_lk).mp $$ Hlk_own with ⟨%hlen_lk, Hraw_lk, Hla, Hlp⟩
  imod (pcellAuth_frag_update (some bs_dt')) $$ Hda Hfdt with ⟨Hda', Hfdt'⟩; ihave #Hv_in' := (cfg.hdt_val_valid_iff inner_mv').mp $$ Hv_dt'
  ihave Hx_c' := (hs_T.hiOwnVal_iff γt γt_canon x' inner_mv').mp $$ Hx'; ihave Hclose_step := Hclose_mtx $$ %bs_dt' %(cfg.dtWrapMv inner_mv') %inner_mv' %x' [] Hla Hfdt' Hv_in' Hx_c' HInv'; · ipureintro; exact huc'
  imod Hclose_step with ⟨Hla', Hown'⟩; imodintro; iexists (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt')
  isplitl [Hown']; { iexact Hown' }; iapply (br.ownPlace_iff γt p_mtx _).mpr; rw [spinMutexSemOwnPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }
  isplitl [Hraw_lk Hla' Hlp]; { iapply (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p_mtx cfg.off_lk) a.cid_lk bs_lk).mpr; isplitr; { ipureintro; exact hlen_lk }; iframe Hraw_lk Hla' Hlp }
  isplitl [Hraw_dt' Hda' Hdp]; { iapply (ucFieldOwnPlace_iff_raw cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p_mtx cfg.off_dt) a.cid_dt bs_dt').mpr; isplitr; { ipureintro; exact hlen_dt' }; iframe Hraw_dt' Hda' Hdp }; iexact Hgaps

section SpinMutexIntoInnerLocal
local instance : Inhabited MrValue := ⟨.Bool false⟩
local instance : Inhabited Qp := ⟨1⟩

/-- Cancelling `into_inner` elimination on `H_mtx.hiOwnVal`. -/
theorem spinMutex_into_inner_hiOwnVal_elim [hs_T : HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (γt : LLBCThreadId) (a : SpinMutexId) (mv : MrValue) (E : CoPset) (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a mv ⊢@{IProp GF}
      |={E}=> ∃ (b : Bool) (mv_dt inner_mv : MrValue), ⌜mv = .Tuple [cfg.lkValOfBool b, mv_dt] ∧ mv_dt = cfg.dtWrapMv inner_mv⌝ ∗ (▷ ∃ x : H_T.HiTy, H_T.hiOwnVal γt x inner_mv ∗ Inv x) := by
  dsimp only [spinMutexHiTyRelWithSem]; unfold spinMutexHiOwnVal
  iintro ⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, %⟨hmv, _, huc⟩, #Hinv, Ho, _, Hflk, _, _, _, _, Hfmv, Htok⟩
  imod (CancelableInvariant.acc_strong E (spinMutexN a.cid_lk) a.γ_mtx 1 (spinMutexInv cfg Inv γt_canon a) hsub) $$ Hinv Ho with ⟨HP, Ho, Hclose⟩
  have hrest_ex : (▷ spinMutexInv cfg Inv γt_canon a) -∗ pcellFrag a.cid_lk (some bs_lk) -∗ pcellFrag a.γ_mv (some ((if b then .Init 1 none else .Uninit) :: bs_dt)) -∗
      |={E \ ↑(spinMutexN a.cid_lk)}=> (▷ ∃ x : H_T.HiTy, (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) := by
    iintro HP Hflk Hfmv; iunfold spinMutexInv at HP; icases HP with (HP1 | HP2 | HP3 | HP4 | HP5)
    · icases HP1 with ⟨%b', %bs_dt', %mv_dt', %inner_mv', %x', >%huc', _, _, _, >Hauth_mv, _, Hrest⟩
      icases pcellAuth_frag_agree $$ Hauth_mv Hfmv with %hmeq; injection hmeq with hm1; injection hm1 with _ hbs_eq; subst bs_dt'
      have hmv_eq : mv_dt' = mv_dt := by have h1 := huc'.2.1; rw [huc.2.1] at h1; cases h1; rfl
      subst mv_dt'; have hin_eq : inner_mv' = inner_mv := by have h1 := huc'.2.2; rw [huc.2.2] at h1; cases h1; rfl
      subst inner_mv'; imodintro; inext; iexists x'; iexact Hrest
    · icases HP2 with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, >Hflk_bad, -⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
    · icases HP3 with ⟨%_, %_, %_, %_, %_, -, -, -, -, >Hflk_bad, -⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
    · icases HP4 with ⟨%_, %_, %_, %_, -, -, -, -, -, >Hflk_bad⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
    · icases HP5 with ⟨%_, -, >Hflk_bad⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
  imod hrest_ex $$ HP Hflk Hfmv with Hrest; imod Hclose $$ %(E \ ↑(spinMutexN a.cid_lk)) [Ho] with -; · iright; iexact Ho
  rw [LawfulSet.subset_union_diff hsub]; imodintro; iexists b, mv_dt, inner_mv; isplitr; { ipureintro; exact ⟨hmv, cfg.hdt_unwrap_wrap mv_dt inner_mv huc.2.2⟩ }
  inext; icases Hrest with ⟨%x, Hwand, HInv⟩; ihave Hx_c := Hwand $$ Htok; ihave Hx := (hs_T.hiOwnVal_iff γt_canon γt x inner_mv).mp $$ Hx_c; iexists x; iframe Hx HInv

end SpinMutexIntoInnerLocal
end SpinMutexOpsAlgebra

/-! ## Section 3: `NaPool` Combinators, Shared CFG Helpers, `SpinMutex::new`, & `StaticGlobals` -/
section SpinMutexCFGAndNew

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

/-! ### `NaPool γt (↑unsyncN)`-Absorbing `LFnSpec` & `SpinMutexMagicSub` Combinators -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem spinMutexNaPoolCombine (γt : LLBCThreadId) (F : CoPset) :
    NaPool γt (↑unsyncN) ∗ NaPool γt F ⊢@{IProp GF} ⌜(↑unsyncN : CoPset) ⊆ (↑unsyncN ∪ F) ∧ F ## (↑unsyncN : CoPset)⌝ ∗ NaPool γt (↑unsyncN ∪ F) := by
  iintro ⟨Hu, HF⟩; icases NaPool_disjoint $$ Hu HF with %hdisj; isplitr; { ipureintro; refine ⟨fun _ hx => LawfulSet.mem_union.mpr (Or.inl hx), LawfulSet.disjoint_symm hdisj⟩ }
  iapply (NaPool_union hdisj).mpr; iframe Hu HF

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem spinMutexNaPoolSplit (γt : LLBCThreadId) (F : CoPset) (hdisj : F ## (↑unsyncN : CoPset)) :
    NaPool γt (↑unsyncN ∪ F) ⊢@{IProp GF} NaPool γt (↑unsyncN) ∗ NaPool γt F := (NaPool_union (LawfulSet.disjoint_symm hdisj)).mp

/-- Construct an `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`. -/
noncomputable def spinMutexUnsyncSpec (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF) : LFnSpec GF where
  Pre := fun γt args => iprop(Pre γt args ∗ NaPool γt (↑unsyncN))
  Post := fun γt rv => iprop(Post γt rv ∗ NaPool γt (↑unsyncN))

theorem lfn_wp_spinMutex_pool_sub (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF)
    (h : ∀ (γt : LLBCThreadId) (F_all : CoPset), (↑unsyncN : CoPset) ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost func (fun args => iprop(Pre γt args ∗ NaPool γt F_all)) (fun rv => iprop(Post γt rv ∗ NaPool γt F_all))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexUnsyncSpec Pre Post) := by
  unfold lfn_wp live_fn_wp; dsimp only [spinMutexUnsyncSpec]
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨Hpre, Hu⟩, HF⟩ Hret Hargs Hdst Hcont
  icases spinMutexNaPoolCombine γt F $$ [Hu HF] with ⟨%⟨hsub, hdisj⟩, HpoolU⟩; · iframe Hu HF
  ihave #Hlive := h γt (↑unsyncN ∪ F) hsub; irevert Hlive; unfold live_fn_spec live_fn_wp; iintro #Hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre HpoolU] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; { iexact Hpre }; iexact HpoolU
  · iintro %rv %cth %hjmp ⟨Hpost, HpoolU'⟩ Hpts; icases spinMutexNaPoolSplit γt F hdisj $$ HpoolU' with ⟨Hu', HF'⟩
    iapply Hcont $$ [] [Hpost Hu' HF'] Hpts; { ipureintro; exact hjmp }; isplitl [Hpost Hu']; { isplitl [Hpost]; { iexact Hpost }; iexact Hu' }; iexact HF'

theorem lfn_wp_spinMutex_frame_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function) (spec₁ spec₂ : LFnSpec GF) (R : LLBCThreadId → IProp GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args ∗ R γt)
    (hPost : ∀ γt rv, spec₁.Post γt rv ∗ R γt ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_wp pc TermPost func spec₁ ⊢@{IProp GF} lfn_wp pc TermPost func spec₂ := by
  unfold lfn_wp live_fn_wp; iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre2, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (hPre γt args) $$ Hpre2 with ⟨Hpre1, HR⟩; imodintro
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre1 Hpool] Hret Hargs Hdst [HR Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre1]; { iexact Hpre1 }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hp1, Hpool'⟩ Hpts; iapply threadWP_fupd; imod (hPost γt rv) $$ [Hp1 HR] with Hp2; { iframe Hp1 HR }
    imodintro; iapply Hcont $$ [] [Hp2 Hpool'] Hpts; { ipureintro; exact hjmp }; isplitl [Hp2]; { iexact Hp2 }; iexact Hpool'

theorem lfn_wp_spinMutex_coupled_post (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post PostWp : LLBCThreadId → MrValue → IProp GF)
    (hLift : ∀ γt rv, Post γt rv ⊢@{IProp GF} |={⊤}=> PostWp γt rv) :
    lfn_wp pc TermPost func (spinMutexUnsyncSpec Pre Post) ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexUnsyncSpec Pre PostWp) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => iprop(emp)) ?_ ?_
  · intro γt args; dsimp only [spinMutexUnsyncSpec]; iintro ⟨Hp, Hpool⟩; imodintro; isplitl [Hp Hpool]; { isplitl [Hp]; { iexact Hp }; iexact Hpool }; itrivial
  · intro γt rv; dsimp only [spinMutexUnsyncSpec]; iintro ⟨⟨Hp, Hpool⟩, _⟩; imod (hLift γt rv) $$ Hp with Hpw; imodintro; isplitl [Hpw]; { iexact Hpw }; iexact Hpool

/-! ### Atomic CAS & Store-False `LCfgWP` Steppers for Shared `&SpinMutex<T>` -/

private theorem sm_cas_args_int_place (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg) (hle_atom : mode.atomicAl ≤ mode.al)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (ptrTy : Ty) (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none)
    (hwf_ret : (Ty.Int mode.casIntTy).Wf T pc.env.prog) (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicCompareExchange arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF} let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up };
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr (fun ret_place dst_ty => iprop(⌜dst_ty = .Int mode.casIntTy⌝ ∗
        live_place_pts_uninit T pc.env ret_place (.own 1) (.Int mode.casIntTy) ∗
        LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments (fun evalArgs => iprop(
          ⌜evalArgs = [(.Ptr ((placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.widen none), ptrTy), (.Int 0, .Int mode.casIntTy), (.Int 1, .Int mode.casIntTy)]⌝ ∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
          (∀ locked_now : Bool, (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗ (if !locked_now then spinMutexGuardTok a else emp) -∗
            live_place_pts T pc.env ret_place (.own 1) (.Int (if locked_now then 1 else 0)) (.Int mode.casIntTy) -∗
            LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))) :
    ▷ P ⊢@{IProp GF} LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }; let p_lk := placeOffset p_mtx cfg.off_lk
  have hp_lk_eq : ({ ptr := p_lk.ptr.thin_pointer.widen none, aligned := true } : MrPlace) = p_lk := by cases p_mtx with | mk pr ab => cases pr with | mk tp md => dsimp only at hmeta_m hal_m; subst hmeta_m hal_m; simp [p_lk, placeOffset, ThinPointer.widen]
  have hsub_sync : (↑syncN : CoPset) ⊆ ⊤ := inv_coPset_sub_top_sg syncN
  have hv_cas : ∀ b : Bool, ⊢@{IProp GF} val_valid T pc.env (.Int (if b then 1 else 0)) (.Int mode.casIntTy) := fun b => by
    unfold val_valid; ipureintro; cases b with | false => exact mode.hrep0_cas | true => exact mode.hrep1_cas
  refine lcfg_intrinsic_step hwide κ γt γf TermPost tid exits callers fr up blk .AtomicCompareExchange arguments ret_expr nb hblk heq hterm P ?_
  iintro HP; ihave Hpl := hstep $$ HP; iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %dst_ty ⟨%hdst, Hun, Hargs⟩; subst hdst; iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun] Hargs
  iintro %evalArgs ⟨%heargs, Hshr, Hcont⟩; subst heargs; icases spinMutex_lk_isAligned_of_shr cfg mode hm Inv γt_canon mtxSem br γt q p_mtx a u $$ Hshr with ⟨%hal_mode, Hshr⟩
  have hal_atom : mode.atomicAl.isAligned p_lk.ptr.thin_pointer.addr = true := mode.cas_atomicAl_isAligned_of_al hle_atom _ hal_mode
  ihave Hw : WPi (embedLangStep tid (self.evalIntrinsicLang pc.env .AtomicCompareExchange [(.Ptr (p_lk.ptr.thin_pointer.widen none), ptrTy), (.Int 0, .Int mode.casIntTy), (.Int 1, .Int mode.casIntTy)] (.Int mode.casIntTy)).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun res => iprop(∃ locked_now : Bool, (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ (if !locked_now then spinMutexGuardTok a else emp) ∗ ⌜res = (.Int (if locked_now then 1 else 0), self)⌝) }} $$ [Hshr]
  · cases hmode : mode with
    | int intTy sz al atomicAl hlay hab hmax hrep0 hrep1 =>
      dsimp only [SpinMutexAtomicMode.casIntTy] at *; rw [hmode] at hal_atom hm
      iapply (iwp_evalIntrinsic_atomicCompareExchange_place (threadWP pc.env TermPost) NoErrPost tid self pc.env p_lk.ptr.thin_pointer ptrTy intTy 0 1 sz al atomicAl hlay hab hmax hal_atom hrep1)
      iexists (⊤ \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk))); imod (spinMutex_try_acquire_place_acc cfg (.int intTy sz al atomicAl hlay hab hmax hrep0 hrep1) hm Inv γt_canon mtxSem br γt q p_mtx a u ⊤ hsub_sync) $$ Hshr with ⟨%locked_now, Hpts_lk, Hclose_lk⟩
      imodintro; iexists (.own 1), (if locked_now then 1 else 0); isplitr; { ipureintro; exact fun _ => rfl }
      isplitl [Hpts_lk]; { dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [hp_lk_eq]; cases locked_now <;> iexact Hpts_lk }
      iintro Hpts_lk'; have hpts_eq : (if (0 : Int) = (if locked_now = true then 1 else 0) then (1 : Int) else if locked_now = true then 1 else 0) = (if true then 1 else 0) := by cases locked_now <;> decide
      irevert Hpts_lk'; rw [hp_lk_eq, hpts_eq]; iintro Hpts_lk'; dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]
      ihave Hcs := Hclose_lk $$ %true [] Hpts_lk'; · ipureintro; exact fun _ => rfl
      imod Hcs with ⟨Hshr', Hgtok⟩; imodintro; iexists locked_now; simp only [Bool.and_true]; isplitl [Hshr']; { iexact Hshr' }; isplitl [Hgtok]; { iexact Hgtok }; itrivial
    | bool hmax =>
      dsimp only [SpinMutexAtomicMode.casIntTy] at *; rw [hmode] at hm
      have hw_bool := iwp_evalIntrinsic_atomicCompareExchange_u8_bool_place (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) self pc.env p_lk.ptr.thin_pointer ptrTy false true hmax
      simp only [Bool.false_eq_true, ↓reduceIte] at hw_bool; iapply hw_bool; iexists (⊤ \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk)))
      imod (spinMutex_try_acquire_place_acc cfg (.bool hmax) hm Inv γt_canon mtxSem br γt q p_mtx a u ⊤ hsub_sync) $$ Hshr with ⟨%locked_now, Hpts_lk, Hclose_lk⟩
      imodintro; iexists (.own 1), locked_now; isplitr; { ipureintro; exact fun _ => rfl }
      isplitl [Hpts_lk]; { dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [hp_lk_eq]; iexact Hpts_lk }
      iintro Hpts_lk'; have hbool_next : (if false = locked_now then true else locked_now) = true := by cases locked_now <;> rfl
      irevert Hpts_lk'; rw [hp_lk_eq, hbool_next]; iintro Hpts_lk'; dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]
      ihave Hcs := Hclose_lk $$ %true [] Hpts_lk'; · ipureintro; exact fun _ => rfl
      imod Hcs with ⟨Hshr', Hgtok⟩; imodintro; iexists locked_now; simp only [Bool.and_true]; isplitl [Hshr']; { iexact Hshr' }; isplitl [Hgtok]; { iexact Hgtok }; itrivial
  iapply wpi_wand $$ Hw; iintro %res ⟨%locked_now, Hshr', Hgtok, %heq_res⟩; subst heq_res; iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; { ipureintro; exact ⟨hwf_ret, rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up nb⟩ }; isplitr; { iapply hv_cas }; isplitl [Hun]; { iexact Hun }
  iintro Hret_live
  ihave Hc := Hcont $$ %locked_now Hshr' [Hgtok] Hret_live
  · cases locked_now <;> iexact Hgtok
  iexact Hc

theorem sm_store_false_step (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg) (hle_atom : mode.atomicAl ≤ mode.al)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (ptrTy : Ty) (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Intrinsic .AtomicStore arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF} let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up };
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr (fun ret_place dst_ty => iprop(⌜dst_ty = MiniRust.unitTy⌝ ∗
        live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
        LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments (fun evalArgs => iprop(
          ⌜evalArgs = [(.Ptr ((placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.widen none), ptrTy), (mode.valOfBool false, mode.innerTy)]⌝ ∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ spinMutexGuardTok a ∗
          ((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗ live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
            LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))) :
    ▷ P ⊢@{IProp GF} LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }; let p_lk := placeOffset p_mtx cfg.off_lk
  have hp_lk_eq : ({ ptr := p_lk.ptr.thin_pointer.widen none, aligned := true } : MrPlace) = p_lk := by cases p_mtx with | mk pr ab => cases pr with | mk tp md => dsimp only at hmeta_m hal_m; subst hmeta_m hal_m; simp [p_lk, placeOffset, ThinPointer.widen]
  have hsub_sync : (↑syncN : CoPset) ⊆ ⊤ := inv_coPset_sub_top_sg syncN
  refine lcfg_intrinsic_step hwide κ γt γf TermPost tid exits callers fr up blk .AtomicStore arguments ret_expr nb hblk heq hterm P ?_
  iintro HP; ihave Hpl := hstep $$ HP; iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %dst_ty ⟨%hdst, Hun, Hargs⟩; subst hdst; iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun] Hargs
  iintro %evalArgs ⟨%heargs, Hshr, Hgtok, Hcont⟩; subst heargs; icases spinMutex_lk_isAligned_of_shr cfg mode hm Inv γt_canon mtxSem br γt q p_mtx a u $$ Hshr with ⟨%hal_mode, Hshr⟩
  have hal_atom : mode.atomicAl.isAligned p_lk.ptr.thin_pointer.addr = true := mode.cas_atomicAl_isAligned_of_al hle_atom _ hal_mode
  ihave Hw : WPi (embedLangStep tid (self.evalIntrinsicLang pc.env .AtomicStore [(.Ptr (p_lk.ptr.thin_pointer.widen none), ptrTy), (mode.valOfBool false, mode.innerTy)] MiniRust.unitTy).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun res => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ ⌜res = (unitValue, self)⌝) }} $$ [Hshr Hgtok]
  · cases hmode : mode with
    | int intTy sz al atomicAl hlay hab hmax hrep0 hrep1 =>
      rw [hmode] at hal_atom hm; simp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy, Bool.false_eq_true, ↓reduceIte] at *
      iapply (iwp_evalIntrinsic_atomicStore_int_place (threadWP pc.env TermPost) NoErrPost tid self pc.env p_lk.ptr.thin_pointer ptrTy 0 intTy sz al atomicAl hlay hab hmax hal_atom hrep0)
      iexists (⊤ \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk))); imod (spinMutex_release_place_acc cfg (.int intTy sz al atomicAl hlay hab hmax hrep0 hrep1) hm Inv γt_canon mtxSem br γt q p_mtx a u ⊤ hsub_sync) $$ [Hshr Hgtok] with ⟨Hpts_lk, Hclose_lk⟩; · iframe Hshr Hgtok
      imodintro; iexists (.Int 1); isplitl [Hpts_lk]; { dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; simp only [↓reduceIte]; rw [hp_lk_eq]; iexact Hpts_lk }
      iintro Hpts_lk'; irevert Hpts_lk'; rw [hp_lk_eq]; iintro Hpts_lk'; dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; simp only [Bool.false_eq_true, ↓reduceIte]
      ihave Hcs := Hclose_lk $$ Hpts_lk'; imod Hcs with Hshr'; imodintro; isplitl [Hshr']; { iexact Hshr' }; itrivial
    | bool hmax =>
      rw [hmode] at hm; dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy] at *
      iapply (iwp_evalIntrinsic_atomicStore_bool_place (threadWP pc.env TermPost) NoErrPost tid self pc.env p_lk.ptr.thin_pointer ptrTy false hmax)
      iexists (⊤ \ (↑(spinMutexN a.cid_lk) ∪ ↑(pcellN .@ a.cid_lk))); imod (spinMutex_release_place_acc cfg (.bool hmax) hm Inv γt_canon mtxSem br γt q p_mtx a u ⊤ hsub_sync) $$ [Hshr Hgtok] with ⟨Hpts_lk, Hclose_lk⟩; · iframe Hshr Hgtok
      imodintro; iexists (.Bool true); isplitl [Hpts_lk]; { dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [hp_lk_eq]; iexact Hpts_lk }
      iintro Hpts_lk'; irevert Hpts_lk'; rw [hp_lk_eq]; iintro Hpts_lk'; dsimp only [SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]
      ihave Hcs := Hclose_lk $$ Hpts_lk'; imod Hcs with Hshr'; imodintro; isplitl [Hshr']; { iexact Hshr' }; itrivial
  iapply wpi_wand $$ Hw; iintro %res ⟨Hshr', %heq_res⟩; rcases res with ⟨rv, th3⟩; rcases Prod.mk.inj heq_res with ⟨rfl, rfl⟩; dsimp only at *
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; { ipureintro; exact ⟨hwf_unit, rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up nb⟩ }
  isplitr; { unfold MiniRust.unitTy unitValue val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }; isplitl [Hun]; { iexact Hun }; iintro Hret_live; iapply Hcont $$ Hshr' Hret_live

/-! ### Shared `LCfgWP` Steppers & Entry/Return Helpers -/

theorem sm_lcfg_validate (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (fnEntry : Bool) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local loc) fnEntry))
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang v ty)) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗ D -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP; iintro ⟨Hp, HD, Hk⟩ Hfr Hpo; iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid _ callers fr up blk loc fnEntry ty ptr v D hblk hne hstmt hfty hloc hwf hd)
  inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp' HD'; ihave Hk' := Hk $$ Hp' HD'; iapply Hk' $$ Hfr Hpo

theorem sm_lcfg_opt_validate (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind) (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p) (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang v ty)) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ _u, D }}) :
    (live_place_pts T pc.env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T pc.env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩; cases retag
  · have hfr : ({ fr with next_stmt := pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    rw [hfr]; iapply Hk $$ Hp HD
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = .ret (Statement.Validate (PlaceExpr.Local loc) false) := by rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (sm_lcfg_validate hwide κ γt γf TermPost tid exits callers fr up _ loc false ty p v D hblk hne hidx hfloc hloc hwf hd)
    inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp' HD'; rw [← hn]; iapply Hk $$ Hp' HD'

theorem sm_lcfg_storageLive {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc)) (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hnone : fr.locals.get loc = none)
    (hsz : Target.validSize T sz = true) (hsorted : specMapSorted fr.locals) :
    ▷ (∀ (id : AllocId) (addr : Address), let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }; let locs' := fr.locals.insertOnly loc ptr;
        iprop(⌜0 < addr ∧ al.isAligned addr = true ∧ SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧ specMapSorted locs' ∧ locs'.entries.Perm ((loc, ptr) :: fr.locals.entries)⌝ -∗ stackSlotTok T id .Stack addr sz al -∗
        live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP; iintro Hk Hfr Hpo; iapply (live_wp_storageLive_fresh pc.env TermPost tid _ callers fr up blk loc ty sz al hblk hne hstmt hfty hlay hnone hsz)
  inext; iintro %id %addr %hp Htok Hun; iapply Hk $$ %id %addr [] Htok Hun Hfr Hpo; ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2, specMapSorted_insertOnly _ loc _ hsorted, LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr.locals loc _ hnone⟩

theorem sm_lcfg_storageDead {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hsorted : specMapSorted fr.locals) (hget : fr.locals.get loc = some ptr) (hprov : ptr.provenance = some (id, ())) :
    ▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        (∀ locs', ⌜specMapSorted locs' ∧ fr.locals.entries.Perm ((loc, ptr) :: locs'.entries)⌝ -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨locs', hrem, hsorted', _, _⟩ := specMap_remove_of_sorted_get_some fr.locals loc ptr hsorted hget
  have hperm := specMap_perm_remove_of_sorted_get_some fr.locals loc ptr hsorted hget; rw [show (fr.locals.remove loc).2 = locs' from by rw [hrem]] at hperm
  unfold LCfgWP; iintro ⟨Htok, Hpt, Hk⟩ Hfr Hpo; iapply (live_wp_storageDead pc.env TermPost tid _ callers fr up blk loc ty sz al ptr locs' id v hblk hne hstmt hfty hlay hrem hprov)
  inext; isplitl [Htok]; { iexact Htok }; isplitl [Hpt]; { iexact Hpt }; iapply Hk $$ %locs' [] Hfr Hpo; ipureintro; exact ⟨hsorted', hperm⟩

theorem sm_lcfg_storageDead_uninit {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align) (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hsorted : specMapSorted fr.locals) (hget : fr.locals.get loc = some ptr) (hprov : ptr.provenance = some (id, ())) :
    ▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (∀ locs', ⌜specMapSorted locs' ∧ fr.locals.entries.Perm ((loc, ptr) :: locs'.entries)⌝ -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨locs', hrem, hsorted', _, _⟩ := specMap_remove_of_sorted_get_some fr.locals loc ptr hsorted hget
  have hperm := specMap_perm_remove_of_sorted_get_some fr.locals loc ptr hsorted hget; rw [show (fr.locals.remove loc).2 = locs' from by rw [hrem]] at hperm
  unfold LCfgWP; iintro ⟨Htok, Hun, Hk⟩ Hfr Hpo; iapply (live_wp_storageDead_uninit pc.env TermPost tid _ callers fr up blk loc ty sz al ptr locs' id hblk hne hstmt hfty hlay hrem hprov)
  inext; isplitl [Htok]; { iexact Htok }; isplitl [Hun]; { iexact Hun }; iapply Hk $$ %locs' [] Hfr Hpo; ipureintro; exact ⟨hsorted', hperm⟩

theorem sm_lcfg_assign_load_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (ty : Ty) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Local src))))
    (hfdst : fr.func.locals.get dst = some ty) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some ty) (hsrc : fr.locals.get src = some src_ptr) (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang v ty)) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ty ∗ live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v ty -∗ live_place_pts_uninit T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) ty -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP; iintro ⟨Hdst, Hsrc, HD, Hk⟩ Hfr Hpo; iapply (live_wp_assign_load_local_ptr_uninit hwide pc.env TermPost tid _ callers fr up blk dst src ty dst_ptr src_ptr (.own 1) v D hblk hne hstmt hfdst hdst hfsrc hsrc hwf hd)
  inext; isplitl [Hdst]; { iexact Hdst }; isplitl [Hsrc]; { iexact Hsrc }; isplitl [HD]; { iexact HD }
  iintro Hdst' Hsrc' HD'; ihave HsrcU := live_place_pts_to_uninit pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) v ty $$ Hsrc'; ihave Hk' := Hk $$ Hdst' HsrcU HD'; iapply Hk' $$ Hfr Hpo

theorem sm_lcfg_switch_int {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (scrut : LocalName) (it : IntType) (scrut_ptr : ThinPointer (BasicProvenance Unit)) (cases : SpecMap Int BbName) (defaultBb : BbName) (c : Int) (R : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Switch (.Load (.Local scrut)) cases defaultBb)
    (hfty : fr.func.locals.get scrut = some (.Int it)) (hloc : fr.locals.get scrut = some scrut_ptr) (hwf : (Ty.Int it).Wf T pc.env.prog) :
    ▷ (live_place_pts T pc.env { ptr := scrut_ptr.widen none, aligned := true } (.own 1) (.Int c) (.Int it) ∗ R ∗
      (live_place_pts T pc.env { ptr := scrut_ptr.widen none, aligned := true } (.own 1) (.Int c) (.Int it) -∗ R -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock ((cases.get c).getD defaultBb)], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP; iintro ⟨Hs, HR, Hk⟩ Hfr Hpo; iapply (live_wp_switch_int pc.env TermPost tid _ callers fr up blk scrut it scrut_ptr cases defaultBb (.own 1) c R hblk heq hterm hfty hloc hwf)
  inext; isplitl [Hs]; { iexact Hs }; isplitl [HR]; { iexact HR }; iintro Hs' HR'; ihave Hk' := Hk $$ Hs' HR'; iapply Hk' $$ Hfr Hpo

theorem sm_enter_1arg (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align)
    (inVal : MrValue) (spec : LFnSpec GF) (Extra : LLBCThreadId → IProp GF) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (Hpre_link : ∀ γt args, spec.Pre γt args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra γt)
    (Henter : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (id_ret id0 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) → specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] →
      let callee_fr : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      (Extra γt ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗ live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP pc.env TermPost tid caller_th')) ⊢@{IProp GF}
        LCfgWP (InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)) γt γf TermPost tid F (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  refine lfn_wp_of_LCfgWP (InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)) TermPost func spec ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro ⟨%hst, %hret_ty, %hfn, %hspa, %hnb, %hns, %hex, %hperm, %_, %hlen2, %hsorted⟩ Hpre Hret_fr Hargs_fr HdstU Hcont
  subst st hfn; rw [hret, hfret] at hret_ty; cases hret_ty; icases (Hpre_link γt args) $$ Hpre with ⟨%ha_eq, Hext⟩; subst ha_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩; · cases hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    have hfr_eq : callee_fr = ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩ := by cases callee_fr; dsimp only at hspa hnb hns hex ⊢; rw [hspa, hnb, hstart, hns, hex]
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc], hfr_eq]
    iapply (Henter γt γf F tid callers caller_fr nb ub caller_ret_ptr up callee_fr.locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted (by simpa [hret, hargs] using hperm)); iframe Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp at hlen2

theorem sm_return_live (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty) (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest)) (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al)) (hwf : callee_ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗ stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗ live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T pc.env fr.func) rest ∗ live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗ NaPool γt F -∗ live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗ threadWP pc.env TermPost tid { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hloc := specMap_get_of_perm_sorted hsorted hperm (List.mem_cons_self ..); obtain ⟨pref, suff, hentries⟩ := List.append_of_mem (hperm.mem_iff.mpr (List.mem_cons_self ..))
  have hperm_rest : List.Perm rest (pref ++ suff) := ((hperm.symm.trans (by rw [hentries])).trans List.perm_middle).cons_inv
  rw [show (callers ++ [caller_fr]) ++ [fr] = callers ++ [caller_fr, fr] by simp [List.append_assoc]]
  iintro ⟨HD, Htok, Hpts, Hrest, Hdst, Hcont⟩
  iapply (lcfg_return_live hwide κ γt γf TermPost tid exits caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitl [HD]; { iexact HD }; isplitl [Htok]; { iexists ret_id, ret_sz, ret_al; isplitr; { ipureintro; exact ⟨hprov, hlay⟩ }; iexact Htok }
  isplitl [Hpts]; { iexact Hpts }; isplitl [Hrest]; { iapply (listSep_perm (live_local_slot_res T pc.env fr.func) hperm_rest).mp; iexact Hrest }; isplitl [Hdst]; { iexact Hdst }; iexact Hcont

theorem sm_lplace_local {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (F : CoPset) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Local loc)
      (fun p t => iprop(⌜p = { ptr := ptr.widen none, aligned := true } ∧ t = ty⌝)) := by
  unfold LPlaceWP; iintro Hf Hp
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env loc fr ty ptr (Thread.curFrame_append_singleton ..) hfloc hloc $$ []; · itrivial
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; isplitr; { ipureintro; rfl }; iframe Hf Hp; ipureintro; exact ⟨rfl, rfl⟩

theorem sm_lcfg_assign_tuple1_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (inTy tupTy : Ty) (headLay : TupleHeadLayout)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF) (htup : tupTy = .Tuple [(Size.ZERO, inTy)] headLay none)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local src)] tupTy)))
    (hfdst : fr.func.locals.get dst = some tupTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some inTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : tupTy.Wf T pc.env.prog) (hwf_src : inTy.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v inTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) tupTy ∗ live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) v inTy ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) tupTy -∗ live_place_pts_uninit T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) inTy -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst htup
  let P_ass : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [(Size.ZERO, inTy)] headLay none) ∗
    live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) v inTy ∗ D ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) (.Tuple [(Size.ZERO, inTy)] headLay none) -∗
      live_place_pts_uninit T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) inTy -∗ D -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Tuple [.Load (.Local src)] (.Tuple [(Size.ZERO, inTy)] headLay none)) P_ass hblk hne hstmt ?_)
  · iintro ⟨Hdst, Hsrc, HD, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr _ dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_tuple (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env [.Load (.Local src)] (.Tuple [(Size.ZERO, inTy)] headLay none) _ P_ass)
    · iapply (iwp_evalValueList_cons (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local src)) [])
      iintro ⟨Hdst, Hsrc, HD, Hk, Hfr, Hpo⟩
      ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr src inTy src_ptr (.own 1) v D (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_src hd $$ [Hsrc HD]; · iframe Hsrc HD
      iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hsrc', HD'⟩; subst hr2; dsimp only
      ihave Hnil := iwp_evalValueList_nil (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env $$ []; · itrivial
      iapply wpi_wand $$ Hnil; iintro %r3 %hr3; rcases r3 with ⟨vs, th3⟩; rcases Prod.mk.inj hr3.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only
      icases live_place_pts_extract_val_valid pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) v inTy $$ Hsrc' with ⟨Hsrc', #Hv⟩
      isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
      isplitr; { (conv => rhs; unfold val_valid tuple_fields_valid SpecList.len); isplitr; { ipureintro; rfl }; isplitr; { iexact Hv }; (conv => rhs; unfold tuple_fields_valid); itrivial }
      iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; ihave HsrcU := live_place_pts_to_uninit pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) v inTy $$ Hsrc'
      ihave Hk' := Hk $$ Hdst' HsrcU HD'; irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
    · dsimp only [P_ass]; iframe Hdst Hsrc HD Hk Hfr Hpo
  · inext; dsimp only [P_ass]; iframe Hdst Hsrc HD Hfr Hpo Hk

theorem sm_lcfg_assign_tuple2_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst f0 f1 : LocalName) (off0 off1 : Offset) (f0Ty f1Ty tupTy : Ty) (headLay : TupleHeadLayout)
    (dst_ptr f0_ptr f1_ptr : ThinPointer (BasicProvenance Unit)) (v0 v1 : MrValue) (D : IProp GF) (htup : tupTy = .Tuple [(off0, f0Ty), (off1, f1Ty)] headLay none)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local f0), .Load (.Local f1)] tupTy)))
    (hfdst : fr.func.locals.get dst = some tupTy) (hdst : fr.locals.get dst = some dst_ptr) (hf0 : fr.func.locals.get f0 = some f0Ty) (hf0_loc : fr.locals.get f0 = some f0_ptr)
    (hf1 : fr.func.locals.get f1 = some f1Ty) (hf1_loc : fr.locals.get f1 = some f1_ptr) (hwf_dst : tupTy.Wf T pc.env.prog) (hwf0 : f0Ty.Wf T pc.env.prog) (hwf1 : f1Ty.Wf T pc.env.prog) (hno0 : f0Ty.hasNoSafePtrs = true)
    (hd1 : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v1 f1Ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) tupTy ∗ live_place_pts T pc.env { ptr := f0_ptr.widen none, aligned := true } (.own 1) v0 f0Ty ∗ live_place_pts T pc.env { ptr := f1_ptr.widen none, aligned := true } (.own 1) v1 f1Ty ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) tupTy -∗
        live_place_pts_uninit T pc.env { ptr := f0_ptr.widen none, aligned := true } (.own 1) f0Ty -∗ live_place_pts_uninit T pc.env { ptr := f1_ptr.widen none, aligned := true } (.own 1) f1Ty -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst htup
  let P_ass : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [(off0, f0Ty), (off1, f1Ty)] headLay none) ∗
    live_place_pts T pc.env { ptr := f0_ptr.widen none, aligned := true } (.own 1) v0 f0Ty ∗ live_place_pts T pc.env { ptr := f1_ptr.widen none, aligned := true } (.own 1) v1 f1Ty ∗ D ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) (.Tuple [(off0, f0Ty), (off1, f1Ty)] headLay none) -∗
      live_place_pts_uninit T pc.env { ptr := f0_ptr.widen none, aligned := true } (.own 1) f0Ty -∗ live_place_pts_uninit T pc.env { ptr := f1_ptr.widen none, aligned := true } (.own 1) f1Ty -∗ D -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hf0, Hf1, HD, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Tuple [.Load (.Local f0), .Load (.Local f1)] (.Tuple [(off0, f0Ty), (off1, f1Ty)] headLay none)) P_ass hblk hne hstmt ?_)
  · iintro ⟨Hdst, Hf0, Hf1, HD, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr _ dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_tuple (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env [.Load (.Local f0), .Load (.Local f1)] (.Tuple [(off0, f0Ty), (off1, f1Ty)] headLay none) _ P_ass)
    · iapply (iwp_evalValueList_cons (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local f0)) [.Load (.Local f1)])
      iintro ⟨Hdst, Hf0, Hf1, HD, Hk, Hfr, Hpo⟩
      ihave Hld0 := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr f0 f0Ty f0_ptr (.own 1) v0 (Thread.curFrame_append_singleton ..) hf0 hf0_loc hwf0 hno0 $$ Hf0
      iapply wpi_wand $$ Hld0; iintro %r0 ⟨%hr0, Hf0'⟩; subst hr0; dsimp only
      iapply (iwp_evalValueList_cons (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local f1)) [] _ P_ass)
      · iintro ⟨Hdst, Hf0', Hf1, HD, Hk, Hfr, Hpo⟩
        ihave Hld1 := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr f1 f1Ty f1_ptr (.own 1) v1 D (Thread.curFrame_append_singleton ..) hf1 hf1_loc hwf1 hd1 $$ [Hf1 HD]; · iframe Hf1 HD
        iapply wpi_wand $$ Hld1; iintro %r1 ⟨%hr1, Hf1', HD'⟩; subst hr1; dsimp only
        ihave Hnil := iwp_evalValueList_nil (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env $$ []; · itrivial
        iapply wpi_wand $$ Hnil; iintro %r2 %hr2; rcases r2 with ⟨vs, th2⟩; rcases Prod.mk.inj hr2.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only
        icases live_place_pts_extract_val_valid pc.env { ptr := f0_ptr.widen none, aligned := true } (.own 1) v0 f0Ty $$ Hf0' with ⟨Hf0', #Hv0⟩
        icases live_place_pts_extract_val_valid pc.env { ptr := f1_ptr.widen none, aligned := true } (.own 1) v1 f1Ty $$ Hf1' with ⟨Hf1', #Hv1⟩
        isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
        isplitr; { (conv => rhs; unfold val_valid tuple_fields_valid SpecList.len); isplitr; { ipureintro; rfl }; isplitr; { iexact Hv0 }; (conv => rhs; unfold tuple_fields_valid); isplitr; { iexact Hv1 }; (conv => rhs; unfold tuple_fields_valid); itrivial }
        iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        ihave Hf0U := live_place_pts_to_uninit pc.env { ptr := f0_ptr.widen none, aligned := true } (.own 1) v0 f0Ty $$ Hf0'
        ihave Hf1U := live_place_pts_to_uninit pc.env { ptr := f1_ptr.widen none, aligned := true } (.own 1) v1 f1Ty $$ Hf1'
        ihave Hk' := Hk $$ Hdst' Hf0U Hf1U HD'; irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
      · dsimp only [P_ass]; iframe Hdst Hf0' Hf1 HD Hk Hfr Hpo
    · dsimp only [P_ass]; iframe Hdst Hf0 Hf1 HD Hk Hfr Hpo
  · inext; dsimp only [P_ass]; iframe Hdst Hf0 Hf1 HD Hk Hfr Hpo

theorem sm_lcfg_assign_variant_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : LocalName) (disc : Int) (dataExpr : ValueExpr)
    (variants : SpecMap Int Variant) (dt : IntType) (edisc : Discriminator) (sz : Size) (al : Align) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (vty : Ty) (vtagger : SpecMap Offset (IntType × Int)) (dataVal : MrValue) (P : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Variant disc dataExpr (.Enum variants dt edisc sz al))))
    (hfdst : fr.func.locals.get dst = some (.Enum variants dt edisc sz al)) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_e : (Ty.Enum variants dt edisc sz al).Wf T pc.env.prog) (hvar : variants.get disc = some ⟨vty, vtagger⟩)
    (hdata : P ⊢@{IProp GF} let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up };
      LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self dataExpr (fun dv _ => iprop(⌜dv = dataVal⌝ ∗ val_valid T pc.env dataVal vty ∗
        (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Variant disc dataVal) (.Enum variants dt edisc sz al) -∗
          LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Enum variants dt edisc sz al) ∗ P) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let enumTy := Ty.Enum variants dt edisc sz al; let P_ass : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) enumTy ∗ P ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, HP⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Variant disc dataExpr enumTy) P_ass hblk hne hstmt ?_)
  · iintro ⟨Hdst, HP, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr enumTy dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_variant (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env disc dataExpr enumTy _ P_ass)
    · iintro ⟨Hdst, HP, Hfr, Hpo⟩; ihave Hdt := hdata $$ HP; ihave Hlv := LValWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hdt Hfr Hpo
      iapply wpi_wand $$ Hlv; iintro %r1 ⟨%hr1, Hfr', Hpo', %hdv, #Hvv, Hk⟩; rcases r1 with ⟨⟨dv, _⟩, th1⟩; dsimp only at hr1; subst th1 hdv
      isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_e⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { (conv => rhs; unfold val_valid); dsimp only; rw [hvar]; iexact Hvv }
      iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; ihave Hk' := Hk $$ Hdst'; irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr' Hpo'
    · dsimp only [P_ass]; iframe Hdst HP Hfr Hpo
  · inext; dsimp only [P_ass]; iframe Hdst HP Hfr Hpo

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem sm_ptr_inbounds_field_acc (p_mtx : MrPlace) (totalSz foff fSz : Size) (dq : DFrac)
    (_hmeta : p_mtx.ptr.metadata = none) (hfit : foff.raw + fSz.raw ≤ totalSz.raw) :
    ptr_inbounds_alive T p_mtx.ptr.thin_pointer totalSz.bytes dq ⊢@{IProp GF}
      ∃ dq' : DFrac, ptr_inbounds_alive T (placeOffset p_mtx foff).ptr.thin_pointer fSz.bytes dq' ∗
        (ptr_inbounds_alive T (placeOffset p_mtx foff).ptr.thin_pointer fSz.bytes dq' -∗ ptr_inbounds_alive T p_mtx.ptr.thin_pointer totalSz.bytes dq) := by
  by_cases hz : fSz.bytesNat = 0
  · have hzb : fSz.bytes = 0 := by simp [Size.bytes]; exact hz
    iintro Hpi; iexists .discard; isplitr [Hpi]; { unfold ptr_inbounds_alive; simp only [hzb, ↓reduceIte]; itrivial }; iintro _; iexact Hpi
  · have hnz_f : fSz.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hpos_f : fSz.bytes > 0 := by change (fSz.raw : Int) > 0; simp [Size.bytesNat] at hz; omega
    have hnz_t : totalSz.bytes ≠ 0 := by simp [Size.bytes] at *; omega
    have hpos_t : totalSz.bytes > 0 := by change (totalSz.raw : Int) > 0; simp [Size.bytesNat] at hz; omega
    unfold ptr_inbounds_alive; simp only [hnz_t, hpos_t, hnz_f, hpos_f, ↓reduceIte]; iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hp, %hge, %hle⟩, #Hi, Hal⟩
    iexists dq; isplitl [Hal]
    · iexists id, kind, ba, asz, aal; isplitr
      · ipureintro; simp only [placeOffset_provenance, placeOffset_addr]
        have h1 : 0 ≤ foff.bytes := Int.natCast_nonneg _; have h2 : (fSz.bytes.natAbs : Int) = fSz.bytes := by simp [Size.bytes]
        have h3 : (totalSz.bytes.natAbs : Int) = totalSz.bytes := by simp [Size.bytes]
        have h4 : foff.bytes + fSz.bytes ≤ totalSz.bytes := by unfold Size.bytes; exact Int.ofNat_le.mpr hfit
        have hge' : 0 ≤ p_mtx.ptr.thin_pointer.addr + foff.bytes - ba := by rw [Int.sub_eq_add_neg, Int.add_right_comm, ← Int.sub_eq_add_neg]; exact Int.add_nonneg hge h1
        have hle' : p_mtx.ptr.thin_pointer.addr + foff.bytes - ba + fSz.bytes ≤ asz.bytes := by
          have h_eq : ∀ a b c d : Int, a + b - c + d = (a - c) + (b + d) := fun a b c d => by omega
          rw [h_eq]; exact Int.le_trans (Int.add_le_add_left h4 _) hle
        rw [h2]; rw [h3] at hle; exact ⟨hp, hge', hle'⟩
      · iframe Hi Hal
    · iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hp', _, _⟩, #Hi', Hal'⟩; have hid : id = id' := by simp only [placeOffset_provenance] at hp'; rw [hp] at hp'; cases hp'; rfl
      subst hid; ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      iexists id, kind, ba, asz, aal; isplitr; { ipureintro; exact ⟨hp, hge, hle⟩ }; iframe Hi Hal'

theorem sm_lcfg_assign_addrOf_field_deref_ref_local_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (inMut : Mutability) (inPt : PointeeInfo) (tupTy : Ty)
    (sizedFields : SpecList (Offset × Ty)) (headLay : TupleHeadLayout) (fieldIdx : Int) (foff : Offset) (fTy : Ty) (outPtrTy : PtrType) (totalSz fSz : Size) (totalAl fAl : Align)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_root : MrPlace) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) tupTy) fieldIdx) outPtrTy)))
    (hfdst : fr.func.locals.get dst = some (.Ptr outPtrTy)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Ref inMut inPt))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr outPtrTy).Wf T pc.env.prog) (hwf_src : (Ty.Ptr (.Ref inMut inPt)).Wf T pc.env.prog)
    (htup : tupTy = .Tuple sizedFields headLay none) (htup_lay : tupTy.layout? T = some (.Sized totalSz totalAl))
    (hin_lay : inPt.layout = .Sized totalSz totalAl) (_hin_inh : inPt.inhabited = true)
    (hge0 : 0 ≤ fieldIdx) (hlt : fieldIdx < SpecList.len sizedFields) (hidx : sizedFields.indexAtM fieldIdx = .ret (foff, fTy)) (hf_lay : fTy.layout? T = some (.Sized fSz fAl))
    (hfit : foff.raw + fSz.raw ≤ totalSz.raw) (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hroot_al : p_root.aligned = true) (hroot_meta : p_root.ptr.metadata = none) (hroot_pos : 0 < p_root.ptr.thin_pointer.addr)
    (hroot_align : totalAl.isAligned p_root.ptr.thin_pointer.addr = true) (_hroot_inb : SpecInt.inBounds p_root.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hf_inb : SpecInt.inBounds (p_root.ptr.thin_pointer.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true) (_hsz_inb : SpecInt.inBounds totalSz.bytes .Signed (Target.ptrSize T) = true)
    (hvs : D ⊢ ∃ dq : DFrac, ptr_inbounds_alive T p_root.ptr.thin_pointer totalSz.bytes dq ∗ (ptr_inbounds_alive T p_root.ptr.thin_pointer totalSz.bytes dq -∗ D))
    (hout_ok : (outPtrTy = .Raw .None) ∨ ∃ outMut outPt, outPtrTy = .Ref outMut outPt ∧ outPt.layout = .Sized fSz fAl ∧ outPt.inhabited = true ∧
      fAl.isAligned (p_root.ptr.thin_pointer.addr + foff.bytes) = true ∧ SpecInt.inBounds fSz.bytes .Signed (Target.ptrSize T) = true) :
    let p_field := placeOffset p_root foff
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr outPtrTy) ∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_root.ptr) (.Ptr (.Ref inMut inPt)) ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_field.ptr) (.Ptr outPtrTy) -∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_root.ptr) (.Ptr (.Ref inMut inPt)) -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p_field; have hsz_in : pc.env.computeSize inPt.layout p_root.ptr.metadata = .ret totalSz := by rw [hin_lay, hroot_meta]; rfl
  have hal_in : pc.env.computeAlign inPt.layout p_root.ptr.metadata = .ret totalAl := by rw [hin_lay, hroot_meta]; rfl
  have htu_ret := Ty.layout_eq_ret_of_layout? T tupTy (.Sized totalSz totalAl) htup_lay; have hf_ret := Ty.layout_eq_ret_of_layout? T fTy (.Sized fSz fAl) hf_lay
  have hvs_fupd : D ⊢ |={⊤, ⊤}=> ∃ dq : DFrac, ptr_inbounds_alive T p_root.ptr.thin_pointer totalSz.bytes dq ∗ (ptr_inbounds_alive T p_root.ptr.thin_pointer totalSz.bytes dq ={⊤, ⊤}=∗ D) := by
    iintro HD; icases hvs $$ HD with ⟨%dq, Hpi, Hcl⟩; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hcl $$ Hpi'
  have h_out_vd : (⊢@{IProp GF} ptr_valid T pc.env p_field.ptr outPtrTy) ∧ (D ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p_field.ptr outPtrTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) := by
    rcases hout_ok with rfl | ⟨outMut, outPt, rfl, hfl_out, hinh_out, hfal_out, hfsz_inb⟩
    · refine ⟨by unfold ptr_valid PtrType.safePointee; isplitr; { ipureintro; simpa [p_field, placeOffset, ThinPointer.widen] using hf_inb }; isplitr; { ipureintro; simp [PtrType.metaKind, p_field, placeOffset, ThinPointer.widen] }; itrivial,
        by iintro HD; unfold GlobalEnv.checkPtrDerefLang; dsimp only [PtrType.safePointee]; rw [embedLangStep_pure]; iapply wpi_pure; iexact HD⟩
    · have hfnz : p_field.ptr.thin_pointer.addr ≠ 0 := by have h1 : 0 ≤ foff.bytes := Int.natCast_nonneg _; simp only [p_field, placeOffset_addr]; exact Int.ne_of_gt (Int.lt_of_lt_of_le hroot_pos (Int.le_add_of_nonneg_right h1))
      have hfm : p_field.ptr.metadata = none := rfl; have hfsz_c : pc.env.computeSize outPt.layout p_field.ptr.metadata = .ret fSz := by rw [hfl_out, hfm]; rfl
      refine ⟨by unfold ptr_valid PtrType.safePointee; isplitr; { ipureintro; simpa [p_field, placeOffset, ThinPointer.widen] using hf_inb }; isplitr; { ipureintro; simp [PtrType.metaKind, LayoutStrategy.metaKind, hfl_out, hfm] }; iexists fSz, fAl; ipureintro; exact ⟨hfsz_c, by rw [hfl_out, hfm]; rfl, hfsz_inb, hfnz, hfal_out, hinh_out⟩,
        iwp_checkPtrDerefLang_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) pc.env p_field.ptr (.Ref outMut outPt) outPt fSz D D rfl hfsz_c (by
          iintro HD; icases hvs $$ HD with ⟨%dq, Hpi, Hcl⟩; icases sm_ptr_inbounds_field_acc p_root totalSz foff fSz dq hroot_meta hfit $$ Hpi with ⟨%dq', Hpi_f, Hpi_b⟩
          imodintro; iexists dq'; isplitl [Hpi_f]; { iexact Hpi_f }; iintro Hpi_f'; imodintro; iapply Hcl $$ (Hpi_b $$ Hpi_f'))⟩
  have hd_src : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_root.ptr) (.Ptr (.Ref inMut inPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p_root.ptr (.Ref inMut inPt) inPt totalSz D D rfl hsz_in hvs_fupd
  have hle_tot : foff ≤ totalSz := Nat.le_trans (Nat.le_add_right foff.raw fSz.raw) hfit
  have hp_f_eq : ({ p_root with ptr := ThinPointer.widen (ThinPointer.mk (p_root.ptr.thin_pointer.addr + foff.bytes) p_root.ptr.thin_pointer.provenance) none } : MrPlace) = p_field := by rcases p_root with ⟨⟨⟨_, _⟩, _⟩, _⟩; dsimp only at hroot_meta ⊢; subst hroot_meta; rfl
  have hp_off0 : (placeOffset p_root Size.ZERO).ptr.thin_pointer = p_root.ptr.thin_pointer := by rcases p_root with ⟨⟨⟨_, _⟩, _⟩, _⟩; simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  let R : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr outPtrTy) ∗
    live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_root.ptr) (.Ptr (.Ref inMut inPt)) ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_field.ptr) (.Ptr outPtrTy) -∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_root.ptr) (.Ptr (.Ref inMut inPt)) -∗ D -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) tupTy) fieldIdx) outPtrTy) iprop(D ∗ R) hblk hne hstmt ?_)
  · iintro ⟨HD, Hdst, Hsrc, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr (.Ptr outPtrTy) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Field (.Deref (.Load (.Local src)) tupTy) fieldIdx) outPtrTy _ iprop(D ∗ R))
    · iapply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Deref (.Load (.Local src)) tupTy) fieldIdx _ iprop(D ∗ R))
      iapply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local src)) tupTy _ iprop(D ∗ R))
      iintro ⟨HD, ⟨Hdst, Hsrc, Hk, Hfr, Hpo⟩⟩
      ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr src (.Ptr (.Ref inMut inPt)) src_ptr (.own 1) (.Ptr p_root.ptr) D (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_src hd_src $$ [Hsrc HD]; · iframe Hsrc HD
      iapply wpi_wand $$ Hld; iintro %r_src ⟨%hr_src, Hsrc', HD'⟩; subst hr_src; dsimp only
      iexists p_root.ptr, (.Ref inMut inPt), inPt, totalAl, totalSz, (.Sized totalSz totalAl), totalAl, ⊤, iprop(D ∗ R); isplitr
      · ipureintro; refine ⟨rfl, rfl, rfl, hal_in, hroot_align, hsz_in, htu_ret, by rw [hroot_meta]; rfl, ?_⟩
        iintro ⟨HD0, HR0⟩; icases hvs $$ HD0 with ⟨%dq, Hpi, Hcl⟩; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro
        icases hvs $$ (Hcl $$ Hpi') with ⟨%dq_f, Hpi_f, Hcl_f⟩; icases sm_ptr_inbounds_field_acc p_root totalSz Size.ZERO foff dq_f hroot_meta (by simp [Size.ZERO]; exact hle_tot) $$ Hpi_f with ⟨%dq_o, Hpi_o, Hpi_ob⟩
        irevert Hpi_o; rw [hp_off0]; iintro Hpi_o'; iexists sizedFields, headLay, none, foff, fTy, (.Sized totalSz totalAl), totalSz, (.Sized fSz fAl), dq_o
        isplitr; { ipureintro; refine ⟨htup, hge0, hlt, hidx, htu_ret, by rw [hroot_meta]; rfl, hle_tot, hf_ret, hinb_off, hf_inb⟩ }; isplitl [Hpi_o']; { iexact Hpi_o' }
        iintro Hpi_o''; irevert Hpi_o''; rw [← hp_off0]; iintro Hpi_o_off; ihave HD2 := Hcl_f $$ (Hpi_ob $$ Hpi_o_off)
        simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp_off0]; rw [show ThinPointer.widen (ThinPointer.mk (p_root.ptr.thin_pointer.addr + foff.bytes) p_root.ptr.thin_pointer.provenance) none = p_field.ptr from congrArg Place.ptr hp_f_eq]
        iexists callers, fr, D; isplitr; { ipureintro; exact ⟨rfl, h_out_vd.2⟩ }; isplitr; { iapply h_out_vd.1 }; isplitl [HD2]; { iexact HD2 }; iintro ⟨#_, HD3⟩
        icases HR0 with ⟨Hdst2, Hsrc2, Hk2, Hfr2, Hpo2⟩; isplitr; { ipureintro; exact ⟨trivial, hwide, hwf_dst⟩ }; isplitl [Hdst2]; { iexact Hdst2 }
        isplitr; { unfold val_valid; iapply h_out_vd.1 }; iintro Hdst3; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }
        ihave Hk3 := Hk2 $$ Hdst3 Hsrc2 HD3; irevert Hk3; unfold LCfgWP; iintro Hk3; iapply Hk3 $$ Hfr2 Hpo2
      · isplitl [HD']; { iexact HD' }; dsimp only [R]; iframe Hdst Hsrc' Hk Hfr Hpo
    · isplitl [HD]; { iexact HD }; dsimp only [R]; iframe Hdst Hsrc Hk Hfr Hpo
  · inext; isplitl [HD]; { iexact HD }; dsimp only [R]; iframe Hdst Hsrc Hk Hfr Hpo

theorem sm_lcfg_assign_load_guard_lock_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dst src : LocalName) (inPtrTy : PtrType) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_guard p_mtx : MrPlace) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Field (.Deref (.Load (.Local src)) gcfg.guardTy) 0))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable gcfg.mtxPointee))) (hdst : fr.locals.get dst = some dst_ptr)
    (_hfsrc : fr.func.locals.get src = some (.Ptr inPtrTy)) (_hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).Wf T pc.env.prog) (_hwf_src : (Ty.Ptr inPtrTy).Wf T pc.env.prog)
    (hg_meta : p_guard.ptr.metadata = none) (hgd_al : p_guard.aligned = true) (_hmtx_meta : p_mtx.ptr.metadata = none)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hg_inb : SpecInt.inBounds (p_guard.ptr.thin_pointer.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true)
    (hd_mtx : D ⊢ WPi embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee))).run @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})
    (hd_deref : iprop(live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) ∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D) ⊢
      WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang pc.env (.Deref (.Load (.Local src)) gcfg.guardTy)).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((pt, ty), th1) => iprop(⌜pt = p_guard ∧ ty = gcfg.guardTy ∧ th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) ∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D) }}) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) ∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) -∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) -∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hlay_ret_g := Ty.layout_eq_ret_of_layout? T gcfg.guardTy _ gcfg.hguard_lay
  have hf0_ret : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [Ty.layout]; simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]; rfl
  have hpi_zero : ⊢@{IProp GF} ptr_inbounds_alive T p_guard.ptr.thin_pointer Size.ZERO.bytes .discard := by unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial
  have hpf0_eq : ({ p_guard with ptr := ThinPointer.widen (ThinPointer.mk (p_guard.ptr.thin_pointer.addr + Size.ZERO.bytes) p_guard.ptr.thin_pointer.provenance) none } : MrPlace) = p_guard := by rcases p_guard with ⟨⟨⟨_, _⟩, _⟩, _⟩; dsimp only at hg_meta ⊢; cases hg_meta; simp [Size.ZERO, Size.bytes, ThinPointer.widen]
  have hpm_eq : placeOffset p_guard Size.ZERO = p_guard := by rcases p_guard with ⟨⟨⟨_, _⟩, _⟩, _⟩; dsimp only at hg_meta hgd_al ⊢; cases hg_meta; cases hgd_al; simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  let R_g := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) -∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) -∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy -∗ D -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  let Q_g := iprop(live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) ∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D ∗ R_g)
  iintro ⟨Hdst, Hsrc, Hgd, HD, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Load (.Field (.Deref (.Load (.Local src)) gcfg.guardTy) 0)) Q_g hblk hne hstmt ?_)
  · iintro ⟨Hsrc, Hgd, HD, HRg⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr _ dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_load (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Field (.Deref (.Load (.Local src)) gcfg.guardTy) 0) _ Q_g)
    · iapply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Deref (.Load (.Local src)) gcfg.guardTy) 0 _ Q_g)
      · iintro ⟨Hsrc, Hgd, HD, HRg⟩; ihave Hdr := hd_deref $$ [Hsrc Hgd HD]; { iframe Hsrc Hgd HD }
        iapply wpi_wand $$ Hdr; iintro %r_d ⟨%⟨hpt, hty, hth⟩, Hsrc', Hgd', HD'⟩; rcases r_d with ⟨⟨pt', ty'⟩, th1'⟩; dsimp only at hpt hty hth; subst pt' ty' th1'
        iexists [(Size.ZERO, .Ptr (.Ref .Immutable gcfg.mtxPointee))], gcfg.guardHead, none, Size.ZERO, .Ptr (.Ref .Immutable gcfg.mtxPointee), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), Target.ptrSize T, (.Sized (Target.ptrSize T) (Target.ptrAlign T)), .discard
        isplitr; { ipureintro; refine ⟨gcfg.hguard_ty, by decide, by simp [SpecList.len], rfl, hlay_ret_g, by rw [hg_meta]; rfl, Nat.zero_le _, hf0_ret, hinb_z, hg_inb⟩ }
        isplitr; { iapply hpi_zero }; iintro _; simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hpf0_eq]
        icases live_place_pts_extract_layout pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hgd' with ⟨%szg, %alg, ⟨%hlg, _, %halg, _⟩, Hgd'⟩; rw [gcfg.hguard_lay] at hlg; cases hlg
        have hal_f : Align.isAligned (Target.ptrAlign T) p_guard.ptr.thin_pointer.addr = true → ∀ f ∈ [(Size.ZERO, Ty.Ptr (.Ref .Immutable gcfg.mtxPointee))], ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → Align.isAligned fal (p_guard.ptr.thin_pointer.addr + f.1.bytes) = true := by
          intro hal f hf fsz fal hfl; simp only [List.mem_singleton] at hf; subst hf; have : fsz = Target.ptrSize T ∧ fal = Target.ptrAlign T := by unfold Ty.layout? at hfl; simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay] at hfl; exact ⟨hfl.1.symm, hfl.2.symm⟩
          rcases this with ⟨rfl, rfl⟩; simpa [Size.ZERO, Size.bytes] using hal
        irevert Hgd'; rw [gcfg.hguard_ty]; iintro Hgd'; icases (live_place_pts_tuple_split pc.env p_guard (.own 1) [.Ptr p_mtx.ptr] [(Size.ZERO, .Ptr (.Ref .Immutable gcfg.mtxPointee))] gcfg.guardHead (gcfg.hguard_ty ▸ gcfg.hguard_wf) (hal_f halg)).mp $$ Hgd' with ⟨%id_g, %off_g, #Hm_g, _, Hfs_g, Hgaps_g⟩
        icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfs_g with ⟨Hf0_pts, _⟩; rw [hpm_eq]; icases live_place_pts_acc_read pc.env p_guard (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) $$ Hf0_pts with ⟨Hf0_place, Hf0_back⟩
        ihave Hre_g : place_pts T pc.env p_guard (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) -∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ [Hf0_back Hgaps_g]
        · iintro Hf0_pl; ihave Hf0_p := Hf0_back $$ Hf0_pl; rw [gcfg.hguard_ty]; iapply (live_place_pts_tuple_split (GF := GF) pc.env p_guard (.own 1) [.Ptr p_mtx.ptr] [(Size.ZERO, .Ptr (.Ref .Immutable gcfg.mtxPointee))] gcfg.guardHead (gcfg.hguard_ty ▸ gcfg.hguard_wf) (hal_f halg)).mpr
          iexists id_g, off_g; isplitr; { iexact Hm_g }; isplitr; { ipureintro; rfl }; isplitr [Hgaps_g]; { rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]; isplitl [Hf0_p]; { rw [hpm_eq]; iexact Hf0_p }; itrivial }; iexact Hgaps_g
        iexists (.own 1), (.Ptr p_mtx.ptr), iprop(D ∗ R_g ∗ live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_guard.ptr) (.Ptr inPtrTy) ∗ (place_pts T pc.env p_guard (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) -∗ live_place_pts T pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy))
        isplitr; { ipureintro; refine ⟨hwf_dst, ?_⟩; iintro ⟨HD2, HRg2, Hsrc2, Hre2⟩; ihave Hw := hd_mtx $$ HD2; iapply wpi_wand $$ Hw; iintro %_ HD3; iframe HD3 HRg2 Hsrc2 Hre2 }
        isplitl [Hf0_place]; { iexact Hf0_place }; isplitl [HD' HRg Hsrc' Hre_g]; { iframe HD' HRg Hsrc' Hre_g }
        iintro ⟨Hf0_pl, HD2, HRg2, Hsrc2, Hre2⟩; ihave Hgd2 := Hre2 $$ Hf0_pl; icases live_place_pts_extract_val_valid pc.env p_guard (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hgd2 with ⟨Hgd2, #Hvg⟩
        icases HRg2 with ⟨Hdst, Hk, Hfr, Hpo⟩; isplitr; { ipureintro; exact ⟨trivial, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
        isplitr; { iapply (show val_valid T pc.env (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ⊢@{IProp GF} val_valid T pc.env (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) from by rw [gcfg.hguard_ty]; iintro Hvg; iunfold val_valid at Hvg; iunfold tuple_fields_valid at Hvg; icases Hvg with ⟨_, Hv0, _⟩; iexact Hv0); iexact Hvg }
        iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }; ihave Hk' := Hk $$ Hdst' Hsrc2 Hgd2 HD2; irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
    · dsimp only [Q_g]; iframe Hsrc Hgd HD HRg
  · inext; dsimp only [Q_g, R_g]; iframe Hsrc Hgd HD Hdst Hk Hfr Hpo

theorem sm_lcfg_assign_const_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : LocalName) (ce : Constant) (cty : Ty) (cv : MrValue)
    (dst_ptr : ThinPointer (BasicProvenance Unit)) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Constant ce cty))) (hfdst : fr.func.locals.get dst = some cty) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf : cty.Wf T pc.env.prog) (hcv : ⊢@{IProp GF} val_valid T pc.env cv cty)
    (hconst : ∀ th : Thread (BasicMem T), ⊢@{IProp GF} WPi (embedLangStep tid (th.evalValueLang pc.env (.Constant ce cty)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ res, ⌜res = ((cv, cty), th)⌝ }}) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) cty ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) cv cty -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let P_ass := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) cty ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) cv cty -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Constant ce cty) P_ass hblk hne hstmt ?_)
  · iintro ⟨Hdst, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr cty dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; ihave Hcv_ev := hconst { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }; iapply wpi_wand $$ Hcv_ev
    iintro %rv %hrv; subst hrv; dsimp only; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply hcv }
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; ihave Hk' := Hk $$ Hdst'; irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
  · inext; dsimp only [P_ass]; iframe Hdst Hk Hfr Hpo

theorem sm_lcfg_call_0arg (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (callee_fn : Function) (calleePtr : ThinPointer (BasicProvenance Unit))
    (dst : LocalName) (dstTy calleeRetTy : Ty) (dst_ptr : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (spec : LFnSpec GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) fr.func.calling_convention [] (.Local dst) (some nb) ub)
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hcptr : pc.env.fn_ptrs.get fnName = some calleePtr) (hfrom : (pc.env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_c : Function.Wf T callee_fn pc.env.prog) (hloc_c : callee_fn.localsValidSize T = true) (hconv : fr.func.calling_convention = callee_fn.calling_convention)
    (hcret : callee_fn.locals.get callee_fn.ret = some calleeRetTy) (hcompat_r : checkAbiCompatibility dstTy calleeRetTy = .ret true) (hcargs : callee_fn.args = []) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗ lfn_spec pc TermPost callee_fn spec ∗ spec.Pre γt [] ∗
      (∀ rv, spec.Post γt rv -∗ live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) rv calleeRetTy -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers fr up blk (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) fr.func.calling_convention [] (.Local dst) nb ub callee_fn spec _ hblk heq hterm ?_
  iintro ⟨Hun, #Hsp, Hpre, Hk⟩; ihave Hpl_ret := sm_lplace_local κ γt γf TermPost tid F callers fr up dst dstTy dst_ptr hfdst hdst
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun Hpre Hk] Hpl_ret
  iintro %ret_place %ret_ty ⟨%hrp, %hrty⟩; subst hrp hrty; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hun]; { iexact Hun }; unfold LValWP; iintro Hf Hp
  ihave Hcfn := iwp_evalValue_constant_fnPointer (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fnName (.Ptr .FnPtr) calleePtr hcptr $$ []; · itrivial
  iapply wpi_wand $$ Hcfn; iintro %rv %hrv; subst hrv; isplitr; { ipureintro; rfl }; iframe Hf Hp; isplitr; { ipureintro; exact hfrom }
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hpre Hk]
  · iintro %evalArgs %hea; subst hea; iexists calleeRetTy; isplitr; { ipureintro; exact ⟨hwf_c, hloc_c, hconv, hcret, hcompat_r, by simp [hcargs], fun _ _ _ hm => by simp [hcargs] at hm⟩ }
    isplitr; { dsimp only [listSep]; itrivial }; isplitr; { iexact Hsp }; isplitl [Hpre]; { iexact Hpre }
    iintro %ret_val %cth %hjmp Hpost Hpts; rw [Thread.jumpToBlock_append_singleton callers fr .Enabled up nb] at hjmp; cases hjmp; iapply Hk $$ Hpost Hpts
  · iapply (LArgListWP_nil κ γt γf (threadWP pc.env TermPost) tid); itrivial

theorem sm_lcfg_call_1arg_live (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (fnName : FnName) (callee_fn : Function) (calleePtr : ThinPointer (BasicProvenance Unit))
    (argLoc dst c0 : LocalName) (argTy calleeATy dstTy calleeRetTy : Ty) (arg_ptr dst_ptr : ThinPointer (BasicProvenance Unit)) (argVal : MrValue)
    (nb : BbName) (ub : Option BbName) (spec : LFnSpec GF) (D D_ctx D_rem : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) fr.func.calling_convention [.InPlace (.Local argLoc)] (.Local dst) (some nb) ub)
    (hfarg : fr.func.locals.get argLoc = some argTy) (harg : fr.locals.get argLoc = some arg_ptr) (hwf_arg : argTy.Wf T pc.env.prog)
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr) (hcptr : pc.env.fn_ptrs.get fnName = some calleePtr) (hfrom : (pc.env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok callee_fn))
    (hwf_c : Function.Wf T callee_fn pc.env.prog) (hloc_c : callee_fn.localsValidSize T = true) (hconv : fr.func.calling_convention = callee_fn.calling_convention)
    (hcret : callee_fn.locals.get callee_fn.ret = some calleeRetTy) (hcompat_r : checkAbiCompatibility dstTy calleeRetTy = .ret true)
    (hcargs : callee_fn.args = [c0]) (hca0 : callee_fn.locals.get c0 = some calleeATy) (hcompat_a : checkAbiCompatibility argTy calleeATy = .ret true)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang argVal argTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})
    (hpre_pack : D ∗ D_ctx ⊢@{IProp GF} spec.Pre γt [(argVal, argTy)] ∗ D_rem) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) argVal argTy ∗ D ∗
      lfn_spec pc TermPost callee_fn spec ∗ D_ctx ∗
      (∀ rv, spec.Post γt rv -∗ live_place_pts_uninit T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) argTy -∗ D_rem -∗
        live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) rv calleeRetTy -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers fr up blk (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) fr.func.calling_convention [.InPlace (.Local argLoc)] (.Local dst) nb ub callee_fn spec _ hblk heq hterm ?_
  iintro ⟨Hun_d, Harg, HD, #Hsp, HDctx, Hk⟩; ihave Hpl_ret := sm_lplace_local κ γt γf TermPost tid F callers fr up dst dstTy dst_ptr hfdst hdst
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun_d Harg HD HDctx Hk] Hpl_ret
  iintro %ret_place %ret_ty ⟨%hrp, %hrty⟩; subst hrp hrty; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hun_d]; { iexact Hun_d }; unfold LValWP; iintro Hf Hp
  ihave Hcfn := iwp_evalValue_constant_fnPointer (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fnName (.Ptr .FnPtr) calleePtr hcptr $$ []; · itrivial
  iapply wpi_wand $$ Hcfn; iintro %rv %hrv; subst hrv; isplitr; { ipureintro; rfl }; iframe Hf Hp; isplitr; { ipureintro; exact hfrom }
  let P_args : IProp GF := iprop(live_place_pts T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) argVal argTy ∗ D ∗ lfn_spec pc TermPost callee_fn spec ∗ D_ctx ∗
    (∀ rv, spec.Post γt rv -∗ live_place_pts_uninit T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) argTy -∗ D_rem -∗ live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) rv calleeRetTy -∗ LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }))
  iapply (LArgListWP_cons κ γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F) _ (.InPlace (.Local argLoc)) [] _ P_args ?_)
  · dsimp only [P_args]; iintro ⟨Harg, HD, #Hsp, HDctx, Hk⟩
    let Φ_arg : MrValue → Ty → IProp GF := fun mv mty => iprop(⌜mv = argVal ∧ mty = argTy⌝ ∗ live_place_pts_uninit T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) argTy ∗ val_valid T pc.env argVal argTy ∗ D)
    iapply (LArgWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (Φ := Φ_arg)) $$ [HDctx Hk]
    · iintro %mv %mty ⟨%⟨hmv, hmty⟩, Hun_a, #Hv_a, HD'⟩; subst hmv hmty
      icases hpre_pack $$ [HD' HDctx] with ⟨Hpre, HDrem⟩; · iframe HD' HDctx
      iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (Φ := fun rest => iprop(⌜rest = []⌝))) $$ [Hun_a HDrem Hpre Hk]
      · iintro %rest %hr; subst hr; iexists calleeRetTy
        isplitr; { ipureintro; refine ⟨hwf_c, hloc_c, hconv, hcret, hcompat_r, by simp [hcargs], fun loc cval cty hm => by rw [hcargs] at hm; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨calleeATy, hca0, hcompat_a, hwf_arg⟩⟩ }
        isplitr; { dsimp only [listSep]; isplitr; { iexact Hv_a }; itrivial }; isplitr; { iexact Hsp }; isplitl [Hpre]; { iexact Hpre }
        iintro %ret_val %cth %hjmp Hpost Hpts; rw [Thread.jumpToBlock_append_singleton callers fr .Enabled up nb] at hjmp; cases hjmp; iapply Hk $$ Hpost Hun_a HDrem Hpts
      · iapply (LArgListWP_nil κ γt γf (threadWP pc.env TermPost) tid); itrivial
    · let P_arg : IProp GF := iprop(live_place_pts T pc.env { ptr := arg_ptr.widen none, aligned := true } (.own 1) argVal argTy ∗ D)
      iapply (larg_inPlace_live κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) _ (.Local argLoc) Φ_arg P_arg ?_)
      · dsimp only [P_arg]; iintro ⟨Harg, HD⟩; ihave Hpl_arg := sm_lplace_local κ γt γf TermPost tid F callers fr up argLoc argTy arg_ptr hfarg harg
        iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Harg HD] Hpl_arg
        iintro %ap %aty ⟨%hap, %haty⟩; rw [hap, haty]; iexists argVal, D; isplitr; { ipureintro; exact ⟨hwf_arg, hd⟩ }; isplitl [Harg]; { iexact Harg }; isplitl [HD]; { iexact HD }
        iintro ⟨Hun_a, #Hv_a, HD'⟩; dsimp only [Φ_arg]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hun_a Hv_a HD'
      · dsimp only [P_arg]; iframe Harg HD
  · dsimp only [P_args]; iframe Harg HD Hsp HDctx Hk

theorem sm_lcfg_assign_addrOf_deref_raw_to_ref_local_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (ptTy : Ty) (outMut : Mutability) (outPt : PointeeInfo)
    (sz : Size) (al : Align) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p_tgt : MrPlace) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local src)) ptTy) (.Ref outMut outPt))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref outMut outPt))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Raw .None))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr (.Ref outMut outPt)).Wf T pc.env.prog) (hwf_src : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog)
    (hlay_pt : ptTy.layout? T = some (.Sized sz al)) (hout_lay : outPt.layout = .Sized sz al) (hout_inh : outPt.inhabited = true)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true) (hmeta : p_tgt.ptr.metadata = none) (hal_t : p_tgt.aligned = true)
    (hpos : 0 < p_tgt.ptr.thin_pointer.addr) (halign : al.isAligned p_tgt.ptr.thin_pointer.addr = true) (hinb : SpecInt.inBounds p_tgt.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hvs : D ⊢ ∃ dq : DFrac, ptr_inbounds_alive T p_tgt.ptr.thin_pointer sz.bytes dq ∗ (ptr_inbounds_alive T p_tgt.ptr.thin_pointer sz.bytes dq -∗ D)) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref outMut outPt)) ∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Raw .None)) ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref outMut outPt)) -∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Raw .None)) -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hpt_ret := Ty.layout_eq_ret_of_layout? T ptTy (.Sized sz al) hlay_pt; have hsz_c : pc.env.computeSize outPt.layout p_tgt.ptr.metadata = .ret sz := by rw [hout_lay, hmeta]; rfl
  have hca_pt : pc.env.computeAlign (.Sized sz al) p_tgt.ptr.metadata = .ret al := by rw [hmeta]; rfl
  have hnz : p_tgt.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hpos
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hpv_out : ⊢@{IProp GF} ptr_valid T pc.env p_tgt.ptr (.Ref outMut outPt) := by
    unfold ptr_valid PtrType.safePointee; isplitr; { ipureintro; exact hinb }; isplitr; { ipureintro; simp [PtrType.metaKind, LayoutStrategy.metaKind, hout_lay, hmeta] }
    iexists sz, al; ipureintro; exact ⟨hsz_c, by rw [hout_lay, hmeta]; rfl, hsz_inb, hnz, halign, hout_inh⟩
  have hd_out : D ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p_tgt.ptr (.Ref outMut outPt)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
    refine iwp_checkPtrDerefLang_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) pc.env p_tgt.ptr (.Ref outMut outPt) outPt sz D D rfl hsz_c ?_
    iintro HD; icases hvs $$ HD with ⟨%dq, Hpi, Hcl⟩; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hcl $$ Hpi'
  have hp_eq : ({ p_tgt with ptr := ThinPointer.widen p_tgt.ptr.thin_pointer none } : MrPlace) = p_tgt := by rcases p_tgt with ⟨⟨⟨_, _⟩, _⟩, _⟩; dsimp only at hmeta ⊢; subst hmeta; rfl
  have hpt_eq_tgt : ({ ptr := p_tgt.ptr, aligned := al.isAligned p_tgt.ptr.thin_pointer.addr } : MrPlace) = p_tgt := by
    rcases p_tgt with ⟨tp, alb⟩; dsimp only at hal_t ⊢; subst hal_t; simp [halign]
  let R : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref outMut outPt)) ∗
    live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Raw .None)) ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref outMut outPt)) -∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Raw .None)) -∗ D -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local src)) ptTy) (.Ref outMut outPt)) iprop(D ∗ R) hblk hne hstmt ?_)
  · iintro ⟨HD, Hdst, Hsrc, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr _ dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Deref (.Load (.Local src)) ptTy) (.Ref outMut outPt) _ iprop(D ∗ R))
    · iapply (iwp_evalPlace_deref_raw (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local src)) ptTy _ iprop(D ∗ R))
      iintro ⟨HD, ⟨Hdst, Hsrc, Hk, Hfr, Hpo⟩⟩
      ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr src _ src_ptr (.own 1) (.Ptr p_tgt.ptr) (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_src hno_raw $$ Hsrc
      iapply wpi_wand $$ Hld; iintro %r_src ⟨%hr_src, Hsrc'⟩; subst hr_src; dsimp only
      iexists p_tgt.ptr, (.Raw .None), (.Sized sz al), al
      isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hpt_ret, hca_pt⟩ }
      iexists callers, fr, D; isplitr; { ipureintro; exact ⟨rfl, hd_out⟩ }; isplitr; { iapply hpv_out }; isplitl [HD]; { iexact HD }; iintro ⟨#_, HD2⟩
      isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
      isplitr; { unfold val_valid; iapply hpv_out }; iintro Hdst3; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      ihave Hk3 := Hk $$ Hdst3 Hsrc' HD2; irevert Hk3; unfold LCfgWP; iintro Hk3; iapply Hk3 $$ Hfr Hpo
    · isplitl [HD]; { iexact HD }; dsimp only [R]; iframe Hdst Hsrc Hk Hfr Hpo
  · inext; isplitl [HD]; { iexact HD }; dsimp only [R]; iframe Hdst Hsrc Hk Hfr Hpo

/-! ### 3.1 `SpinMutex::new(val) -> SpinMutex<T>` (`NaPool`-Absorbing `LFnSpec` & `lfn_wp`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract `(bs_lk, bs_dt)` and allocate `H_mtx.ownHiPlace` from `live_place_pts` at `p`. -/
theorem spinMutex_alloc_ownHiPlace_of_pts [hs_T : HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (mutexId : MutexId) (p : MrPlace) (x : H_T.HiTy) (inner_mv : MrValue)
    (hal_p : cfg.head.align.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts T pc.env p (.own 1) (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) cfg.rty.ty ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x inner_mv ∗ Inv x ⊢@{IProp GF}
      |={⊤}=> ∃ (a : SpinMutexId) (v_mtx : LLBCVal), ⌜a.mutexId = mutexId⌝ ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p a v_mtx := by
  iintro ⟨Hpts, #Hv_in, Hx, HInv⟩; rw [cfg.hrty_ty]
  icases (live_place_pts_tuple_split pc.env p (.own 1) [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p hal_p)).mp $$ Hpts with ⟨%id_m, %off_m, #Hm_m, _, Hfields, Hgaps⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hpts_lk, Hfields2⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields2 with ⟨Hpts_dt, _⟩
  icases live_place_pts_decode pc.env (placeOffset p cfg.off_lk) (.own 1) (cfg.lkValOfBool false) cfg.lkTy $$ Hpts_lk with ⟨%bs_lk, %hdec_lk, Hraw_lk, _⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p cfg.off_lk) (.own 1) bs_lk cfg.lkTy $$ Hraw_lk with ⟨%slk, %_, ⟨%hslk, _, _, _, %hlen_lk⟩, Hraw_lk⟩
  rw [cfg.hlk_lay] at hslk; cases hslk
  icases live_place_pts_decode pc.env (placeOffset p cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy $$ Hpts_dt with ⟨%bs_dt, %hdec_dt, Hraw_dt, _⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p cfg.off_dt) (.own 1) bs_dt cfg.dtTy $$ Hraw_dt with ⟨%sdt, %_, ⟨%hsdt, _, _, _, %hlen_dt⟩, Hraw_dt⟩
  rw [cfg.hdt_lay] at hsdt; cases hsdt
  ihave Hx_c := (hs_T.hiOwnVal_iff γt γt_canon x inner_mv).mp $$ Hx
  imod (spinMutex_new_alloc cfg Inv γt_canon γt mutexId bs_lk bs_dt (cfg.dtWrapMv inner_mv) inner_mv x ⊤ ⟨hlen_lk, hdec_lk⟩ (cfg.ucDecodes_of_wrap hlen_dt hdec_dt))
    $$ Hv_in Hx_c HInv with ⟨%a, %ha_id, Hown_rel, Hla, Hlp, Hda, Hdp⟩
  let v_mtx := mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt; imodintro; iexists a, v_mtx; isplitr; { ipureintro; exact ha_id }
  unfold HiTyRel.ownHiPlace; dsimp only [spinMutexHiTyRelWithSem]; isplitl [Hown_rel]; { iexact Hown_rel }; iapply (br.ownPlace_iff γt p v_mtx).mpr; rw [spinMutexSemOwnPlace_mk]
  iexists id_m, off_m; isplitr; { rw [← cfg.hrty_ty]; iexact Hm_m }
  isplitl [Hraw_lk Hla Hlp]; { iapply (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p cfg.off_lk) a.cid_lk bs_lk).mpr; isplitr; { ipureintro; exact hlen_lk }; iframe Hraw_lk Hla Hlp }
  isplitl [Hraw_dt Hda Hdp]; { iapply (ucFieldOwnPlace_iff_raw cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p cfg.off_dt) a.cid_dt bs_dt).mpr; isplitr; { ipureintro; exact hlen_dt }; iframe Hraw_dt Hda Hdp }
  unfold gapListShrPts; iexact Hgaps

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Allocate fresh `SpinMutexId` + `H_mtx.hiOwnVal` while preserving stack `live_place_pts` on `p` (for `SpinMutex::new` return). -/
theorem spinMutex_alloc_hiOwnVal_of_pts [hs_T : HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (mutexId : MutexId) (p : MrPlace) (x : H_T.HiTy) (inner_mv : MrValue) :
    live_place_pts T pc.env p (.own 1) (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) cfg.rty.ty ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x inner_mv ∗ Inv x ⊢@{IProp GF}
      |={⊤}=> ∃ a : SpinMutexId, ⌜a.mutexId = mutexId⌝ ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) ∗
        live_place_pts T pc.env p (.own 1) (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) cfg.rty.ty := by
  iintro ⟨Hpts, #Hv_in, Hx, HInv⟩
  icases live_place_pts_extract_layout pc.env p (.own 1) (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) cfg.rty.ty $$ Hpts with ⟨%szp, %alp, ⟨%hlp, _, %halp, _⟩, Hpts⟩
  have hal_p : cfg.head.align.isAligned p.ptr.thin_pointer.addr = true := by have h1 := cfg.tuple_layout?; rw [hlp] at h1; cases h1; exact halp
  rw [cfg.hrty_ty]
  icases (live_place_pts_tuple_split pc.env p (.own 1) [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p hal_p)).mp $$ Hpts with ⟨%id_m, %off_m, #Hm_m, _, Hfields, Hgaps⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hpts_lk, Hfields2⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields2 with ⟨Hpts_dt, _⟩
  icases live_place_pts_decode pc.env (placeOffset p cfg.off_lk) (.own 1) (cfg.lkValOfBool false) cfg.lkTy $$ Hpts_lk with ⟨%bs_lk, %hdec_lk, Hraw_lk, #Hv_lk⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p cfg.off_lk) (.own 1) bs_lk cfg.lkTy $$ Hraw_lk with ⟨%slk, %_, ⟨%hslk, _, _, _, %hlen_lk⟩, Hraw_lk⟩
  rw [cfg.hlk_lay] at hslk; cases hslk
  icases live_place_pts_decode pc.env (placeOffset p cfg.off_dt) (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy $$ Hpts_dt with ⟨%bs_dt, %hdec_dt, Hraw_dt, #Hv_dt⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p cfg.off_dt) (.own 1) bs_dt cfg.dtTy $$ Hraw_dt with ⟨%sdt, %_, ⟨%hsdt, _, _, _, %hlen_dt⟩, Hraw_dt⟩
  rw [cfg.hdt_lay] at hsdt; cases hsdt
  have hlk_dec : cfg.lkDecodesBool bs_lk false := ⟨hlen_lk, hdec_lk⟩
  have huc_dec : cfg.ucDecodes bs_dt (cfg.dtWrapMv inner_mv) inner_mv := cfg.ucDecodes_of_wrap hlen_dt hdec_dt
  ihave Hx_c := (hs_T.hiOwnVal_iff γt γt_canon x inner_mv).mp $$ Hx
  imod (spinMutex_new_alloc cfg Inv γt_canon γt mutexId bs_lk bs_dt (cfg.dtWrapMv inner_mv) inner_mv x ⊤ hlk_dec huc_dec)
    $$ Hv_in Hx_c HInv with ⟨%a, %ha_id, Hown_rel, Hla, Hlp, Hda, Hdp⟩
  imodintro; iexists a; isplitr; { ipureintro; exact ha_id }
  isplitl [Hown_rel Hla Hlp Hda Hdp]
  · dsimp only [spinMutexHiTyRelWithSem]; iunfold spinMutexOwnRel at Hown_rel; unfold spinMutexHiOwnVal
    icases Hown_rel with ⟨%b', %bl', %bd', %md', %im', %⟨hmkeq, hlk', huc'⟩, #Hinv', Ho', Hflk', Hfdt', Hfmv', Htok', _⟩
    have hbl_bd : bl' = bs_lk ∧ bd' = bs_dt := by have h1 := congrArg (extractSpinMutexOwn? cfg.lkWrapped cfg.dtWrapped) hmkeq; rw [extractSpinMutexOwn?_mk, extractSpinMutexOwn?_mk] at h1; cases h1; exact ⟨rfl, rfl⟩
    rw [hbl_bd.1] at hlk'; rw [hbl_bd.2] at huc'
    have hb_eq : b' = false := cfg.lkDecodesBool_inj hlk' hlk_dec
    have hmd_im := cfg.ucDecodes_inj huc' huc_dec
    irevert Hflk' Hfdt' Hfmv' Htok'; rw [hbl_bd.1, hbl_bd.2, hb_eq, hmd_im.2]; iintro Hflk' Hfdt' Hfmv' Htok'
    iexists false, bs_lk, bs_dt, (cfg.dtWrapMv inner_mv), inner_mv; isplitr; { ipureintro; exact ⟨rfl, hlk_dec, huc_dec⟩ }
    iframe Hinv' Ho' Hla Hflk' Hlp Hda Hfdt' Hdp Hfmv' Htok'
  · iapply (live_place_pts_tuple_split pc.env p (.own 1) [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p hal_p)).mpr
    iexists id_m, off_m; isplitr; { rw [← cfg.hrty_ty]; iexact Hm_m }; isplitr; { ipureintro; rfl }
    isplitl [Hraw_lk Hraw_dt]
    · rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]
      isplitl [Hraw_lk]; { unfold live_place_pts; iexists bs_lk; isplitr; { ipureintro; exact hdec_lk }; iframe Hraw_lk Hv_lk }
      isplitl [Hraw_dt]; { unfold live_place_pts; iexists bs_dt; isplitr; { ipureintro; exact hdec_dt }; iframe Hraw_dt Hv_dt }; itrivial
    · iexact Hgaps

/-- Direct `SpinMutexId`-returning `NaPool`-absorbing `LFnSpec` for `SpinMutex::new(val) -> SpinMutex<T>`. -/
noncomputable def spinMutexNewAuthSpec {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (x : H_T.HiTy) (mv_in : MrValue) (mid : MutexId := 0) : LFnSpec GF :=
  spinMutexUnsyncSpec (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in ∗ Inv x))
    (fun γt rv => iprop(∃ a : SpinMutexId, ⌜a.mutexId = mid⌝ ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a rv))

/-- Consuming-polarity `wpWith`-coupled `NaPool`-absorbing `LFnSpec` for `SpinMutex::new(val) -> SpinMutex<T>`. -/
noncomputable def spinMutexNewWpSpec {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : MutexId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue) : LFnSpec GF :=
  spinMutexUnsyncSpec (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in ∗ Inv x ∗ wpWith MSpecs ⊤ TermPost (spin_mutex_new_itree (Eff := Eff) x) Φ))
    (fun γt rv => iprop(∃ a : SpinMutexId, (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a rv ∗ Φ a.mutexId))

theorem spinMutexNew_wp_lfn_wp_of_auth {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Φ : MutexId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue) :
    (∀ mid : MutexId, lfn_wp pc TermPost func (spinMutexNewAuthSpec cfg Inv γt_canon mtxSem br x mv_in mid)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexNewWpSpec cfg Inv γt_canon mtxSem br MSpecs TermPost Φ x mv_in) := by
  unfold lfn_wp live_fn_wp; dsimp only [spinMutexNewWpSpec, spinMutexNewAuthSpec, spinMutexUnsyncSpec]
  iintro Hauth %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨⟨%ha, Hhi, Hinv, Hwp⟩, Hpu⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (wpWith_spin_mutex_new_consume ms x Φ) $$ Hwp with ⟨%mid, HΦ⟩; imodintro
  ihave Hauth_mid := Hauth $$ %mid
  iapply Hauth_mid $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi Hinv Hpu Hpool] Hret Hargs Hdst [HΦ Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]; { isplitl [Hhi Hinv]; { isplitr; { ipureintro; exact ha }; iframe Hhi Hinv }; iexact Hpu }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨⟨⟨%a, %ha_id, Hhi'⟩, Hpu'⟩, Hpool'⟩ Hpts
    iapply Hcont $$ [] [Hhi' HΦ Hpu' Hpool'] Hpts; { ipureintro; exact hjmp }
    isplitr [Hpool']; { isplitr [Hpu']; { iexists a; rw [ha_id]; iframe Hhi' HΦ }; iexact Hpu' }; iexact Hpool'

/-- `lfn_wp` verification of `SpinMutex::new(val) -> SpinMutex<T>` (parametric over `AtomicBool::new` / `AtomicU32::new` and `UnsafeCell::new`). -/
theorem spinMutexNew_auth_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func lkNewFn dtNewFn : Function) (lkNewName dtNewName : FnName)
    (ret a0 t_lk t_dt t_lk_arg lc0 dc0 : LocalName) (b0 b1 b2 b3 b_ret : BbName) (bu1 bu2 : Option BbName)
    (b1_stmts b3_stmts : List Statement) (retagRet : Bool) (x : H_T.HiTy) (mv_in : MrValue) (mid : MutexId := 0)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_lk : t_lk ≠ ret ∧ t_lk ≠ a0)
    (hdist_dt : t_dt ≠ ret ∧ t_dt ≠ a0 ∧ t_dt ≠ t_lk)
    (hdist_arg : t_lk_arg ≠ ret ∧ t_lk_arg ≠ a0 ∧ t_lk_arg ≠ t_lk ∧ t_lk_arg ≠ t_dt)
    (hfret : func.locals.get ret = some cfg.rty.ty) (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty)
    (hflk : func.locals.get t_lk = some cfg.lkTy) (hfdt : func.locals.get t_dt = some cfg.dtTy) (hflarg : func.locals.get t_lk_arg = some mode.innerTy)
    (_hcompat_r : checkAbiCompatibility cfg.rty.ty cfg.rty.ty = .ret true)
    (hcompat_lk : checkAbiCompatibility cfg.lkTy cfg.lkTy = .ret true) (hcompat_dt : checkAbiCompatibility cfg.dtTy cfg.dtTy = .ret true)
    (hcompat_la : checkAbiCompatibility mode.innerTy mode.innerTy = .ret true) (hcompat_in : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk, .StorageLive t_dt, .StorageLive t_lk_arg,
        .Assign (.Local t_lk_arg) (.Constant mode.lkConst mode.innerTy)],
      .Call (.Constant (.FnPointer lkNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_arg)] (.Local t_lk) (some b1) bu1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b2, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_lk) false])
    (hbb2 : func.blocks.get b2 = some ⟨[.StorageDead t_lk_arg],
      .Call (.Constant (.FnPointer dtNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local a0)] (.Local t_dt) (some b3) bu2, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b_ret, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local t_dt) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local t_lk), .Load (.Local t_dt)] cfg.rty.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_dt, .StorageDead t_lk], .Return, .Regular⟩)
    (lkNewPtr dtNewPtr : ThinPointer (BasicProvenance Unit))
    (hLkPtr : pc.env.fn_ptrs.get lkNewName = some lkNewPtr) (hLkFrom : (pc.env.fnFromPtr (.Ptr (lkNewPtr.widen none))).run = .ret (.ok lkNewFn))
    (hLkWf : Function.Wf T lkNewFn pc.env.prog) (hLkLoc : lkNewFn.localsValidSize T = true) (hLkConv : func.calling_convention = lkNewFn.calling_convention)
    (hLkRet : lkNewFn.locals.get lkNewFn.ret = some cfg.lkTy) (hLkArgs : lkNewFn.args = [lc0]) (hLkA0 : lkNewFn.locals.get lc0 = some mode.innerTy)
    (hLkSpec : ⊢@{IProp GF} lfn_spec pc TermPost lkNewFn
      (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(mode.valOfBool false, mode.innerTy)]⌝)) (fun _ rv => iprop(⌜rv = cfg.lkValOfBool false⌝))))
    (hDtPtr : pc.env.fn_ptrs.get dtNewName = some dtNewPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtNewPtr.widen none))).run = .ret (.ok dtNewFn))
    (hDtWf : Function.Wf T dtNewFn pc.env.prog) (hDtLoc : dtNewFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtNewFn.calling_convention)
    (hDtRet : dtNewFn.locals.get dtNewFn.ret = some cfg.dtTy) (hDtArgs : dtNewFn.args = [dc0]) (hDtA0 : dtNewFn.locals.get dc0 = some H_T.semInterp.resolvedTy.ty)
    (hDtSpec : ⊢@{IProp GF} lfn_spec pc TermPost dtNewFn
      (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝)) (fun _ rv => iprop(⌜rv = cfg.dtWrapMv mv_in⌝)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexNewAuthSpec cfg Inv γt_canon mtxSem br x mv_in mid) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_in := H_T.semInterp.tyWf.ty_wf
  have hwf_la := (Function.wf_locals_get hwf hflarg).1
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized cfg.dtSz cfg.dtAl) := cfg.hT_lay
  have hlay_la : mode.innerTy.layout? T = some (.Sized mode.sz mode.al) := mode.hlay_opt
  have hsz_lk : Target.validSize T cfg.lkSz = true := ty_wf_layout_sized_validSize T pc.env.prog cfg.lkTy cfg.lkSz cfg.lkAl cfg.hlk_wf cfg.hlk_lay
  have hsz_dt : Target.validSize T cfg.dtSz = true := ty_wf_layout_sized_validSize T pc.env.prog cfg.dtTy cfg.dtSz cfg.dtAl cfg.hdt_wf cfg.hdt_lay
  have hsz_la : Target.validSize T mode.sz = true := ty_wf_layout_sized_validSize T pc.env.prog mode.innerTy mode.sz mode.al hwf_la hlay_la
  have hno_la : mode.innerTy.hasNoSafePtrs = true := by cases mode <;> simp [SpinMutexAtomicMode.innerTy, Ty.hasNoSafePtrs]
  refine sm_enter_1arg TermPost func ret a0 b0 H_T.semInterp.resolvedTy.ty cfg.rty.ty cfg.dtSz cfg.head.headSizeAndAlign.1 cfg.dtAl cfg.head.align
    mv_in (spinMutexNewAuthSpec cfg Inv γt_canon mtxSem br x mv_in mid) (fun γt => iprop(H_T.hiOwnVal γt x mv_in ∗ Inv x ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_in cfg.tuple_layout? (fun γt args => by
      dsimp only [spinMutexNewAuthSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%ha, Hx, Hinv⟩, Hpu⟩; isplitr; { ipureintro; exact ha }; iframe Hx Hinv Hpu) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hx, HInv, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  have hconst_ev : ∀ th : Thread (BasicMem T), ⊢@{IProp GF} WPi (embedLangStep tid (th.evalValueLang pc.env (.Constant mode.lkConst mode.innerTy)).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ res, ⌜res = ((mode.valOfBool false, mode.innerTy), th)⌝ }} := fun th => by
    cases mode with
    | bool _ => dsimp only [SpinMutexAtomicMode.lkConst, SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [evalValueLang_constant_bool, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    | int _ _ _ _ _ _ _ _ _ => dsimp only [SpinMutexAtomicMode.lkConst, SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [evalValueLang_constant_int, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
  have hd_tok : H_T.hiDerefTok mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_in H_T.semInterp.resolvedTy.ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiDerefTok mv_in }} := H_T.hi_check_deref (threadWP pc.env TermPost) ⊤ tid mv_in
  have hd_dt : H_T.hiDerefTok mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (cfg.dtWrapMv mv_in) cfg.dtTy).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiDerefTok mv_in }} := cfg.hdt_check_deref (threadWP pc.env TermPost) ⊤ tid mv_in _ _ hd_tok
  have hd_rty : H_T.hiDerefTok mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv mv_in]) cfg.rty.ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiDerefTok mv_in }} := by
    have hw_lk : ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (cfg.lkValOfBool false) cfg.lkTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
      iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (cfg.lkValOfBool false) cfg.lkTy cfg.hlk_noSafe); iapply cfg.lk_live_pts_val_valid
    rw [cfg.hrty_ty]
    iapply (iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost tid pc.env [cfg.lkValOfBool false, cfg.dtWrapMv mv_in] [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head)
    iapply (iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env (cfg.lkValOfBool false) [cfg.dtWrapMv mv_in] cfg.off_lk cfg.lkTy [(cfg.off_dt, cfg.dtTy)]
      (H_T.hiDerefTok mv_in) (H_T.hiDerefTok mv_in) (H_T.hiDerefTok mv_in))
    · iintro Htok; ihave Hw := hw_lk; iapply wpi_wand $$ Hw; iintro %_ _; iexact Htok
    · iapply (iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env (cfg.dtWrapMv mv_in) [] cfg.off_dt cfg.dtTy []
        (H_T.hiDerefTok mv_in) (H_T.hiDerefTok mv_in) (H_T.hiDerefTok mv_in))
      · exact hd_dt
      · iintro Htok; iapply (iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost tid pc.env); iexact Htok
  icases H_T.hiOwnVal_acc_deref γt x mv_in $$ Hx with ⟨Hdtok, Hwand_d⟩
  -- 1. Validate a0
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true H_T.semInterp.resolvedTy.ty p0 mv_in (H_T.hiDerefTok mv_in)
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_in hd_tok)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdtok]; { iexact Hdtok }; iintro Hp0 Hdtok; rw [show fr0.next_stmt + 1 = 1 from rfl]
  -- 2. StorageLive t_lk, t_dt, t_lk_arg
  have hnone_lk : fr0.locals.get t_lk = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist_lk.1, hdist_lk.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_lk cfg.lkTy cfg.lkSz cfg.lkAl hbb0 rfl rfl hflk cfg.hlk_lay hnone_lk hsz_lk hsorted)
  inext; iintro %id_lk %addr_lk %⟨_, _, _, hsorted1, hperm1⟩ Htok_lk Hun_lk; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_lk : ThinPointer (BasicProvenance Unit) := { addr := addr_lk, provenance := some (id_lk, ()) }
  have hpr_lk : p_lk.provenance = some (id_lk, ()) := rfl
  have hperm1' : (fr0.locals.insertOnly t_lk p_lk).entries.Perm [(t_lk, p_lk), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone_dt : (fr0.locals.insertOnly t_lk p_lk).get t_dt = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist_dt.1, hdist_dt.2.1, hdist_dt.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := fr0.locals.insertOnly t_lk p_lk, next_stmt := 2 } up _ t_dt cfg.dtTy cfg.dtSz cfg.dtAl hbb0 rfl rfl hfdt cfg.hdt_lay hnone_dt hsz_dt hsorted1)
  inext; iintro %id_dt %addr_dt %⟨_, _, _, hsorted2, hperm2⟩ Htok_dt Hun_dt; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_lk p_lk, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_dt : ThinPointer (BasicProvenance Unit) := { addr := addr_dt, provenance := some (id_dt, ()) }
  have hpr_dt : p_dt.provenance = some (id_dt, ()) := rfl
  have hperm2' : ((fr0.locals.insertOnly t_lk p_lk).insertOnly t_dt p_dt).entries.Perm [(t_dt, p_dt), (t_lk, p_lk), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  have hnone_la : ((fr0.locals.insertOnly t_lk p_lk).insertOnly t_dt p_dt).get t_lk_arg = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2' (fun _ hm => by simp [hdist_arg.1, hdist_arg.2.1, hdist_arg.2.2.1, hdist_arg.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := (fr0.locals.insertOnly t_lk p_lk).insertOnly t_dt p_dt, next_stmt := 3 } up _ t_lk_arg mode.innerTy mode.sz mode.al hbb0 rfl rfl hflarg hlay_la hnone_la hsz_la hsorted2)
  inext; iintro %id_la %addr_la %⟨_, _, _, hsorted3, hperm3⟩ Htok_la Hun_la; rw [show ({ fr0 with locals := (fr0.locals.insertOnly t_lk p_lk).insertOnly t_dt p_dt, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
  let p_la : ThinPointer (BasicProvenance Unit) := { addr := addr_la, provenance := some (id_la, ()) }
  have hpr_la : p_la.provenance = some (id_la, ()) := rfl
  let locs3 := ((fr0.locals.insertOnly t_lk p_lk).insertOnly t_dt p_dt).insertOnly t_lk_arg p_la
  have hperm3' : List.Perm locs3.entries [(t_lk_arg, p_la), (t_dt, p_dt), (t_lk, p_lk), (ret, ret_ptr), (a0, p0)] :=
    hperm3.trans (List.Perm.cons _ hperm2')
  -- 3. Assign t_lk_arg := Constant lkConst
  iapply (sm_lcfg_assign_const_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs3, next_stmt := 4 } up _ t_lk_arg mode.lkConst mode.innerTy (mode.valOfBool false) p_la hbb0 rfl rfl hflarg (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_la (mode.hval_valid pc.env false) hconst_ev)
  inext; isplitl [Hun_la]; { iexact Hun_la }; iintro Hpt_la; rw [show ({ fr0 with locals := locs3, next_stmt := 4 } : StackFrame (BasicMem T)).next_stmt + 1 = 5 from rfl]
  -- 4. Call lkNewFn [t_lk_arg] -> t_lk
  have hd_la : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (mode.valOfBool false) mode.innerTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (mode.valOfBool false) mode.innerTy hno_la); iapply (mode.hval_valid pc.env false)
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs3, next_stmt := 5 } up _ lkNewName lkNewFn lkNewPtr t_lk_arg t_lk lc0 mode.innerTy mode.innerTy cfg.lkTy cfg.lkTy p_la p_lk (mode.valOfBool false) b1 bu1
    (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(mode.valOfBool false, mode.innerTy)]⌝)) (fun _ rv => iprop(⌜rv = cfg.lkValOfBool false⌝)))
    iprop(emp) (NaPool γt (↑unsyncN)) iprop(emp)
    hbb0 rfl rfl hflarg (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_la hflk (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hLkPtr hLkFrom hLkWf hLkLoc hLkConv hLkRet hcompat_lk hLkArgs hLkA0 hcompat_la hd_la
    (by iintro ⟨_, Hp⟩; dsimp only [spinMutexUnsyncSpec]; isplitl [Hp]; { isplitr; { ipureintro; rfl }; iexact Hp }; itrivial))
  inext; isplitl [Hun_lk]; { iexact Hun_lk }; isplitl [Hpt_la]; { iexact Hpt_la }; isplitr; { itrivial }; isplitr; { iapply hLkSpec }; isplitl [Hpu]; { iexact Hpu }
  iintro %rv_lk Hpost_lk Hun_la _ Hpt_lk; irevert Hpost_lk; dsimp only [spinMutexUnsyncSpec]; iintro ⟨%hrv_lk, Hpu⟩; subst rv_lk
  -- 5. b1 opt validate t_lk + Goto b2
  let frB1 := ({ fr0 with locals := locs3, next_stmt := 5 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hd_lk : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (cfg.lkValOfBool false) cfg.lkTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (cfg.lkValOfBool false) cfg.lkTy cfg.hlk_noSafe); iapply cfg.lk_live_pts_val_valid
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) [] [] (.Goto b2) .Regular t_lk cfg.lkTy p_lk (cfg.lkValOfBool false) iprop(emp)
    (by rcases hb1 with rfl | rfl <;> exact hbb1) rfl hflk (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) cfg.hlk_wf hd_lk)
  isplitl [Hpt_lk]; { iexact Hpt_lk }; isplitr; { itrivial }; iintro Hpt_lk _
  rw [show (([] : List Statement).length + if (b1_stmts != []) = true then (1 : Int) else 0) = (if (b1_stmts != []) = true then 1 else 0) from by simp]
  iapply (LCfgWP_goto κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frB1 with next_stmt := if (b1_stmts != []) = true then 1 else 0 } up ⟨b1_stmts, .Goto b2, .Regular⟩ b2 hbb1 (by rcases hb1 with rfl | rfl <;> rfl) rfl)
  inext
  -- 6. b2: StorageDead t_lk_arg, Call dtNewFn [a0] -> t_dt
  let frB2 := ({ frB1 with next_stmt := if (b1_stmts != []) = true then 1 else 0 } : StackFrame (BasicMem T)).jumpToBlock b2
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB2 up _ t_lk_arg mode.innerTy mode.sz mode.al p_la id_la hbb2 rfl rfl hflarg hlay_la hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hpr_la)
  inext; isplitl [Htok_la]; { iexact Htok_la }; isplitl [Hun_la]; { iexact Hun_la }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩; rw [show frB2.next_stmt + 1 = 1 from rfl]
  have hperm4 : locs4.entries.Perm [(t_dt, p_dt), (t_lk, p_lk), (ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3').cons_inv
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frB2 with locals := locs4, next_stmt := 1 } up _ dtNewName dtNewFn dtNewPtr a0 t_dt dc0 H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty cfg.dtTy cfg.dtTy p0 p_dt mv_in b3 bu2
    (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝)) (fun _ rv => iprop(⌜rv = cfg.dtWrapMv mv_in⌝)))
    (H_T.hiDerefTok mv_in) (NaPool γt (↑unsyncN)) (H_T.hiDerefTok mv_in)
    hbb2 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_in hfdt (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hcompat_dt hDtArgs hDtA0 hcompat_in hd_tok
    (by iintro ⟨Hdt, Hp⟩; dsimp only [spinMutexUnsyncSpec]; isplitr [Hdt]; { isplitr; { ipureintro; rfl }; iexact Hp }; iexact Hdt))
  inext; isplitl [Hun_dt]; { iexact Hun_dt }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdtok]; { iexact Hdtok }; isplitr; { iapply hDtSpec }; isplitl [Hpu]; { iexact Hpu }
  iintro %rv_dt Hpost_dt Hun0 Hdtok Hpt_dt; irevert Hpost_dt; dsimp only [spinMutexUnsyncSpec]; iintro ⟨%hrv_dt, Hpu⟩; subst rv_dt
  -- 7. b3 opt validate t_dt + Goto b_ret
  let frB3 := ({ frB2 with locals := locs4, next_stmt := 1 } : StackFrame (BasicMem T)).jumpToBlock b3
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB3 up (b3_stmts != []) [] [] (.Goto b_ret) .Regular t_dt cfg.dtTy p_dt (cfg.dtWrapMv mv_in) (H_T.hiDerefTok mv_in)
    (by rcases hb3 with rfl | rfl <;> exact hbb3) rfl hfdt (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) cfg.hdt_wf hd_dt)
  isplitl [Hpt_dt]; { iexact Hpt_dt }; isplitl [Hdtok]; { iexact Hdtok }; iintro Hpt_dt Hdtok
  rw [show (([] : List Statement).length + if (b3_stmts != []) = true then (1 : Int) else 0) = (if (b3_stmts != []) = true then 1 else 0) from by simp]
  iapply (LCfgWP_goto κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frB3 with next_stmt := if (b3_stmts != []) = true then 1 else 0 } up ⟨b3_stmts, .Goto b_ret, .Regular⟩ b_ret hbb3 (by rcases hb3 with rfl | rfl <;> rfl) rfl)
  inext
  -- 8. b_ret: Assign ret := (t_lk, t_dt), opt validate ret, StorageDead t_dt, StorageDead t_lk, Return
  let frR := ({ frB3 with next_stmt := if (b3_stmts != []) = true then 1 else 0 } : StackFrame (BasicMem T)).jumpToBlock b_ret
  iapply (sm_lcfg_assign_tuple2_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frR up _ ret t_lk t_dt cfg.off_lk cfg.off_dt cfg.lkTy cfg.dtTy cfg.rty.ty cfg.head
    ret_ptr p_lk p_dt (cfg.lkValOfBool false) (cfg.dtWrapMv mv_in) (H_T.hiDerefTok mv_in) cfg.hrty_ty hbbret
    (by cases retagRet <;> simp [frR, StackFrame.jumpToBlock, SpecList.len]) (by cases retagRet <;> rfl)
    hfret (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hflk (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp))
    hfdt (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_ret cfg.hlk_wf cfg.hdt_wf cfg.hlk_noSafe hd_dt)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_lk]; { iexact Hpt_lk }; isplitl [Hpt_dt]; { iexact Hpt_dt }; isplitl [Hdtok]; { iexact Hdtok }
  iintro Hpret Hun_lk Hun_dt Hdtok; rw [show frR.next_stmt + 1 = 1 from rfl]
  let preRet : SpecList Statement := [.Assign (.Local ret) (.Tuple [.Load (.Local t_lk), .Load (.Local t_dt)] cfg.rty.ty)]
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frR with next_stmt := 1 } up retagRet preRet [.StorageDead t_dt, .StorageDead t_lk] .Return .Regular
    ret cfg.rty.ty ret_ptr (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv mv_in]) (H_T.hiDerefTok mv_in)
    (by simpa [frR, frB3, frB2, frB1, fr0, StackFrame.jumpToBlock, preRet, List.append_assoc] using hbbret) rfl hfret (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_ret hd_rty)
  isplitl [Hpret]; { iexact Hpret }; isplitl [Hdtok]; { iexact Hdtok }; iintro Hpret Hdtok
  let frD1 : StackFrame (BasicMem T) := { frR with next_stmt := preRet.length + if retagRet then 1 else 0 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_dt cfg.dtTy cfg.dtSz cfg.dtAl p_dt id_dt hbbret
    (by cases retagRet <;> simp [frD1, preRet, SpecList.len]) (by cases retagRet <;> rfl) hfdt cfg.hdt_lay hsorted4 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hpr_dt)
  inext; isplitl [Htok_dt]; { iexact Htok_dt }; isplitl [Hun_dt]; { iexact Hun_dt }; iintro %locs5 %⟨hsorted5, hperm5_raw⟩
  have hperm5 : locs5.entries.Perm [(t_lk, p_lk), (ret, ret_ptr), (a0, p0)] := (hperm5_raw.symm.trans hperm4).cons_inv
  let frD2 : StackFrame (BasicMem T) := { frD1 with locals := locs5, next_stmt := frD1.next_stmt + 1 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD2 up _ t_lk cfg.lkTy cfg.lkSz cfg.lkAl p_lk id_lk hbbret
    (by cases retagRet <;> simp [frD2, frD1, preRet, SpecList.len]) (by cases retagRet <;> rfl) hflk cfg.hlk_lay hsorted5 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hpr_lk)
  inext; isplitl [Htok_lk]; { iexact Htok_lk }; isplitl [Hun_lk]; { iexact Hun_lk }; iintro %locs6 %⟨hsorted6, hperm6_raw⟩
  have hperm6 : locs6.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm6_raw.symm.trans hperm5).cons_inv
  let frEnd : StackFrame (BasicMem T) := { frD2 with locals := locs6, next_stmt := frD2.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm6
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr cfg.rty.ty (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv mv_in])
    id_ret cfg.head.headSizeAndAlign.1 cfg.head.align [(a0, p0)] (H_T.hiDerefTok mv_in) hbbret
    (by cases retagRet <;> simp [frEnd, frD2, frD1, preRet, SpecList.len]) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted6 hperm_end hprov_ret cfg.tuple_layout? hwf_ret hd_rty)
  isplitl [Hdtok]; { iexact Hdtok }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hun0]; { dsimp only [listSep]; isplitl [Htok0 Hun0]; { rw [hfn_end]; iapply (live_local_slot_res_of_uninit pc.env func a0 p0 id0 cfg.dtSz cfg.dtAl H_T.semInterp.resolvedTy.ty hfa0 hlay_in hprov0); iframe Htok0 Hun0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro Hdtok Hpo_f Hcaller_pts; iapply threadWP_fupd
  ihave Hx' := Hwand_d $$ Hdtok
  icases live_place_pts_extract_val_valid pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv mv_in]) cfg.rty.ty $$ Hcaller_pts with ⟨Hcaller_pts, #Hv_ret⟩
  have hv_in : val_valid T pc.env (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv mv_in]) cfg.rty.ty ⊢@{IProp GF} val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty := by
    rw [cfg.hrty_ty]; iintro Hv; iunfold val_valid at Hv; iunfold tuple_fields_valid at Hv; icases Hv with ⟨_, _, Hrest⟩
    iunfold tuple_fields_valid at Hrest; icases Hrest with ⟨#Hv1, _⟩; iapply (cfg.hdt_val_valid_iff mv_in).mp; iexact Hv1
  ihave #Hv_in := hv_in $$ Hv_ret
  imod (spinMutex_alloc_hiOwnVal_of_pts cfg Inv γt_canon γt mtxSem br mid { ptr := caller_ret_ptr.widen none, aligned := true } x mv_in) $$ [Hcaller_pts Hx' HInv] with ⟨%a, %ha_id, Hhi_mtx, Hcaller_pts'⟩
  · iframe Hcaller_pts Hv_in Hx' HInv
  imodintro; iapply Hcont $$ [] [Hhi_mtx Hpu] Hpo_f Hcaller_pts'
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [spinMutexNewAuthSpec, spinMutexUnsyncSpec]; isplitl [Hhi_mtx]; { iexists a; isplitr; { ipureintro; exact ha_id }; iexact Hhi_mtx }; iexact Hpu

theorem spinMutexNew_wp_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func lkNewFn dtNewFn : Function) (lkNewName dtNewName : FnName)
    (ret a0 t_lk t_dt t_lk_arg lc0 dc0 : LocalName) (b0 b1 b2 b3 b_ret : BbName) (bu1 bu2 : Option BbName)
    (b1_stmts b3_stmts : List Statement) (retagRet : Bool) (Φ : MutexId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_lk : t_lk ≠ ret ∧ t_lk ≠ a0) (hdist_dt : t_dt ≠ ret ∧ t_dt ≠ a0 ∧ t_dt ≠ t_lk) (hdist_arg : t_lk_arg ≠ ret ∧ t_lk_arg ≠ a0 ∧ t_lk_arg ≠ t_lk ∧ t_lk_arg ≠ t_dt)
    (hfret : func.locals.get ret = some cfg.rty.ty) (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty)
    (hflk : func.locals.get t_lk = some cfg.lkTy) (hfdt : func.locals.get t_dt = some cfg.dtTy) (hflarg : func.locals.get t_lk_arg = some mode.innerTy)
    (_hcompat_r : checkAbiCompatibility cfg.rty.ty cfg.rty.ty = .ret true) (hcompat_lk : checkAbiCompatibility cfg.lkTy cfg.lkTy = .ret true)
    (hcompat_dt : checkAbiCompatibility cfg.dtTy cfg.dtTy = .ret true) (hcompat_la : checkAbiCompatibility mode.innerTy mode.innerTy = .ret true)
    (hcompat_in : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk, .StorageLive t_dt, .StorageLive t_lk_arg,
        .Assign (.Local t_lk_arg) (.Constant mode.lkConst mode.innerTy)],
      .Call (.Constant (.FnPointer lkNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_arg)] (.Local t_lk) (some b1) bu1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b2, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_lk) false])
    (hbb2 : func.blocks.get b2 = some ⟨[.StorageDead t_lk_arg],
      .Call (.Constant (.FnPointer dtNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local a0)] (.Local t_dt) (some b3) bu2, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b_ret, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local t_dt) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local t_lk), .Load (.Local t_dt)] cfg.rty.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_dt, .StorageDead t_lk], .Return, .Regular⟩)
    (lkNewPtr dtNewPtr : ThinPointer (BasicProvenance Unit))
    (hLkPtr : pc.env.fn_ptrs.get lkNewName = some lkNewPtr) (hLkFrom : (pc.env.fnFromPtr (.Ptr (lkNewPtr.widen none))).run = .ret (.ok lkNewFn))
    (hLkWf : Function.Wf T lkNewFn pc.env.prog) (hLkLoc : lkNewFn.localsValidSize T = true) (hLkConv : func.calling_convention = lkNewFn.calling_convention)
    (hLkRet : lkNewFn.locals.get lkNewFn.ret = some cfg.lkTy) (hLkArgs : lkNewFn.args = [lc0]) (hLkA0 : lkNewFn.locals.get lc0 = some mode.innerTy)
    (hLkSpec : ⊢@{IProp GF} lfn_spec pc TermPost lkNewFn
      (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(mode.valOfBool false, mode.innerTy)]⌝)) (fun _ rv => iprop(⌜rv = cfg.lkValOfBool false⌝))))
    (hDtPtr : pc.env.fn_ptrs.get dtNewName = some dtNewPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtNewPtr.widen none))).run = .ret (.ok dtNewFn))
    (hDtWf : Function.Wf T dtNewFn pc.env.prog) (hDtLoc : dtNewFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtNewFn.calling_convention)
    (hDtRet : dtNewFn.locals.get dtNewFn.ret = some cfg.dtTy) (hDtArgs : dtNewFn.args = [dc0]) (hDtA0 : dtNewFn.locals.get dc0 = some H_T.semInterp.resolvedTy.ty)
    (hDtSpec : ⊢@{IProp GF} lfn_spec pc TermPost dtNewFn
      (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝)) (fun _ rv => iprop(⌜rv = cfg.dtWrapMv mv_in⌝)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexNewWpSpec cfg Inv γt_canon mtxSem br MSpecs TermPost Φ x mv_in) := by
  iapply (spinMutexNew_wp_lfn_wp_of_auth cfg Inv γt_canon mtxSem br MSpecs ms TermPost func Φ x mv_in)
  iintro %mid; exact spinMutexNew_auth_lfn_wp hwide cfg mode hm Inv γt_canon mtxSem br TermPost func lkNewFn dtNewFn lkNewName dtNewName
    ret a0 t_lk t_dt t_lk_arg lc0 dc0 b0 b1 b2 b3 b_ret bu1 bu2 b1_stmts b3_stmts retagRet x mv_in mid
    hwf hargs hret hstart hdist_lk hdist_dt hdist_arg hfret hfa0 hflk hfdt hflarg _hcompat_r hcompat_lk hcompat_dt hcompat_la hcompat_in
    hbb0 hbb1 hb1 hbb2 hbb3 hb3 hbbret lkNewPtr dtNewPtr hLkPtr hLkFrom hLkWf hLkLoc hLkConv hLkRet hLkArgs hLkA0 hLkSpec
    hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

/-! ### 3.2 `const`-Initialized `static LOCK: SpinMutex<T>` (`StaticGlobals` Literal Decoding) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Allocate a `.literal` `StaticGlobalEntry` for `static LOCK: SpinMutex<T> = SpinMutex::new(...)`
    from `global_init_res` in `|={⊤}=>` (zero `▷` laters), minting its `SpinMutexId` and `e.entryInv`. -/
theorem spinMutex_alloc_literal_entry [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon γt₀ : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gid : MiniRust.LLBC.GlobalDeclId) (symTy : Aeneas.Sym.SymTy)
    (gName : GlobalName) (g : Global) (vaultN : Namespace) (mutexId : MutexId)
    (x : H_T.HiTy) (inner_mv : MrValue) (F : CoPset) (usedLoans : List LLBC.Loan)
    (hsz : cfg.head.headSizeAndAlign.1.bytesNat = g.bytes.length)
    (hal : cfg.head.align ≤ g.align)
    (hdec : ∀ bs, initGlobalBytes T pc.env.global_ptrs g = .ret bs →
      OptionT.run (cfg.rty.ty.decode T bs) = .ret (some (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]))) :
    global_init_res T pc.env (gName, g) ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
      H_T.hiOwnVal γt₀ x inner_mv ∗
      Inv x ∗
      NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (a : SpinMutexId) (e : StaticGlobalEntry T GF Eff₀ pc),
        ⌜e.gid = gid ∧ e.symTy = symTy ∧ e.H = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br ∧
          HEq e.hiVal a ∧ e.backing = .literal gName vaultN ∧ e.staticLoan ∉ usedLoans ∧
          a.mutexId = mutexId⌝ ∗
        e.entryInv ∗ NaPool γt₀ F := by
  iintro ⟨Hinit, #Hv_in, Hx, HInv, Hpool⟩
  icases global_init_res_to_live_place_pts_raw pc.env gName g cfg.rty.ty cfg.head.headSizeAndAlign.1 cfg.head.align cfg.tuple_layout? hsz hal $$ Hinit with
    ⟨%ptr, %id, %bs, %⟨hget, hprov, hpos, _, hal_ty, hinb_end, hinb0, hinitBs, _⟩, #Hinfo, Hraw, _⟩
  ihave #Hv_lk := cfg.lk_live_pts_val_valid false; ihave #Hv_dt := (cfg.hdt_val_valid_iff inner_mv).mpr $$ Hv_in
  have hv_tup : ⊢@{IProp GF} val_valid T pc.env (cfg.dtWrapMv inner_mv) cfg.dtTy -∗ val_valid T pc.env (cfg.lkValOfBool false) cfg.lkTy -∗
      val_valid T pc.env (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) cfg.rty.ty := by
    iintro #Hvd #Hvl; rw [cfg.hrty_ty]; (conv => rhs; unfold val_valid tuple_fields_valid SpecList.len)
    isplitr; { ipureintro; rfl }; isplitr; { iexact Hvl }; (conv => rhs; unfold tuple_fields_valid); isplitr; { iexact Hvd }; (conv => rhs; unfold tuple_fields_valid); itrivial
  ihave #Hv_tup := hv_tup $$ Hv_dt Hv_lk
  ihave Hpts := live_place_pts_of_decode pc.env (cachePlace ptr) (.own 1) (.Tuple [cfg.lkValOfBool false, cfg.dtWrapMv inner_mv]) bs cfg.rty.ty (hdec bs hinitBs) $$ Hraw Hv_tup
  imod (spinMutex_alloc_ownHiPlace_of_pts cfg Inv γt_canon γt₀ mtxSem br mutexId (cachePlace ptr) x inner_mv (by simpa [cachePlace, ThinPointer.widen] using hal_ty)) $$ [Hpts Hx HInv] with
    ⟨%a, %v_mtx, %ha_id, Hhi_place⟩; · iframe Hpts Hv_in Hx HInv
  imod (lazyHiSyncPayload_alloc (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (cachePlace ptr) a vaultN ⊤ F γt₀ v_mtx CoPset.subseteq_top) $$ [Hhi_place Hpool] with ⟨Hpay, Hpool'⟩
  · iframe Hhi_place Hpool
  haveI : Persistent (PROP := IProp GF) (lazyHiSyncPayload (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (cachePlace ptr) a vaultN) :=
    @instPersistentLazyHiSyncPayload T _ hlc GF _ _ _ Eff₀ pc _ (instHiSyncSpinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (cachePlace ptr) a vaultN
  icases Hpay with #Hpay; imod (loanAddrTok_alloc_cofinite (GF := GF) usedLoans (cachePlace ptr)) with ⟨%ℓ, %hnot, #Haddr⟩; imodintro
  have hsz_b : cfg.head.headSizeAndAlign.1.bytes = (g.bytes.length : Int) := by
    change (cfg.head.headSizeAndAlign.1.raw : Int) = (g.bytes.length : Int)
    exact congrArg Int.ofNat hsz
  have hinb_sz : SpecInt.inBounds ((cachePlace ptr).ptr.thin_pointer.addr + cfg.head.headSizeAndAlign.1.bytes)
      .Unsigned (Target.ptrSize T) = true := by
    simpa [cachePlace, ThinPointer.widen, hsz_b] using hinb_end
  have hhal : cfg.head.align.isAligned (cachePlace ptr).ptr.thin_pointer.addr = true := by
    simpa [cachePlace, ThinPointer.widen] using hal_ty
  have hpos_p : 0 < (cachePlace ptr).ptr.thin_pointer.addr := by
    simpa [cachePlace, ThinPointer.widen] using hpos
  have hp_eq : (⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ : MrPlace) = cachePlace ptr := by
    cases ptr with | mk addr prov => dsimp only at hprov; subst hprov; rfl
  ihave #Hlive_inb := (live_place_inbounds_of_whole_alloc (GF := GF) id .Global ptr.addr cfg.head.headSizeAndAlign.1 g.align) $$ Hinfo
  have hlay_mtx : (spinMutexHiTyRelWithSem (Eff := Eff₀) cfg Inv γt_canon mtxSem br).semInterp.resolvedTy.ty.layout? T =
      some (.Sized cfg.head.headSizeAndAlign.1 cfg.head.align) := by
    dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]; exact cfg.tuple_layout?
  let e : StaticGlobalEntry T GF Eff₀ pc := { gid := gid, symTy := symTy, H := spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br, hiVal := a, place := cachePlace ptr, staticLoan := ℓ, backing := .literal gName vaultN }
  iexists a, e; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, HEq.rfl, rfl, hnot, ha_id⟩ }
  isplitr
  · unfold StaticGlobalEntry.entryInv; dsimp only [e]
    isplitr; { iexact Haddr }
    isplitr; { ipureintro; exact ⟨hget, rfl, rfl, hinb0⟩ }
    isplitr
    · unfold StaticPlaceInboundsFor StaticPlaceInboundsForTy; rw [hlay_mtx]
      isplitr; { ipureintro; exact ⟨hpos_p, hhal, hinb_sz⟩ }
      irevert Hlive_inb; rw [hp_eq]; iintro #Hlive_inb; iexact Hlive_inb
    · iexact Hpay
  · iexact Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- 0-step shared access to a `'static` `SpinMutex<T>` literal global from `sglob.inv`. -/
theorem spinMutex_static_mint_shrHiPlace (sglob : StaticGlobalEnv T GF Eff₀ pc)
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {e : StaticGlobalEntry T GF Eff₀ pc} {gName : GlobalName} {vaultN : Namespace} {a : SpinMutexId}
    (hmem : e ∈ sglob.entries) (hbak : e.backing = .literal gName vaultN) (hH : e.H = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) (hval : HEq e.hiVal a) (γt : LLBCThreadId) :
    sglob.inv ⊢@{IProp GF} |={⊤}=> ∃ (q : Qp) (u : LLBCVal),
      (e.staticLoan ↦addr e.place) ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q e.place a () u ∗
      StaticPlaceInboundsFor (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br) e.place ∗
      live_place_inbounds T e.place cfg.head.headSizeAndAlign.1 := by
  iintro #Hsglob
  ihave ⟨_, _, #Hinb_s⟩ := sglob.entryBounds_of_inv hmem $$ Hsglob
  imod (sglob.access_literal hmem hbak γt) $$ Hsglob with ⟨%q, %w, %u, #Haddr, Hshr⟩; imodintro; iexists q, u; isplitr; { iexact Haddr }
  cases e with | mk gid symTy H_e hiVal place staticLoan backing meta? =>
  dsimp only at hH hval; subst hH; have ha_eq : hiVal = a := eq_of_heq hval; subst ha_eq; cases w
  have hlay_mtx : (spinMutexHiTyRelWithSem (Eff := Eff₀) cfg Inv γt_canon mtxSem br).semInterp.resolvedTy.ty.layout? T =
      some (.Sized cfg.head.headSizeAndAlign.1 cfg.head.align) := by
    dsimp only [spinMutexHiTyRelWithSem]; rw [br.resolvedTy_eq]; exact cfg.tuple_layout?
  isplitl [Hshr]; { iexact Hshr }
  isplitr; { iexact Hinb_s }
  iunfold StaticPlaceInboundsFor at Hinb_s; iunfold StaticPlaceInboundsForTy at Hinb_s
  irevert Hinb_s; rw [hlay_mtx]; iintro ⟨_, #Hlive_inb⟩; iexact Hlive_inb

/-! ## Section 4: `SpinMutex::try_lock` & `SpinMutex::lock` (CAS Spin-Loop via `LCfgWP_loop`) -/
section SpinMutexLockOps

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

/-- `Option<SpinMutexGuard<'a, T>>` enum layout configuration (`noneDisc` / `someDisc`). -/
structure SpinMutexOptionGuardLayoutCfg (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) where
  variants  : SpecMap Int Variant
  discrTy   : IntType
  edisc     : Discriminator
  optSz     : Size
  optAl     : Align
  noneDisc  : Int
  someDisc  : Int
  noneTag   : SpecMap Offset (IntType × Int)
  someTag   : SpecMap Offset (IntType × Int)
  hopt_wf   : (Ty.Enum variants discrTy edisc optSz optAl).Wf T pc.env.prog
  hopt_lay  : (Ty.Enum variants discrTy edisc optSz optAl).layout? T = some (.Sized optSz optAl)
  hnone_var : variants.get noneDisc = some ⟨MiniRust.unitTy, noneTag⟩
  hsome_var : variants.get someDisc = some ⟨gcfg.guardTy, someTag⟩

def SpinMutexOptionGuardLayoutCfg.optTy {cfg : SpinMutexLayoutCfg T pc H_T} {gcfg : SpinMutexGuardLayoutCfg T cfg}
    (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg) : Ty :=
  .Enum ocfg.variants ocfg.discrTy ocfg.edisc ocfg.optSz ocfg.optAl

theorem sm_hd_lk (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (lkPt : PointeeInfo) (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pos : cfg.lkSz.bytesNat > 0) (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) :
    let D_inb := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
    D_inb ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (placeOffset p_mtx cfg.off_lk).ptr) (.Ptr (.Ref .Immutable lkPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_inb }} := by
  intro D_inb
  refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env (placeOffset p_mtx cfg.off_lk).ptr (.Ref .Immutable lkPt) lkPt cfg.lkSz _ _ rfl (by rw [hlk_pt_lay]; rfl) ?_
  iintro ⟨#Hinb_l, Hs⟩; ihave #Hinb_lk := (live_place_inbounds_offset p_mtx cfg.head.headSizeAndAlign.1 cfg.off_lk cfg.lkSz hfit_lk) $$ Hinb_l
  icases spinMutex_shrHiPlace_lk_inbounds_vs cfg Inv γt_canon mtxSem br γt q p_mtx a u hlk_pos $$ Hinb_lk Hs with ⟨%dq, Hpi, Hbk⟩
  imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; isplitr; { iexact Hinb_l }; iapply Hbk $$ Hpi'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sm_vs_mtx_shr (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (hlk_pos : cfg.lkSz.bytesNat > 0) :
    let D_inb := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
    D_inb ⊢@{IProp GF} ∃ dq : DFrac, ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq ∗ (ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq -∗ D_inb) := by
  iintro ⟨#Hinb_l, Hs⟩; icases spinMutex_shrHiPlace_ptr_inbounds_vs cfg Inv γt_canon mtxSem br γt q p_mtx a u hlk_pos $$ Hinb_l Hs with ⟨%dq, Hpi, Hbk⟩
  iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; isplitr; { iexact Hinb_l }; iapply Hbk $$ Hpi'

theorem sm_hd_mtx_shr (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace)
    (a : SpinMutexId) (u : LLBCVal) (hlk_pos : cfg.lkSz.bytesNat > 0) (hmeta_m : p_mtx.ptr.metadata = none) :
    let D_inb := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
    D_inb ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_inb }} := by
  refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_mtx.ptr (.Ref .Immutable gcfg.mtxPointee) gcfg.mtxPointee cfg.head.headSizeAndAlign.1 _ _ rfl (by rw [gcfg.hmtx_pt_lay, hmeta_m]; rfl) ?_
  iintro HD; icases sm_vs_mtx_shr cfg Inv γt_canon mtxSem br γt q p_mtx a u hlk_pos $$ HD with ⟨%dq, Hpi, Hbk⟩
  imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hbk $$ Hpi'

theorem sm_hd_guard_shr (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId) (q : Qp) (p_mtx : MrPlace)
    (a : SpinMutexId) (u : LLBCVal) (hlk_pos : cfg.lkSz.bytesNat > 0) (hmeta_m : p_mtx.ptr.metadata = none) :
    let D_inb := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
    D_inb ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_inb }} := by
  rw [gcfg.hguard_ty]
  iapply (iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost tid pc.env [.Ptr p_mtx.ptr] [(Size.ZERO, .Ptr (.Ref .Immutable gcfg.mtxPointee))] gcfg.guardHead)
  iapply (iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env (.Ptr p_mtx.ptr) [] Size.ZERO (.Ptr (.Ref .Immutable gcfg.mtxPointee)) [] _ _ _
    (sm_hd_mtx_shr cfg gcfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u hlk_pos hmeta_m))
  iintro HD; iapply (iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost tid pc.env); iexact HD

theorem sm_hd_guard_rel_mtx (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId)
    (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace) (x : H_T.HiTy) (hlk_pos : cfg.lkSz.bytesNat > 0) (hmeta_m : p_mtx.ptr.metadata = none)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
      {{ fun () => spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) }} := by
  refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_mtx.ptr (.Ref .Immutable gcfg.mtxPointee) gcfg.mtxPointee cfg.head.headSizeAndAlign.1 _ _ rfl (by rw [gcfg.hmtx_pt_lay, hmeta_m]; rfl) ?_
  iintro Hg; icases spinMutexGuardRel_ptr_inbounds_vs cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hlk_pos $$ Hg with ⟨%dq, Hpi, Hbk⟩
  imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hbk $$ Hpi'

/-- Helper spec & `lfn_wp` proof for `compare_exchange(false, true, Acquire, Relaxed)` over `sm_cas_args_int_place`. -/
noncomputable def spinMutexTryAcquireSpec (cfg : SpinMutexLayoutCfg T pc H_T) (_mode : SpinMutexAtomicMode T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (lkPt : PointeeInfo) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_lk).ptr, .Ptr (.Ref .Immutable lkPt))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1))
    (fun γt rv => iprop(∃ locked_now : Bool, ⌜rv = .Int (if locked_now then 1 else 0)⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ (if !locked_now then spinMutexGuardTok a else emp)))

theorem spinMutexTryAcquire_lfn_wp (hwide : Target.WidePtrWf T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg) (hle_atom : mode.atomicAl ≤ mode.al)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (lkPt : PointeeInfo)
    (ret a0 t_cur t_new : LocalName) (b0 b1 : BbName) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (_hlk_pt_inh : lkPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none)
    (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_cur ≠ ret ∧ t_cur ≠ a0 ∧ t_new ≠ ret ∧ t_new ≠ a0 ∧ t_new ≠ t_cur)
    (hfret : func.locals.get ret = some (.Int mode.casIntTy)) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hftc : func.locals.get t_cur = some (.Int mode.casIntTy)) (hftn : func.locals.get t_new = some (.Int mode.casIntTy))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_cur, .StorageLive t_new,
        .Assign (.Local t_cur) (.Constant (.Int 0) (.Int mode.casIntTy)),
        .Assign (.Local t_new) (.Constant (.Int 1) (.Int mode.casIntTy))],
      .Intrinsic .AtomicCompareExchange [.Load (.Local a0), .Load (.Local t_cur), .Load (.Local t_new)] (.Local ret) (some b1), .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t_new, .StorageDead t_cur], .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hlay_cas := mode.hlay_cas (T := T)
  have hsz_cas : Target.validSize T mode.sz = true := ty_wf_layout_sized_validSize T pc.env.prog (.Int mode.casIntTy) mode.sz mode.al hwf_ret hlay_cas
  have hno_cas : (Ty.Int mode.casIntTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  have hrep0 := mode.hrep0_cas (T := T); have hrep1 := mode.hrep1_cas (T := T)
  let p_lk := placeOffset p_mtx cfg.off_lk
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref .Immutable lkPt)) (.Int mode.casIntTy) (Target.ptrSize T) mode.sz (Target.ptrAlign T) mode.al
    (.Ptr p_lk.ptr) (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)
    (fun γt => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 hlay_cas (fun γt args => by
      dsimp only [spinMutexTryAcquireSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%ha, Hs, #Hi⟩, Hp⟩; isplitr; { ipureintro; exact ha }; iframe Hs Hi Hp) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hshr, #Hinb_m, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  have hconst_ev : ∀ (i : Int) (th : Thread (BasicMem T)), ⊢@{IProp GF} WPi (embedLangStep tid (th.evalValueLang pc.env (.Constant (.Int i) (.Int mode.casIntTy))).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ res, ⌜res = ((.Int i, .Int mode.casIntTy), th)⌝ }} := fun i th => by
    rw [evalValueLang_constant_int, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
  have hval_cas : ∀ i : Int, mode.casIntTy.canRepresent i = true → ⊢@{IProp GF} val_valid T pc.env (.Int i) (.Int mode.casIntTy) := fun i hr => by unfold val_valid; ipureintro; exact hr
  let D_lk := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hd_lk := sm_hd_lk cfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u lkPt hlk_pt_lay hlk_pos hfit_lk
  have hd_cas : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int 0) (.Int mode.casIntTy)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Int 0) (.Int mode.casIntTy) hno_cas); iapply (hval_cas 0 hrep0)
  -- 1. Validate a0, StorageLive t_cur, t_new, Assign constants
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Immutable lkPt)) p0 (.Ptr p_lk.ptr) D_lk
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_lk)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_lk]; isplitr; { iexact Hinb_m }; iexact Hshr }
  iintro Hp0 ⟨_, Hshr⟩; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone_c : fr0.locals.get t_cur = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_cur (.Int mode.casIntTy) mode.sz mode.al hbb0 rfl rfl hftc hlay_cas hnone_c hsz_cas hsorted)
  inext; iintro %id_c %addr_c %⟨_, _, _, hsorted1, hperm1⟩ Htok_c Hun_c; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_c : ThinPointer (BasicProvenance Unit) := { addr := addr_c, provenance := some (id_c, ()) }
  have hperm1' : (fr0.locals.insertOnly t_cur p_c).entries.Perm [(t_cur, p_c), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone_n : (fr0.locals.insertOnly t_cur p_c).get t_new = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := fr0.locals.insertOnly t_cur p_c, next_stmt := 2 } up _ t_new (.Int mode.casIntTy) mode.sz mode.al hbb0 rfl rfl hftn hlay_cas hnone_n hsz_cas hsorted1)
  inext; iintro %id_n %addr_n %⟨_, _, _, hsorted2, hperm2⟩ Htok_n Hun_n; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_cur p_c, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_n : ThinPointer (BasicProvenance Unit) := { addr := addr_n, provenance := some (id_n, ()) }
  let locs2 := (fr0.locals.insertOnly t_cur p_c).insertOnly t_new p_n
  have hperm2' : locs2.entries.Perm [(t_new, p_n), (t_cur, p_c), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  iapply (sm_lcfg_assign_const_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs2, next_stmt := 3 } up _ t_cur (.Int 0) (.Int mode.casIntTy) (.Int 0) p_c hbb0 rfl rfl hftc (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ret (hval_cas 0 hrep0) (hconst_ev 0))
  inext; isplitl [Hun_c]; { iexact Hun_c }; iintro Hpt_c; rw [show ({ fr0 with locals := locs2, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
  iapply (sm_lcfg_assign_const_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs2, next_stmt := 4 } up _ t_new (.Int 1) (.Int mode.casIntTy) (.Int 1) p_n hbb0 rfl rfl hftn (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ret (hval_cas 1 hrep1) (hconst_ev 1))
  inext; isplitl [Hun_n]; { iexact Hun_n }; iintro Hpt_n; rw [show ({ fr0 with locals := locs2, next_stmt := 4 } : StackFrame (BasicMem T)).next_stmt + 1 = 5 from rfl]
  -- 2. AtomicCompareExchange
  let frCas : StackFrame (BasicMem T) := { fr0 with locals := locs2, next_stmt := 5 }
  have hp_lk_w : ({ ptr := p_lk.ptr.thin_pointer.widen none, aligned := true } : MrPlace) = p_lk := by cases p_mtx with | mk pr ab => cases pr with | mk tp md => dsimp only at hmeta_m hal_m; subst hmeta_m hal_m; simp [p_lk, placeOffset, ThinPointer.widen]
  have hp_lk_thin : (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.widen none = (placeOffset p_mtx cfg.off_lk).ptr := by cases p_mtx with | mk pr ab => cases pr with | mk tp md => dsimp only at hmeta_m; subst hmeta_m; simp [placeOffset, ThinPointer.widen]
  let P_cas : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int mode.casIntTy) ∗
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗
    live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 0) (.Int mode.casIntTy) ∗
    live_place_pts T pc.env { ptr := p_n.widen none, aligned := true } (.own 1) (.Int 1) (.Int mode.casIntTy) ∗
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
    live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (.Int mode.casIntTy) ∗
    stackSlotTok T id_ret .Stack ret_ptr.addr mode.sz mode.al ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗ stackSlotTok T id_n .Stack p_n.addr mode.sz mode.al ∗ NaPool γt (↑unsyncN) ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val (.Int mode.casIntTy) -∗ threadWP pc.env TermPost tid caller_th'))
  iapply (sm_cas_args_int_place hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frCas up _
    [.Load (.Local a0), .Load (.Local t_cur), .Load (.Local t_new)] (.Local ret) b1 cfg mode hm hle_atom Inv γt_canon mtxSem br q p_mtx a u (.Ptr (.Ref .Immutable lkPt)) hal_m hmeta_m hwf_ret hbb0 rfl rfl P_cas ?_)
  · dsimp only [P_cas]; iintro ⟨Hun_ret, Hp0, Hpt_c, Hpt_n, Hshr, #Hinb_p, HdstU, Htok_ret, Htok0, Htok_c, Htok_n, Hpu, Hcont⟩
    ihave Hpl_ret := sm_lplace_local κ γt γf TermPost tid F (callers ++ [caller_fr]) frCas up ret (.Int mode.casIntTy) ret_ptr hfret (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp))
    iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun_ret Hp0 Hpt_c Hpt_n Hshr HdstU Htok_ret Htok0 Htok_c Htok_n Hpu Hcont] Hpl_ret
    iintro %rp %rty ⟨%hrp, %hrty⟩; subst hrp hrty; isplitr; { ipureintro; rfl }; isplitl [Hun_ret]; { iexact Hun_ret }
    let rest_args := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (.Int mode.casIntTy) ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr mode.sz mode.al ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗ stackSlotTok T id_n .Stack p_n.addr mode.sz mode.al ∗ NaPool γt (↑unsyncN) ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val (.Int mode.casIntTy) -∗ threadWP pc.env TermPost tid caller_th'))
    iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ (.Load (.Local a0)) [.Load (.Local t_cur), .Load (.Local t_new)] _ iprop(live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗ D_lk ∗ live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 0) (.Int mode.casIntTy) ∗ live_place_pts T pc.env { ptr := p_n.widen none, aligned := true } (.own 1) (.Int 1) (.Int mode.casIntTy) ∗ rest_args) ?_)
    · iintro ⟨Hp0, ⟨#Hinb_p, Hshr⟩, Hpt_c, Hpt_n, Hrest⟩; unfold LValWP; iintro Hf Hpo
      ihave Hld0 := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := (callers ++ [caller_fr]) ++ [frCas], state := .Enabled, unwind_payloads := up } pc.env frCas a0 (.Ptr (.Ref .Immutable lkPt)) p0 (.own 1) (.Ptr p_lk.ptr) D_lk (Thread.curFrame_append_singleton ..) hfa0 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_a0 hd_lk $$ [Hp0 Hshr]; · iframe Hp0; dsimp only [D_lk]; isplitr; { iexact Hinb_p }; iexact Hshr
      iapply wpi_wand $$ Hld0; iintro %r0 ⟨%hr0, Hp0', ⟨_, Hshr'⟩⟩; subst hr0; isplitr; { ipureintro; rfl }; iframe Hf Hpo
      iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ (.Load (.Local t_cur)) [.Load (.Local t_new)] _ iprop(live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 0) (.Int mode.casIntTy) ∗ live_place_pts T pc.env { ptr := p_n.widen none, aligned := true } (.own 1) (.Int 1) (.Int mode.casIntTy) ∗ live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ rest_args) ?_)
      · iintro ⟨Hpt_c, Hpt_n, Hp0', Hshr', Hrest⟩; unfold LValWP; iintro Hf Hpo
        ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := (callers ++ [caller_fr]) ++ [frCas], state := .Enabled, unwind_payloads := up } pc.env frCas t_cur (.Int mode.casIntTy) p_c (.own 1) (.Int 0) (Thread.curFrame_append_singleton ..) hftc (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ret hno_cas $$ Hpt_c
        iapply wpi_wand $$ Hld1; iintro %r1 ⟨%hr1, Hpt_c'⟩; subst hr1; isplitr; { ipureintro; rfl }; iframe Hf Hpo
        iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ (.Load (.Local t_new)) [] _ iprop(live_place_pts T pc.env { ptr := p_n.widen none, aligned := true } (.own 1) (.Int 1) (.Int mode.casIntTy) ∗ live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 0) (.Int mode.casIntTy) ∗ live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ rest_args) ?_)
        · iintro ⟨Hpt_n, Hpt_c', Hp0', Hshr', Hrest⟩; unfold LValWP; iintro Hf Hpo
          ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := (callers ++ [caller_fr]) ++ [frCas], state := .Enabled, unwind_payloads := up } pc.env frCas t_new (.Int mode.casIntTy) p_n (.own 1) (.Int 1) (Thread.curFrame_append_singleton ..) hftn (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ret hno_cas $$ Hpt_n
          iapply wpi_wand $$ Hld2; iintro %r2 ⟨%hr2, Hpt_n'⟩; subst hr2; isplitr; { ipureintro; rfl }; iframe Hf Hpo
          iapply LValTypedListWP_nil_post; rw [hp_lk_thin]; isplitr; { ipureintro; rfl }; isplitl [Hshr']; { iexact Hshr' }
          iintro %locked_now Hshr'' Hgtok Hret_pts
          dsimp only [rest_args]; icases Hrest with ⟨_, HdstU, Htok_ret, Htok0, Htok_c, Htok_n, Hpu, Hcont⟩
          let frB1 := frCas.jumpToBlock b1
          iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up _ t_new (.Int mode.casIntTy) mode.sz mode.al p_n id_n (.Int 1) hbb1 rfl rfl hftn hlay_cas hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) rfl)
          inext; isplitl [Htok_n]; { iexact Htok_n }; isplitl [Hpt_n']; { iexact Hpt_n' }; iintro %locs3 %⟨hsorted3, hperm3_raw⟩; rw [show frB1.next_stmt + 1 = 1 from rfl]
          have hperm3 : locs3.entries.Perm [(t_cur, p_c), (ret, ret_ptr), (a0, p0)] := (hperm3_raw.symm.trans hperm2').cons_inv
          iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frB1 with locals := locs3, next_stmt := 1 } up _ t_cur (.Int mode.casIntTy) mode.sz mode.al p_c id_c (.Int 0) hbb1 rfl rfl hftc hlay_cas hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) rfl)
          inext; isplitl [Htok_c]; { iexact Htok_c }; isplitl [Hpt_c']; { iexact Hpt_c' }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩; rw [show ({ frB1 with locals := locs3, next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
          have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3).cons_inv
          let frEnd : StackFrame (BasicMem T) := { frB1 with locals := locs4, next_stmt := 2 }
          have hfn_end : frEnd.func = func := rfl
          have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm4
          have hd_ret_cas : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int (if locked_now then 1 else 0)) (.Int mode.casIntTy)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
            iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env _ _ hno_cas); unfold val_valid; ipureintro; cases locked_now <;> first | exact hrep1 | exact hrep0
          iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr (.Int mode.casIntTy) (.Int (if locked_now then 1 else 0)) id_ret mode.sz mode.al [(a0, p0)] emp hbb1 rfl rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted4 hperm_end hprov_ret hlay_cas hwf_ret hd_ret_cas)
          isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hret_pts]; { iexact Hret_pts }
          isplitl [Htok0 Hp0']; { dsimp only [listSep]; isplitl [Htok0 Hp0']; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0' }; itrivial }
          isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
          iapply Hcont $$ [] [Hshr'' Hgtok Hpu] Hpo_f Hc_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
          dsimp only [spinMutexTryAcquireSpec, spinMutexUnsyncSpec]; isplitr [Hpu]; { iexists locked_now; isplitr; { ipureintro; rfl }; iframe Hshr'' Hgtok }; iexact Hpu
        · dsimp only [rest_args]; iframe Hpt_n Hpt_c' Hp0' Hshr' Hrest
      · dsimp only [rest_args]; iframe Hpt_c Hpt_n Hp0' Hshr' Hrest
    · dsimp only [rest_args, D_lk]; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { isplitr; { iexact Hinb_p }; iexact Hshr }; iframe Hpt_c Hpt_n HdstU Htok_ret Htok0 Htok_c Htok_n Hpu Hcont; iexact Hinb_p
  · inext; dsimp only [P_cas]; iframe Hun_ret Hp0 Hpt_c Hpt_n Hshr HdstU Htok_ret Htok0 Htok_c Htok_n Hpu Hcont; iexact Hinb_m

/-- `NaPool`-absorbing `Auth` `LFnSpec` for `SpinMutex::try_lock(&'a self) -> Option<SpinMutexGuard<'a, T>>`. -/
noncomputable def spinMutexTryLockAuthSpec {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1))
    (fun γt rv => iprop(∃ acquired : Bool, ⌜rv = .Variant (if acquired then ocfg.someDisc else ocfg.noneDisc) (if acquired then .Tuple [.Ptr p_mtx.ptr] else unitValue)⌝ ∗
      if acquired then ∃ x : H_T.HiTy, spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) else (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u))

/-- Consuming-polarity `wpWith`-coupled `LFnSpec` for `SpinMutex::try_lock(&'a self)`. -/
noncomputable def spinMutexTryLockWpSpec {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_try_lock_itree (Eff := Eff) a.mutexId) Φ))
    (fun γt rv => iprop(∃ acquired : Bool, ⌜rv = .Variant (if acquired then ocfg.someDisc else ocfg.noneDisc) (if acquired then .Tuple [.Ptr p_mtx.ptr] else unitValue)⌝ ∗
      (if acquired then ∃ x : H_T.HiTy, spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ Φ (some ⟨a.mutexId, x⟩)
       else (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ Φ none)))

theorem spinMutexTryLock_wp_lfn_wp_of_auth {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs) (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) :
    lfn_wp pc TermPost func (spinMutexTryLockAuthSpec cfg gcfg ocfg Inv γt_canon mtxSem br q p_mtx a u) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexTryLockWpSpec cfg gcfg ocfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_mtx a u) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => iprop(wpWith MSpecs ⊤ TermPost (spin_mutex_try_lock_itree (Eff := Eff) a.mutexId) Φ)) ?_ ?_
  · intro γt args; dsimp only [spinMutexTryLockWpSpec, spinMutexTryLockAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hs, #Hi, Hwp⟩, Hp⟩; imodintro; isplitr [Hwp]; { isplitl [Hs]; { isplitr; { ipureintro; exact ha }; iframe Hs Hi }; iexact Hp }; iexact Hwp
  · intro γt rv; dsimp only [spinMutexTryLockWpSpec, spinMutexTryLockAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%acq, %hrv, Hres⟩, Hpu⟩, Hwp⟩
    cases acq
    · simp only [Bool.false_eq_true, ↓reduceIte] at *; imod (wpWith_spin_mutex_try_lock_none_consume ms a.mutexId Φ) $$ Hwp with HΦ
      imodintro; isplitr [Hpu]; { iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; isplitr; { ipureintro; exact hrv }; iframe Hres HΦ }; iexact Hpu
    · simp only [↓reduceIte] at *; icases Hres with ⟨%x, Hgd⟩
      imod (wpWith_spin_mutex_try_lock_some_consume ms a.mutexId x Φ) $$ Hwp with HΦ
      imodintro; isplitr [Hpu]; { iexists true; simp only [↓reduceIte]; isplitr; { ipureintro; exact hrv }; iexists x; iframe Hgd HΦ }; iexact Hpu

/-- `NaPool`-absorbing `Auth` `LFnSpec` for `SpinMutex::lock(&'a self) -> SpinMutexGuard<'a, T>`. -/
noncomputable def spinMutexLockAuthSpec {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1))
    (fun γt rv => iprop(⌜rv = .Tuple [.Ptr p_mtx.ptr]⌝ ∗ ∃ x : H_T.HiTy, spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])))

/-- Consuming-polarity `wpWith`-coupled `LFnSpec` for `SpinMutex::lock(&'a self)`. -/
noncomputable def spinMutexLockWpSpec {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Immutable gcfg.mtxPointee))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_lock_itree (Eff := Eff) a.mutexId) Φ))
    (fun γt rv => iprop(⌜rv = .Tuple [.Ptr p_mtx.ptr]⌝ ∗
      ∃ x : H_T.HiTy, spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ Φ ⟨a.mutexId, x⟩))

theorem spinMutexLock_wp_lfn_wp_of_auth {H_T : HiTyRel T GF Eff₀ pc} (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs) (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) :
    lfn_wp pc TermPost func (spinMutexLockAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_mtx a u) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexLockWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_mtx a u) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => iprop(wpWith MSpecs ⊤ TermPost (spin_mutex_lock_itree (Eff := Eff) a.mutexId) Φ)) ?_ ?_
  · intro γt args; dsimp only [spinMutexLockWpSpec, spinMutexLockAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hs, #Hi, Hwp⟩, Hp⟩; imodintro; isplitr [Hwp]; { isplitl [Hs]; { isplitr; { ipureintro; exact ha }; iframe Hs Hi }; iexact Hp }; iexact Hwp
  · intro γt rv; dsimp only [spinMutexLockWpSpec, spinMutexLockAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%hrv, Hres⟩, Hpu⟩, Hwp⟩; icases Hres with ⟨%x, Hgd⟩
    imod (wpWith_spin_mutex_lock_consume ms a.mutexId x Φ) $$ Hwp with HΦ
    imodintro; isplitr [Hpu]; { isplitr; { ipureintro; exact hrv }; iexists x; iframe Hgd HΦ }; iexact Hpu

/-- Shared preamble for `try_lock` & `lock`: validates `a0 : &SpinMutex<T>`, allocates `(t_lk_ref, t_cas)`, and projects `t_lk_ref := &(*a0).lock`. -/
private theorem sm_spinMutex_enter_lock_ref (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (mode : SpinMutexAtomicMode T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr0 : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ret a0 t_lk_ref t_cas : LocalName) (b0 : BbName) (b0_term : Terminator) (lkPt : PointeeInfo) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr) (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true)
    (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true) (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true) (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true) (hsz_cas : Target.validSize T mode.sz = true) (hlay_cas : (Ty.Int mode.casIntTy).layout? T = some (.Sized mode.sz mode.al))
    (hdist : t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_cas ≠ ret ∧ t_cas ≠ a0 ∧ t_cas ≠ t_lk_ref)
    (hfa0 : fr0.func.locals.get a0 = some (.Ptr (.Ref .Immutable gcfg.mtxPointee))) (hf_ref : fr0.func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hf_cas : fr0.func.locals.get t_cas = some (.Int mode.casIntTy))
    (hwf_a0 : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).Wf T pc.env.prog) (hwf_ref : (Ty.Ptr (.Ref .Immutable lkPt)).Wf T pc.env.prog)
    (hbb0 : fr0.func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk_ref, .StorageLive t_cas,
        .Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))], b0_term, .Regular⟩)
    (hnb0 : fr0.next_block = b0) (hns0 : fr0.next_stmt = 0) (hsorted0 : specMapSorted fr0.locals) (hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0)]) :
    let p_lk := placeOffset p_mtx cfg.off_lk
    (live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      (∀ p_lkr p_c id_lkr id_c locs2, ⌜p_lkr.provenance = some (id_lkr, ()) ∧ p_c.provenance = some (id_c, ()) ∧ specMapSorted locs2 ∧ locs2.entries.Perm [(t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)]⌝ -∗
        stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) -∗ stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al -∗
        live_place_pts T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) -∗
        live_place_pts_uninit T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int mode.casIntTy) -∗
        live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) -∗
        (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr0 with locals := locs2, next_stmt := 4 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up } := by
  intro p_lk; have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_ref : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  have hsz_ptr : Target.validSize T (Target.ptrSize T) = true := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Ref .Immutable lkPt)) _ _ hwf_ref hlay_ref
  have hbb0' : fr0.func.blocks.get fr0.next_block = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk_ref, .StorageLive t_cas,
      .Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))], b0_term, .Regular⟩ := by rw [hnb0]; exact hbb0
  iintro ⟨Hp0, Hshr, #Hinb_m, Hcont⟩
  let D_inb := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hvs_m := sm_vs_mtx_shr cfg Inv γt_canon mtxSem br γt q p_mtx a u hlk_pos
  let hd_m := sm_hd_mtx_shr cfg gcfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u hlk_pos hmeta_m
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ callers fr0 up _ a0 true (.Ptr (.Ref .Immutable gcfg.mtxPointee)) p0 (.Ptr p_mtx.ptr) D_inb hbb0' (by rw [hns0]; rfl) (by rw [hns0]; rfl) hfa0 (specMap_get_of_perm_sorted hsorted0 hperm0 (by simp)) hwf_a0 hd_m)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }; iintro Hp0 ⟨_, Hshr⟩; rw [show fr0.next_stmt + 1 = 1 from by rw [hns0]; rfl]
  have hnone1 : fr0.locals.get t_lk_ref = none := specMap_get_none_of_perm_not_mem hsorted0 hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ callers { fr0 with next_stmt := 1 } up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0' rfl rfl hf_ref hlay_ref hnone1 hsz_ptr hsorted0)
  inext; iintro %id_lkr %addr_lkr %⟨_, _, _, hsorted1, hperm1⟩ Htok_lkr Hun_lkr; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_lkr : ThinPointer (BasicProvenance Unit) := { addr := addr_lkr, provenance := some (id_lkr, ()) }
  have hperm1' : (fr0.locals.insertOnly t_lk_ref p_lkr).entries.Perm [(t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone2 : (fr0.locals.insertOnly t_lk_ref p_lkr).get t_cas = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ callers { fr0 with locals := fr0.locals.insertOnly t_lk_ref p_lkr, next_stmt := 2 } up _ t_cas (.Int mode.casIntTy) mode.sz mode.al hbb0' rfl rfl hf_cas hlay_cas hnone2 hsz_cas hsorted1)
  inext; iintro %id_c %addr_c %⟨_, _, _, hsorted2, hperm2⟩ Htok_c Hun_c; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_lk_ref p_lkr, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_c : ThinPointer (BasicProvenance Unit) := { addr := addr_c, provenance := some (id_c, ()) }
  let locs2 := (fr0.locals.insertOnly t_lk_ref p_lkr).insertOnly t_cas p_c
  have hperm2' : locs2.entries.Perm [(t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  iapply (sm_lcfg_assign_addrOf_field_deref_ref_local_uninit hwide κ γt γf TermPost tid _ callers { fr0 with locals := locs2, next_stmt := 3 } up _ t_lk_ref a0 .Immutable gcfg.mtxPointee cfg.rty.ty
    [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head 0 cfg.off_lk cfg.lkTy (.Ref .Immutable lkPt) cfg.head.headSizeAndAlign.1 cfg.lkSz cfg.head.align cfg.lkAl p_lkr p0 p_mtx D_inb
    hbb0' rfl rfl hf_ref (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ref hwf_a0 cfg.hrty_ty cfg.tuple_layout?
    gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh (Int.le_refl 0) (by simp [SpecList.len]) rfl cfg.hlk_lay hfit_lk hinb_off_lk hal_m hmeta_m hpos_m hal_addr_m hinb_m hf_lk_inb hsz_inb_m hvs_m
    (Or.inr ⟨.Immutable, lkPt, rfl, hlk_pt_lay, hlk_pt_inh, hlk_al_addr, hsz_inb_lk⟩))
  inext; isplitl [Hun_lkr]; { iexact Hun_lkr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }
  iintro Hpt_lkr Hp0 ⟨_, Hshr⟩; rw [show ({ fr0 with locals := locs2, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
  iapply Hcont $$ %p_lkr %p_c %id_lkr %id_c %locs2 [] Htok_lkr Htok_c Hpt_lkr Hun_c Hp0 Hshr
  ipureintro; exact ⟨rfl, rfl, hsorted2, hperm2'⟩

/-- `lfn_wp` verification of `SpinMutex::try_lock(&'a self) -> Option<SpinMutexGuard<'a, T>>`. -/
theorem spinMutexTryLock_auth_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (mode : SpinMutexAtomicMode T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func casFn : Function) (casName : FnName) (lkPt : PointeeInfo)
    (ret a0 t_lk_ref t_cas t_guard c0 : LocalName) (b0 b1 b_ok b_fail bu : BbName) (u_opt : Option BbName) (cases : SpecMap Int BbName) (b1_stmts : List Statement)
    (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr) (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true)
    (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true) (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true) (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true) (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_cas ≠ ret ∧ t_cas ≠ a0 ∧ t_cas ≠ t_lk_ref ∧ t_guard ≠ ret ∧ t_guard ≠ a0 ∧ t_guard ≠ t_lk_ref ∧ t_guard ≠ t_cas)
    (hfret : func.locals.get ret = some ocfg.optTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hf_ref : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hf_cas : func.locals.get t_cas = some (.Int mode.casIntTy)) (hf_gd : func.locals.get t_guard = some gcfg.guardTy)
    (_hcompat_r : checkAbiCompatibility ocfg.optTy ocfg.optTy = .ret true) (hcompat_cas : checkAbiCompatibility (.Int mode.casIntTy) (.Int mode.casIntTy) = .ret true)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk_ref, .StorageLive t_cas,
        .Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))],
      .Call (.Constant (.FnPointer casName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_ref)] (.Local t_cas) (some b1) u_opt, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Switch (.Load (.Local t_cas)) cases bu, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_cas) false])
    (hcases0 : cases.get 0 = some b_ok) (hcases1 : cases.get 1 = none ∧ bu = b_fail)
    (hbb_ok : func.blocks.get b_ok = some ⟨[.StorageLive t_guard, .Assign (.Local t_guard) (.Tuple [.Load (.Local a0)] gcfg.guardTy),
        .Assign (.Local ret) (.Variant ocfg.someDisc (.Load (.Local t_guard)) ocfg.optTy), .StorageDead t_guard, .StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩)
    (hbb_fail : func.blocks.get b_fail = some ⟨[.Assign (.Local ret) (.Variant ocfg.noneDisc (.Tuple [] MiniRust.unitTy) ocfg.optTy),
        .StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩)
    (casPtr : ThinPointer (BasicProvenance Unit)) (hCasPtr : pc.env.fn_ptrs.get casName = some casPtr) (hCasFrom : (pc.env.fnFromPtr (.Ptr (casPtr.widen none))).run = .ret (.ok casFn))
    (hCasWf : Function.Wf T casFn pc.env.prog) (hCasLoc : casFn.localsValidSize T = true) (hCasConv : func.calling_convention = casFn.calling_convention)
    (hCasRet : casFn.locals.get casFn.ret = some (.Int mode.casIntTy)) (hCasArgs : casFn.args = [c0]) (hCasA0 : casFn.locals.get c0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hCasSpec : ⊢@{IProp GF} lfn_spec pc TermPost casFn (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexTryLockAuthSpec cfg gcfg ocfg Inv γt_canon mtxSem br q p_mtx a u) := by
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1; have hwf_ref := (Function.wf_locals_get hwf hf_ref).1
  have hwf_cas := (Function.wf_locals_get hwf hf_cas).1; have hwf_opt : ocfg.optTy.Wf T pc.env.prog := ocfg.hopt_wf
  have hlay_cas := mode.hlay_cas (T := T)
  have hmk_m : (PtrType.Ref .Immutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_m]
  have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_ref : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  have hsz_cas := ty_wf_layout_sized_validSize T pc.env.prog (.Int mode.casIntTy) mode.sz mode.al hwf_cas hlay_cas
  have hsz_gd := ty_wf_layout_sized_validSize T pc.env.prog gcfg.guardTy _ _ gcfg.hguard_wf gcfg.hguard_lay
  have hno_cas : (Ty.Int mode.casIntTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_unit : MiniRust.unitTy.hasNoSafePtrs = true := by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hrep0 := mode.hrep0_cas (T := T); have hrep1 := mode.hrep1_cas (T := T)
  let p_lk := placeOffset p_mtx cfg.off_lk
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ocfg.optTy (Target.ptrSize T) ocfg.optSz (Target.ptrAlign T) ocfg.optAl
    (.Ptr p_mtx.ptr) (spinMutexTryLockAuthSpec cfg gcfg ocfg Inv γt_canon mtxSem br q p_mtx a u)
    (fun γt => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 ocfg.hopt_lay (fun γt args => by
      dsimp only [spinMutexTryLockAuthSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%ha, Hs, #Hi⟩, Hp⟩; isplitr; { ipureintro; exact ha }; iframe Hs Hi Hp) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hshr, #Hinb_m, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  iapply (sm_spinMutex_enter_lock_ref hwide cfg gcfg mode Inv γt_canon mtxSem br TermPost κ γt γf tid _ (callers ++ [caller_fr]) fr0 up
    ret a0 t_lk_ref t_cas b0 _ lkPt q p_mtx a u ret_ptr p0 hlk_pt_lay hlk_pt_inh hlk_pos hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_lk hinb_off_lk hf_lk_inb hlk_al_addr hsz_inb_m hsz_inb_lk hsz_cas hlay_cas
    ⟨hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1⟩ hfa0 hf_ref hf_cas hwf_a0 hwf_ref hbb0 rfl rfl hsorted hperm0)
  isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb_m }
  iintro %p_lkr %p_c %id_lkr %id_c %locs2 %⟨hpr_lkr, hpr_c, hsorted2, hperm2⟩ Htok_lkr Htok_c Hpt_lkr Hun_c Hp0 Hshr
  let D_lk := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hd_lk := sm_hd_lk cfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u lkPt hlk_pt_lay hlk_pos hfit_lk
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs2, next_stmt := 4 } up _ casName casFn casPtr t_lk_ref t_cas c0
    (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) (.Int mode.casIntTy) (.Int mode.casIntTy) p_lkr p_c (.Ptr p_lk.ptr) b1 u_opt
    (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u) D_lk (NaPool γt (↑unsyncN)) iprop(emp)
    hbb0 rfl rfl hf_ref (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_ref hf_cas (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hCasPtr hCasFrom hCasWf hCasLoc hCasConv hCasRet hcompat_cas hCasArgs hCasA0 hcompat_ref hd_lk
    (by iintro ⟨⟨#Hinb_l, Hs⟩, Hp⟩; dsimp only [spinMutexTryAcquireSpec, spinMutexUnsyncSpec]; isplitl [Hs Hp]; { isplitr [Hp]; { isplitr; { ipureintro; rfl }; isplitl [Hs]; { iexact Hs }; iexact Hinb_l }; iexact Hp }; itrivial))
  inext; isplitl [Hun_c]; { iexact Hun_c }; isplitl [Hpt_lkr]; { iexact Hpt_lkr }; isplitl [Hshr]; { dsimp only [D_lk]; isplitr; { iexact Hinb_m }; iexact Hshr }; isplitr; { iapply hCasSpec }; isplitl [Hpu]; { iexact Hpu }
  iintro %rv_c Hpost_c Hun_lkr _ Hpt_c; irevert Hpost_c; dsimp only [spinMutexTryAcquireSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%locked_now, %hrv_c, Hshr, Htok⟩, Hpu⟩; subst rv_c
  let frB1 := ({ fr0 with locals := locs2, next_stmt := 4 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hd_c : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int (if locked_now then 1 else 0)) (.Int mode.casIntTy)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env _ _ hno_cas); unfold val_valid; ipureintro; cases locked_now <;> first | exact hrep1 | exact hrep0
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) [] [] (.Switch (.Load (.Local t_cas)) cases bu) .Regular
    t_cas (.Int mode.casIntTy) p_c (.Int (if locked_now then 1 else 0)) iprop(emp) (by rcases hb1 with rfl | rfl <;> exact hbb1) rfl hf_cas (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_cas hd_c)
  isplitl [Hpt_c]; { iexact Hpt_c }; isplitr; { itrivial }; iintro Hpt_c _
  let frSw : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (b1_stmts != []) then 1 else 0 }
  let R_sw : IProp GF := iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ (if !locked_now then spinMutexGuardTok a else emp) ∗
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ocfg.optTy ∗
    stackSlotTok T id_ret .Stack ret_ptr.addr ocfg.optSz ocfg.optAl ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗
    live_place_pts_uninit T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable lkPt)) ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ocfg.optTy ∗ NaPool γt (↑unsyncN) ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (spinMutexTryLockAuthSpec cfg gcfg ocfg Inv γt_canon mtxSem br q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ocfg.optTy -∗ threadWP pc.env TermPost tid caller_th'))
  iapply (sm_lcfg_switch_int κ γt γf TermPost tid _ (callers ++ [caller_fr]) frSw up ⟨b1_stmts, .Switch (.Load (.Local t_cas)) cases bu, .Regular⟩
    t_cas mode.casIntTy p_c cases bu (if locked_now then 1 else 0) R_sw hbb1 (by rcases hb1 with rfl | rfl <;> rfl) rfl hf_cas (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_cas)
  inext; isplitl [Hpt_c]; { iexact Hpt_c }; isplitl [Hshr Htok Hp0 Hun_ret Htok_ret Htok0 Htok_lkr Htok_c Hun_lkr HdstU Hpu Hcont]
  · dsimp only [R_sw]; iframe Hshr Hp0 Hun_ret Htok_ret Htok0 Htok_lkr Htok_c Hun_lkr HdstU Hpu Hcont; iexact Htok
  iintro Hpt_c ⟨Hshr, Htok, Hp0, Hun_ret, Htok_ret, Htok0, Htok_lkr, Htok_c, Hun_lkr, HdstU, Hpu, Hcont⟩
  cases locked_now
  · -- Acquired (`0 => b_ok`)
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD]; rw [hcases0]; dsimp only
    iapply LCfgWP_fupd; imod (spinMutexGuard_checkout_rel cfg Inv γt_canon mtxSem br γt q p_mtx a u hal_m hmeta_m ⊤ CoPset.subseteq_top) $$ Hinb_m Hshr [Htok] with Hgd_later; · { simp only [Bool.not_false, ↓reduceIte]; iexact Htok }; imodintro
    let frOk := frSw.jumpToBlock b_ok
    have hnone_g : frOk.locals.get t_guard = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2 (fun _ hm => by simp [hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2] at hm)
    iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) frOk up _ t_guard gcfg.guardTy (Target.ptrSize T) (Target.ptrAlign T) hbb_ok rfl rfl hf_gd gcfg.hguard_lay hnone_g hsz_gd hsorted2)
    inext; iintro %id_g %addr_g %⟨_, _, _, hsorted3, hperm3⟩ Htok_g Hun_g; rw [show frOk.next_stmt + 1 = 1 from rfl]
    icases Hgd_later with ⟨%x, Hgd⟩
    let p_g : ThinPointer (BasicProvenance Unit) := { addr := addr_g, provenance := some (id_g, ()) }
    let locs3 := frOk.locals.insertOnly t_guard p_g
    have hperm3' : locs3.entries.Perm [(t_guard, p_g), (t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := hperm3.trans (List.Perm.cons _ hperm2)
    let hd_gd_m := sm_hd_guard_rel_mtx cfg gcfg Inv γt_canon γt q a u p_mtx x hlk_pos hmeta_m TermPost tid
    have hd_gd : spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) }} :=
      spinMutexGuardRel_check_deref (threadWP pc.env TermPost) ⊤ tid cfg gcfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hlk_pos
    iapply (sm_lcfg_assign_tuple1_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frOk with locals := locs3, next_stmt := 1 } up _ t_guard a0 (.Ptr (.Ref .Immutable gcfg.mtxPointee)) gcfg.guardTy gcfg.guardHead
      p_g p0 (.Ptr p_mtx.ptr) (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) gcfg.hguard_ty hbb_ok rfl rfl hf_gd (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp))
      hfa0 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) gcfg.hguard_wf hwf_a0 hd_gd_m)
    inext; isplitl [Hun_g]; { iexact Hun_g }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hgd]; { iexact Hgd }; iintro Hpt_g Hun0 Hgd; rw [show ({ frOk with locals := locs3, next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
    let R_var : IProp GF := iprop(live_place_pts T pc.env { ptr := p_g.widen none, aligned := true } (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      stackSlotTok T id_g .Stack p_g.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗ stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 0) (.Int mode.casIntTy) ∗
      live_place_pts_uninit T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable lkPt)) ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr ocfg.optSz ocfg.optAl ∗
      live_place_pts_uninit T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
      stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ocfg.optTy ∗ NaPool γt (↑unsyncN) ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (spinMutexTryLockAuthSpec cfg gcfg ocfg Inv γt_canon mtxSem br q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ocfg.optTy -∗ threadWP pc.env TermPost tid caller_th'))
    iapply (sm_lcfg_assign_variant_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frOk with locals := locs3, next_stmt := 2 } up _ ret ocfg.someDisc (.Load (.Local t_guard))
      ocfg.variants ocfg.discrTy ocfg.edisc ocfg.optSz ocfg.optAl ret_ptr gcfg.guardTy ocfg.someTag (.Tuple [.Ptr p_mtx.ptr]) R_var hbb_ok rfl rfl hfret (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_opt ocfg.hsome_var ?_)
    · dsimp only [R_var]; iintro ⟨Hpt_g, Hgd, Htok_g, Htok_c, Htok_lkr, Hpt_c, Hun_lkr, Htok_ret, Hun0, Htok0, HdstU, Hpu, Hcont⟩; unfold LValWP; iintro Hf Hpo
      ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := (callers ++ [caller_fr]) ++ [{ frOk with locals := locs3, next_stmt := 2 }], state := .Enabled, unwind_payloads := up }
        pc.env { frOk with locals := locs3, next_stmt := 2 } t_guard gcfg.guardTy p_g (.own 1) (.Tuple [.Ptr p_mtx.ptr]) _ (Thread.curFrame_append_singleton ..) hf_gd (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) gcfg.hguard_wf hd_gd $$ [Hpt_g Hgd]; · iframe Hpt_g Hgd
      iapply wpi_wand $$ Hld; iintro %rv_g ⟨%hrv_g, Hpt_g', Hgd'⟩; subst hrv_g; isplitr; { ipureintro; rfl }; iframe Hf Hpo
      icases live_place_pts_extract_val_valid pc.env { ptr := p_g.widen none, aligned := true } (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hpt_g' with ⟨Hpt_g', #Hv_g⟩
      isplitr; { ipureintro; rfl }; isplitr; { iexact Hv_g }; iintro Hpret_opt; rw [show ({ frOk with locals := locs3, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
      ihave Hun_g' := live_place_pts_to_uninit pc.env { ptr := p_g.widen none, aligned := true } (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hpt_g'
      iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frOk with locals := locs3, next_stmt := 3 } up _ t_guard gcfg.guardTy (Target.ptrSize T) (Target.ptrAlign T) p_g id_g hbb_ok rfl rfl hf_gd gcfg.hguard_lay hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) rfl)
      inext; isplitl [Htok_g]; { iexact Htok_g }; isplitl [Hun_g']; { iexact Hun_g' }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩; rw [show ({ frOk with locals := locs3, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
      have hperm4 : locs4.entries.Perm [(t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3').cons_inv
      iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frOk with locals := locs4, next_stmt := 4 } up _ t_cas (.Int mode.casIntTy) mode.sz mode.al p_c id_c (.Int 0) hbb_ok rfl rfl hf_cas hlay_cas hsorted4 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hpr_c)
      inext; isplitl [Htok_c]; { iexact Htok_c }; isplitl [Hpt_c]; { iexact Hpt_c }; iintro %locs5 %⟨hsorted5, hperm5_raw⟩; rw [show ({ frOk with locals := locs4, next_stmt := 4 } : StackFrame (BasicMem T)).next_stmt + 1 = 5 from rfl]
      have hperm5 : locs5.entries.Perm [(t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := (hperm5_raw.symm.trans hperm4).cons_inv
      iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frOk with locals := locs5, next_stmt := 5 } up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) p_lkr id_lkr hbb_ok rfl rfl hf_ref hlay_ref hsorted5 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hpr_lkr)
      inext; isplitl [Htok_lkr]; { iexact Htok_lkr }; isplitl [Hun_lkr]; { iexact Hun_lkr }; iintro %locs6 %⟨hsorted6, hperm6_raw⟩; rw [show ({ frOk with locals := locs5, next_stmt := 5 } : StackFrame (BasicMem T)).next_stmt + 1 = 6 from rfl]
      have hperm6 : locs6.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm6_raw.symm.trans hperm5).cons_inv
      let frEnd : StackFrame (BasicMem T) := { frOk with locals := locs6, next_stmt := 6 }
      have hfn_end : frEnd.func = func := rfl
      have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm6
      have hd_opt : spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Variant ocfg.someDisc (.Tuple [.Ptr p_mtx.ptr])) ocfg.optTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) }} :=
        iwp_checkValueDerefLang_enum (threadWP pc.env TermPost) NoErrPost tid pc.env ocfg.someDisc (.Tuple [.Ptr p_mtx.ptr]) ocfg.variants ocfg.discrTy ocfg.edisc ocfg.optSz ocfg.optAl gcfg.guardTy ocfg.someTag _ _ ocfg.hsome_var hd_gd
      iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr ocfg.optTy (.Variant ocfg.someDisc (.Tuple [.Ptr p_mtx.ptr]))
        id_ret ocfg.optSz ocfg.optAl [(a0, p0)] _ hbb_ok rfl rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted6 hperm_end hprov_ret ocfg.hopt_lay hwf_opt hd_opt)
      isplitl [Hgd']; { iexact Hgd' }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret_opt]; { dsimp only [SpinMutexOptionGuardLayoutCfg.optTy]; iexact Hpret_opt }
      isplitl [Htok0 Hun0]; { dsimp only [listSep]; isplitl [Htok0 Hun0]; { rw [hfn_end]; iapply (live_local_slot_res_of_uninit pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) hfa0 hlay_a0 hprov0); iframe Htok0 Hun0 }; itrivial }
      isplitl [HdstU]; { iexact HdstU }; iintro Hgd_fin Hpo_f Hc_pts
      iapply Hcont $$ [] [Hgd_fin Hpu] Hpo_f Hc_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
      dsimp only [spinMutexTryLockAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]; { iexists true; simp only [↓reduceIte]; isplitr; { ipureintro; exact trivial }; iexists x; iexact Hgd_fin }; iexact Hpu
    · inext; isplitl [Hun_ret]; { dsimp only [SpinMutexOptionGuardLayoutCfg.optTy]; iexact Hun_ret }; dsimp only [R_var]; iframe Hpt_g Hgd Htok_g Htok_c Htok_lkr Hpt_c Hun_lkr Htok_ret Hun0 Htok0 HdstU Hpu Hcont
  · -- Contended (`1 => b_fail`)
    simp only [↓reduceIte, Option.getD]; rw [hcases1.1, hcases1.2]; dsimp only; let frFl := frSw.jumpToBlock b_fail
    let R_fail : IProp GF := iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
      live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
      stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗ live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 1) (.Int mode.casIntTy) ∗
      stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable lkPt)) ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr ocfg.optSz ocfg.optAl ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ocfg.optTy ∗ NaPool γt (↑unsyncN) ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (spinMutexTryLockAuthSpec cfg gcfg ocfg Inv γt_canon mtxSem br q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ocfg.optTy -∗ threadWP pc.env TermPost tid caller_th'))
    iapply (sm_lcfg_assign_variant_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frFl up _ ret ocfg.noneDisc (.Tuple [] MiniRust.unitTy)
      ocfg.variants ocfg.discrTy ocfg.edisc ocfg.optSz ocfg.optAl ret_ptr MiniRust.unitTy ocfg.noneTag unitValue R_fail hbb_fail rfl rfl hfret (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_opt ocfg.hnone_var ?_)
    · dsimp only [R_fail]; iintro ⟨Hshr, Hp0, Htok_c, Hpt_c, Htok_lkr, Hun_lkr, Htok_ret, Htok0, HdstU, Hpu, Hcont⟩; unfold LValWP; iintro Hf Hpo
      iapply (iwp_evalValue_tuple (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := (callers ++ [caller_fr]) ++ [frFl], state := .Enabled, unwind_payloads := up } pc.env [] MiniRust.unitTy _ iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ R_fail))
      · iintro ⟨Hf, Hpo, Hrest⟩; irevert Hrest; dsimp only [R_fail]; iintro ⟨Hshr, Hp0, Htok_c, Hpt_c, Htok_lkr, Hun_lkr, Htok_ret, Htok0, HdstU, Hpu, Hcont⟩
        ihave Hnil := iwp_evalValueList_nil (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := (callers ++ [caller_fr]) ++ [frFl], state := .Enabled, unwind_payloads := up } pc.env $$ []; · itrivial
        iapply wpi_wand $$ Hnil; iintro %r0 %hr0; subst hr0; isplitr; { ipureintro; rfl }; iframe Hf Hpo; isplitr; { ipureintro; rfl }
        isplitr; { unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }
        iintro Hpret_opt; rw [show frFl.next_stmt + 1 = 1 from rfl]
        iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frFl with next_stmt := 1 } up _ t_cas (.Int mode.casIntTy) mode.sz mode.al p_c id_c (.Int 1) hbb_fail rfl rfl hf_cas hlay_cas hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hpr_c)
        inext; isplitl [Htok_c]; { iexact Htok_c }; isplitl [Hpt_c]; { iexact Hpt_c }; iintro %locs3 %⟨hsorted3, hperm3_raw⟩; rw [show ({ frFl with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
        have hperm3 : locs3.entries.Perm [(t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := (hperm3_raw.symm.trans hperm2).cons_inv
        iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frFl with locals := locs3, next_stmt := 2 } up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) p_lkr id_lkr hbb_fail rfl rfl hf_ref hlay_ref hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hpr_lkr)
        inext; isplitl [Htok_lkr]; { iexact Htok_lkr }; isplitl [Hun_lkr]; { iexact Hun_lkr }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩; rw [show ({ frFl with locals := locs3, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
        have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3).cons_inv
        let frEnd : StackFrame (BasicMem T) := { frFl with locals := locs4, next_stmt := 3 }
        have hfn_end : frEnd.func = func := rfl
        have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm4
        have hd_none : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Variant ocfg.noneDisc unitValue) ocfg.optTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
          refine iwp_checkValueDerefLang_enum (threadWP pc.env TermPost) NoErrPost tid pc.env ocfg.noneDisc unitValue ocfg.variants ocfg.discrTy ocfg.edisc ocfg.optSz ocfg.optAl MiniRust.unitTy ocfg.noneTag _ _ ocfg.hnone_var ?_
          iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_unit); unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
        iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr ocfg.optTy (.Variant ocfg.noneDisc unitValue)
          id_ret ocfg.optSz ocfg.optAl [(a0, p0)] emp hbb_fail rfl rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted4 hperm_end hprov_ret ocfg.hopt_lay hwf_opt hd_none)
        isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret_opt]; { dsimp only [SpinMutexOptionGuardLayoutCfg.optTy]; iexact Hpret_opt }
        isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0 }; itrivial }
        isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
        iapply Hcont $$ [] [Hshr Hpu] Hpo_f Hc_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
        dsimp only [spinMutexTryLockAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]; { iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; isplitr; { ipureintro; exact trivial }; iexact Hshr }; iexact Hpu
      · iframe Hf Hpo; dsimp only [R_fail]; iframe Hshr Hp0 Htok_c Hpt_c Htok_lkr Hun_lkr Htok_ret Htok0 HdstU Hpu Hcont
    · inext; isplitl [Hun_ret]; { dsimp only [SpinMutexOptionGuardLayoutCfg.optTy]; iexact Hun_ret }; dsimp only [R_fail]; iframe Hshr Hp0 Htok_c Hpt_c Htok_lkr Hun_lkr Htok_ret Htok0 HdstU Hpu Hcont

theorem spinMutexTryLock_wp_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (mode : SpinMutexAtomicMode T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func casFn : Function) (casName : FnName) (lkPt : PointeeInfo)
    (ret a0 t_lk_ref t_cas t_guard c0 : LocalName) (b0 b1 b_ok b_fail bu : BbName) (u_opt : Option BbName) (cases : SpecMap Int BbName) (b1_stmts : List Statement)
    (Φ : Option (SpinMutexGuardVal H_T.HiTy) → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr) (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true)
    (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true) (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true) (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true) (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_cas ≠ ret ∧ t_cas ≠ a0 ∧ t_cas ≠ t_lk_ref ∧ t_guard ≠ ret ∧ t_guard ≠ a0 ∧ t_guard ≠ t_lk_ref ∧ t_guard ≠ t_cas)
    (hfret : func.locals.get ret = some ocfg.optTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hf_ref : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hf_cas : func.locals.get t_cas = some (.Int mode.casIntTy)) (hf_gd : func.locals.get t_guard = some gcfg.guardTy)
    (_hcompat_r : checkAbiCompatibility ocfg.optTy ocfg.optTy = .ret true) (hcompat_cas : checkAbiCompatibility (.Int mode.casIntTy) (.Int mode.casIntTy) = .ret true)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk_ref, .StorageLive t_cas,
        .Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))],
      .Call (.Constant (.FnPointer casName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_ref)] (.Local t_cas) (some b1) u_opt, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Switch (.Load (.Local t_cas)) cases bu, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_cas) false])
    (hcases0 : cases.get 0 = some b_ok) (hcases1 : cases.get 1 = none ∧ bu = b_fail)
    (hbb_ok : func.blocks.get b_ok = some ⟨[.StorageLive t_guard, .Assign (.Local t_guard) (.Tuple [.Load (.Local a0)] gcfg.guardTy),
        .Assign (.Local ret) (.Variant ocfg.someDisc (.Load (.Local t_guard)) ocfg.optTy), .StorageDead t_guard, .StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩)
    (hbb_fail : func.blocks.get b_fail = some ⟨[.Assign (.Local ret) (.Variant ocfg.noneDisc (.Tuple [] MiniRust.unitTy) ocfg.optTy),
        .StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩)
    (casPtr : ThinPointer (BasicProvenance Unit)) (hCasPtr : pc.env.fn_ptrs.get casName = some casPtr) (hCasFrom : (pc.env.fnFromPtr (.Ptr (casPtr.widen none))).run = .ret (.ok casFn))
    (hCasWf : Function.Wf T casFn pc.env.prog) (hCasLoc : casFn.localsValidSize T = true) (hCasConv : func.calling_convention = casFn.calling_convention)
    (hCasRet : casFn.locals.get casFn.ret = some (.Int mode.casIntTy)) (hCasArgs : casFn.args = [c0]) (hCasA0 : casFn.locals.get c0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hCasSpec : ⊢@{IProp GF} lfn_spec pc TermPost casFn (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexTryLockWpSpec cfg gcfg ocfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_mtx a u) := by
  iapply (spinMutexTryLock_wp_lfn_wp_of_auth cfg gcfg ocfg Inv γt_canon mtxSem br MSpecs ms TermPost func Φ q p_mtx a u)
  exact spinMutexTryLock_auth_lfn_wp hwide cfg gcfg ocfg mode Inv γt_canon mtxSem br TermPost func casFn casName lkPt ret a0 t_lk_ref t_cas t_guard c0
    b0 b1 b_ok b_fail bu u_opt cases b1_stmts q p_mtx a u hlk_pt_lay hlk_pt_inh hlk_pos hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_lk hinb_off_lk hf_lk_inb
    hlk_al_addr hsz_inb_m hsz_inb_lk hwf hargs hret hstart hdist hfret hfa0 hf_ref hf_cas hf_gd _hcompat_r hcompat_cas hcompat_ref hbb0 hbb1 hb1 hcases0 hcases1 hbb_ok hbb_fail
    casPtr hCasPtr hCasFrom hCasWf hCasLoc hCasConv hCasRet hCasArgs hCasA0 hCasSpec

private theorem sm_spinMutex_lock_b_ok (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (mode : SpinMutexAtomicMode T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (func : Function) (lkPt : PointeeInfo) (ret a0 t_lk_ref t_cas : LocalName)
    (b_ok nb : BbName) (ub : Option BbName) (retagRet : Bool) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (caller_ret_ptr ret_ptr p0 p_lkr p_c : ThinPointer (BasicProvenance Unit)) (id_ret id0 id_lkr id_c : AllocId) (locs2 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pos : cfg.lkSz.bytesNat > 0) (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none)
    (hret : func.ret = ret) (hfret : func.locals.get ret = some gcfg.guardTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hf_ref : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hf_cas : func.locals.get t_cas = some (.Int mode.casIntTy))
    (hwf_a0 : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).Wf T pc.env.prog) (hlay_cas : (Ty.Int mode.casIntTy).layout? T = some (.Sized mode.sz mode.al))
    (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hpr_lkr : p_lkr.provenance = some (id_lkr, ())) (hpr_c : p_c.provenance = some (id_c, ()))
    (hsorted2 : specMapSorted locs2) (hperm2 : locs2.entries.Perm [(t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)])
    (hbb_ok : func.blocks.get b_ok = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local a0)] gcfg.guardTy)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩) :
    let frOk : StackFrame (BasicMem T) := ⟨func, locs2, .BackToCaller (some nb) ub caller_ret_ptr, b_ok, 0, ()⟩
    (live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
      spinMutexGuardTok a ∗ live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
      live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) gcfg.guardTy ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗
      live_place_pts T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 0) (.Int mode.casIntTy) ∗
      live_place_pts_uninit T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable lkPt)) ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) gcfg.guardTy ∗ NaPool γt (↑unsyncN) ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (spinMutexLockAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val gcfg.guardTy -∗ threadWP pc.env TermPost tid caller_th')) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [caller_fr] ++ [frOk], state := .Enabled, unwind_payloads := up } := by
  intro frOk
  have hmk_m : (PtrType.Ref .Immutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_m]
  have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_ref : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  let D_inb := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hd_m_shr := sm_hd_mtx_shr cfg gcfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u hlk_pos hmeta_m
  let hd_gd_shr := sm_hd_guard_shr cfg gcfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u hlk_pos hmeta_m
  iintro ⟨#Hinb_m, Hshr, Htok, Hp0, Hun_ret, Htok_ret, Htok0, Htok_lkr, Htok_c, Hpt_c, Hun_lkr, HdstU, Hpu, Hcont⟩
  iapply (sm_lcfg_assign_tuple1_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frOk up _ ret a0 (.Ptr (.Ref .Immutable gcfg.mtxPointee)) gcfg.guardTy gcfg.guardHead
    ret_ptr p0 (.Ptr p_mtx.ptr) D_inb gcfg.hguard_ty hbb_ok (by cases retagRet <;> simp [frOk, SpecList.len]) (by cases retagRet <;> rfl)
    hfret (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) gcfg.hguard_wf hwf_a0 hd_m_shr)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }
  iintro Hpret Hun0 ⟨_, Hshr⟩; rw [show frOk.next_stmt + 1 = 1 from rfl]
  let preOk : SpecList Statement := [.Assign (.Local ret) (.Tuple [.Load (.Local a0)] gcfg.guardTy)]
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frOk with next_stmt := 1 } up retagRet preOk [.StorageDead t_cas, .StorageDead t_lk_ref] .Return .Regular
    ret gcfg.guardTy ret_ptr (.Tuple [.Ptr p_mtx.ptr]) D_inb (by simpa [frOk, preOk, List.append_assoc] using hbb_ok) rfl hfret (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) gcfg.hguard_wf hd_gd_shr)
  isplitl [Hpret]; { iexact Hpret }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }; iintro Hpret ⟨_, Hshr⟩
  iapply LCfgWP_fupd; imod (spinMutexGuard_checkout_rel cfg Inv γt_canon mtxSem br γt q p_mtx a u hal_m hmeta_m ⊤ CoPset.subseteq_top) $$ Hinb_m Hshr Htok with Hgd_later; imodintro
  let frD1 : StackFrame (BasicMem T) := { frOk with next_stmt := preOk.length + if retagRet then 1 else 0 }
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_cas (.Int mode.casIntTy) mode.sz mode.al p_c id_c (.Int 0) hbb_ok
    (by cases retagRet <;> simp [frD1, preOk, SpecList.len]) (by cases retagRet <;> rfl) hf_cas hlay_cas hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hpr_c)
  inext; isplitl [Htok_c]; { iexact Htok_c }; isplitl [Hpt_c]; { iexact Hpt_c }; iintro %locs3 %⟨hsorted3, hperm3_raw⟩
  icases Hgd_later with ⟨%x, Hgd⟩
  have hperm3 : locs3.entries.Perm [(t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := (hperm3_raw.symm.trans hperm2).cons_inv
  let frD2 : StackFrame (BasicMem T) := { frD1 with locals := locs3, next_stmt := frD1.next_stmt + 1 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD2 up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) p_lkr id_lkr hbb_ok
    (by cases retagRet <;> simp [frD2, frD1, preOk, SpecList.len]) (by cases retagRet <;> rfl) hf_ref hlay_ref hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hpr_lkr)
  inext; isplitl [Htok_lkr]; { iexact Htok_lkr }; isplitl [Hun_lkr]; { iexact Hun_lkr }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩
  have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3).cons_inv
  let frEnd : StackFrame (BasicMem T) := { frD2 with locals := locs4, next_stmt := frD2.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm4
  have hd_gd : spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
      {{ fun () => spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) }} :=
    spinMutexGuardRel_check_deref (threadWP pc.env TermPost) ⊤ tid cfg gcfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hlk_pos
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr gcfg.guardTy (.Tuple [.Ptr p_mtx.ptr])
    id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] _ hbb_ok (by cases retagRet <;> simp [frEnd, frD2, frD1, preOk, SpecList.len]) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted4 hperm_end hprov_ret gcfg.hguard_lay gcfg.hguard_wf hd_gd)
  isplitl [Hgd]; { iexact Hgd }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hun0]; { dsimp only [listSep]; isplitl [Htok0 Hun0]; { rw [hfn_end]; iapply (live_local_slot_res_of_uninit pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) hfa0 hlay_a0 hprov0); iframe Htok0 Hun0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro Hgd_fin Hpo_f Hc_pts
  iapply Hcont $$ [] [Hgd_fin Hpu] Hpo_f Hc_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
  dsimp only [spinMutexLockAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]; { isplitr; { ipureintro; rfl }; iexists x; iexact Hgd_fin }; iexact Hpu

/-- `lfn_wp` verification of `SpinMutex::lock(&'a self) -> SpinMutexGuard<'a, T>` (CAS + `spin_loop` via `LCfgWP_loop`). -/
theorem spinMutexLock_auth_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (mode : SpinMutexAtomicMode T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func casFn spinLoopFn : Function) (casName spinLoopName : FnName) (lkPt : PointeeInfo)
    (ret a0 t_lk_ref t_cas t_sp c0 : LocalName) (b0 b_loop b_sw b_ok b_spin b_back : BbName) (u1 u2 : Option BbName) (cases : SpecMap Int BbName) (bsw_stmts : List Statement) (retagRet : Bool)
    (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr) (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true)
    (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true) (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true) (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true) (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_cas ≠ ret ∧ t_cas ≠ a0 ∧ t_cas ≠ t_lk_ref ∧ t_sp ≠ ret ∧ t_sp ≠ a0 ∧ t_sp ≠ t_lk_ref ∧ t_sp ≠ t_cas)
    (hfret : func.locals.get ret = some gcfg.guardTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hf_ref : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hf_cas : func.locals.get t_cas = some (.Int mode.casIntTy)) (hf_sp : func.locals.get t_sp = some MiniRust.unitTy)
    (hcompat_cas : checkAbiCompatibility (.Int mode.casIntTy) (.Int mode.casIntTy) = .ret true)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk_ref, .StorageLive t_cas], .Goto b_loop, .Regular⟩)
    (hbb_loop : func.blocks.get b_loop = some ⟨[.Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))],
      .Call (.Constant (.FnPointer casName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_ref)] (.Local t_cas) (some b_sw) u1, .Regular⟩)
    (hbb_sw : func.blocks.get b_sw = some ⟨bsw_stmts, .Switch (.Load (.Local t_cas)) cases b_spin, .Regular⟩) (hbsw : bsw_stmts = [] ∨ bsw_stmts = [.Validate (.Local t_cas) false])
    (hcases0 : cases.get 0 = some b_ok) (hcases1 : cases.get 1 = none)
    (hbb_spin : func.blocks.get b_spin = some ⟨[.StorageLive t_sp], .Call (.Constant (.FnPointer spinLoopName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t_sp) (some b_back) u2, .Regular⟩)
    (hbb_back : func.blocks.get b_back = some ⟨[.StorageDead t_sp], .Goto b_loop, .Regular⟩)
    (hbb_ok : func.blocks.get b_ok = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local a0)] gcfg.guardTy)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩)
    (casPtr spPtr : ThinPointer (BasicProvenance Unit))
    (hCasPtr : pc.env.fn_ptrs.get casName = some casPtr) (hCasFrom : (pc.env.fnFromPtr (.Ptr (casPtr.widen none))).run = .ret (.ok casFn))
    (hCasWf : Function.Wf T casFn pc.env.prog) (hCasLoc : casFn.localsValidSize T = true) (hCasConv : func.calling_convention = casFn.calling_convention)
    (hCasRet : casFn.locals.get casFn.ret = some (.Int mode.casIntTy)) (hCasArgs : casFn.args = [c0]) (hCasA0 : casFn.locals.get c0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hCasSpec : ⊢@{IProp GF} lfn_spec pc TermPost casFn (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u))
    (hSpPtr : pc.env.fn_ptrs.get spinLoopName = some spPtr) (hSpFrom : (pc.env.fnFromPtr (.Ptr (spPtr.widen none))).run = .ret (.ok spinLoopFn))
    (hSpWf : Function.Wf T spinLoopFn pc.env.prog) (hSpLoc : spinLoopFn.localsValidSize T = true) (hSpConv : func.calling_convention = spinLoopFn.calling_convention)
    (hSpRet : spinLoopFn.locals.get spinLoopFn.ret = some MiniRust.unitTy) (hSpArgs : spinLoopFn.args = [])
    (hSpSpec : ⊢@{IProp GF} lfn_spec pc TermPost spinLoopFn (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = []⌝)) (fun _ rv => iprop(⌜rv = unitValue⌝)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexLockAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_mtx a u) := by
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1; have hwf_ref := (Function.wf_locals_get hwf hf_ref).1
  have hwf_cas := (Function.wf_locals_get hwf hf_cas).1; have hwf_sp := (Function.wf_locals_get hwf hf_sp).1
  have hlay_cas := mode.hlay_cas (T := T)
  have hmk_m : (PtrType.Ref .Immutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_m]
  have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_ref : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  have hlay_u : MiniRust.unitTy.layout? T = some (LayoutStrategy.Sized Size.ZERO Align.ONE) := rfl
  have hsz_cas := ty_wf_layout_sized_validSize T pc.env.prog (.Int mode.casIntTy) mode.sz mode.al hwf_cas hlay_cas
  have hsz_u : Target.validSize T Size.ZERO = true := ty_wf_layout_sized_validSize T pc.env.prog MiniRust.unitTy Size.ZERO Align.ONE hwf_sp hlay_u
  have hno_cas : (Ty.Int mode.casIntTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hrep0 := mode.hrep0_cas (T := T); have hrep1 := mode.hrep1_cas (T := T)
  let p_lk := placeOffset p_mtx cfg.off_lk
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref .Immutable gcfg.mtxPointee)) gcfg.guardTy (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr p_mtx.ptr) (spinMutexLockAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_mtx a u)
    (fun γt => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 gcfg.hguard_lay (fun γt args => by
      dsimp only [spinMutexLockAuthSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%ha, Hs, #Hi⟩, Hp⟩; isplitr; { ipureintro; exact ha }; iframe Hs Hi Hp) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hshr, #Hinb_m, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  have hsz_ptr : Target.validSize T (Target.ptrSize T) = true := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Ref .Immutable lkPt)) _ _ hwf_ref hlay_ref
  let D_inb : IProp GF := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hvs_m := sm_vs_mtx_shr cfg Inv γt_canon mtxSem br γt q p_mtx a u hlk_pos
  let hd_m_shr := sm_hd_mtx_shr cfg gcfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u hlk_pos hmeta_m
  let hd_lk := sm_hd_lk cfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u lkPt hlk_pt_lay hlk_pos hfit_lk
  let hd_gd_shr := sm_hd_guard_shr cfg gcfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u hlk_pos hmeta_m
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Immutable gcfg.mtxPointee)) p0 (.Ptr p_mtx.ptr) D_inb hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_m_shr)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }; iintro Hp0 ⟨_, Hshr⟩; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone1 : fr0.locals.get t_lk_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hf_ref hlay_ref hnone1 hsz_ptr hsorted)
  inext; iintro %id_lkr %addr_lkr %⟨_, _, _, hsorted1, hperm1⟩ Htok_lkr Hun_lkr; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_lkr : ThinPointer (BasicProvenance Unit) := { addr := addr_lkr, provenance := some (id_lkr, ()) }
  have hpr_lkr : p_lkr.provenance = some (id_lkr, ()) := rfl
  have hperm1' : (fr0.locals.insertOnly t_lk_ref p_lkr).entries.Perm [(t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone2 : (fr0.locals.insertOnly t_lk_ref p_lkr).get t_cas = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := fr0.locals.insertOnly t_lk_ref p_lkr, next_stmt := 2 } up _ t_cas (.Int mode.casIntTy) mode.sz mode.al hbb0 rfl rfl hf_cas hlay_cas hnone2 hsz_cas hsorted1)
  inext; iintro %id_c %addr_c %⟨_, _, _, hsorted2, hperm2⟩ Htok_c Hun_c; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_lk_ref p_lkr, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_c : ThinPointer (BasicProvenance Unit) := { addr := addr_c, provenance := some (id_c, ()) }
  have hpr_c : p_c.provenance = some (id_c, ()) := rfl
  let locs2 := (fr0.locals.insertOnly t_lk_ref p_lkr).insertOnly t_cas p_c
  have hperm2' : locs2.entries.Perm [(t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  iapply (LCfgWP_goto κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs2, next_stmt := 3 } up _ b_loop hbb0 rfl rfl)
  inext
  let frLoop : StackFrame (BasicMem T) := ({ fr0 with locals := locs2, next_stmt := 3 } : StackFrame (BasicMem T)).jumpToBlock b_loop
  let thLoop : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [frLoop], state := .Enabled, unwind_payloads := up }
  let InvLoop : Thread (BasicMem T) → IProp GF := fun th => iprop(⌜th = thLoop⌝ ∗
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
    live_place_pts_uninit T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable lkPt)) ∗
    live_place_pts_uninit T pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int mode.casIntTy) ∗
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
    stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) gcfg.guardTy ∗
    stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) gcfg.guardTy ∗
    NaPool γt (↑unsyncN) ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (spinMutexLockAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val gcfg.guardTy -∗ threadWP pc.env TermPost tid caller_th'))
  iapply (LCfgWP_loop κ γt γf TermPost tid F b_loop InvLoop (fun _ _ => iprop(False)))
  · iintro !> %th %hcur ⟨%hth, Hp0, Hun_lkr, Hun_c, Hshr, Htok_ret, Hun_ret, Htok0, Htok_lkr, Htok_c, HdstU, Hpu, Hcont⟩ HIH; subst th
    iapply (sm_lcfg_assign_addrOf_field_deref_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frLoop up _ t_lk_ref a0 .Immutable gcfg.mtxPointee cfg.rty.ty
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head 0 cfg.off_lk cfg.lkTy (.Ref .Immutable lkPt) cfg.head.headSizeAndAlign.1 cfg.lkSz cfg.head.align cfg.lkAl p_lkr p0 p_mtx D_inb
      hbb_loop rfl rfl hf_ref (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ref hwf_a0 cfg.hrty_ty cfg.tuple_layout?
      gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh (Int.le_refl 0) (by simp [SpecList.len]) rfl cfg.hlk_lay hfit_lk hinb_off_lk hal_m hmeta_m hpos_m hal_addr_m hinb_m hf_lk_inb hsz_inb_m hvs_m
      (Or.inr ⟨.Immutable, lkPt, rfl, hlk_pt_lay, hlk_pt_inh, hlk_al_addr, hsz_inb_lk⟩))
    inext; isplitl [Hun_lkr]; { iexact Hun_lkr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }
    iintro Hpt_lkr Hp0 ⟨_, Hshr⟩; rw [show frLoop.next_stmt + 1 = 1 from rfl]
    iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frLoop with next_stmt := 1 } up _ casName casFn casPtr t_lk_ref t_cas c0
      (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) (.Int mode.casIntTy) (.Int mode.casIntTy) p_lkr p_c (.Ptr p_lk.ptr) b_sw u1
      (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u) D_inb (NaPool γt (↑unsyncN)) iprop(emp)
      hbb_loop rfl rfl hf_ref (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ref hf_cas (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hCasPtr hCasFrom hCasWf hCasLoc hCasConv hCasRet hcompat_cas hCasArgs hCasA0 hcompat_ref hd_lk
      (by iintro ⟨⟨#Hinb_l, Hs⟩, Hp⟩; dsimp only [spinMutexTryAcquireSpec, spinMutexUnsyncSpec]; isplitl [Hs Hp]; { isplitr [Hp]; { isplitr; { ipureintro; rfl }; isplitl [Hs]; { iexact Hs }; iexact Hinb_l }; iexact Hp }; itrivial))
    inext; isplitl [Hun_c]; { iexact Hun_c }; isplitl [Hpt_lkr]; { iexact Hpt_lkr }; isplitl [Hshr]; { dsimp only [D_inb]; isplitr; { iexact Hinb_m }; iexact Hshr }; isplitr; { iapply hCasSpec }; isplitl [Hpu]; { iexact Hpu }
    iintro %rv_c Hpost_c Hun_lkr _ Hpt_c; irevert Hpost_c; dsimp only [spinMutexTryAcquireSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%locked_now, %hrv_c, Hshr, Htok⟩, Hpu⟩; subst rv_c
    let frB1 := ({ frLoop with next_stmt := 1 } : StackFrame (BasicMem T)).jumpToBlock b_sw
    iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (bsw_stmts != []) [] [] (.Switch (.Load (.Local t_cas)) cases b_spin) .Regular
      t_cas (.Int mode.casIntTy) p_c (.Int (if locked_now then 1 else 0)) iprop(emp) (by rcases hbsw with rfl | rfl <;> exact hbb_sw) rfl hf_cas (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_cas
      (by iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env _ _ hno_cas); unfold val_valid; ipureintro; cases locked_now <;> first | exact hrep1 | exact hrep0))
    isplitl [Hpt_c]; { iexact Hpt_c }; isplitr; { itrivial }; iintro Hpt_c _
    let frSw : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (bsw_stmts != []) then 1 else 0 }
    let IHHyp : IProp GF := iprop(∀ th', ⌜th'.curBlock? = some b_loop⌝ -∗ InvLoop th' -∗ LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False)) th')
    let R_sw : IProp GF := iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ (if !locked_now then spinMutexGuardTok a else emp) ∗
      (if locked_now then IHHyp else emp) ∗
      live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee)) ∗
      live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) gcfg.guardTy ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id_lkr .Stack p_lkr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ stackSlotTok T id_c .Stack p_c.addr mode.sz mode.al ∗
      live_place_pts_uninit T pc.env { ptr := p_lkr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable lkPt)) ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) gcfg.guardTy ∗ NaPool γt (↑unsyncN) ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (spinMutexLockAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val gcfg.guardTy -∗ threadWP pc.env TermPost tid caller_th'))
    iapply (sm_lcfg_switch_int κ γt γf TermPost tid _ (callers ++ [caller_fr]) frSw up ⟨bsw_stmts, .Switch (.Load (.Local t_cas)) cases b_spin, .Regular⟩
      t_cas mode.casIntTy p_c cases b_spin (if locked_now then 1 else 0) R_sw hbb_sw (by rcases hbsw with rfl | rfl <;> rfl) rfl hf_cas (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_cas)
    inext; isplitl [Hpt_c]; { iexact Hpt_c }; isplitl [Hshr Htok HIH Hp0 Hun_ret Htok_ret Htok0 Htok_lkr Htok_c Hun_lkr HdstU Hpu Hcont]
    · dsimp only [R_sw]; iframe Hshr Hp0 Hun_ret Htok_ret Htok0 Htok_lkr Htok_c Hun_lkr HdstU Hpu Hcont; isplitl [Htok]; { iexact Htok }; cases locked_now with | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial | true => simp only [↓reduceIte]; iexact HIH
    iintro Hpt_c ⟨Hshr, Htok, HIH, Hp0, Hun_ret, Htok_ret, Htok0, Htok_lkr, Htok_c, Hun_lkr, HdstU, Hpu, Hcont⟩
    cases locked_now
    · -- Acquired (`0 => b_ok`)
      simp only [Bool.false_eq_true, ↓reduceIte, Option.getD]; rw [hcases0]; dsimp only
      have hfrOk_eq : frSw.jumpToBlock b_ok = ⟨func, locs2, .BackToCaller (some nb) ub caller_ret_ptr, b_ok, 0, ()⟩ := rfl
      rw [hfrOk_eq]
      iapply (sm_spinMutex_lock_b_ok hwide cfg gcfg mode Inv γt_canon mtxSem br TermPost κ γt γf tid _ callers caller_fr up func lkPt
        ret a0 t_lk_ref t_cas b_ok nb ub retagRet q p_mtx a u caller_ret_ptr ret_ptr p0 p_lkr p_c id_ret id0 id_lkr id_c locs2
        hlk_pt_lay hlk_pos hal_m hmeta_m hret hfret hfa0 hf_ref hf_cas hwf_a0 hlay_cas hprov_ret hprov0 hpr_lkr hpr_c hsorted2 hperm2' hbb_ok)
      isplitr; { iexact Hinb_m }; isplitl [Hshr]; { iexact Hshr }; isplitl [Htok]; { simp only [Bool.not_false, ↓reduceIte]; iexact Htok }
      iframe Hp0 Hun_ret Htok_ret Htok0 Htok_lkr Htok_c Hpt_c Hun_lkr HdstU Hpu Hcont
    · -- Contended (`1 => b_spin -> b_back -> b_loop`)
      simp only [↓reduceIte, Option.getD]; rw [hcases1]; dsimp only
      let frSp := frSw.jumpToBlock b_spin
      have hnone_sp : frSp.locals.get t_sp = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2' (fun _ hm => by simp [hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2] at hm)
      iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) frSp up _ t_sp MiniRust.unitTy Size.ZERO Align.ONE hbb_spin rfl rfl hf_sp hlay_u hnone_sp hsz_u hsorted2)
      inext; iintro %id_sp %addr_sp %⟨_, _, _, hsorted3, hperm3⟩ Htok_sp Hun_sp; rw [show frSp.next_stmt + 1 = 1 from rfl]
      let p_sp : ThinPointer (BasicProvenance Unit) := { addr := addr_sp, provenance := some (id_sp, ()) }
      let locs3 := frSp.locals.insertOnly t_sp p_sp
      have hperm3' : locs3.entries.Perm [(t_sp, p_sp), (t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := hperm3.trans (List.Perm.cons _ hperm2')
      iapply (sm_lcfg_call_0arg hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frSp with locals := locs3, next_stmt := 1 } up _ spinLoopName spinLoopFn spPtr t_sp MiniRust.unitTy MiniRust.unitTy p_sp b_back u2 _
        hbb_spin rfl rfl hf_sp (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hSpPtr hSpFrom hSpWf hSpLoc hSpConv hSpRet hcompat_u hSpArgs)
      inext; isplitl [Hun_sp]; { iexact Hun_sp }; isplitr; { iapply hSpSpec }; isplitl [Hpu]; { dsimp only [spinMutexUnsyncSpec]; isplitr; { ipureintro; rfl }; iexact Hpu }
      iintro %rv_sp Hpost_sp Hpt_sp; irevert Hpost_sp; dsimp only [spinMutexUnsyncSpec]; iintro ⟨%hrv_sp, Hpu⟩; subst rv_sp
      let frBk := ({ frSp with locals := locs3, next_stmt := 1 } : StackFrame (BasicMem T)).jumpToBlock b_back
      iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frBk up _ t_sp MiniRust.unitTy Size.ZERO Align.ONE p_sp id_sp unitValue hbb_back rfl rfl hf_sp hlay_u hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) rfl)
      inext; isplitl [Htok_sp]; { iexact Htok_sp }; isplitl [Hpt_sp]; { iexact Hpt_sp }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩; rw [show frBk.next_stmt + 1 = 1 from rfl]
      have hperm4 : locs4.entries.Perm [(t_cas, p_c), (t_lk_ref, p_lkr), (ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3').cons_inv
      have hlocs4_eq : locs4 = locs2 := specMap_eq_of_sorted_get hsorted4 hsorted2 (fun k => by
        by_cases hm : ∃ v, (k, v) ∈ locs2.entries
        · obtain ⟨v, hv⟩ := hm; rw [specMap_get_of_perm_sorted hsorted4 (hperm4.trans hperm2'.symm) hv, specMap_get_of_sorted_mem hsorted2 hv]
        · rw [specMap_get_none_of_perm_not_mem hsorted4 (hperm4.trans hperm2'.symm) (fun v h => hm ⟨v, h⟩), specMap_get_none_of_not_mem (fun v h => hm ⟨v, h⟩)])
      iapply (LCfgWP_goto κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frBk with locals := locs4, next_stmt := 1 } up _ b_loop hbb_back rfl rfl)
      inext; rw [hlocs4_eq]; ihave Hun_c := live_place_pts_to_uninit pc.env { ptr := p_c.widen none, aligned := true } (.own 1) (.Int 1) (.Int mode.casIntTy) $$ Hpt_c
      iapply HIH $$ [] [Hp0 Hun_lkr Hun_c Hshr Htok_ret Hun_ret Htok0 Htok_lkr Htok_c HdstU Hpu Hcont]
      · ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) _ .Enabled up
      · dsimp only [InvLoop]; isplitr; { ipureintro; rfl }; iframe Hp0 Hun_lkr Hun_c Hshr Htok_ret Hun_ret Htok0 Htok_lkr Htok_c HdstU Hpu Hcont
  · ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) _ .Enabled up
  · dsimp only [InvLoop]; isplitr; { ipureintro; rfl }; iframe Hp0 Hun_lkr Hun_c Hshr Htok_ret Hun_ret Htok0 Htok_lkr Htok_c HdstU Hpu Hcont

theorem spinMutexLock_wp_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (mode : SpinMutexAtomicMode T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func casFn spinLoopFn : Function) (casName spinLoopName : FnName) (lkPt : PointeeInfo)
    (ret a0 t_lk_ref t_cas t_sp c0 : LocalName) (b0 b_loop b_sw b_ok b_spin b_back : BbName) (u1 u2 : Option BbName) (cases : SpecMap Int BbName) (bsw_stmts : List Statement) (retagRet : Bool)
    (Φ : SpinMutexGuardVal H_T.HiTy → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr) (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true)
    (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true) (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true) (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true) (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_cas ≠ ret ∧ t_cas ≠ a0 ∧ t_cas ≠ t_lk_ref ∧ t_sp ≠ ret ∧ t_sp ≠ a0 ∧ t_sp ≠ t_lk_ref ∧ t_sp ≠ t_cas)
    (hfret : func.locals.get ret = some gcfg.guardTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hf_ref : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hf_cas : func.locals.get t_cas = some (.Int mode.casIntTy)) (hf_sp : func.locals.get t_sp = some MiniRust.unitTy)
    (hcompat_cas : checkAbiCompatibility (.Int mode.casIntTy) (.Int mode.casIntTy) = .ret true)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_lk_ref, .StorageLive t_cas], .Goto b_loop, .Regular⟩)
    (hbb_loop : func.blocks.get b_loop = some ⟨[.Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))],
      .Call (.Constant (.FnPointer casName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_ref)] (.Local t_cas) (some b_sw) u1, .Regular⟩)
    (hbb_sw : func.blocks.get b_sw = some ⟨bsw_stmts, .Switch (.Load (.Local t_cas)) cases b_spin, .Regular⟩) (hbsw : bsw_stmts = [] ∨ bsw_stmts = [.Validate (.Local t_cas) false])
    (hcases0 : cases.get 0 = some b_ok) (hcases1 : cases.get 1 = none)
    (hbb_spin : func.blocks.get b_spin = some ⟨[.StorageLive t_sp], .Call (.Constant (.FnPointer spinLoopName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t_sp) (some b_back) u2, .Regular⟩)
    (hbb_back : func.blocks.get b_back = some ⟨[.StorageDead t_sp], .Goto b_loop, .Regular⟩)
    (hbb_ok : func.blocks.get b_ok = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local a0)] gcfg.guardTy)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_cas, .StorageDead t_lk_ref], .Return, .Regular⟩)
    (casPtr spPtr : ThinPointer (BasicProvenance Unit))
    (hCasPtr : pc.env.fn_ptrs.get casName = some casPtr) (hCasFrom : (pc.env.fnFromPtr (.Ptr (casPtr.widen none))).run = .ret (.ok casFn))
    (hCasWf : Function.Wf T casFn pc.env.prog) (hCasLoc : casFn.localsValidSize T = true) (hCasConv : func.calling_convention = casFn.calling_convention)
    (hCasRet : casFn.locals.get casFn.ret = some (.Int mode.casIntTy)) (hCasArgs : casFn.args = [c0]) (hCasA0 : casFn.locals.get c0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hCasSpec : ⊢@{IProp GF} lfn_spec pc TermPost casFn (spinMutexTryAcquireSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u))
    (hSpPtr : pc.env.fn_ptrs.get spinLoopName = some spPtr) (hSpFrom : (pc.env.fnFromPtr (.Ptr (spPtr.widen none))).run = .ret (.ok spinLoopFn))
    (hSpWf : Function.Wf T spinLoopFn pc.env.prog) (hSpLoc : spinLoopFn.localsValidSize T = true) (hSpConv : func.calling_convention = spinLoopFn.calling_convention)
    (hSpRet : spinLoopFn.locals.get spinLoopFn.ret = some MiniRust.unitTy) (hSpArgs : spinLoopFn.args = [])
    (hSpSpec : ⊢@{IProp GF} lfn_spec pc TermPost spinLoopFn (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = []⌝)) (fun _ rv => iprop(⌜rv = unitValue⌝)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexLockWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_mtx a u) := by
  iapply (spinMutexLock_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br MSpecs ms TermPost func Φ q p_mtx a u)
  exact spinMutexLock_auth_lfn_wp hwide cfg gcfg mode Inv γt_canon mtxSem br TermPost func casFn spinLoopFn casName spinLoopName lkPt
    ret a0 t_lk_ref t_cas t_sp c0 b0 b_loop b_sw b_ok b_spin b_back u1 u2 cases bsw_stmts retagRet q p_mtx a u
    hlk_pt_lay hlk_pt_inh hlk_pos hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_lk hinb_off_lk hf_lk_inb hlk_al_addr hsz_inb_m hsz_inb_lk
    hwf hargs hret hstart hdist hfret hfa0 hf_ref hf_cas hf_sp hcompat_cas hcompat_ref hcompat_u
    hbb0 hbb_loop hbb_sw hbsw hcases0 hcases1 hbb_spin hbb_back hbb_ok casPtr spPtr
    hCasPtr hCasFrom hCasWf hCasLoc hCasConv hCasRet hCasArgs hCasA0 hCasSpec
    hSpPtr hSpFrom hSpWf hSpLoc hSpConv hSpRet hSpArgs hSpSpec

end SpinMutexLockOps

end SpinMutexCFGAndNew

end Aeneas.Stdlib
