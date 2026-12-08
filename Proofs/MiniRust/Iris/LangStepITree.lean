import Iris.BI
import Iris.ProofMode
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.Invariants
import Iris.Instances.Lib.Token
import IrisITree.Core.Handler
import IrisITree.Core.Wpi
import IrisITree.Effects.Step
import MiniRustSpec.Lang.LangStep
import Proofs.MiniRust.Iris.ITreeBase
import Proofs.MiniRust.Iris.MiniRustConc
import Proofs.MiniRust.Iris.BasicMemITree

/-!
# Unified MiniRust `IrisITree` Language & Machine Effect Stack (`MiniRust.Iris.LangStepITree`)

Shared interface connecting `ITreeBase`, `MiniRustConc`, and `BasicMemITree` to both
`MachineAdequacy` and the language WP layer (`LangWP`, `AtomicWP`, `ConcLangWP`, `CallWP`, `CfgWP`):

1. **Effect & Handler Stacks:**
   - `langSpawnE M` / `langSpawnH M SpawnOblig`: single-step spawn effect returning `ThreadId`.
   - `machineOtherE M := miniRustConcE M ⊕ₑ stepE ⊕ₑ miniRustBaseTermE inst.Provenance`
   - `langE M := (langSpawnE M ⊕ₑ machineOtherE M) ⊕ₑ memCastE M`
   - `machineE M := machineOtherE M ⊕ₑ raceMemCastE M`
   - `langH T SpawnOblig TermPost` and `machineH T TermPost`.
2. **Embeddings & Coinductive Thread Execution:**
   - `embedLangStep tid`: embeds `Specr.ITree (LangStepSig M) (Except TerminationInfo α)` into `ITree (langE M) α`.
   - `embedRaceStep env tid`: embeds `Specr.ITree (RaceLangSig M) (Except TerminationInfo α)` into `ITree (machineE M) α`.
   - `threadITree env tid th`: coinductive (`partial_fixpoint`) `ITree (machineE M) PEmpty` executing a single thread
     with exact 1-to-1 `StepE.step` alignment to `Machine.step`.
   - `interp_expandLang_embedLangStep`: exact equational bridge between `ITree.interp (expandLangEvent env tid)`
     and `Specr`'s `expandNonAtomic`.
3. **Top-Level `threadWP` & One-Step Rule (`threadWP_step`):**
   - `threadWP env TermPost tid th := WPi (threadITree env tid th) @> machineH T TermPost; ⊤ {{ _v, False }}`
   - `threadWP_step` unfolds one `Thread.stepLang` via `wpi_step` + `wpi_expandNonAtomic_with` + `wpi_conc_{yield,block}`.
4. **Core `embedLangStep` `WPi` Lifting Rules** for `MemReq`, `CastReq`, `ConcReq`, `MiniRustReq`, and `PanicM`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.ITree (Effect Subeffect)
open _root_.ITree.Effects
open Specr MiniRust

/-! ## 1. Effects & Logical Handlers (`langE`, `machineE`, `langH`, `machineH`) -/

section EffectsAndHandlers

/-- Single-step spawn effect used in `langE M` so `LangStep` proofs do not depend on `threadITree`. -/
@[implicit_reducible]
def langSpawnE (M : Type) [Memory M] : ITree.Effect.{0} where
  I := StackFrame M
  O _ := ThreadId

unif_hint (M : Type) (inst : Memory M) (fr : StackFrame M) where
  |- (@langSpawnE M inst).O fr ≟ ThreadId

/-- Mask-native logical handler for `langSpawnE M`, parameterized by `SpawnOblig`. -/
def langSpawnH (M : Type) [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF]
    (SpawnOblig : ThreadId → Thread M → IProp GF) :
    IrisITree.IHandler (IProp GF) (langSpawnE M) where
  ihandle initFrame Φ _ :=
    iprop(∃ (n : Nat), thread_count n ∗
      (⌜0 < n⌝ -∗ thread_count (n + 1) -∗
        thread_status n (.own (Qp.half 1)) .Running ={∅}=∗
        (Φ (n : Int) ∗
         SpawnOblig (n : Int) { stack := [initFrame], state := .Enabled, unwind_payloads := [] })))
  ihandle_mono _ _ _ _ _ := by
    iintro HΦ _ ⟨%n, Hcnt, Hk⟩
    iexists n
    isplitl [Hcnt]; · iexact Hcnt
    iintro %hgt Hcnt' Hhalf
    imod Hk $$ %hgt Hcnt' Hhalf with ⟨Hpar, Hch⟩
    imodintro
    isplitl [Hpar HΦ]
    · iapply HΦ $$ Hpar
    · iexact Hch

instance langSpawnH_sequential (M : Type) [Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [ThreadStatusGS GF]
    (SpawnOblig : ThreadId → Thread M → IProp GF) :
    Sequential (langSpawnH M SpawnOblig) where
  is_seq := by
    dsimp only [langSpawnH]
    iintro %_ %_ %_ H
    iexact H

/-- Shared non-memory effect stack used in both `langE` and `machineE`. -/
abbrev machineOtherE (M : Type) [inst : Memory M] : ITree.Effect.{0} :=
  miniRustConcE M ⊕ₑ stepE ⊕ₑ miniRustBaseTermE inst.Provenance

/-- Non-memory effect stack of a single `LangStep` computation. -/
abbrev langOtherE (M : Type) [inst : Memory M] : ITree.Effect.{0} :=
  langSpawnE M ⊕ₑ machineOtherE M

/-- Complete effect stack for single-step `LangStep` reasoning (non-split `memCastE`). -/
abbrev langE (M : Type) [inst : Memory M] : ITree.Effect.{0} :=
  langOtherE M ⊕ₑ memCastE M

/-- Complete effect stack for split-step coinductive machine execution (`raceMemCastE`). -/
abbrev machineE (M : Type) [inst : Memory M] : ITree.Effect.{0} :=
  machineOtherE M ⊕ₑ raceMemCastE M

/-- Logical handler for `machineOtherE (BasicMem T)`. -/
abbrev machineOtherH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    IrisITree.IHandler (IProp GF) (machineOtherE (BasicMem T)) :=
  miniRustConcH (BasicMem T) ⊕ₕ stepH BIBase.later ⊕ₕ baseTermH (BasicProvenance Unit) TermPost

/-- Logical handler for `langOtherE (BasicMem T)`. -/
abbrev langOtherH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) :
    IrisITree.IHandler (IProp GF) (langOtherE (BasicMem T)) :=
  langSpawnH (BasicMem T) SpawnOblig ⊕ₕ machineOtherH T TermPost

/-- Complete single-step logical handler for `langE (BasicMem T)`. -/
abbrev langH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) :
    IrisITree.IHandler (IProp GF) (langE (BasicMem T)) :=
  langOtherH T SpawnOblig TermPost ⊕ₕ basicMemH T

/-- Complete split-step logical handler for `machineE (BasicMem T)`. -/
abbrev machineH (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) :
    IrisITree.IHandler (IProp GF) (machineE (BasicMem T)) :=
  machineOtherH T TermPost ⊕ₕ raceMemH T

/-- Monotonicity of `langH` in `TermPost`. -/
theorem langH_wandH_term {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost₁ TermPost₂ : TerminationInfo → IProp GF)
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info) :
    WandH (langH T SpawnOblig TermPost₁) (langH T SpawnOblig TermPost₂) := by
  letI : WandH (termH TermPost₁) (termH TermPost₂) := termH_wandH hTerm
  infer_instance

/-- Monotonicity of `langH` in `SpawnOblig`. -/
theorem langH_wandH_spawn {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (Spawn₁ Spawn₂ : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (hSpawn : ∀ ctid cth, Spawn₁ ctid cth ⊢ Spawn₂ ctid cth) :
    WandH (langH T Spawn₁ TermPost) (langH T Spawn₂ TermPost) := by
  letI : WandH (langSpawnH (BasicMem T) Spawn₁) (langSpawnH (BasicMem T) Spawn₂) := ⟨by
    intro fr Φ s
    dsimp only [langSpawnH]
    iintro ⟨%n, Hcnt, Hk⟩
    iexists n
    isplitl [Hcnt]; · iexact Hcnt
    iintro %hgt Hcnt' Hhalf
    imod Hk $$ %hgt Hcnt' Hhalf with ⟨Hpar, Hch⟩
    imodintro
    isplitl [Hpar]; · iexact Hpar
    iapply hSpawn; iexact Hch⟩
  infer_instance

end EffectsAndHandlers

/-! ## 2. `LangStep` / `RaceLang` Embeddings & Coinductive `threadITree` -/

section ThreadITree

/-- Yield at a split-step non-atomic boundary and emit the `StepE.step` tick for the resumed step. -/
def yieldStep {M : Type} [inst : Memory M] (tid : ThreadId) :
    ITree.ITree (machineE M) Unit :=
  (miniRustConcE M).trigger (.yield tid) >>= fun () => StepE.step

/-- Translate a `ConcReq M` into `langE M` (using `langSpawnE` for `.spawn`). -/
def triggerConcLangE {M : Type} [inst : Memory M] (tid : ThreadId) :
    (q : ConcReq M) → ITree.ITree (langE M) (ConcResp q)
  | .spawn initFrame => (langSpawnE M).trigger initFrame
  | .join target =>
    ((miniRustConcE M).trigger (.join tid target) : ITree.ITree (langE M) (Except TerminationInfo Bool)) >>= fun
      | .ok b => pure b
      | .error info => TermE.term info
  | .lockCreate => (miniRustConcE M).trigger (.lockCreate tid)
  | .lockAcquire lockId =>
    ((miniRustConcE M).trigger (.lockAcquire tid lockId) : ITree.ITree (langE M) (Except TerminationInfo Bool)) >>= fun
      | .ok b => pure b
      | .error info => TermE.term info
  | .lockRelease lockId =>
    ((miniRustConcE M).trigger (.lockRelease tid lockId) : ITree.ITree (langE M) (Except TerminationInfo Unit)) >>= fun
      | .ok () => pure ()
      | .error info => TermE.term info
  | .finishBottomFrame =>
    ((miniRustConcE M).trigger (.finishBottomFrame tid) : ITree.ITree (langE M) (Except TerminationInfo (Option Unit))) >>= fun
      | .ok (some ()) => pure ()
      | .ok none => StepE.step >>= fun () => TermE.term .Deadlock
      | .error info => TermE.term info

/-- Translate a single `LangStepSig M` event into `langE M`. -/
def triggerLangStep {M : Type} [inst : Memory M] (tid : ThreadId) :
    (q : (LangStepSig M).Req) → ITree.ITree (langE M) ((LangStepSig M).Resp q)
  | .inl (.inl q) => triggerMiniRustBase q
  | .inl (.inr q) => triggerConcLangE tid q
  | .inr q => triggerMemCast (M := M) q

/-- Embed a finite `LangStepSig M` computation into `ITree (langE M) α`, routing `.error info`
to `TermE.term info`. -/
def embedLangStep {M : Type} [inst : Memory M] (tid : ThreadId) {α : Type} :
    Specr.ITree (LangStepSig M) (Except TerminationInfo α) → ITree.ITree (langE M) α :=
  embedResultITree (triggerLangStep tid)

/-- Translate a `RaceConcReq M` event into `machineE M`, using `spawnTree` for `.spawn`. -/
def triggerRaceConcE {M : Type} [inst : Memory M] (tid : ThreadId)
    (spawnTree : ThreadId → Thread M → ITree.ITree (machineE M) PEmpty) :
    (q : RaceConcReq M) → ITree.ITree (machineE M) (RaceConcResp q)
  | .yield => yieldStep tid
  | .base (.spawn initFrame) =>
    ((miniRustConcE M).trigger (.spawn tid) : ITree.ITree (machineE M) SpawnResult) >>= fun
      | .parent ctid => pure ctid
      | .child ctid =>
        spawnTree ctid { stack := [initFrame], state := .Enabled, unwind_payloads := [] } >>= nofun
  | .base (.join target) =>
    ((miniRustConcE M).trigger (.join tid target) : ITree.ITree (machineE M) (Except TerminationInfo Bool)) >>= fun
      | .ok b => pure b
      | .error info => TermE.term info
  | .base .lockCreate => (miniRustConcE M).trigger (.lockCreate tid)
  | .base (.lockAcquire lockId) =>
    ((miniRustConcE M).trigger (.lockAcquire tid lockId) : ITree.ITree (machineE M) (Except TerminationInfo Bool)) >>= fun
      | .ok b => pure b
      | .error info => TermE.term info
  | .base (.lockRelease lockId) =>
    ((miniRustConcE M).trigger (.lockRelease tid lockId) : ITree.ITree (machineE M) (Except TerminationInfo Unit)) >>= fun
      | .ok () => pure ()
      | .error info => TermE.term info
  | .base .finishBottomFrame =>
    ((miniRustConcE M).trigger (.finishBottomFrame tid) : ITree.ITree (machineE M) (Except TerminationInfo (Option Unit))) >>= fun
      | .ok (some ()) => pure ()
      | .ok none => StepE.step >>= fun () => TermE.term .Deadlock
      | .error info => TermE.term info

/-- Translate a `RaceLangSig M` event into `machineE M`. -/
def triggerRaceLangStep {M : Type} [inst : Memory M] (tid : ThreadId)
    (spawnTree : ThreadId → Thread M → ITree.ITree (machineE M) PEmpty) :
    (q : (RaceLangSig M).Req) → ITree.ITree (machineE M) ((RaceLangSig M).Resp q)
  | .inl (.inl q) => triggerMiniRustBase q
  | .inl (.inr q) => triggerRaceConcE tid spawnTree q
  | .inr q => triggerRaceMemCast (M := M) q

/-- Embed a finite `RaceLangSig M` computation into `ITree (machineE M) α`, parameterized by
`spawnTree` so `threadITree` can tie the recursive knot via `partial_fixpoint`. -/
def embedRaceStepWith {M : Type} [inst : Memory M] (tid : ThreadId)
    (spawnTree : ThreadId → Thread M → ITree.ITree (machineE M) PEmpty) {α : Type} :
    Specr.ITree (RaceLangSig M) (Except TerminationInfo α) → ITree.ITree (machineE M) α :=
  embedResultITree (triggerRaceLangStep tid spawnTree)

private theorem triggerRaceConcE_mono {M : Type} [inst : Memory M]
    {α : Type} [Lean.Order.PartialOrder α]
    (tid : ThreadId)
    (f : α → ThreadId → Thread M → ITree.ITree (machineE M) PEmpty)
    (hf : Lean.Order.monotone f)
    (q : (RaceConcSig M).Req) :
    Lean.Order.monotone (fun x => triggerRaceConcE tid (f x) q) := by
  cases q with
  | yield => intro _ _ _; exact Lean.Order.PartialOrder.rel_refl
  | base cq =>
    cases cq with
    | spawn initFrame =>
      intro x y hxy
      dsimp only [triggerRaceConcE]
      apply Lean.Order.MonoBind.bind_mono_right
      intro sr
      cases sr with
      | parent ctid => exact Lean.Order.PartialOrder.rel_refl
      | child ctid =>
        apply Lean.Order.MonoBind.bind_mono_left
        exact hf x y hxy ctid _
    | join _ | lockCreate | lockAcquire _ | lockRelease _ | finishBottomFrame =>
      intro _ _ _; exact Lean.Order.PartialOrder.rel_refl

@[partial_fixpoint_monotone]
theorem embedRaceStepWith_mono {M : Type} [inst : Memory M]
    {α β : Type} [Lean.Order.PartialOrder α]
    (tid : ThreadId)
    (f : α → ThreadId → Thread M → ITree.ITree (machineE M) PEmpty)
    (hf : Lean.Order.monotone f)
    (t : Specr.ITree (RaceLangSig M) (Except TerminationInfo β)) :
    Lean.Order.monotone (fun x => embedRaceStepWith tid (f x) t) := by
  induction t with
  | ret res =>
    intro _ _ _
    cases res <;> dsimp only [embedRaceStepWith, embedResultITree] <;> exact Lean.Order.PartialOrder.rel_refl
  | vis q k ih =>
    dsimp only [embedRaceStepWith, embedResultITree]
    apply ITree.bind_mono (fun x => triggerRaceLangStep tid (f x) q)
      (fun x r => embedRaceStepWith tid (f x) (k r))
    · cases q with
      | inl q1 =>
        cases q1 with
        | inl _ => intro _ _ _; exact Lean.Order.PartialOrder.rel_refl
        | inr cq => exact triggerRaceConcE_mono tid f hf cq
      | inr _ => intro _ _ _; exact Lean.Order.PartialOrder.rel_refl
    · intro x y hxy r
      exact ih r x y hxy

/-- Coinductive `ITree` for a single MiniRust thread executing in `machineE M`.
Each `Machine.step` transition begins with exactly one `StepE.step` tick (including resumed
mid-step non-atomic accesses via `yieldStep` and deadlock transitions). -/
def threadITree {M : Type} [inst : Memory M] (env : GlobalEnv M)
    (tid : ThreadId) (th : Thread M) : ITree.ITree (machineE M) PEmpty := do
  StepE.step
  let th' ← embedRaceStepWith tid (threadITree env) (expandNonAtomic (th.stepLang env).run)
  match th'.state with
  | .Enabled =>
    (miniRustConcE M).trigger (.yield tid)
    threadITree env tid th'
  | .Terminated =>
    TermE.term (.Ub "unreachable: thread terminated without finishBottomFrame")
  | st =>
    match ← (miniRustConcE M).trigger (.block tid st) with
    | some () => threadITree env tid { th' with state := .Enabled }
    | none => do
      StepE.step
      TermE.term .Deadlock
partial_fixpoint

/-- Concrete `RaceLangSig M` embedding tied to `threadITree env`. -/
abbrev embedRaceStep {M : Type} [inst : Memory M] (env : GlobalEnv M) (tid : ThreadId) {α : Type} :
    Specr.ITree (RaceLangSig M) (Except TerminationInfo α) → ITree.ITree (machineE M) α :=
  embedRaceStepWith tid (threadITree env)

end ThreadITree

/-! ## 3. Exact Split-Step Expansion Bridge (`expandLangEvent`, `wpi_expandLang`, `threadWP_step`) -/

section ExpansionBridge

private theorem itree_bind_pure {E : ITree.Effect.{0}} {α : Type} (t : ITree.ITree E α) :
    t >>= pure = t := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | ret a => simp
    | tau t' => simp only [ITree.tau_bind, ITree.tau_approx_1, ih]
    | vis i k =>
      simp only [ITree.vis_bind, ITree.vis_approx_1]
      congr 1; funext o; exact ih (k o)

/-- Event translation from `langOtherE M` into `machineE M` (lowering `langSpawnE` into
`miniRustConcE.spawn` + `threadITree env`, identity on `machineOtherE M`). -/
def expandLangOtherEvent {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) :
    (i : (langOtherE M).I) → ITree.ITree (machineE M) ((langOtherE M).O i)
  | .inl initFrame =>
    (miniRustConcE M).trigger (.spawn tid) >>= fun
      | .parent ctid => pure ctid
      | .child ctid =>
        threadITree env ctid { stack := [initFrame], state := .Enabled, unwind_payloads := [] } >>= nofun
  | .inr i => (machineOtherE M).trigger i

/-- Full event translation from `langE M` into `machineE M` matching `Specr`'s `expandNonAtomic`. -/
def expandLangEvent {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) :
    (i : (langE M).I) → ITree.ITree (machineE M) ((langE M).O i)
  | .inl i => expandLangOtherEvent env tid i
  | .inr i => expandNonAtomicEvent (M := M) (yieldStep tid) i

private theorem interp_expandLang_term {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) (info : TerminationInfo) {α : Type} :
    ITree.ITree.interp (expandLangEvent env tid) (TermE.term info : ITree.ITree (langE M) α) =
      TermE.term info := by
  unfold TermE.term
  rw [itree_interp_trigger_bind]
  have htrig : ITree.ITree.interp (expandLangEvent env tid)
      (termE.trigger info : ITree.ITree (langE M) PEmpty) = termE.trigger info := by
    simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure]
    change (expandLangEvent env tid (.inl (.inr (.inr (.inr (.inl info))))) >>= pure) = _
    rw [itree_bind_pure]
    rfl
  rw [htrig]
  congr 1; funext x; exact nomatch x

private theorem interp_expandLang_step {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) :
    ITree.ITree.interp (expandLangEvent env tid) (StepE.step : ITree.ITree (langE M) PUnit) =
      StepE.step := by
  unfold StepE.step
  simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure]
  change (expandLangEvent env tid (.inl (.inr (.inr (.inl ⟨⟩)))) >>= pure) = _
  rw [itree_bind_pure]
  rfl

private theorem interp_expandLang_conc {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) (q : (miniRustConcE M).I) :
    ITree.ITree.interp (expandLangEvent env tid)
      ((miniRustConcE M).trigger q : ITree.ITree (langE M) ((miniRustConcE M).O q)) =
      (miniRustConcE M).trigger q := by
  simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure]
  change (expandLangEvent env tid (.inl (.inr (.inl q))) >>= pure) = _
  rw [itree_bind_pure]
  rfl

private theorem interp_expandLang_base {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) (q : (miniRustBaseE inst.Provenance).I) :
    ITree.ITree.interp (expandLangEvent env tid)
      ((miniRustBaseE inst.Provenance).trigger q : ITree.ITree (langE M) _) =
      (miniRustBaseE inst.Provenance).trigger q := by
  simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure]
  change (expandLangEvent env tid (.inl (.inr (.inr (.inr (.inr q))))) >>= pure) = _
  rw [itree_bind_pure]
  rfl

private theorem interp_expandLang_mem {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) (q : (memCastE M).I) :
    ITree.ITree.interp (expandLangEvent env tid)
      ((memCastE M).trigger q : ITree.ITree (langE M) ((memCastE M).O q)) =
      expandNonAtomicEvent (M := M) (yieldStep tid) q := by
  simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure]
  change (expandLangEvent env tid (.inr q) >>= pure) = _
  rw [itree_bind_pure]
  rfl

private theorem interp_expandLang_spawn {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) (fr : StackFrame M) :
    ITree.ITree.interp (expandLangEvent env tid)
      ((langSpawnE M).trigger fr : ITree.ITree (langE M) ThreadId) =
      expandLangOtherEvent env tid (.inl fr) := by
  simp only [ITree.Effect.trigger, ITree.interp_vis, ITree.interp_pure]
  change (expandLangEvent env tid (.inl (.inl fr)) >>= pure) = _
  rw [itree_bind_pure]
  rfl

private theorem interp_expandLang_concReq_bind {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) {α : Type} (cq : ConcReq M)
    (k : ConcResp cq → ITree.ITree (langE M) α) :
    ITree.ITree.interp (expandLangEvent env tid) (triggerConcLangE tid cq >>= k) =
      triggerRaceConcE tid (threadITree env) (.base cq) >>= fun r =>
        ITree.ITree.interp (expandLangEvent env tid) (k r) := by
  cases cq with
  | spawn initFrame =>
    dsimp only [triggerConcLangE, triggerRaceConcE]
    rw [itree_interp_trigger_bind, interp_expandLang_spawn]
    rfl
  | join target =>
    dsimp only [triggerConcLangE, triggerRaceConcE]
    rw [LawfulMonad.bind_assoc, itree_interp_trigger_bind, interp_expandLang_conc,
      LawfulMonad.bind_assoc]
    congr 1; funext res
    cases res with
    | ok b => simp only [pure_bind]
    | error info =>
      simp only [TermE.term_bind, interp_expandLang_term]
  | lockCreate =>
    dsimp only [triggerConcLangE, triggerRaceConcE]
    rw [itree_interp_trigger_bind, interp_expandLang_conc]
  | lockAcquire lockId =>
    dsimp only [triggerConcLangE, triggerRaceConcE]
    rw [LawfulMonad.bind_assoc, itree_interp_trigger_bind, interp_expandLang_conc,
      LawfulMonad.bind_assoc]
    congr 1; funext res
    cases res with
    | ok b => simp only [pure_bind]
    | error info =>
      simp only [TermE.term_bind, interp_expandLang_term]
  | lockRelease lockId =>
    dsimp only [triggerConcLangE, triggerRaceConcE]
    rw [LawfulMonad.bind_assoc, itree_interp_trigger_bind, interp_expandLang_conc,
      LawfulMonad.bind_assoc]
    congr 1; funext res
    cases res with
    | ok u => simp only [pure_bind]
    | error info =>
      simp only [TermE.term_bind, interp_expandLang_term]
  | finishBottomFrame =>
    dsimp only [triggerConcLangE, triggerRaceConcE]
    rw [LawfulMonad.bind_assoc, itree_interp_trigger_bind, interp_expandLang_conc,
      LawfulMonad.bind_assoc]
    congr 1; funext res
    cases res with
    | error info =>
      simp only [TermE.term_bind, interp_expandLang_term]
    | ok opt =>
      cases opt with
      | some u => simp only [pure_bind]
      | none =>
        rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
        have hst : ITree.ITree.interp (expandLangEvent env tid)
            ((stepE.trigger ⟨⟩ : ITree.ITree (langE M) PUnit) >>= fun () =>
              TermE.term .Deadlock >>= k) =
            (stepE.trigger ⟨⟩ >>= fun () =>
              ITree.ITree.interp (expandLangEvent env tid) (TermE.term .Deadlock >>= k)) := by
          rw [itree_interp_trigger_bind, show ITree.ITree.interp (expandLangEvent env tid)
            (stepE.trigger ⟨⟩ : ITree.ITree (langE M) PUnit) = stepE.trigger ⟨⟩ from
            interp_expandLang_step env tid]
        change ITree.ITree.interp (expandLangEvent env tid)
            ((stepE.trigger ⟨⟩ : ITree.ITree (langE M) PUnit) >>= fun () =>
              TermE.term .Deadlock >>= k) = _
        rw [hst]
        change (StepE.step >>= fun () => _) = (StepE.step >>= fun () => _)
        congr 1; funext u; cases u
        simp only [TermE.term_bind, interp_expandLang_term]

private theorem interp_expandLang_memCast_bind {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) {α : Type}
    (q : (memCastE M).I)
    (k : (MemCastSig M).Resp q → ITree.ITree (langE M) α) :
    ITree.ITree.interp (expandLangEvent env tid) (triggerMemCast (M := M) q >>= k) =
      ITree.ITree.interp (expandLangEvent env tid) (triggerMemCast (M := M) q) >>= fun r =>
        ITree.ITree.interp (expandLangEvent env tid) (k r) := by
  unfold triggerMemCast
  rw [LawfulMonad.bind_assoc, itree_interp_trigger_bind, itree_interp_trigger_bind,
    LawfulMonad.bind_assoc]
  congr 1; funext res
  cases q with
  | inl mq =>
    cases res with
    | ok r => simp only [unwrapMemCast, LawfulMonad.pure_bind, ITree.interp_pure]
    | error info => simp only [unwrapMemCast, TermE.term_bind, interp_expandLang_term]
  | inr cq =>
    cases res with
    | ok r => simp only [unwrapMemCast, LawfulMonad.pure_bind, ITree.interp_pure]
    | error info => simp only [unwrapMemCast, TermE.term_bind, interp_expandLang_term]

/-- Exact equational bridge: interpreting `embedLangStep tid t` with `expandLangEvent env tid`
yields `embedRaceStep env tid (expandNonAtomic t)`. -/
theorem interp_expandLang_embedLangStep {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (tid : ThreadId) {α : Type}
    (t : Specr.ITree (LangStepSig M) (Except TerminationInfo α)) :
    ITree.ITree.interp (expandLangEvent env tid) (embedLangStep tid t) =
      embedRaceStep env tid (expandNonAtomic t) := by
  induction t with
  | ret res =>
    cases res with
    | ok a =>
      simp only [embedLangStep, embedResultITree, expandNonAtomic, embedRaceStep,
        embedRaceStepWith, ITree.interp_pure]
    | error info =>
      exact interp_expandLang_term env tid info
  | vis q k ih =>
    cases q with
    | inl q1 =>
      cases q1 with
      | inl bq =>
        let bq' : Specr.MiniRustReq inst.Provenance := bq
        let k' : Specr.MiniRustResp inst.Provenance bq' →
            Specr.ITree (LangStepSig M) (Except TerminationInfo α) := k
        change ITree.ITree.interp (expandLangEvent env tid)
            ((miniRustBaseE inst.Provenance).trigger bq' >>= fun r => embedLangStep tid (k' r)) =
          ((miniRustBaseE inst.Provenance).trigger bq' >>= fun r =>
            embedRaceStep env tid (expandNonAtomic (k' r)))
        rw [itree_interp_trigger_bind, interp_expandLang_base]
        congr 1; funext r; exact ih r
      | inr cq =>
        let cq' : ConcReq M := cq
        let k' : ConcResp cq' → Specr.ITree (LangStepSig M) (Except TerminationInfo α) := k
        change ITree.ITree.interp (expandLangEvent env tid)
            (triggerConcLangE tid cq' >>= fun r => embedLangStep tid (k' r)) =
          (triggerRaceConcE tid (threadITree env) (.base cq') >>= fun r =>
            embedRaceStep env tid (expandNonAtomic (k' r)))
        rw [interp_expandLang_concReq_bind]
        congr 1; funext r; exact ih r
    | inr q2 =>
      cases q2 with
      | inr castq =>
        let castq' : CastReq inst.Provenance := castq
        let k' : CastResp inst.Provenance castq' →
            Specr.ITree (LangStepSig M) (Except TerminationInfo α) := k
        change ITree.ITree.interp (expandLangEvent env tid)
            (triggerMemCast (M := M) (.inr castq') >>= fun r => embedLangStep tid (k' r)) =
          (triggerRaceMemCast (M := M) (.inr castq') >>= fun r =>
            embedRaceStep env tid (expandNonAtomic (k' r)))
        rw [interp_expandLang_memCast_bind (q := .inr castq'),
          interp_triggerMemCast_cast (expandLangEvent env tid) (yieldStep tid)
            (fun info => interp_expandLang_term env tid info)
            (interp_expandLang_mem env tid)]
        congr 1; funext r; exact ih r
      | inl mq =>
        have hbase : ∀ (mq : MemReq inst.Provenance inst.FrameExtra)
            (k : MemResp inst.Provenance inst.FrameExtra mq →
              Specr.ITree (LangStepSig M) (Except TerminationInfo α)),
            (∀ r, ITree.ITree.interp (expandLangEvent env tid) (embedLangStep tid (k r)) =
              embedRaceStep env tid (expandNonAtomic (k r))) →
            expandNonAtomicEvent (M := M) (yieldStep (M := M) tid) (.inl mq) =
              (raceMemCastE M).trigger (.inl (.base mq)) →
            ITree.ITree.interp (expandLangEvent env tid)
              (triggerMemCast (M := M) (.inl mq) >>= fun r => embedLangStep tid (k r)) =
            (triggerRaceMemCast (M := M) (.inl (.base mq)) >>= fun r =>
              embedRaceStep env tid (expandNonAtomic (k r))) := by
          intro mq' k' ih' hbeq
          rw [interp_expandLang_memCast_bind (q := .inl mq'),
            interp_triggerMemCast_base (M := M) (expandLangEvent env tid) (yieldStep tid)
              (fun info => interp_expandLang_term env tid info)
              (interp_expandLang_mem env tid) mq' hbeq]
          congr 1; funext r; exact ih' r
        cases mq with
        | store ptr bytes align atomicity =>
          cases atomicity with
          | None =>
            have hstep : ∀ (k' : Unit → Specr.ITree (LangStepSig M) (Except TerminationInfo α)),
                (∀ r, ITree.ITree.interp (expandLangEvent env tid) (embedLangStep tid (k' r)) =
                  embedRaceStep env tid (expandNonAtomic (k' r))) →
                ITree.ITree.interp (expandLangEvent env tid)
                  (triggerMemCast (M := M) (.inl (.store ptr bytes align .None)) >>=
                    fun r => embedLangStep tid (k' r)) =
                (triggerRaceMemCast (M := M) (.inl (.beginNaStore ptr bytes align)) >>= fun r =>
                  embedRaceStep env tid
                    (match r with
                     | some tok =>
                       .vis (.inl (.inr .yield)) fun () =>
                         .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k' ())
                     | none => expandNonAtomic (k' ()))) := by
              intro k' ih'
              rw [interp_expandLang_memCast_bind (q := .inl (.store ptr bytes align .None)),
                interp_triggerMemCast_naStore (expandLangEvent env tid) (yieldStep tid)
                  (fun info => interp_expandLang_term env tid info)
                  (interp_expandLang_mem env tid)]
              simp only [LawfulMonad.bind_assoc]
              congr 1; funext tokOpt
              cases tokOpt with
              | none => simp only [pure_bind]; exact ih' ()
              | some tok =>
                simp only [embedRaceStep, embedRaceStepWith, embedResultITree,
                  triggerRaceLangStep, triggerRaceConcE, LawfulMonad.bind_assoc]
                congr 1; funext u; cases u
                congr 1; funext u2; cases u2
                exact ih' ()
            exact hstep k ih
          | Atomic => exact hbase (.store ptr bytes align .Atomic) k ih rfl
        | storeUnwrap ptr bytes align atomicity =>
          cases atomicity with
          | None =>
            have hstep : ∀ (k' : Unit → Specr.ITree (LangStepSig M) (Except TerminationInfo α)),
                (∀ r, ITree.ITree.interp (expandLangEvent env tid) (embedLangStep tid (k' r)) =
                  embedRaceStep env tid (expandNonAtomic (k' r))) →
                ITree.ITree.interp (expandLangEvent env tid)
                  (triggerMemCast (M := M) (.inl (.storeUnwrap ptr bytes align .None)) >>=
                    fun r => embedLangStep tid (k' r)) =
                (triggerRaceMemCast (M := M) (.inl (.beginNaStoreUnwrap ptr bytes align)) >>= fun r =>
                  embedRaceStep env tid
                    (match r with
                     | some tok =>
                       .vis (.inl (.inr .yield)) fun () =>
                         .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k' ())
                     | none => expandNonAtomic (k' ()))) := by
              intro k' ih'
              rw [interp_expandLang_memCast_bind (q := .inl (.storeUnwrap ptr bytes align .None)),
                interp_triggerMemCast_naStoreUnwrap (expandLangEvent env tid) (yieldStep tid)
                  (fun info => interp_expandLang_term env tid info)
                  (interp_expandLang_mem env tid)]
              simp only [LawfulMonad.bind_assoc]
              congr 1; funext tokOpt
              cases tokOpt with
              | none => simp only [pure_bind]; exact ih' ()
              | some tok =>
                simp only [embedRaceStep, embedRaceStepWith, embedResultITree,
                  triggerRaceLangStep, triggerRaceConcE, LawfulMonad.bind_assoc]
                congr 1; funext u; cases u
                congr 1; funext u2; cases u2
                exact ih' ()
            exact hstep k ih
          | Atomic => exact hbase (.storeUnwrap ptr bytes align .Atomic) k ih rfl
        | load ptr len align atomicity =>
          cases atomicity with
          | None =>
            have hstep : ∀ (k' : SpecList (AbstractByte inst.Provenance) →
                  Specr.ITree (LangStepSig M) (Except TerminationInfo α)),
                (∀ r, ITree.ITree.interp (expandLangEvent env tid) (embedLangStep tid (k' r)) =
                  embedRaceStep env tid (expandNonAtomic (k' r))) →
                ITree.ITree.interp (expandLangEvent env tid)
                  (triggerMemCast (M := M) (.inl (.load ptr len align .None)) >>=
                    fun r => embedLangStep tid (k' r)) =
                (triggerRaceMemCast (M := M) (.inl (.beginNaLoad ptr len align)) >>= fun (bytes, tokOpt) =>
                  embedRaceStep env tid
                    (match tokOpt with
                     | some tok =>
                       .vis (.inl (.inr .yield)) fun () =>
                         .vis (.inr (.inl (.endAccess tok))) fun () => expandNonAtomic (k' bytes)
                     | none => expandNonAtomic (k' bytes))) := by
              intro k' ih'
              rw [interp_expandLang_memCast_bind (q := .inl (.load ptr len align .None)),
                interp_triggerMemCast_naLoad (expandLangEvent env tid) (yieldStep tid)
                  (fun info => interp_expandLang_term env tid info)
                  (interp_expandLang_mem env tid)]
              simp only [LawfulMonad.bind_assoc]
              congr 1; funext pair
              rcases pair with ⟨bytes, tokOpt⟩
              cases tokOpt with
              | none => simp only [pure_bind]; exact ih' bytes
              | some tok =>
                simp only [embedRaceStep, embedRaceStepWith, embedResultITree,
                  triggerRaceLangStep, triggerRaceConcE, LawfulMonad.bind_assoc, pure_bind]
                congr 1; funext u; cases u
                congr 1; funext u2; cases u2
                exact ih' bytes
            exact hstep k ih
          | Atomic => exact hbase (.load ptr len align .Atomic) k ih rfl
        | allocate kind size align => exact hbase (.allocate kind size align) k ih rfl
        | deallocate ptr kind size align => exact hbase (.deallocate ptr kind size align) k ih rfl
        | atomicRmw ptr len align f => exact hbase (.atomicRmw ptr len align f) k ih rfl
        | isDereferenceable ptr len => exact hbase (.isDereferenceable ptr len) k ih rfl
        | dereferenceable ptr len => exact hbase (.dereferenceable ptr len) k ih rfl
        | retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup =>
          exact hbase (.retagPtr fe ptr ptrTy fnEntry implicitWrites vtableLookup) k ih rfl
        | endCall fe => exact hbase (.endCall fe) k ih rfl
        | leakCheck => exact hbase .leakCheck k ih rfl

/-- Top-level thread weakest precondition: `WPi` over `threadITree` with `machineH`. -/
def threadWP {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (th : Thread (BasicMem T)) : IProp GF :=
  WPi (threadITree env tid th) @> machineH T TermPost; ⊤ {{ _v, False }}

theorem wpi_yieldStep {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (Φ : Unit → IProp GF) :
    Φ () -∗
    WPi (yieldStep (M := BasicMem T) tid) @> machineH T TermPost; ⊤ {{ Φ }} := by
  iintro HΦ
  unfold yieldStep
  iapply wpi_bind
  iapply (wpi_conc_yield (M := BasicMem T) (H := machineH T TermPost) tid)
  iapply (wpi_step (H := machineH T TermPost) (m := BIBase.later) ⊤ ⊤)
  inext
  imodintro
  iexact HΦ

/-- Split-step expansion for `langE` computations into `machineE` via `wpi_translation`. -/
theorem wpi_expandLang {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {α : Type} (Ms Me : CoPset)
    (t : ITree.ITree (langE (BasicMem T)) α) (Φ : α → IProp GF) :
    WPi t @> langH T (threadWP env TermPost) TermPost; Ms, Me {{ Φ }} -∗
    WPi (ITree.ITree.interp (expandLangEvent env tid) t) @> machineH T TermPost; Ms, Me {{ Φ }} := by
  iintro Hwp
  iapply IrisITree.wpi_translation $$ Hwp
  iintro !> %i %k %Ψ Hh
  cases i with
  | inl i_other =>
    cases i_other with
    | inl initFrame =>
      dsimp only [langH, langOtherH, sumH, langSpawnH, expandLangEvent, expandLangOtherEvent]
      rw [LawfulMonad.bind_assoc]
      iapply (wpi_trigger_bind (H' := miniRustConcH (BasicMem T)))
      imodintro
      dsimp only [miniRustConcH]
      icases Hh with ⟨%n, Hcnt, Hk⟩
      iexists n
      isplitl [Hcnt]; · iexact Hcnt
      iintro %hgt Hcnt' Hhalf
      imod Hk $$ %hgt Hcnt' Hhalf with ⟨Hpar, Hch⟩
      imodintro
      isplitl [Hpar]
      · simp only [pure_bind]
        iexact Hpar
      · let tChild : ITree.ITree (machineE (BasicMem T)) α :=
          threadITree env (n : Int)
            { stack := [initFrame], state := .Enabled, unwind_payloads := [] } >>= nofun
        have hchild : ((threadITree env (n : Int)
            { stack := [initFrame], state := .Enabled, unwind_payloads := [] } >>= nofun) >>=
              fun r => ITree.ITree.interp (expandLangEvent env tid) (k r)) = tChild := by
          rw [LawfulMonad.bind_assoc]; congr 1; funext x; exact nomatch x
        rw [hchild]
        ieval (unfold threadWP) at Hch
        ihave Hch1 : WPi tChild @> machineH T TermPost; ⊤, Me {{ _v, False }} $$ [Hch]
        · dsimp only [tChild]
          iapply (wpi_bind (A := PEmpty))
          iapply wpi_wand $$ Hch
          iintro %x ⟨⟩
        iapply (fupd_wpi_empty (H := machineH T TermPost) (Ms := ⊤) (Me := Me)
          (t := tChild) (fun _ => iprop(False))).mp $$ Hch1
    | inr i_mo =>
      cases i_mo with
      | inl i_conc =>
        dsimp only [langH, langOtherH, machineOtherH, sumH, expandLangEvent, expandLangOtherEvent]
        have htr : ((machineOtherE (BasicMem T)).trigger (.inl i_conc) :
            ITree.ITree (machineE (BasicMem T)) _) = (miniRustConcE (BasicMem T)).trigger i_conc := rfl
        rw [htr]
        iapply (wpi_trigger_bind (H' := miniRustConcH (BasicMem T)))
        imodintro
        iexact Hh
      | inr i_sb =>
        cases i_sb with
        | inl i_step =>
          dsimp only [langH, langOtherH, machineOtherH, sumH, expandLangEvent, expandLangOtherEvent]
          have htr : ((machineOtherE (BasicMem T)).trigger (.inr (.inl i_step)) :
              ITree.ITree (machineE (BasicMem T)) _) = stepE.trigger i_step := rfl
          rw [htr]
          iapply (wpi_trigger_bind (H' := stepH BIBase.later))
          imodintro
          iexact Hh
        | inr i_bt =>
          cases i_bt with
          | inl i_term =>
            dsimp only [langH, langOtherH, machineOtherH, baseTermH, sumH, expandLangEvent, expandLangOtherEvent]
            have htr : ((machineOtherE (BasicMem T)).trigger (.inr (.inr (.inl i_term))) :
                ITree.ITree (machineE (BasicMem T)) _) = termE.trigger i_term := rfl
            rw [htr]
            iapply (wpi_trigger_bind (H' := termH TermPost))
            imodintro
            iexact Hh
          | inr i_base =>
            dsimp only [langH, langOtherH, machineOtherH, baseTermH, sumH, expandLangEvent, expandLangOtherEvent]
            have htr : ((machineOtherE (BasicMem T)).trigger (.inr (.inr (.inr i_base))) :
                ITree.ITree (machineE (BasicMem T)) _) =
                (miniRustBaseE (BasicProvenance Unit)).trigger i_base := rfl
            rw [htr]
            iapply (wpi_trigger_bind (H' := miniRustBaseH (BasicProvenance Unit)))
            imodintro
            iexact Hh
  | inr i_mem =>
    dsimp only [langH, sumH, expandLangEvent]
    iapply (wpi_expandNonAtomicEvent (yieldStep tid) (wpi_yieldStep TermPost tid) i_mem
      (fun a => ITree.ITree.interp (expandLangEvent env tid) (k a)) Me Ψ) $$ Hh

/-- Fancy-update elimination on `threadWP`. -/
theorem threadWP_fupd {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (th : Thread (BasicMem T)) :
    (|={⊤}=> threadWP env TermPost tid th) ⊢ threadWP env TermPost tid th := by
  unfold threadWP
  iintro H
  iapply fupd_wpi $$ H

/-- Monotonicity of `threadWP` in `TermPost`. -/
theorem threadWP_mono_term {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost₁ TermPost₂ : TerminationInfo → IProp GF)
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info)
    (tid : ThreadId) (th : Thread (BasicMem T)) :
    threadWP env TermPost₁ tid th ⊢ threadWP env TermPost₂ tid th := by
  letI : WandH (termH TermPost₁) (termH TermPost₂) := termH_wandH hTerm
  letI : WandH (machineH T TermPost₁) (machineH T TermPost₂) := inferInstance
  unfold threadWP
  iintro H
  iapply wpi_wandH $$ H

/-- One-step unfolding rule for `threadWP`: consumes one `▷` (from `StepE.step`),
runs `embedLangStep tid (th.stepLang env).run` under `langH`, and handles `.Enabled` /
`.BlockedOnJoin` / `.BlockedOnLock` transitions via `miniRustConcH`. -/
theorem threadWP_step {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (th : Thread (BasicMem T)) :
    ▷ WPi (embedLangStep tid (th.stepLang env).run) @>
        langH T (threadWP env TermPost) TermPost; ⊤
      {{ th',
        match th'.state with
        | .Enabled => threadWP env TermPost tid th'
        | .BlockedOnJoin target =>
          (thread_terminated target.toNat -∗
            threadWP env TermPost tid { th' with state := .Enabled }) ∧
          ▷ TermPost .Deadlock
        | .BlockedOnLock lid =>
          (∃ Q : IProp GF,
            lockClaimVS lid tid Q ∗
            (Q -∗ threadWP env TermPost tid { th' with state := .Enabled })) ∧
          ▷ TermPost .Deadlock
        | .Terminated => False }} -∗
    threadWP env TermPost tid th := by
  rw (occs := [1]) [show threadWP env TermPost tid th =
      WPi (threadITree env tid th) @> machineH T TermPost; ⊤ {{ _v, False }} from rfl]
  rw [threadITree]
  iintro Hstep
  iapply wpi_bind
  iapply (wpi_step (H := machineH T TermPost) (m := BIBase.later) ⊤ ⊤)
  inext
  imodintro
  iapply wpi_bind
  have hexp : embedRaceStepWith tid (threadITree env) (expandNonAtomic (th.stepLang env).run) =
      ITree.ITree.interp (expandLangEvent env tid) (embedLangStep tid (th.stepLang env).run) :=
    (interp_expandLang_embedLangStep env tid (th.stepLang env).run).symm
  rw [hexp]
  iapply wpi_wand $$ [Hstep]
  · iapply (wpi_expandLang env TermPost tid ⊤ ⊤) $$ Hstep
  iintro %th' Hpost
  cases hst : th'.state with
  | Enabled =>
    ieval (unfold threadWP) at Hpost
    iapply wpi_bind
    iapply (wpi_conc_yield (M := BasicMem T) (H := machineH T TermPost) tid)
    iexact Hpost
  | Terminated =>
    icases Hpost with ⟨⟩
  | BlockedOnJoin target =>
    ieval (unfold threadWP) at Hpost
    iapply wpi_bind
    iapply (wpi_conc_block_join_raw (M := BasicMem T) (H := machineH T TermPost) tid target)
    isplit
    · icases Hpost with ⟨Hok, -⟩
      iintro #Hterm
      iapply Hok $$ Hterm
    · icases Hpost with ⟨-, Hdead⟩
      iapply wpi_bind
      iapply (wpi_step (H := machineH T TermPost) (m := BIBase.later) ⊤ ⊤)
      inext; imodintro
      iapply wpi_term $$ Hdead
  | BlockedOnLock lid =>
    ieval (unfold threadWP) at Hpost
    iapply wpi_bind
    iapply (wpi_trigger (H' := miniRustConcH (BasicMem T)))
    dsimp only [miniRustConcH]
    iapply fupd_mask_intro_subseteq (by simp)
    isplit
    · icases Hpost with ⟨⟨%Q, Hcl, Hwake⟩, -⟩
      iexists Q
      isplitl [Hcl]; · iexact Hcl
      iintro HQ
      iapply fupd_mask_intro_subseteq (by simp)
      iapply Hwake $$ HQ
    · icases Hpost with ⟨-, Hdead⟩
      iapply fupd_mask_intro_subseteq (by simp)
      iapply wpi_bind
      iapply (wpi_step (H := machineH T TermPost) (m := BIBase.later) ⊤ ⊤)
      inext; imodintro
      iapply wpi_term $$ Hdead

end ExpansionBridge

/-! ## 4. Core `embedLangStep` Equational & `WPi` Lifting Lemmas -/

section LangStepCoreRules

variable {M : Type} [inst : Memory M]

@[simp] theorem embedLangStep_ret_ok (tid : ThreadId) {α : Type} (a : α) :
    embedLangStep (M := M) tid (.ret (.ok a)) = pure a := rfl

@[simp] theorem embedLangStep_ret_error (tid : ThreadId) {α : Type} (info : TerminationInfo) :
    embedLangStep (M := M) tid (α := α) (.ret (.error info)) = TermE.term info := rfl

@[simp] theorem embedLangStep_pure (tid : ThreadId) {α : Type} (a : α) :
    embedLangStep (M := M) tid (pure a : LangStepM M α).run = pure a := rfl

@[simp] theorem embedLangStep_bind (tid : ThreadId) {α β : Type}
    (t : LangStepM M α) (f : α → LangStepM M β) :
    embedLangStep (M := M) tid (t >>= f).run =
      embedLangStep (M := M) tid t.run >>= fun a => embedLangStep (M := M) tid (f a).run :=
  embedResultITree_bind (triggerLangStep tid) t f

@[simp] theorem embedLangStep_triggerMem (tid : ThreadId)
    (q : MemReq inst.Provenance inst.FrameExtra) :
    embedLangStep (M := M) tid (triggerMem (M := M) q).run =
      triggerMemCast (M := M) (.inl q) := by
  change (triggerMemCast (M := M) (.inl q) >>= pure) = _
  exact itree_bind_pure _

@[simp] theorem embedLangStep_triggerCast (tid : ThreadId)
    (q : CastReq inst.Provenance) :
    embedLangStep (M := M) tid (triggerCast (M := M) q).run =
      triggerMemCast (M := M) (.inr q) := by
  change (triggerMemCast (M := M) (.inr q) >>= pure) = _
  exact itree_bind_pure _

@[simp] theorem embedLangStep_triggerConcLang (tid : ThreadId) (q : ConcReq M) :
    embedLangStep (M := M) tid (triggerConcLang (M := M) q).run =
      triggerConcLangE tid q := by
  change (triggerConcLangE tid q >>= pure) = _
  exact itree_bind_pure _

@[simp] theorem embedLangStep_liftSpecLang (tid : ThreadId) {α : Type}
    (m : NdResultM inst.Provenance α) :
    embedLangStep (M := M) tid (liftSpecLang (M := M) m).run =
      embedResultITree (GE := langE M) triggerMiniRustBase m.run := by
  have aux : ∀ tr : Specr.SpecTree inst.Provenance (Except TerminationInfo α),
      embedLangStep (M := M) tid (Specr.ITree.inl (Specr.ITree.inl tr)) =
        embedResultITree (GE := langE M) triggerMiniRustBase tr := by
    intro tr
    induction tr with
    | ret res => cases res <;> rfl
    | vis q k ih =>
      simp only [Specr.ITree.inl, embedLangStep, embedResultITree, triggerLangStep]
      congr 1; funext r; exact ih r
  exact aux m.run

section LangStepWpi

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

theorem wpi_lang_wand_term
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost₁ TermPost₂ : TerminationInfo → IProp GF)
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info)
    (tid : ThreadId) {α : Type} (Ms Me : CoPset)
    (t : Specr.ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α)) (Φ : α → IProp GF) :
    WPi (embedLangStep tid t) @> langH T SpawnOblig TermPost₁; Ms, Me {{ Φ }} -∗
    WPi (embedLangStep tid t) @> langH T SpawnOblig TermPost₂; Ms, Me {{ Φ }} := by
  letI : WandH (langH T SpawnOblig TermPost₁) (langH T SpawnOblig TermPost₂) :=
    langH_wandH_term SpawnOblig TermPost₁ TermPost₂ hTerm
  iintro H
  iapply wpi_wandH $$ H

theorem wpi_lang_noErr_weaken
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {α : Type} (Ms Me : CoPset)
    (t : Specr.ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α)) (Φ : α → IProp GF) :
    WPi (embedLangStep tid t) @> langH T SpawnOblig NoErrPost; Ms, Me {{ Φ }} -∗
    WPi (embedLangStep tid t) @> langH T SpawnOblig TermPost; Ms, Me {{ Φ }} :=
  wpi_lang_wand_term SpawnOblig NoErrPost TermPost (fun _ => by iintro ⟨⟩) tid Ms Me t Φ

theorem wpi_lang_noErr_bind
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {α β : Type} (Ms Mm Me : CoPset)
    (t : LangStepM (BasicMem T) α) (f : α → LangStepM (BasicMem T) β) (Φ : β → IProp GF) :
    WPi (embedLangStep tid t.run) @> langH T SpawnOblig NoErrPost; Ms, Mm
      {{ a, WPi (embedLangStep tid (f a).run) @> langH T SpawnOblig TermPost; Mm, Me {{ Φ }} }} -∗
    WPi (embedLangStep tid (t >>= f).run) @> langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  iintro H
  rw [embedLangStep_bind]
  iapply (wpi_bind_strong Mm)
  iapply wpi_lang_noErr_weaken $$ H

theorem wpi_lang_liftPanic
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {α : Type} (Ms : CoPset)
    (m : PanicM α) {a : α} (hm : m = .ret a) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (liftM m : LangStepM (BasicMem T) α).run) @>
        langH T SpawnOblig TermPost; Ms {{ r, ⌜r = a⌝ }} := by
  have hrun : (liftM m : LangStepM (BasicMem T) α).run = .ret (.ok a) := by
    simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
      Functor.map]
    rw [hm]; rfl
  rw [hrun, embedLangStep_ret_ok]
  iintro _
  iapply wpi_pure
  ipureintro; rfl

theorem wpi_lang_liftResultPanic
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {α : Type} (Ms : CoPset)
    (m : ResultPanicM α) {a : α} (hm : m.run = .ret (.ok a)) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (liftM m : LangStepM (BasicMem T) α).run) @>
        langH T SpawnOblig TermPost; Ms {{ r, ⌜r = a⌝ }} := by
  have hrun : (liftM m : LangStepM (BasicMem T) α).run = .ret (.ok a) := by
    simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk]
    dsimp only [ExceptT.run] at hm
    rw [hm]; rfl
  rw [hrun, embedLangStep_ret_ok]
  iintro _
  iapply wpi_pure
  ipureintro; rfl

/-- High-level `WPi` rule for `triggerConcLang (.spawn initFrame)` inside `langH`. -/
theorem wpi_lang_spawn [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (Ms Me : CoPset) (N : Namespace) (tid : ThreadId) (n : Nat)
    (initFrame : StackFrame (BasicMem T))
    (Q : ThreadId → IProp GF) (Φ : ThreadId → IProp GF) :
    thread_count n -∗
    (∀ γ, ⌜0 < n⌝ -∗ finish_oblig N γ (n : Int) (Q (n : Int)) -∗
      SpawnOblig (n : Int) { stack := [initFrame], state := .Enabled, unwind_payloads := [] }) -∗
    (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) ={Ms, Me}=∗
      Φ (n : Int)) -∗
    WPi (embedLangStep tid (triggerConcLang (.spawn initFrame)).run) @>
      langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  rw [embedLangStep_triggerConcLang]
  dsimp only [triggerConcLangE]
  iintro Hcnt Hchild Hparent
  iapply (wpi_trigger (H' := langSpawnH (BasicMem T) SpawnOblig))
  iapply fupd_mask_intro (by simp)
  iintro Hmask
  dsimp only [langSpawnH]
  iexists n
  isplitl [Hcnt]; · iexact Hcnt
  iintro %hgt Hcnt' Hhalf
  have hn_nat : (n : Int).toNat = n := Int.toNat_natCast n
  have hge0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have hne0 : (n : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hgt)
  imod Hmask
  imod (token_alloc (GF := GF)) with ⟨%γ_join, Hjoin⟩
  imod (token_alloc (GF := GF)) with ⟨%γ_fin, Hfin⟩
  let γ : GName × GName := (γ_join, γ_fin)
  imod (inv_alloc N Ms (join_inv_body γ n (Q (n : Int)))) $$ [Hhalf] with #Hinv
  · imodintro; unfold join_inv_body; ileft; iexact Hhalf
  ihave Hjh : join_handle N γ (n : Int) (Q (n : Int)) $$ [Hjoin]
  · unfold join_handle join_inv
    isplit; · ipureintro; exact hge0
    isplit; · rw [hn_nat]; iexact Hinv
    iexact Hjoin
  imod Hparent $$ %γ %hgt Hcnt' Hjh with Hφ
  iapply fupd_mask_intro (by simp)
  iintro HcloseMe
  isplitl [Hφ HcloseMe]
  · imod HcloseMe; imodintro; iexact Hφ
  · iapply Hchild $$ %γ %hgt [Hfin]
    unfold finish_oblig join_inv
    isplit; · ipureintro; exact hne0
    isplit; · rw [hn_nat]; iexact Hinv
    iexact Hfin

/-- High-level `WPi` rule for `triggerConcLang (.join target)` inside `langH`. -/
theorem wpi_lang_join [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid target : ThreadId)
    (Q : IProp GF) (Φ : Bool → IProp GF) :
    join_handle N γ target Q -∗
    (∀ done : Bool,
      (match done with | true => ▷ Q | false => join_handle N γ target Q) -∗ Φ done) -∗
    WPi (embedLangStep tid (triggerConcLang (.join target)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  rw [embedLangStep_triggerConcLang]
  dsimp only [triggerConcLangE]
  iintro Hjh Hk
  iapply (wpi_bind (A := Except TerminationInfo Bool))
  iapply (wpi_conc_join (M := BasicMem T) (H := langH T SpawnOblig TermPost) N γ tid target Q) $$ Hjh
  iintro %done Hres
  iapply wpi_pure
  iapply Hk $$ %done Hres

/-- High-level `WPi` rule for `triggerConcLang .lockCreate` inside `langH`. -/
theorem wpi_lang_lockCreate
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (Ms Me : CoPset) (N : Namespace) (tid : ThreadId)
    (n : Nat) (R : IProp GF) (Φ : LockId → IProp GF) :
    par_lock_count n -∗
    ▷ R -∗
    (par_lock_count (n + 1) -∗ is_par_lock N n R ={Ms, Me}=∗ Φ (n : Int)) -∗
    WPi (embedLangStep tid (triggerConcLang .lockCreate).run) @>
      langH T SpawnOblig TermPost; Ms, Me {{ Φ }} := by
  rw [embedLangStep_triggerConcLang]
  dsimp only [triggerConcLangE]
  exact wpi_conc_lockCreate (M := BasicMem T) (H := langH T SpawnOblig TermPost) Ms Me N tid n R Φ

/-- High-level `WPi` rule for `triggerConcLang (.lockAcquire lockId)` inside `langH`. -/
theorem wpi_lang_lockAcquire
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lockId : LockId)
    (R : IProp GF) (Φ : Bool → IProp GF) :
    ⌜0 ≤ lockId⌝ -∗
    is_par_lock N lockId.toNat R -∗
    (∀ acq : Bool,
      (match acq with
       | true => par_lock_owner lockId.toNat tid ∗ ▷ R
       | false => emp) -∗ Φ acq) -∗
    WPi (embedLangStep tid (triggerConcLang (.lockAcquire lockId)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  rw [embedLangStep_triggerConcLang]
  dsimp only [triggerConcLangE]
  iintro %h0 #Hlock Hk
  iapply (wpi_bind (A := Except TerminationInfo Bool))
  iapply (wpi_conc_lockAcquire (M := BasicMem T) (H := langH T SpawnOblig TermPost) N tid lockId R)
    $$ %h0 Hlock
  iintro %acq Hres
  iapply wpi_pure
  iapply Hk $$ %acq Hres

/-- High-level `WPi` rule for `triggerConcLang (.lockRelease lockId)` inside `langH`. -/
theorem wpi_lang_lockRelease
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lockId : LockId)
    (R : IProp GF) (Φ : Unit → IProp GF) :
    ⌜0 ≤ lockId⌝ -∗
    is_par_lock N lockId.toNat R -∗
    par_lock_owner lockId.toNat tid -∗
    ▷ R -∗
    Φ () -∗
    WPi (embedLangStep tid (triggerConcLang (.lockRelease lockId)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  rw [embedLangStep_triggerConcLang]
  dsimp only [triggerConcLangE]
  iintro %h0 #Hlock Hown HR Hϕ
  iapply (wpi_bind (A := Except TerminationInfo Unit))
  iapply (wpi_conc_lockRelease (M := BasicMem T) (H := langH T SpawnOblig TermPost) N tid lockId R)
    $$ %h0 Hlock Hown HR
  iapply wpi_pure
  iexact Hϕ

/-- High-level `WPi` rule for `triggerConcLang .finishBottomFrame` inside `langH`:
discharges any postcondition `Φ` given `finish_oblig`, `▷ Q`, and `▷ TermPost .Deadlock`. -/
theorem wpi_lang_finishBottomFrame [TokenG GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    (Q : IProp GF) (Φ : Unit → IProp GF) :
    finish_oblig N γ tid Q -∗
    ▷ Q -∗
    ▷ TermPost .Deadlock -∗
    WPi (embedLangStep tid (triggerConcLang .finishBottomFrame).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  rw [embedLangStep_triggerConcLang]
  dsimp only [triggerConcLangE]
  iintro Hfin HQ Hdead
  iapply (wpi_bind (A := Except TerminationInfo (Option Unit)))
  iapply (wpi_conc_finishBottomFrame (M := BasicMem T) (H := langH T SpawnOblig TermPost)
    N γ tid Q) $$ Hfin HQ
  iapply wpi_bind
  iapply (wpi_step (H := langH T SpawnOblig TermPost) (m := BIBase.later) ⊤ ⊤)
  inext; imodintro
  iapply wpi_term $$ Hdead

end LangStepWpi

end LangStepCoreRules

end MiniRust.Iris
