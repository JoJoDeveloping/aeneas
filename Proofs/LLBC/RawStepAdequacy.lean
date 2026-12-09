import LLBC.Import.Lower
import LLBC.Import.Json
import Tools.LayoutCompute

/-!
# Raw 1-Step MiniRust Execution Traces & Pure LLBC Import-Pipeline Bridges

This module is **100% pure / Iris-free** (importing only `LLBC.Import.Lower`,
`LLBC.Import.Json`, and `Tools.LayoutCompute` — and *not* `LLBC.Adequacy` or any Iris module) and provides:

1. **Part A — Elementary Raw 1-Step MiniRust Operational Traces (`BasicMem T`):**
   Connects the coinductive `SpecTree` safety predicate `SafeStepsIO` directly to
   `Machine.new (BasicMem T) prog () .Stdout .Stderr` and raw 1-step `Machine.step`
   transitions, via elementary inductive relations (`RawTreeStep`, `RawStepsTrace`,
   `RawMachineTrace`) and explicit `AngelicResolver` / `DemonicAdversary` witnesses,
   without any `SafeSteps` jargon in the conclusions.

   **Scope of Memory Model:** This targets `ConcurrentMemory (BasicMem T)` — proving
   spatial, temporal, and validity safety together with SC-DRF data-race freedom.
   Tree Borrows aliasing checks (`TreeBorrowsMemory`) are out of scope.

2. **Part B — Pure Imported-Rust (`LLBC.Crate` / JSON) → `monomorphize?` Bridges:**
   Defines `parseAndMonomorphizeLlbc?` and connects `Lean.Json.parse`,
   `MiniRust.LLBC.parseLlbcJson`, `importLlbc?`, `monomorphizeLlbc?`,
   `monomorphizeLlbcWithOracle?`, and `monomorphize3Tier?` directly to
   `completeBundleOracle?`, `verifyFixedOracle`, and `monomorphize?`.
-/

namespace LLBC

open Specr MiniRust MiniRust.Poly MiniRust.LLBC

/-! ## Part A: Elementary Raw 1-Step MiniRust Execution Traces -/

section RawStepTraces

/-- Outcome of resolving a single finite `SpecTree` step (such as `(Machine.new ...).run`
    or `(Machine.step m).run`) under an angelic resolver and demonic choices. -/
inductive RawTreeOutcome (S ERes : Type) where
  | panic (msg : String)
  | terminated (info : ERes) (out err : String)
  | next (s' : S) (out err : String)
  deriving Repr, DecidableEq

/-- Outcome of resolving a `SpecTree` against a total `DemonicAdversary` that may
    return `none` if a `.pick` predicate is unsatisfiable. -/
inductive AdvTreeOutcome (S ERes : Type) where
  | panic (msg : String)
  | stuckPick
  | terminated (info : ERes) (out err : String)
  | next (s' : S) (out err : String)
  deriving Repr, DecidableEq

/-- Outcome of a finite `k`-step prefix of raw `Machine.step` execution from
    `Machine.new`. -/
inductive RawTraceResult (S ERes : Type) where
  | panicked (stepsDone : Nat) (msg : String)
  | terminated (stepsDone : Nat) (info : ERes) (out err : String)
  | running (stepsDone : Nat) (state : S) (out err : String)
  deriving Repr, DecidableEq

/-- Outcome of a finite `k`-step prefix driven by a concrete `DemonicAdversary`. -/
inductive AdvTraceResult (S ERes : Type) where
  | panicked (stepsDone : Nat) (msg : String)
  | stuckPick (stepsDone : Nat)
  | terminated (stepsDone : Nat) (info : ERes) (out err : String)
  | running (stepsDone : Nat) (state : S) (out err : String)
  deriving Repr, DecidableEq

/-- An angelic strategy resolving `.predict` nodes given the choice domain, predicate,
    accumulated `(stdout, stderr)`, and remaining `SpecTree` continuation.
    Returns `none` if no safe choice exists (which triggers a spec panic in `RawTreeStep`). -/
structure AngelicResolver (Prov S ERes : Type) where
  choose? : (dom : ChoiceType Prov) → (pred : dom.Carrier → Bool) →
    String → String →
    ({ x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) →
    Option { x : dom.Carrier // pred x = true }

/-- A concrete demonic scheduler / allocator adversary resolving `.pick` nodes given the
    choice domain, optional distribution, predicate, accumulated `(stdout, stderr)`, and
    remaining `SpecTree` continuation. -/
structure DemonicAdversary (Prov S ERes : Type) where
  choose? : (dom : ChoiceType Prov) → (distr : Option dom.Distr) → (pred : dom.Carrier → Bool) →
    String → String →
    ({ x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) →
    Option { x : dom.Carrier // pred x = true }

/-- Elementary single-tree operational resolution relation over `SpecTree Prov (Except ERes S)`:
    - `.write` appends to `out` or `err`;
    - `.pick` branches universally over **every** valid demonic choice `x : { x // pred x = true }`;
    - `.predict` follows the witness supplied by `angel.choose?` (panicking if `none`);
    - `.panic` produces `.panic msg`;
    - `.ret (.error info)` / `.ret (.ok s')` terminate or yield the next machine state. -/
inductive RawTreeStep {Prov S ERes : Type}
    (angel : AngelicResolver Prov S ERes) :
    String → String → SpecTree Prov (Except ERes S) → RawTreeOutcome S ERes → Prop where
  | term (info : ERes) (out err : String) :
      RawTreeStep angel out err (.ret (.error info)) (.terminated info out err)
  | next (s' : S) (out err : String) :
      RawTreeStep angel out err (.ret (.ok s')) (.next s' out err)
  | panic (msg out err : String)
      (k : Empty → SpecTree Prov (Except ERes S)) :
      RawTreeStep angel out err (.vis (.panic msg) k) (.panic msg)
  | write_stdout (text out err : String)
      (k : Unit → SpecTree Prov (Except ERes S)) (res : RawTreeOutcome S ERes) :
      RawTreeStep angel (out ++ text) err (k ()) res →
      RawTreeStep angel out err (.vis (.write .Stdout text) k) res
  | write_stderr (text out err : String)
      (k : Unit → SpecTree Prov (Except ERes S)) (res : RawTreeOutcome S ERes) :
      RawTreeStep angel out (err ++ text) (k ()) res →
      RawTreeStep angel out err (.vis (.write .Stderr text) k) res
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (out err : String)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S))
      (x : { x : dom.Carrier // pred x = true }) (res : RawTreeOutcome S ERes) :
      RawTreeStep angel out err (k x) res →
      RawTreeStep angel out err (.vis (.pick dom distr pred) k) res
  | predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)
      (out err : String)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S))
      (x : { x : dom.Carrier // pred x = true }) (res : RawTreeOutcome S ERes) :
      angel.choose? dom pred out err k = some x →
      RawTreeStep angel out err (k x) res →
      RawTreeStep angel out err (.vis (.predict dom pred) k) res
  | predict_stuck (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)
      (out err : String)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      angel.choose? dom pred out err k = none →
      RawTreeStep angel out err (.vis (.predict dom pred) k) (.panic "angelic predict stuck")

/-- Multi-step raw operational trace starting from an initialized machine state `s`. -/
inductive RawStepsTrace {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes) :
    Nat → Nat → S → String → String → RawTraceResult S ERes → Prop where
  | zero (done : Nat) (s : S) (out err : String) :
      RawStepsTrace step angel 0 done s out err (.running done s out err)
  | step_panic (n done : Nat) (s : S) (out err msg : String) :
      RawTreeStep angel out err (step s) (.panic msg) →
      RawStepsTrace step angel (n + 1) done s out err (.panicked done msg)
  | step_term (n done : Nat) (s : S) (out err : String) (info : ERes) (out' err' : String) :
      RawTreeStep angel out err (step s) (.terminated info out' err') →
      RawStepsTrace step angel (n + 1) done s out err (.terminated (done + 1) info out' err')
  | step_next (n done : Nat) (s s' : S) (out err out' err' : String)
      (res : RawTraceResult S ERes) :
      RawTreeStep angel out err (step s) (.next s' out' err') →
      RawStepsTrace step angel n (done + 1) s' out' err' res →
      RawStepsTrace step angel (n + 1) done s out err res

/-- Whole-program raw operational trace starting from an initial tree `t₀` (such as
    `(Machine.new (BasicMem T) prog () .Stdout .Stderr).run`) and running up to `k` raw
    `step` transitions. -/
inductive RawMachineTrace {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes) :
    Nat → SpecTree Prov (Except ERes S) → RawTraceResult S ERes → Prop where
  | init_panic (k : Nat) (t₀ : SpecTree Prov (Except ERes S)) (msg : String) :
      RawTreeStep angel "" "" t₀ (.panic msg) →
      RawMachineTrace step angel k t₀ (.panicked 0 msg)
  | init_term (k : Nat) (t₀ : SpecTree Prov (Except ERes S)) (info : ERes) (out err : String) :
      RawTreeStep angel "" "" t₀ (.terminated info out err) →
      RawMachineTrace step angel k t₀ (.terminated 0 info out err)
  | init_ok (k : Nat) (t₀ : SpecTree Prov (Except ERes S)) (s₀ : S) (out₀ err₀ : String)
      (res : RawTraceResult S ERes) :
      RawTreeStep angel "" "" t₀ (.next s₀ out₀ err₀) →
      RawStepsTrace step angel k 0 s₀ out₀ err₀ res →
      RawMachineTrace step angel k t₀ res

/-- Deterministic single-tree resolution driven by concrete `angel` and `demon`. -/
def resolveTreeWith {Prov S ERes : Type}
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (out err : String) :
    SpecTree Prov (Except ERes S) → AdvTreeOutcome S ERes
  | .ret (.error info) => .terminated info out err
  | .ret (.ok s') => .next s' out err
  | .vis (.panic msg) _ => .panic msg
  | .vis (.write .Stdout text) k => resolveTreeWith angel demon (out ++ text) err (k ())
  | .vis (.write .Stderr text) k => resolveTreeWith angel demon out (err ++ text) (k ())
  | .vis (.pick dom distr pred) k =>
    match demon.choose? dom distr pred out err k with
    | some x => resolveTreeWith angel demon out err (k x)
    | none => .stuckPick
  | .vis (.predict dom pred) k =>
    match angel.choose? dom pred out err k with
    | some x => resolveTreeWith angel demon out err (k x)
    | none => .panic "angelic predict stuck"

/-- Deterministic `k`-step execution driven by concrete `angel` and `demon`. -/
def runRawStepsWith {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (fuel done : Nat) (s : S) (out err : String) : AdvTraceResult S ERes :=
  match fuel with
  | 0 => .running done s out err
  | n + 1 =>
    match resolveTreeWith angel demon out err (step s) with
    | .panic msg => .panicked done msg
    | .stuckPick => .stuckPick done
    | .terminated info out' err' => .terminated (done + 1) info out' err'
    | .next s' out' err' => runRawStepsWith step angel demon n (done + 1) s' out' err'

/-- Whole-program `k`-step execution from `t₀` driven by concrete `angel` and `demon`. -/
def runRawMachineWith {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (k : Nat) (t₀ : SpecTree Prov (Except ERes S)) : AdvTraceResult S ERes :=
  match resolveTreeWith angel demon "" "" t₀ with
  | .panic msg => .panicked 0 msg
  | .stuckPick => .stuckPick 0
  | .terminated info out err => .terminated 0 info out err
  | .next s₀ out₀ err₀ => runRawStepsWith step angel demon k 0 s₀ out₀ err₀

theorem resolveTreeWith_to_rawTreeStep {Prov S ERes : Type}
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (out err : String) (t : SpecTree Prov (Except ERes S)) :
    (∀ msg, resolveTreeWith angel demon out err t = .panic msg →
      RawTreeStep angel out err t (.panic msg)) ∧
    (∀ info out' err', resolveTreeWith angel demon out err t = .terminated info out' err' →
      RawTreeStep angel out err t (.terminated info out' err')) ∧
    (∀ s' out' err', resolveTreeWith angel demon out err t = .next s' out' err' →
      RawTreeStep angel out err t (.next s' out' err')) := by
  induction t generalizing out err with
  | ret res =>
    cases res with
    | error info =>
      refine ⟨fun _ h => (by cases h), fun _ _ _ h => ?_, fun _ _ _ h => (by cases h)⟩
      cases h; exact .term info out err
    | ok s' =>
      refine ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => ?_⟩
      cases h; exact .next s' out err
  | vis q k ih =>
    cases q with
    | panic msg =>
      refine ⟨fun _ h => ?_, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      cases h; exact .panic msg out err k
    | write st text =>
      cases st with
      | Stdout =>
        obtain ⟨ihP, ihT, ihN⟩ := ih () (out ++ text) err
        exact ⟨fun msg h => .write_stdout text out err k (.panic msg) (ihP msg h),
          fun info out' err' h => .write_stdout text out err k (.terminated info out' err') (ihT info out' err' h),
          fun s' out' err' h => .write_stdout text out err k (.next s' out' err') (ihN s' out' err' h)⟩
      | Stderr =>
        obtain ⟨ihP, ihT, ihN⟩ := ih () out (err ++ text)
        exact ⟨fun msg h => .write_stderr text out err k (.panic msg) (ihP msg h),
          fun info out' err' h => .write_stderr text out err k (.terminated info out' err') (ihT info out' err' h),
          fun s' out' err' h => .write_stderr text out err k (.next s' out' err') (ihN s' out' err' h)⟩
    | pick dom distr pred =>
      simp only [resolveTreeWith]
      cases hch : demon.choose? dom distr pred out err k with
      | none =>
        exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      | some x =>
        obtain ⟨ihP, ihT, ihN⟩ := ih x out err
        exact ⟨fun msg h => .pick dom distr pred out err k x (.panic msg) (ihP msg h),
          fun info out' err' h => .pick dom distr pred out err k x (.terminated info out' err') (ihT info out' err' h),
          fun s' out' err' h => .pick dom distr pred out err k x (.next s' out' err') (ihN s' out' err' h)⟩
    | predict dom pred =>
      simp only [resolveTreeWith]
      cases hch : angel.choose? dom pred out err k with
      | none =>
        refine ⟨fun _ h => ?_, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
        cases h; exact .predict_stuck dom pred out err k hch
      | some x =>
        obtain ⟨ihP, ihT, ihN⟩ := ih x out err
        exact ⟨fun msg h => .predict dom pred out err k x (.panic msg) hch (ihP msg h),
          fun info out' err' h => .predict dom pred out err k x (.terminated info out' err') hch (ihT info out' err' h),
          fun s' out' err' h => .predict dom pred out err k x (.next s' out' err') hch (ihN s' out' err' h)⟩

theorem runRawStepsWith_to_rawStepsTrace {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (fuel done : Nat) (s : S) (out err : String) :
    (∀ d msg, runRawStepsWith step angel demon fuel done s out err = .panicked d msg →
      RawStepsTrace step angel fuel done s out err (.panicked d msg)) ∧
    (∀ d info out' err', runRawStepsWith step angel demon fuel done s out err = .terminated d info out' err' →
      RawStepsTrace step angel fuel done s out err (.terminated d info out' err')) ∧
    (∀ d s' out' err', runRawStepsWith step angel demon fuel done s out err = .running d s' out' err' →
      RawStepsTrace step angel fuel done s out err (.running d s' out' err')) := by
  induction fuel generalizing done s out err with
  | zero =>
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => ?_⟩
    cases h; exact .zero done s out err
  | succ n ih =>
    dsimp only [runRawStepsWith]
    have htree := resolveTreeWith_to_rawTreeStep angel demon out err (step s)
    cases hres : resolveTreeWith angel demon out err (step s) with
    | panic msg =>
      refine ⟨fun _ _ h => ?_, fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
      cases h; exact .step_panic n done s out err msg (htree.1 msg hres)
    | stuckPick =>
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
    | terminated info out' err' =>
      refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => ?_, fun _ _ _ _ h => (by cases h)⟩
      cases h; exact .step_term n done s out err info out' err' (htree.2.1 info out' err' hres)
    | next s' out' err' =>
      obtain ⟨ihP, ihT, ihR⟩ := ih (done + 1) s' out' err'
      exact ⟨fun d msg h => .step_next n done s s' out err out' err' (.panicked d msg)
          (htree.2.2 s' out' err' hres) (ihP d msg h),
        fun d info out'' err'' h => .step_next n done s s' out err out' err' (.terminated d info out'' err'')
          (htree.2.2 s' out' err' hres) (ihT d info out'' err'' h),
        fun d s'' out'' err'' h => .step_next n done s s' out err out' err' (.running d s'' out'' err'')
          (htree.2.2 s' out' err' hres) (ihR d s'' out'' err'' h)⟩

theorem runRawMachineWith_to_rawMachineTrace {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (k : Nat) (t₀ : SpecTree Prov (Except ERes S)) :
    (∀ d msg, runRawMachineWith step angel demon k t₀ = .panicked d msg →
      RawMachineTrace step angel k t₀ (.panicked d msg)) ∧
    (∀ d info out err, runRawMachineWith step angel demon k t₀ = .terminated d info out err →
      RawMachineTrace step angel k t₀ (.terminated d info out err)) ∧
    (∀ d s' out err, runRawMachineWith step angel demon k t₀ = .running d s' out err →
      RawMachineTrace step angel k t₀ (.running d s' out err)) := by
  dsimp only [runRawMachineWith]
  have htree := resolveTreeWith_to_rawTreeStep angel demon "" "" t₀
  cases hres : resolveTreeWith angel demon "" "" t₀ with
  | panic msg =>
    refine ⟨fun _ _ h => ?_, fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
    cases h; exact .init_panic k t₀ msg (htree.1 msg hres)
  | stuckPick =>
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | terminated info out err =>
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => ?_, fun _ _ _ _ h => (by cases h)⟩
    cases h; exact .init_term k t₀ info out err (htree.2.1 info out err hres)
  | next s₀ out₀ err₀ =>
    have hsteps := runRawStepsWith_to_rawStepsTrace step angel demon k 0 s₀ out₀ err₀
    exact ⟨fun d msg h => .init_ok k t₀ s₀ out₀ err₀ (.panicked d msg)
        (htree.2.2 s₀ out₀ err₀ hres) (hsteps.1 d msg h),
      fun d info out err h => .init_ok k t₀ s₀ out₀ err₀ (.terminated d info out err)
        (htree.2.2 s₀ out₀ err₀ hres) (hsteps.2.1 d info out err h),
      fun d s' out err h => .init_ok k t₀ s₀ out₀ err₀ (.running d s' out err)
        (htree.2.2 s₀ out₀ err₀ hres) (hsteps.2.2 d s' out err h)⟩

/-- Canonical angelic resolver extracted from `SafeStepsIO`. -/
noncomputable def angelicResolverOfSafeStepsIO {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (TermOk : ERes → String → String → Prop) :
    AngelicResolver Prov S ERes where
  choose? _ _ out err k :=
    letI := Classical.propDecidable (∃ x, SafeStepsIO step TermOk out err (k x))
    if h : ∃ x, SafeStepsIO step TermOk out err (k x) then
      some (Classical.choose h)
    else
      none

private theorem rawTreeStep_of_safeStepsIO {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk : ERes → String → String → Prop}
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    {res : RawTreeOutcome S ERes}
    (hsafe : SafeStepsIO step TermOk out err t)
    (htrace : RawTreeStep (angelicResolverOfSafeStepsIO step TermOk) out err t res) :
    (∀ msg, res ≠ .panic msg) ∧
    (∀ info out' err', res = .terminated info out' err' → TermOk info out' err') ∧
    (∀ s' out' err', res = .next s' out' err' → SafeStepsIO step TermOk out' err' (step s')) := by
  induction htrace with
  | term info out err =>
    cases hsafe with
    | term _ _ _ hok =>
      exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h; exact hok), fun _ _ _ h => (by cases h)⟩
  | next s' out err =>
    cases hsafe with
    | next _ _ _ hs' =>
      exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h; exact hs')⟩
  | panic msg out err k =>
    cases hsafe
  | write_stdout text out err k res _ ih =>
    cases hsafe with
    | write _ _ _ _ _ hk => exact ih hk
  | write_stderr text out err k res _ ih =>
    cases hsafe with
    | write _ _ _ _ _ hk => exact ih hk
  | pick dom distr pred out err k x res _ ih =>
    cases hsafe with
    | pick _ _ _ _ _ _ hk => exact ih (hk x)
  | predict dom pred out err k x res hch _ ih =>
    cases hsafe with
    | predict _ _ _ _ _ hk =>
      dsimp only [angelicResolverOfSafeStepsIO] at hch
      simp only [hk, ↓reduceDIte] at hch
      cases hch
      exact ih (Classical.choose_spec hk)
  | predict_stuck dom pred out err k hch =>
    cases hsafe with
    | predict _ _ _ _ _ hk =>
      dsimp only [angelicResolverOfSafeStepsIO] at hch
      simp only [hk, ↓reduceDIte] at hch
      cases hch

private theorem rawStepsTrace_of_safeStepsIO {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk : ERes → String → String → Prop}
    {n done : Nat} {s : S} {out err : String} {res : RawTraceResult S ERes}
    (hsafe : SafeStepsIO step TermOk out err (step s))
    (htrace : RawStepsTrace step (angelicResolverOfSafeStepsIO step TermOk) n done s out err res) :
    (∀ d msg, res ≠ .panicked d msg) ∧
    (∀ d info out' err', res = .terminated d info out' err' → d ≤ done + n ∧ TermOk info out' err') ∧
    (∀ d s_k out_k err_k, res = .running d s_k out_k err_k →
      d = done + n ∧ SafeStepsIO step TermOk out_k err_k (step s_k)) := by
  induction htrace with
  | zero done s out err =>
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => ?_⟩
    cases h; exact ⟨rfl, hsafe⟩
  | step_panic n done s out err msg htree =>
    have hstep := rawTreeStep_of_safeStepsIO hsafe htree
    exact False.elim (hstep.1 msg rfl)
  | step_term n done s out err info out' err' htree =>
    have hstep := rawTreeStep_of_safeStepsIO hsafe htree
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => ?_, fun _ _ _ _ h => (by cases h)⟩
    cases h
    exact ⟨by omega, hstep.2.1 info out' err' rfl⟩
  | step_next n done s s' out err out' err' res htree _ ih =>
    have hstep := rawTreeStep_of_safeStepsIO hsafe htree
    obtain ⟨ihP, ihT, ihR⟩ := ih (hstep.2.2 s' out' err' rfl)
    refine ⟨ihP, fun d info out'' err'' h => ?_, fun d s_k out_k err_k h => ?_⟩
    · obtain ⟨hd, hok⟩ := ihT d info out'' err'' h
      exact ⟨by omega, hok⟩
    · obtain ⟨hd, hs⟩ := ihR d s_k out_k err_k h
      exact ⟨by omega, hs⟩

private theorem safeStepsIO_canonical_raw_1step_safety (T : Type) [Target T]
    (prog : Program) (TermOk : TerminationInfo → String → String → Prop)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run) :
    let step : Machine (BasicMem T) → SpecTree (BasicProvenance Unit) (Except TerminationInfo (Machine (BasicMem T))) :=
      fun s => (Machine.step s).run
    let angel := angelicResolverOfSafeStepsIO step TermOk
    ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
      RawMachineTrace step angel k
        (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
      (∀ d msg, res ≠ .panicked d msg) ∧
      (∀ d info out err, res = .terminated d info out err →
        d ≤ k ∧ TermOk info out err) ∧
      (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
        d = k ∧
        ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
          (∀ msg, res1 ≠ .panic msg) ∧
          (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) := by
  intro step angel k res htrace
  cases htrace with
  | init_panic msg htree =>
    have hstep := rawTreeStep_of_safeStepsIO hsafe htree
    exact False.elim (hstep.1 msg rfl)
  | init_term info out err htree =>
    have hstep := rawTreeStep_of_safeStepsIO hsafe htree
    refine ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => ?_, fun _ _ _ _ h => (by cases h)⟩
    cases h
    exact ⟨Nat.zero_le k, hstep.2.1 info out err rfl⟩
  | init_ok m₀ out₀ err₀ res htree hsteps =>
    have hstep := rawTreeStep_of_safeStepsIO hsafe htree
    have hmulti := rawStepsTrace_of_safeStepsIO (hstep.2.2 m₀ out₀ err₀ rfl) hsteps
    refine ⟨hmulti.1, fun d info out err ht => ?_, fun d m_k out_k err_k hrun => ?_⟩
    · obtain ⟨hd, hok⟩ := hmulti.2.1 d info out err ht
      exact ⟨by omega, hok⟩
    · obtain ⟨hd, hsafe_k⟩ := hmulti.2.2 d m_k out_k err_k hrun
      refine ⟨by omega, fun res1 hnext => ?_⟩
      have hnextOk := rawTreeStep_of_safeStepsIO hsafe_k hnext
      exact ⟨hnextOk.1, hnextOk.2.1⟩

/-- **Raw 1-Step MiniRust Safety Theorem (`BasicMem T`):**
Given `SafeStepsIO (fun s => (Machine.step s).run) TermOk "" "" (Machine.new (BasicMem T) prog () .Stdout .Stderr).run`,
there exists an angelic strategy resolving `.predict` nodes such that for **every** demonic
scheduler/allocator resolution and **every** finite prefix of `k` raw `Machine.step` transitions
from `Machine.new (BasicMem T) prog () .Stdout .Stderr`:
1. Neither `Machine.new` nor any of the `k` raw `Machine.step` transitions ever panics (`.panic _`).
2. If the raw execution terminates after `≤ k` `Machine.step` transitions with `(info, out, err)`,
   then `TermOk info out err` holds.
3. If the raw execution has not terminated after `k` steps (reaching `m_k` with `(out_k, err_k)`),
   then the next raw `(Machine.step m_k).run` step is also safe (never panics, and any termination
   satisfies `TermOk`). -/
theorem SafeStepsIO_to_raw_1step_safety (T : Type) [Target T]
    (prog : Program) (TermOk : TerminationInfo → String → String → Prop)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧ TermOk info out err) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) :=
  ⟨angelicResolverOfSafeStepsIO (fun s => (Machine.step s).run) TermOk,
    safeStepsIO_canonical_raw_1step_safety T prog TermOk hsafe⟩

/-- Concrete-adversary version of `SafeStepsIO_to_raw_1step_safety`: for **every**
`DemonicAdversary` resolving `.pick` nodes (scheduling + allocation) and **every** `k : Nat`,
`runRawMachineWith` never panics, every termination satisfies `TermOk`, and every running state
has a panic-free, `TermOk`-respecting next `Machine.step`. -/
theorem SafeStepsIO_to_adv_1step_safety (T : Type) [Target T]
    (prog : Program) (TermOk : TerminationInfo → String → String → Prop)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (demon : DemonicAdversary (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo)
        (k : Nat),
        let res := runRawMachineWith (fun s => (Machine.step s).run) angel demon k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧ TermOk info out err) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          let res1 := resolveTreeWith angel demon out_k err_k (Machine.step m_k).run
          (∀ msg, res1 ≠ .panic msg) ∧
          (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) := by
  obtain ⟨angel, hraw⟩ := SafeStepsIO_to_raw_1step_safety T prog TermOk hsafe
  refine ⟨angel, fun demon k => ?_⟩
  have hbridge := runRawMachineWith_to_rawMachineTrace
    (fun s => (Machine.step s).run) angel demon k
    (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
  refine ⟨fun d msg hp => ?_, fun d info out err ht => ?_, fun d m_k out_k err_k hr => ?_⟩
  · exact (hraw k (.panicked d msg) (hbridge.1 d msg hp)).1 d msg rfl
  · exact (hraw k (.terminated d info out err) (hbridge.2.1 d info out err ht)).2.1 d info out err rfl
  · obtain ⟨hk, hnext⟩ := (hraw k (.running d m_k out_k err_k) (hbridge.2.2 d m_k out_k err_k hr)).2.2
      d m_k out_k err_k rfl
    have htree := resolveTreeWith_to_rawTreeStep angel demon out_k err_k (Machine.step m_k).run
    refine ⟨hk, fun msg hp => ?_, fun info out' err' ht => ?_⟩
    · exact (hnext (.panic msg) (htree.1 msg hp)).1 msg rfl
    · exact (hnext (.terminated info out' err') (htree.2.1 info out' err' ht)).2 info out' err' rfl

/-- A `DemonicAdversary` is total (non-stuck) if whenever a `.pick` predicate is satisfiable,
    it returns `some x` (where `x : { x : dom.Carrier // pred x = true }` already carries
    `pred x = true`). -/
def DemonicAdversary.IsTotal {Prov S ERes : Type}
    (demon : DemonicAdversary Prov S ERes) : Prop :=
  ∀ (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
    (out err : String)
    (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)),
    (∃ x : dom.Carrier, pred x = true) →
    ∃ x, demon.choose? dom distr pred out err k = some x

/-- Canonical inhabited-total `DemonicAdversary` witness (noncomputable via `Classical.choose`). -/
noncomputable def classicalDemonicAdversary {Prov S ERes : Type} :
    DemonicAdversary Prov S ERes where
  choose? dom _ pred _ _ _ :=
    letI := Classical.propDecidable (∃ x : dom.Carrier, pred x = true)
    if h : ∃ x : dom.Carrier, pred x = true then
      some ⟨Classical.choose h, Classical.choose_spec h⟩
    else
      none

theorem classicalDemonicAdversary_isTotal {Prov S ERes : Type} :
    (classicalDemonicAdversary : DemonicAdversary Prov S ERes).IsTotal := by
  intro dom distr pred out err k hex
  dsimp only [classicalDemonicAdversary]
  simp only [hex, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Inductive predicate stating that every `.pick` node reachable in a `SpecTree` has
    a satisfiable predicate (`∃ x, pred x = true`). -/
inductive TreePicksInhabited {Prov S ERes : Type} :
    SpecTree Prov (Except ERes S) → Prop where
  | ret (r : Except ERes S) : TreePicksInhabited (.ret r)
  | panic (msg : String) (k : Empty → SpecTree Prov (Except ERes S)) :
      TreePicksInhabited (.vis (.panic msg) k)
  | write_stdout (text : String) (k : Unit → SpecTree Prov (Except ERes S)) :
      TreePicksInhabited (k ()) →
      TreePicksInhabited (.vis (.write .Stdout text) k)
  | write_stderr (text : String) (k : Unit → SpecTree Prov (Except ERes S)) :
      TreePicksInhabited (k ()) →
      TreePicksInhabited (.vis (.write .Stderr text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∃ x : dom.Carrier, pred x = true) →
      (∀ x, TreePicksInhabited (k x)) →
      TreePicksInhabited (.vis (.pick dom distr pred) k)
  | predict (dom : ChoiceType Prov) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∀ x, TreePicksInhabited (k x)) →
      TreePicksInhabited (.vis (.predict dom pred) k)

/-- Under a total `DemonicAdversary`, resolving a `TreePicksInhabited` tree never produces
    `.stuckPick`. -/
theorem resolveTreeWith_ne_stuckPick {Prov S ERes : Type}
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (hdemon : demon.IsTotal)
    (out err : String) (t : SpecTree Prov (Except ERes S))
    (ht : TreePicksInhabited t) :
    resolveTreeWith angel demon out err t ≠ .stuckPick := by
  induction t generalizing out err with
  | ret res =>
    cases res <;> simp [resolveTreeWith]
  | vis q k ih =>
    cases q with
    | panic msg => simp [resolveTreeWith]
    | write st text =>
      cases st with
      | Stdout =>
        cases ht with
        | write_stdout _ _ hk =>
          simpa [resolveTreeWith] using ih () (out ++ text) err hk
      | Stderr =>
        cases ht with
        | write_stderr _ _ hk =>
          simpa [resolveTreeWith] using ih () out (err ++ text) hk
    | pick dom distr pred =>
      cases ht with
      | pick _ _ _ _ hex hk =>
        obtain ⟨x, hx⟩ := hdemon dom distr pred out err k hex
        simp only [resolveTreeWith, hx]
        exact ih x out err (hk x)
    | predict dom pred =>
      cases ht with
      | predict _ _ _ hk =>
        simp only [resolveTreeWith]
        cases hch : angel.choose? dom pred out err k with
        | none => intro h; cases h
        | some x => exact ih x out err (hk x)

/-- Appends a single `.next` step onto a running `RawStepsTrace`. -/
theorem RawStepsTrace.snoc_running {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {angel : AngelicResolver Prov S ERes}
    {n done d : Nat} {s₀ s s' : S} {out₀ err₀ out err out' err' : String}
    (htrace : RawStepsTrace step angel n done s₀ out₀ err₀ (.running d s out err))
    (htree : RawTreeStep angel out err (step s) (.next s' out' err')) :
    RawStepsTrace step angel (n + 1) done s₀ out₀ err₀ (.running (d + 1) s' out' err') := by
  generalize hres : RawTraceResult.running d s out err = res at htrace
  induction htrace generalizing d s out err with
  | zero done s₁ out₁ err₁ =>
    cases hres
    exact .step_next 0 done s₁ s' out₁ err₁ out' err' (.running (done + 1) s' out' err')
      htree (.zero (done + 1) s' out' err')
  | step_panic => cases hres
  | step_term => cases hres
  | step_next m done s₁ s₂ out₁ err₁ out₂ err₂ res hstep _ ih =>
    cases hres
    exact .step_next (m + 1) done s₁ s₂ out₁ err₁ out₂ err₂ (.running (d + 1) s' out' err')
      hstep (ih htree rfl)

/-- Appends a single `.next` step onto a running `RawMachineTrace`. -/
theorem RawMachineTrace.snoc_running {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {angel : AngelicResolver Prov S ERes}
    {n d : Nat} {t₀ : SpecTree Prov (Except ERes S)}
    {s s' : S} {out err out' err' : String}
    (htrace : RawMachineTrace step angel n t₀ (.running d s out err))
    (htree : RawTreeStep angel out err (step s) (.next s' out' err')) :
    RawMachineTrace step angel (n + 1) t₀ (.running (d + 1) s' out' err') := by
  cases htrace with
  | init_ok s₀ out₀ err₀ _ hinit hsteps =>
    exact .init_ok (n + 1) t₀ s₀ out₀ err₀ (.running (d + 1) s' out' err')
      hinit (RawStepsTrace.snoc_running hsteps htree)

/-- Every state reached along a running `RawMachineTrace` preserves an inductive state
    invariant `Inv`. -/
theorem rawMachineTrace_inv {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {angel : AngelicResolver Prov S ERes}
    {t₀ : SpecTree Prov (Except ERes S)}
    (Inv : S → Prop)
    (hinit : ∀ s₀ out₀ err₀, RawTreeStep angel "" "" t₀ (.next s₀ out₀ err₀) → Inv s₀)
    (hpres : ∀ s s' out err out' err', Inv s →
      RawTreeStep angel out err (step s) (.next s' out' err') → Inv s')
    {n d : Nat} {s : S} {out err : String}
    (htrace : RawMachineTrace step angel n t₀ (.running d s out err)) :
    Inv s := by
  cases htrace with
  | init_ok s₀ out₀ err₀ _ h0 hsteps =>
    have hs₀ : Inv s₀ := hinit s₀ out₀ err₀ h0
    clear h0
    generalize (0 : Nat) = done₀ at hsteps
    generalize hres : RawTraceResult.running d s out err = res at hsteps
    induction hsteps generalizing d s out err with
    | zero done s₁ out₁ err₁ =>
      cases hres; exact hs₀
    | step_panic => cases hres
    | step_term => cases hres
    | step_next m done s₁ s₂ out₁ err₁ out₂ err₂ res hstep _ ih =>
      cases hres
      exact ih (hpres s₁ s₂ out₁ err₁ out₂ err₂ hs₀ hstep) rfl

/-- Under a total `DemonicAdversary`, `runRawStepsWith` never produces `.stuckPick` when
    every reachable intermediate state within `fuel` steps satisfies `TreePicksInhabited`. -/
theorem runRawStepsWith_ne_stuckPick {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (hdemon : demon.IsTotal)
    {s₀ : S} {out₀ err₀ : String}
    (fuel done : Nat) (s : S) (out err : String)
    (hreach : RawStepsTrace step angel done 0 s₀ out₀ err₀ (.running done s out err))
    (hstep : ∀ d s' out' err', d < done + fuel →
      RawStepsTrace step angel d 0 s₀ out₀ err₀ (.running d s' out' err') →
      TreePicksInhabited (step s')) :
    ∀ d, runRawStepsWith step angel demon fuel done s out err ≠ .stuckPick d := by
  induction fuel generalizing done s out err with
  | zero =>
    intro d h
    simp [runRawStepsWith] at h
  | succ n ih =>
    intro d
    dsimp only [runRawStepsWith]
    have hns := resolveTreeWith_ne_stuckPick angel demon hdemon out err (step s)
      (hstep done s out err (by omega) hreach)
    cases hres : resolveTreeWith angel demon out err (step s) with
    | panic msg => intro h; cases h
    | stuckPick => exact False.elim (hns hres)
    | terminated info out' err' => intro h; cases h
    | next s' out' err' =>
      have htree := (resolveTreeWith_to_rawTreeStep angel demon out err (step s)).2.2
        s' out' err' hres
      have hreach' := RawStepsTrace.snoc_running hreach htree
      exact ih (done + 1) s' out' err' hreach'
        (fun d' s'' out'' err'' hd' htr' => hstep d' s'' out'' err'' (by omega) htr') d

/-- Under a total `DemonicAdversary`, `runRawMachineWith` never produces `.stuckPick` when
    the initial tree `t₀` and every `RawMachineTrace`-reachable state at depth `< k`
    satisfy `TreePicksInhabited`. -/
theorem runRawMachineWith_ne_stuckPick {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (hdemon : demon.IsTotal)
    {t₀ : SpecTree Prov (Except ERes S)}
    (ht₀ : TreePicksInhabited t₀)
    (k : Nat)
    (hstep : ∀ d s out err, d < k →
      RawMachineTrace step angel d t₀ (.running d s out err) →
      TreePicksInhabited (step s)) :
    ∀ d, runRawMachineWith step angel demon k t₀ ≠ .stuckPick d := by
  intro d
  dsimp only [runRawMachineWith]
  have hns := resolveTreeWith_ne_stuckPick angel demon hdemon "" "" t₀ ht₀
  cases hres : resolveTreeWith angel demon "" "" t₀ with
  | panic msg => intro h; cases h
  | stuckPick => exact False.elim (hns hres)
  | terminated info out err => intro h; cases h
  | next s₀ out₀ err₀ =>
    have hinit := (resolveTreeWith_to_rawTreeStep angel demon "" "" t₀).2.2 s₀ out₀ err₀ hres
    refine runRawStepsWith_ne_stuckPick step angel demon hdemon k 0 s₀ out₀ err₀
      (.zero 0 s₀ out₀ err₀) (fun d' s' out' err' hd' hsteps => ?_) d
    exact hstep d' s' out' err' (by omega)
      (.init_ok d' t₀ s₀ out₀ err₀ (.running d' s' out' err') hinit hsteps)

/-- Invariant-based convenience wrapper for `runRawMachineWith_ne_stuckPick`. -/
theorem runRawMachineWith_ne_stuckPick_inv {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (angel : AngelicResolver Prov S ERes)
    (demon : DemonicAdversary Prov S ERes)
    (hdemon : demon.IsTotal)
    {t₀ : SpecTree Prov (Except ERes S)}
    (ht₀ : TreePicksInhabited t₀)
    (Inv : S → Prop)
    (hinit : ∀ s₀ out₀ err₀, RawTreeStep angel "" "" t₀ (.next s₀ out₀ err₀) → Inv s₀)
    (hpres : ∀ s s' out err out' err', Inv s →
      RawTreeStep angel out err (step s) (.next s' out' err') → Inv s')
    (hstepInv : ∀ s, Inv s → TreePicksInhabited (step s))
    (k : Nat) :
    ∀ d, runRawMachineWith step angel demon k t₀ ≠ .stuckPick d :=
  runRawMachineWith_ne_stuckPick step angel demon hdemon ht₀ k fun _ s _ _ _ htrace =>
    hstepInv s (rawMachineTrace_inv Inv hinit hpres htrace)

/-- Non-vacuous total-adversary refinement of `SafeStepsIO_to_adv_1step_safety`: for any
    `DemonicAdversary.IsTotal` adversary (when `Machine.new` and all states reachable from
    `Machine.new` under `angelicResolverOfSafeStepsIO` satisfy `TreePicksInhabited`),
    `runRawMachineWith` neither panics nor gets `.stuckPick`, every termination satisfies
    `TermOk`, and every running state has a panic-free, non-`.stuckPick`,
    `TermOk`-respecting next `Machine.step`. -/
theorem SafeStepsIO_to_total_adv_1step_safety (T : Type) [Target T]
    (prog : Program) (TermOk : TerminationInfo → String → String → Prop)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (hinitPicks : TreePicksInhabited (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (hstepPicks : ∀ d s out err,
      RawMachineTrace (fun s => (Machine.step s).run)
        (angelicResolverOfSafeStepsIO (fun s => (Machine.step s).run) TermOk)
        d (Machine.new (BasicMem T) prog () .Stdout .Stderr).run (.running d s out err) →
      TreePicksInhabited (Machine.step s).run) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (demon : DemonicAdversary (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
        demon.IsTotal →
        ∀ (k : Nat),
          let res := runRawMachineWith (fun s => (Machine.step s).run) angel demon k
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
          (∀ d msg, res ≠ .panicked d msg) ∧
          (∀ d, res ≠ .stuckPick d) ∧
          (∀ d info out err, res = .terminated d info out err →
            d ≤ k ∧ TermOk info out err) ∧
          (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
            d = k ∧
            let res1 := resolveTreeWith angel demon out_k err_k (Machine.step m_k).run
            (∀ msg, res1 ≠ .panic msg) ∧
            res1 ≠ .stuckPick ∧
            (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) := by
  let step : Machine (BasicMem T) →
      SpecTree (BasicProvenance Unit) (Except TerminationInfo (Machine (BasicMem T))) :=
    fun s => (Machine.step s).run
  let angel := angelicResolverOfSafeStepsIO step TermOk
  have hraw := safeStepsIO_canonical_raw_1step_safety T prog TermOk hsafe
  refine ⟨angel, fun demon hdemon k => ?_⟩
  have hbridge := runRawMachineWith_to_rawMachineTrace step angel demon k
    (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
  refine ⟨fun d msg hp => (hraw k (.panicked d msg) (hbridge.1 d msg hp)).1 d msg rfl,
    runRawMachineWith_ne_stuckPick step angel demon hdemon hinitPicks k
      (fun d s out err _ htr => hstepPicks d s out err htr),
    fun d info out err ht =>
      (hraw k (.terminated d info out err) (hbridge.2.1 d info out err ht)).2.1 d info out err rfl,
    fun d m_k out_k err_k hr => ?_⟩
  have htrace := hbridge.2.2 d m_k out_k err_k hr
  obtain ⟨hk, hnext⟩ := (hraw k (.running d m_k out_k err_k) htrace).2.2 d m_k out_k err_k rfl
  have htree := resolveTreeWith_to_rawTreeStep angel demon out_k err_k (Machine.step m_k).run
  have hpicks := hstepPicks d m_k out_k err_k (hk ▸ htrace)
  refine ⟨hk, fun msg hp => (hnext (.panic msg) (htree.1 msg hp)).1 msg rfl,
    resolveTreeWith_ne_stuckPick angel demon hdemon out_k err_k (Machine.step m_k).run hpicks,
    fun info out' err' ht => (hnext (.terminated info out' err') (htree.2.1 info out' err' ht)).2
      info out' err' rfl⟩

/-- Trace-scoped wrapper for `SafeStepsIO_to_total_adv_1step_safety` quantifying over arbitrary
    `angel` (avoiding `angelicResolverOfSafeStepsIO` in the theorem statement). -/
theorem SafeStepsIO_to_total_adv_1step_safety_of_all_angel (T : Type) [Target T]
    (prog : Program) (TermOk : TerminationInfo → String → String → Prop)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (hinitPicks : TreePicksInhabited (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (hstepPicks : ∀ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo)
      d s out err,
      RawMachineTrace (fun s => (Machine.step s).run) angel d
        (Machine.new (BasicMem T) prog () .Stdout .Stderr).run (.running d s out err) →
      TreePicksInhabited (Machine.step s).run) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (demon : DemonicAdversary (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
        demon.IsTotal →
        ∀ (k : Nat),
          let res := runRawMachineWith (fun s => (Machine.step s).run) angel demon k
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
          (∀ d msg, res ≠ .panicked d msg) ∧
          (∀ d, res ≠ .stuckPick d) ∧
          (∀ d info out err, res = .terminated d info out err →
            d ≤ k ∧ TermOk info out err) ∧
          (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
            d = k ∧
            let res1 := resolveTreeWith angel demon out_k err_k (Machine.step m_k).run
            (∀ msg, res1 ≠ .panic msg) ∧
            res1 ≠ .stuckPick ∧
            (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) :=
  SafeStepsIO_to_total_adv_1step_safety T prog TermOk hsafe hinitPicks
    (hstepPicks (angelicResolverOfSafeStepsIO (fun s => (Machine.step s).run) TermOk))

/-- Corollary: when `TermOk` only admits `.MachineStop`, `.MemoryLeak`, and optionally
    `.Deadlock`, no raw `Machine.step` execution prefix can ever panic or terminate with
    `.Ub`, `.Abort`, or `.IllFormed`. -/
theorem SafeStepsIO_to_no_ub_panic_abort (T : Type) [Target T]
    (prog : Program) (TermOk : TerminationInfo → String → String → Prop)
    (hTermOk : ∀ info out err, TermOk info out err →
      info = .MachineStop ∨ info = .MemoryLeak ∨ info = .Deadlock)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  obtain ⟨angel, hraw⟩ := SafeStepsIO_to_raw_1step_safety T prog TermOk hsafe
  refine ⟨angel, fun k res htrace => ?_⟩
  obtain ⟨hnp, hterm, hrun⟩ := hraw k res htrace
  have hbad : ∀ info out err, TermOk info out err →
      (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg) := by
    intro info out err hok
    rcases hTermOk info out err hok with rfl | rfl | rfl <;>
      exact ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩
  refine ⟨hnp, fun d info out err ht => ?_, fun d m_k out_k err_k hr => ?_⟩
  · obtain ⟨hd, hok⟩ := hterm d info out err ht
    exact ⟨hd, hbad info out err hok⟩
  · obtain ⟨hd, hnext⟩ := hrun d m_k out_k err_k hr
    refine ⟨hd, fun res1 hr1 => ?_⟩
    obtain ⟨hnp1, ht1⟩ := hnext res1 hr1
    exact ⟨hnp1, fun info out' err' ht' => hbad info out' err' (ht1 info out' err' ht')⟩

end RawStepTraces

/-! ## Part B: Pure Imported-Rust (`LLBC.Crate` / JSON) → `monomorphize?` Bridges -/

section LlbcPipelineBridges

/-- Parse raw Charon `.llbc` JSON text, reject erroneous crates (`krate.hasErrors = true`),
    and lower + monomorphize via the 3-tier pipeline, returning `(crate, effectiveBundle, program)`. -/
def parseAndMonomorphizeLlbc? (T : Type) [Target T] (rawJson : String)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (MiniRust.LLBC.Crate × PolyBundle × Program) := do
  let json ← Lean.Json.parse rawJson
  let krate ← MiniRust.LLBC.parseLlbcJson json
  if krate.hasErrors then
    throw "parseAndMonomorphizeLlbc?: Charon crate has `hasErrors = true`"
  let (effectiveBundle, prog) ←
    MiniRust.LLBC.monomorphizeLlbc? T krate clientOracle targetTriple? allowHarnessIntrinsics
  return (krate, effectiveBundle, prog)

private theorem withFreshClosures_idem (bundle : PolyBundle) :
    bundle.withFreshClosures.withFreshClosures = bundle.withFreshClosures := by
  simp [PolyBundle.withFreshClosures]

private theorem completeBundleOracle?_withFreshClosures (T : Type) [Target T]
    (bundle : PolyBundle) (clientOracle : LayoutOracle) (fuel : Nat)
    (skipInitialVerify bestEffort : Bool) :
    completeBundleOracle? T bundle.withFreshClosures clientOracle fuel skipInitialVerify bestEffort =
      completeBundleOracle? T bundle clientOracle fuel skipInitialVerify bestEffort := by
  conv => lhs; unfold completeBundleOracle?
  conv => rhs; unfold completeBundleOracle?
  rw [withFreshClosures_idem]

/-- `monomorphize3Tier?` returns an `effectiveBundle` produced by `completeBundleOracle?`
    that passes `verifyFixedOracle` and whose `monomorphize?` produces `prog`. -/
theorem monomorphize3Tier?_to_monomorphize? (T : Type) [Target T]
    (bundle : PolyBundle) (clientOracle : LayoutOracle := { entries := [] })
    (fuel : Nat := 1000) (effectiveBundle : PolyBundle) (prog : Program)
    (h : monomorphize3Tier? T bundle clientOracle fuel = .ok (effectiveBundle, prog)) :
    completeBundleOracle? T bundle clientOracle fuel = .ok effectiveBundle ∧
    verifyFixedOracle T effectiveBundle = .ok () ∧
    monomorphize? T effectiveBundle fuel = .ok prog := by
  unfold monomorphize3Tier? at h
  dsimp only at h
  rw [completeBundleOracle?_withFreshClosures] at h
  cases hcomp : completeBundleOracle? T bundle clientOracle fuel with
  | error e =>
    rw [hcomp] at h; cases h
  | ok b' =>
    rw [hcomp] at h
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hver : verifyFixedOracle T b' with
    | error e =>
      rw [hver] at h; cases h
    | ok u =>
      rw [hver] at h
      dsimp only at h
      cases hmono : monomorphize? T b' fuel with
      | error e =>
        rw [hmono] at h; cases h
      | ok p' =>
        rw [hmono] at h
        cases h
        exact ⟨rfl, by cases u; exact hver, hmono⟩

/-- `monomorphizeLlbc?` decomposes into `importLlbc?` followed by `completeBundleOracle?`,
    `verifyFixedOracle`, and `monomorphize?`. -/
theorem monomorphizeLlbc?_to_monomorphize? (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (effectiveBundle : PolyBundle) (prog : Program)
    (h : monomorphizeLlbc? T krate clientOracle targetTriple? = .ok (effectiveBundle, prog)) :
    ∃ rustcBundle : PolyBundle,
      importLlbc? T krate targetTriple? = .ok rustcBundle ∧
      completeBundleOracle? T rustcBundle clientOracle = .ok effectiveBundle ∧
      verifyFixedOracle T effectiveBundle = .ok () ∧
      monomorphize? T effectiveBundle = .ok prog := by
  unfold monomorphizeLlbc? at h
  cases himp : importLlbc? T krate targetTriple? with
  | error e =>
    rw [himp] at h; cases h
  | ok rustcBundle =>
    rw [himp] at h
    dsimp only [Bind.bind, Except.bind] at h
    obtain ⟨hcomp, hver, hmono⟩ :=
      monomorphize3Tier?_to_monomorphize? T rustcBundle clientOracle 1000 effectiveBundle prog h
    exact ⟨rustcBundle, rfl, hcomp, hver, hmono⟩

/-- `monomorphizeLlbcWithOracle?` decomposes into `lowerCrateToPoly` with `some oracle`,
    followed by `completeBundleOracle?`, `verifyFixedOracle`, and `monomorphize?`. -/
theorem monomorphizeLlbcWithOracle?_to_monomorphize? (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (effectiveBundle : PolyBundle) (prog : Program)
    (h : monomorphizeLlbcWithOracle? T krate oracle clientOracle targetTriple? = .ok (effectiveBundle, prog)) :
    ∃ loweredBundle : PolyBundle,
      lowerCrateToPoly krate targetTriple? (some oracle) = .ok loweredBundle ∧
      completeBundleOracle? T loweredBundle clientOracle = .ok effectiveBundle ∧
      verifyFixedOracle T effectiveBundle = .ok () ∧
      monomorphize? T effectiveBundle = .ok prog := by
  unfold monomorphizeLlbcWithOracle? at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hlow : lowerCrateToPoly krate targetTriple? (some oracle) with
      | error e =>
        rw [hlow] at h; cases h
      | ok loweredBundle =>
        rw [hlow] at h
        dsimp only at h
        obtain ⟨hcomp, hver, hmono⟩ :=
          monomorphize3Tier?_to_monomorphize? T loweredBundle clientOracle 1000 effectiveBundle prog h
        exact ⟨loweredBundle, rfl, hcomp, hver, hmono⟩

/-- `parseAndMonomorphizeLlbc?` decomposes into `Lean.Json.parse`,
    `MiniRust.LLBC.parseLlbcJson`, `krate.hasErrors = false`, `importLlbc?`,
    `completeBundleOracle?`, `verifyFixedOracle`, and `monomorphize?`. -/
theorem parseAndMonomorphizeLlbc?_to_monomorphize? (T : Type) [Target T]
    (rawJson : String)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (krate : MiniRust.LLBC.Crate) (effectiveBundle : PolyBundle) (prog : Program)
    (h : parseAndMonomorphizeLlbc? T rawJson clientOracle targetTriple? = .ok (krate, effectiveBundle, prog)) :
    (∃ json : Lean.Json,
      Lean.Json.parse rawJson = .ok json ∧
      MiniRust.LLBC.parseLlbcJson json = .ok krate ∧
      krate.hasErrors = false) ∧
    ∃ rustcBundle : PolyBundle,
      importLlbc? T krate targetTriple? = .ok rustcBundle ∧
      completeBundleOracle? T rustcBundle clientOracle = .ok effectiveBundle ∧
      verifyFixedOracle T effectiveBundle = .ok () ∧
      monomorphize? T effectiveBundle = .ok prog := by
  unfold parseAndMonomorphizeLlbc? at h
  cases hparse : Lean.Json.parse rawJson with
  | error e =>
    rw [hparse] at h; cases h
  | ok json =>
    rw [hparse] at h
    dsimp only [Bind.bind, Except.bind] at h
    cases hcrate : MiniRust.LLBC.parseLlbcJson json with
    | error e =>
      rw [hcrate] at h; cases h
    | ok krate' =>
      rw [hcrate] at h
      dsimp only [Bind.bind, Except.bind] at h
      cases herr : krate'.hasErrors with
      | true =>
        rw [herr] at h
        simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        rw [herr] at h
        dsimp only [ite_false, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
        cases hmono : MiniRust.LLBC.monomorphizeLlbc? T krate' clientOracle targetTriple? with
        | error e =>
          rw [hmono] at h; cases h
        | ok pair =>
          rw [hmono] at h
          dsimp only [Pure.pure, Except.pure] at h
          cases h
          exact ⟨⟨json, rfl, hcrate, herr⟩,
            monomorphizeLlbc?_to_monomorphize? T krate clientOracle targetTriple? pair.1 pair.2 hmono⟩

/-- `importLlbcStrict?` decomposes into `selectTarget`, `validateTargetInfo`,
    `lowerCrateToPoly`, and `verifyFixedOracle`. -/
theorem importLlbcStrict?_to_verifyFixedOracle (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate)
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false)
    (bundle : PolyBundle)
    (h : importLlbcStrict? T krate targetTriple? allowHarnessIntrinsics = .ok bundle) :
    ∃ ti,
      selectTarget krate targetTriple? = .ok ti ∧
      validateTargetInfo T krate ti = .ok () ∧
      lowerCrateToPoly krate targetTriple? none allowHarnessIntrinsics = .ok bundle ∧
      verifyFixedOracle T bundle = .ok () := by
  unfold importLlbcStrict? at h
  dsimp only [Bind.bind, Except.bind] at h
  cases hti : selectTarget krate targetTriple? with
  | error e => rw [hti] at h; cases h
  | ok ti =>
    rw [hti] at h
    dsimp only at h
    cases hval : validateTargetInfo T krate ti with
    | error e => rw [hval] at h; cases h
    | ok u =>
      rw [hval] at h
      dsimp only at h
      cases hlow : lowerCrateToPoly krate targetTriple? none allowHarnessIntrinsics with
      | error e => rw [hlow] at h; cases h
      | ok b =>
        rw [hlow] at h
        dsimp only at h
        cases hver : verifyFixedOracle T b with
        | error e => rw [hver] at h; cases h
        | ok u2 =>
          rw [hver] at h
          cases h
          exact ⟨ti, rfl, by cases u; exact hval, rfl, by cases u2; exact hver⟩

/-- `monomorphizeLlbc?` (parameterized by `allowHarnessIntrinsics`) decomposes into `importLlbc?`
    followed by `completeBundleOracle?`, `verifyFixedOracle`, and `monomorphize?`. -/
theorem monomorphizeLlbc?_to_monomorphize?_with_intrinsics (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool)
    (effectiveBundle : PolyBundle) (prog : Program)
    (h : monomorphizeLlbc? T krate clientOracle targetTriple? allowHarnessIntrinsics = .ok (effectiveBundle, prog)) :
    ∃ rustcBundle : PolyBundle,
      importLlbc? T krate targetTriple? allowHarnessIntrinsics = .ok rustcBundle ∧
      completeBundleOracle? T rustcBundle clientOracle = .ok effectiveBundle ∧
      verifyFixedOracle T effectiveBundle = .ok () ∧
      monomorphize? T effectiveBundle = .ok prog := by
  unfold monomorphizeLlbc? at h
  cases himp : importLlbc? T krate targetTriple? allowHarnessIntrinsics with
  | error e =>
    rw [himp] at h; cases h
  | ok rustcBundle =>
    rw [himp] at h
    dsimp only [Bind.bind, Except.bind] at h
    obtain ⟨hcomp, hver, hmono⟩ :=
      monomorphize3Tier?_to_monomorphize? T rustcBundle clientOracle 1000 effectiveBundle prog h
    exact ⟨rustcBundle, rfl, hcomp, hver, hmono⟩

/-- `monomorphizeLlbcWithOracle?` (parameterized by `allowHarnessIntrinsics`) decomposes into
    `lowerCrateToPoly` with `some oracle`, followed by `completeBundleOracle?`,
    `verifyFixedOracle`, and `monomorphize?`. -/
theorem monomorphizeLlbcWithOracle?_to_monomorphize?_with_intrinsics (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool)
    (effectiveBundle : PolyBundle) (prog : Program)
    (h : monomorphizeLlbcWithOracle? T krate oracle clientOracle targetTriple? allowHarnessIntrinsics =
        .ok (effectiveBundle, prog)) :
    ∃ loweredBundle : PolyBundle,
      lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics = .ok loweredBundle ∧
      completeBundleOracle? T loweredBundle clientOracle = .ok effectiveBundle ∧
      verifyFixedOracle T effectiveBundle = .ok () ∧
      monomorphize? T effectiveBundle = .ok prog := by
  unfold monomorphizeLlbcWithOracle? at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hlow : lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics with
      | error e =>
        rw [hlow] at h; cases h
      | ok loweredBundle =>
        rw [hlow] at h
        dsimp only at h
        obtain ⟨hcomp, hver, hmono⟩ :=
          monomorphize3Tier?_to_monomorphize? T loweredBundle clientOracle 1000 effectiveBundle prog h
        exact ⟨loweredBundle, rfl, hcomp, hver, hmono⟩

/-- `parseAndMonomorphizeLlbc?` (parameterized by `allowHarnessIntrinsics`) decomposes into
    `Lean.Json.parse`, `MiniRust.LLBC.parseLlbcJson`, `krate.hasErrors = false`, `importLlbc?`,
    `completeBundleOracle?`, `verifyFixedOracle`, and `monomorphize?`. -/
theorem parseAndMonomorphizeLlbc?_to_monomorphize?_with_intrinsics (T : Type) [Target T]
    (rawJson : String)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool)
    (krate : MiniRust.LLBC.Crate) (effectiveBundle : PolyBundle) (prog : Program)
    (h : parseAndMonomorphizeLlbc? T rawJson clientOracle targetTriple? allowHarnessIntrinsics =
        .ok (krate, effectiveBundle, prog)) :
    (∃ json : Lean.Json,
      Lean.Json.parse rawJson = .ok json ∧
      MiniRust.LLBC.parseLlbcJson json = .ok krate ∧
      krate.hasErrors = false) ∧
    ∃ rustcBundle : PolyBundle,
      importLlbc? T krate targetTriple? allowHarnessIntrinsics = .ok rustcBundle ∧
      completeBundleOracle? T rustcBundle clientOracle = .ok effectiveBundle ∧
      verifyFixedOracle T effectiveBundle = .ok () ∧
      monomorphize? T effectiveBundle = .ok prog := by
  unfold parseAndMonomorphizeLlbc? at h
  cases hparse : Lean.Json.parse rawJson with
  | error e =>
    rw [hparse] at h; cases h
  | ok json =>
    rw [hparse] at h
    dsimp only [Bind.bind, Except.bind] at h
    cases hcrate : MiniRust.LLBC.parseLlbcJson json with
    | error e =>
      rw [hcrate] at h; cases h
    | ok krate' =>
      rw [hcrate] at h
      dsimp only [Bind.bind, Except.bind] at h
      cases herr : krate'.hasErrors with
      | true =>
        rw [herr] at h
        simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        rw [herr] at h
        dsimp only [ite_false, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
        cases hmono : MiniRust.LLBC.monomorphizeLlbc? T krate' clientOracle targetTriple? allowHarnessIntrinsics with
        | error e =>
          rw [hmono] at h; cases h
        | ok pair =>
          rw [hmono] at h
          dsimp only [Pure.pure, Except.pure] at h
          cases h
          exact ⟨⟨json, rfl, hcrate, herr⟩,
            monomorphizeLlbc?_to_monomorphize?_with_intrinsics T krate clientOracle targetTriple?
              allowHarnessIntrinsics pair.1 pair.2 hmono⟩

end LlbcPipelineBridges

end LLBC
