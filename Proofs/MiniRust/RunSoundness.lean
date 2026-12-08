import Proofs.MiniRust.Run

/-!
# General Execution Soundness: Mathematical `SafeSteps` → Executable `Run.lean`

This module connects the mathematical `SpecTree` coinductive safety predicate (`SafeSteps`)
to the pure executable interpreter in `MiniRust.Run` (`runProgramPure`, `runBasicProgramPure`),
proving standard Iris partial-correctness soundness: whenever a program is `SafeSteps` and
has no `.predict` events (`NoPredictSteps`), running it for *any* PRNG `seed : Nat` and *any*
`maxSteps : Nat` can never trigger a spec panic, and if it terminates, it terminates in a
`TermOk` state (`RunOutcome.Safe`).
-/

namespace MiniRust

open Specr

section SoundnessPredicates

/-- Partial-correctness outcome predicate: execution never hits a spec panic, and if it
terminates with `info`, `TermOk info` holds. -/
def RunOutcome.Safe (TermOk : TerminationInfo → Prop) : RunOutcome → Prop
  | .Terminated info => TermOk info
  | .SpecPanic _ => False
  | .StuckPick _ => True
  | .FuelExhausted => True

theorem RunOutcome.safe_iff {TermOk : TerminationInfo → Prop} {o : RunOutcome} :
    o.Safe TermOk ↔ (∀ msg, o ≠ .SpecPanic msg) ∧ (∀ info, o = .Terminated info → TermOk info) := by
  cases o <;> simp [RunOutcome.Safe]

/-- Partial-correctness I/O safety predicate on `RunResult`: execution never hits `.SpecPanic`,
and if it terminates with `info`, `TermOk info res.stdout res.stderr` holds. -/
def RunResult.SafeIO (TermOk : TerminationInfo → String → String → Prop) (res : RunResult) : Prop :=
  match res.outcome with
  | .Terminated info => TermOk info res.stdout res.stderr
  | .SpecPanic _ => False
  | .StuckPick _ => True
  | .FuelExhausted => True

theorem RunResult.safeIO_iff {TermOk : TerminationInfo → String → String → Prop} {res : RunResult} :
    res.SafeIO TermOk ↔
      (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
      (∀ info, res.outcome = .Terminated info → TermOk info res.stdout res.stderr) := by
  cases h : res.outcome <;> simp [RunResult.SafeIO, h]

/-- Single-tree predicate ruling out `.predict` events along all branches of a `SpecTree`. -/
inductive NoPredictTree {Prov α : Type} : SpecTree Prov α → Prop where
  | ret (a : α) : NoPredictTree (.ret a)
  | panic (msg : String) (k : Empty → SpecTree Prov α) : NoPredictTree (.vis (.panic msg) k)
  | write (st : DynWrite) (text : String) (k : Unit → SpecTree Prov α) :
      NoPredictTree (k ()) → NoPredictTree (.vis (.write st text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov α) :
      (∀ x, NoPredictTree (k x)) → NoPredictTree (.vis (.pick dom distr pred) k)

/-- Coinductive predicate ruling out `.predict` events across all reachable small steps. -/
coinductive NoPredictSteps {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S)) :
    SpecTree Prov (Except ERes S) → Prop where
  | term (e : ERes) : NoPredictSteps step (.ret (.error e))
  | next (s' : S) : NoPredictSteps step (step s') → NoPredictSteps step (.ret (.ok s'))
  | panic (msg : String) (k : Empty → SpecTree Prov (Except ERes S)) :
      NoPredictSteps step (.vis (.panic msg) k)
  | write (st : DynWrite) (text : String) (k : Unit → SpecTree Prov (Except ERes S)) :
      NoPredictSteps step (k ()) → NoPredictSteps step (.vis (.write st text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      (∀ x, NoPredictSteps step (k x)) →
      NoPredictSteps step (.vis (.pick dom distr pred) k)

end SoundnessPredicates

section InterpreterSoundness

private theorem interpSpecTree_pickInt {Prov α : Type}
    (exposed : List (Prov × Address × Size)) (g : StdGen) (outAcc errAcc : String)
    (addrForOptProv : ∀ {pred : Option Prov → Bool},
      ({ x : Option Prov // pred x = true } → SpecTree Prov (Except TerminationInfo α)) →
      Option Address)
    (distr : Option IntDistribution) (pred : Int → Bool)
    (k : (MiniRustSig Prov).Resp (.pick .int distr pred) → SpecTree Prov (Except TerminationInfo α)) :
    interpSpecTree exposed g outAcc errAcc addrForOptProv (.vis (.pick .int distr pred) k) =
      match samplePickInt g distr pred with
      | .ok (choice, g') => interpSpecTree exposed g' outAcc errAcc addrForOptProv (k choice)
      | .error msg => .error (.StuckPick msg) := by
  rw [interpSpecTree.eq_5]
  cases samplePickInt g distr pred <;> rfl

private theorem interpSpecTree_pickOptProv {Prov α : Type}
    (exposed : List (Prov × Address × Size)) (g : StdGen) (outAcc errAcc : String)
    (addrForOptProv : ∀ {pred : Option Prov → Bool},
      ({ x : Option Prov // pred x = true } → SpecTree Prov (Except TerminationInfo α)) →
      Option Address)
    (distr : Option Unit) (pred : Option Prov → Bool)
    (k : (MiniRustSig Prov).Resp (.pick .optProv distr pred) → SpecTree Prov (Except TerminationInfo α)) :
    interpSpecTree exposed g outAcc errAcc addrForOptProv (.vis (.pick .optProv distr pred) k) =
      match choosePredictOptProv exposed (addrForOptProv k) pred with
      | .ok choice => interpSpecTree exposed g outAcc errAcc addrForOptProv (k choice)
      | .error msg => .error (.StuckPick msg) := by
  rw [interpSpecTree.eq_6]
  cases choosePredictOptProv exposed (addrForOptProv k) pred <;> rfl

private theorem interpSpecTree_noPanic_aux {Prov S : Type}
    {step : S → SpecTree Prov (Except TerminationInfo S)}
    {TermOk : TerminationInfo → Prop}
    (exposed : List (Prov × Address × Size)) (g : StdGen) (outAcc errAcc : String)
    (addrForOptProv : ∀ {pred : Option Prov → Bool},
      ({ x : Option Prov // pred x = true } → SpecTree Prov (Except TerminationInfo S)) →
      Option Address)
    (t : SpecTree Prov (Except TerminationInfo S))
    (hsafe : SafeSteps step TermOk t)
    (hnopred : NoPredictSteps step t) :
    match interpSpecTree exposed g outAcc errAcc addrForOptProv t with
    | .error (.SpecPanic _) => False
    | .error (.StuckPick _) => True
    | .error _ => False
    | .ok (.error info, _, _, _) => TermOk info
    | .ok (.ok s', _, _, _) =>
      SafeSteps step TermOk (step s') ∧ NoPredictSteps step (step s') := by
  induction t generalizing g outAcc errAcc with
  | ret res =>
    cases res with
    | error info =>
      dsimp only [interpSpecTree]
      cases hsafe with
      | term _ hok => exact hok
    | ok s' =>
      dsimp only [interpSpecTree]
      cases hsafe with
      | next _ hs' =>
        cases hnopred with
        | next _ hn' => exact ⟨hs', hn'⟩
  | vis q k ih =>
    cases q with
    | panic msg => cases hsafe
    | write st text =>
      dsimp only [interpSpecTree]
      cases hsafe with
      | write _ _ _ hk =>
        cases hnopred with
        | write _ _ _ hnk =>
          exact ih () g _ _ hk hnk
    | pick dom distr pred =>
      cases dom with
      | int =>
        cases hsafe with
        | pick _ _ _ _ hk =>
          cases hnopred with
          | pick _ _ _ _ hnk =>
            rw [interpSpecTree_pickInt]
            cases hsp : samplePickInt g distr pred with
            | error _ => trivial
            | ok p => exact ih p.1 p.2 outAcc errAcc (hk p.1) (hnk p.1)
      | optProv =>
        cases hsafe with
        | pick _ _ _ _ hk =>
          cases hnopred with
          | pick _ _ _ _ hnk =>
            rw [interpSpecTree_pickOptProv]
            cases hcp : choosePredictOptProv exposed (addrForOptProv k) pred with
            | error _ => trivial
            | ok c => exact ih c g outAcc errAcc (hk c) (hnk c)
    | predict dom pred => cases hnopred

private theorem runLoop_no_ub_or_panic {M : Type} [inst : Memory M]
    (getExposed : Machine M → List (inst.Provenance × Address × Size))
    {TermOk : TerminationInfo → Prop}
    (fuel stepsDone : Nat) (g : StdGen) (outAcc errAcc : String) (m : Machine M)
    (hsafe : SafeSteps (fun s => (Machine.step s).run) TermOk (m.step).run)
    (hnopred : NoPredictSteps (fun s => (Machine.step s).run) (m.step).run) :
    let res := runLoop getExposed fuel stepsDone g outAcc errAcc m
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → TermOk info) := by
  induction fuel generalizing stepsDone g outAcc errAcc m with
  | zero =>
    dsimp only [runLoop]
    refine ⟨fun _ h => ?_, fun _ h => ?_⟩
    · cases h
    · cases h
  | succ n ih =>
    have haux : ∀ {addrFor} {r},
        interpSpecTree (getExposed m) g outAcc errAcc addrFor (m.step).run = r →
        match r with
        | .error (.SpecPanic _) => False
        | .error (.StuckPick _) => True
        | .error _ => False
        | .ok (.error info, _, _, _) => TermOk info
        | .ok (.ok s', _, _, _) =>
          SafeSteps (fun s => (Machine.step s).run) TermOk (s'.step).run ∧
          NoPredictSteps (fun s => (Machine.step s).run) (s'.step).run := by
      intro addrFor r heq
      have h := interpSpecTree_noPanic_aux (getExposed m) g outAcc errAcc addrFor (m.step).run hsafe hnopred
      rw [heq] at h
      rcases r with out | ⟨res, _, _, _⟩
      · cases out <;> exact h
      · cases res <;> exact h
    change (fun res : RunResult =>
      (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
      (∀ info, res.outcome = .Terminated info → TermOk info))
      (runLoop getExposed (n + 1) stepsDone g outAcc errAcc m)
    rw [runLoop]
    dsimp only
    split
    · rename_i out hstep
      have h := haux hstep
      cases out with
      | SpecPanic _ => exact False.elim h
      | StuckPick _ =>
        dsimp only
        refine ⟨fun _ h => ?_, fun _ h => ?_⟩
        · cases h
        · cases h
      | Terminated _ => exact False.elim h
      | FuelExhausted => exact False.elim h
    · rename_i info _ out' err' hstep
      have h := haux hstep
      dsimp only
      refine ⟨fun _ h => ?_, fun info' h' => ?_⟩
      · cases h
      · cases h'; exact h
    · rename_i m' g' out' err' hstep
      have h := haux hstep
      exact ih (stepsDone + 1) g' out' err' m' h.1 h.2

/-- Whenever `Machine.new` and every reachable `Machine.step` satisfy `SafeSteps` and `NoPredictSteps`,
`runProgramPure` can NEVER hit a spec panic or terminate with an unacceptable outcome, for ANY `seed`
and ANY `maxSteps`. -/
theorem runProgramPure_no_ub_or_panic_of_safeSteps (M : Type) [inst : Memory M]
    (prog : Program) (params : inst.Params)
    (getExposed : Machine M → List (inst.Provenance × Address × Size))
    {TermOk : TerminationInfo → Prop}
    (hsafe : SafeSteps (fun s => (Machine.step s).run) TermOk
      (Machine.new M prog params .Stdout .Stderr).run)
    (hnopred : NoPredictSteps (fun s => (Machine.step s).run)
      (Machine.new M prog params .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    let res := runProgramPure M prog params getExposed seed maxSteps
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → TermOk info) := by
  dsimp only [runProgramPure]
  have haux := interpSpecTree_noPanic_aux [] (mkStdGen seed) "" "" (fun {_} _ => none)
    (Machine.new M prog params .Stdout .Stderr).run hsafe hnopred
  cases hinit : interpSpecTree [] (mkStdGen seed) "" "" (fun {_} _ => none)
      (Machine.new M prog params .Stdout .Stderr).run with
  | error out =>
    rw [hinit] at haux
    cases out with
    | SpecPanic _ => exact False.elim haux
    | StuckPick _ =>
      refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
    | Terminated _ => exact False.elim haux
    | FuelExhausted => exact False.elim haux
  | ok p =>
    rw [hinit] at haux
    rcases p with ⟨res, g1, outAcc, errAcc⟩
    cases res with
    | error info =>
      refine ⟨fun _ h => ?_, fun info' h => ?_⟩
      · cases h
      · cases h; exact haux
    | ok m0 =>
      exact runLoop_no_ub_or_panic getExposed maxSteps 0 g1 outAcc errAcc m0 haux.1 haux.2

/-- Partial-correctness corollary: whenever `Machine.new` and every reachable `Machine.step` satisfy
`SafeSteps` and `NoPredictSteps`, `runProgramPure` satisfies `RunOutcome.Safe TermOk` for ANY `seed`
and ANY `maxSteps`. -/
theorem runProgramPure_safe_of_safeSteps (M : Type) [inst : Memory M]
    (prog : Program) (params : inst.Params)
    (getExposed : Machine M → List (inst.Provenance × Address × Size))
    {TermOk : TerminationInfo → Prop}
    (hsafe : SafeSteps (fun s => (Machine.step s).run) TermOk
      (Machine.new M prog params .Stdout .Stderr).run)
    (hnopred : NoPredictSteps (fun s => (Machine.step s).run)
      (Machine.new M prog params .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    RunOutcome.Safe TermOk (runProgramPure M prog params getExposed seed maxSteps).outcome :=
  RunOutcome.safe_iff.mpr
    (runProgramPure_no_ub_or_panic_of_safeSteps M prog params getExposed hsafe hnopred seed maxSteps)

private theorem interpSpecTree_io_aux {Prov S : Type}
    {step : S → SpecTree Prov (Except TerminationInfo S)}
    {TermOk : TerminationInfo → String → String → Prop}
    (exposed : List (Prov × Address × Size)) (g : StdGen) (outAcc errAcc : String)
    (addrForOptProv : ∀ {pred : Option Prov → Bool},
      ({ x : Option Prov // pred x = true } → SpecTree Prov (Except TerminationInfo S)) →
      Option Address)
    (t : SpecTree Prov (Except TerminationInfo S))
    (hsafe : SafeStepsIO step TermOk outAcc errAcc t)
    (hnopred : NoPredictSteps step t) :
    match interpSpecTree exposed g outAcc errAcc addrForOptProv t with
    | .error (.SpecPanic _) => False
    | .error (.StuckPick _) => True
    | .error _ => False
    | .ok (.error info, _, out', err') => TermOk info out' err'
    | .ok (.ok s', _, out', err') =>
      SafeStepsIO step TermOk out' err' (step s') ∧ NoPredictSteps step (step s') := by
  induction t generalizing g outAcc errAcc with
  | ret res =>
    cases res with
    | error info =>
      dsimp only [interpSpecTree]
      cases hsafe with
      | term _ _ _ hok => exact hok
    | ok s' =>
      dsimp only [interpSpecTree]
      cases hsafe with
      | next _ _ _ hs' =>
        cases hnopred with
        | next _ hn' => exact ⟨hs', hn'⟩
  | vis q k ih =>
    cases q with
    | panic msg => cases hsafe
    | write st text =>
      dsimp only [interpSpecTree]
      cases hsafe with
      | write _ _ _ _ _ hk =>
        cases hnopred with
        | write _ _ _ hnk =>
          cases st <;> exact ih () g _ _ hk hnk
    | pick dom distr pred =>
      cases dom with
      | int =>
        cases hsafe with
        | pick _ _ _ _ _ _ hk =>
          cases hnopred with
          | pick _ _ _ _ hnk =>
            rw [interpSpecTree_pickInt]
            cases hsp : samplePickInt g distr pred with
            | error _ => trivial
            | ok p => exact ih p.1 p.2 outAcc errAcc (hk p.1) (hnk p.1)
      | optProv =>
        cases hsafe with
        | pick _ _ _ _ _ _ hk =>
          cases hnopred with
          | pick _ _ _ _ hnk =>
            rw [interpSpecTree_pickOptProv]
            cases hcp : choosePredictOptProv exposed (addrForOptProv k) pred with
            | error _ => trivial
            | ok c => exact ih c g outAcc errAcc (hk c) (hnk c)
    | predict dom pred => cases hnopred

private theorem runLoop_io_safe {M : Type} [inst : Memory M]
    (getExposed : Machine M → List (inst.Provenance × Address × Size))
    {TermOk : TerminationInfo → String → String → Prop}
    (fuel stepsDone : Nat) (g : StdGen) (outAcc errAcc : String) (m : Machine M)
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk outAcc errAcc (m.step).run)
    (hnopred : NoPredictSteps (fun s => (Machine.step s).run) (m.step).run) :
    let res := runLoop getExposed fuel stepsDone g outAcc errAcc m
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → TermOk info res.stdout res.stderr) := by
  induction fuel generalizing stepsDone g outAcc errAcc m with
  | zero =>
    dsimp only [runLoop]
    refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
  | succ n ih =>
    have haux : ∀ {addrFor} {r},
        interpSpecTree (getExposed m) g outAcc errAcc addrFor (m.step).run = r →
        match r with
        | .error (.SpecPanic _) => False
        | .error (.StuckPick _) => True
        | .error _ => False
        | .ok (.error info, _, out', err') => TermOk info out' err'
        | .ok (.ok s', _, out', err') =>
          SafeStepsIO (fun s => (Machine.step s).run) TermOk out' err' (s'.step).run ∧
          NoPredictSteps (fun s => (Machine.step s).run) (s'.step).run := by
      intro addrFor r heq
      have h := interpSpecTree_io_aux (getExposed m) g outAcc errAcc addrFor (m.step).run hsafe hnopred
      rw [heq] at h
      rcases r with out | ⟨res, _, _, _⟩
      · cases out <;> exact h
      · cases res <;> exact h
    change (fun res : RunResult =>
      (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
      (∀ info, res.outcome = .Terminated info → TermOk info res.stdout res.stderr))
      (runLoop getExposed (n + 1) stepsDone g outAcc errAcc m)
    rw [runLoop]
    dsimp only
    split
    · rename_i out hstep
      have h := haux hstep
      cases out with
      | SpecPanic _ => exact False.elim h
      | StuckPick _ =>
        dsimp only
        refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
      | Terminated _ => exact False.elim h
      | FuelExhausted => exact False.elim h
    · rename_i info _ out' err' hstep
      have h := haux hstep
      dsimp only
      refine ⟨fun _ h => ?_, fun info' h' => ?_⟩
      · cases h
      · cases h'; exact h
    · rename_i m' g' out' err' hstep
      have h := haux hstep
      exact ih (stepsDone + 1) g' out' err' m' h.1 h.2

/-- I/O-aware partial-correctness soundness for `runProgramPure`: whenever `Machine.new` and
every reachable `Machine.step` satisfy `SafeStepsIO` (starting from `""`, `""`) and
`NoPredictSteps`, `runProgramPure` never hits a spec panic, and any `.Terminated info` satisfies
`TermOk info res.stdout res.stderr` for ANY `seed` and ANY `maxSteps`. -/
theorem runProgramPure_no_ub_or_panic_io_of_safeStepsIO (M : Type) [inst : Memory M]
    (prog : Program) (params : inst.Params)
    (getExposed : Machine M → List (inst.Provenance × Address × Size))
    {TermOk : TerminationInfo → String → String → Prop}
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new M prog params .Stdout .Stderr).run)
    (hnopred : NoPredictSteps (fun s => (Machine.step s).run)
      (Machine.new M prog params .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    let res := runProgramPure M prog params getExposed seed maxSteps
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → TermOk info res.stdout res.stderr) := by
  dsimp only [runProgramPure]
  have haux := interpSpecTree_io_aux [] (mkStdGen seed) "" "" (fun {_} _ => none)
    (Machine.new M prog params .Stdout .Stderr).run hsafe hnopred
  cases hinit : interpSpecTree [] (mkStdGen seed) "" "" (fun {_} _ => none)
      (Machine.new M prog params .Stdout .Stderr).run with
  | error out =>
    rw [hinit] at haux
    cases out with
    | SpecPanic _ => exact False.elim haux
    | StuckPick _ =>
      refine ⟨fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
    | Terminated _ => exact False.elim haux
    | FuelExhausted => exact False.elim haux
  | ok p =>
    rw [hinit] at haux
    rcases p with ⟨res, g1, outAcc, errAcc⟩
    cases res with
    | error info =>
      refine ⟨fun _ h => ?_, fun info' h => ?_⟩
      · cases h
      · cases h; exact haux
    | ok m0 =>
      exact runLoop_io_safe getExposed maxSteps 0 g1 outAcc errAcc m0 haux.1 haux.2

/-- Partial-correctness `RunResult.SafeIO` corollary for `runProgramPure`. -/
theorem runProgramPure_safeIO_of_safeStepsIO (M : Type) [inst : Memory M]
    (prog : Program) (params : inst.Params)
    (getExposed : Machine M → List (inst.Provenance × Address × Size))
    {TermOk : TerminationInfo → String → String → Prop}
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new M prog params .Stdout .Stderr).run)
    (hnopred : NoPredictSteps (fun s => (Machine.step s).run)
      (Machine.new M prog params .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    (runProgramPure M prog params getExposed seed maxSteps).SafeIO TermOk :=
  RunResult.safeIO_iff.mpr
    (runProgramPure_no_ub_or_panic_io_of_safeStepsIO M prog params getExposed hsafe hnopred seed maxSteps)

end InterpreterSoundness

section NoInt2PtrPredict

/-- Syntactic check that a terminator is not `.Intrinsic .PointerWithExposedProvenance`. -/
def Terminator.noInt2Ptr : Terminator → Bool
  | .Intrinsic .PointerWithExposedProvenance _ _ _ => false
  | _ => true

/-- Syntactic check that a basic block has no `int2ptr` intrinsic terminator. -/
def BasicBlock.noInt2Ptr (bb : BasicBlock) : Bool :=
  bb.terminator.noInt2Ptr

/-- Syntactic check that all basic blocks of a function avoid `int2ptr`. -/
def Function.noInt2Ptr (fn : Function) : Bool :=
  fn.blocks.entries.all (fun (_, bb) => bb.noInt2Ptr)

/-- Syntactic check that no function in `prog` uses the `int2ptr` intrinsic. -/
def Program.noInt2Ptr (prog : Program) : Bool :=
  prog.functions.entries.all (fun (_, fn) => fn.noInt2Ptr)

private inductive NoPredWith {Prov α : Type} (P : α → Prop) : SpecTree Prov α → Prop where
  | ret {a : α} : P a → NoPredWith P (.ret a)
  | panic (msg : String) (k : Empty → SpecTree Prov α) : NoPredWith P (.vis (.panic msg) k)
  | write (st : DynWrite) (text : String) (k : Unit → SpecTree Prov α) :
      NoPredWith P (k ()) → NoPredWith P (.vis (.write st text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov α) :
      (∀ x, NoPredWith P (k x)) → NoPredWith P (.vis (.pick dom distr pred) k)

private def NoPredExcept {Prov α : Type} (P : α → Prop) (m : NdResultM Prov α) : Prop :=
  NoPredWith (fun | .error _ => True | .ok a => P a) m.run

private theorem noPredWith_mono {Prov α : Type} {P Q : α → Prop}
    (h : ∀ a, P a → Q a) {t : SpecTree Prov α} (ht : NoPredWith P t) : NoPredWith Q t := by
  induction ht with
  | ret ha => exact .ret (h _ ha)
  | panic msg k => exact .panic msg k
  | write st text k _ ih => exact .write st text k ih
  | pick dom distr pred k _ ih => exact .pick dom distr pred k ih

private theorem noPredWith_bind {Prov α β : Type} {P : α → Prop} {Q : β → Prop}
    {t : SpecTree Prov α} {f : α → SpecTree Prov β}
    (ht : NoPredWith P t) (hf : ∀ a, P a → NoPredWith Q (f a)) : NoPredWith Q (t >>= f) := by
  induction ht with
  | ret ha => exact hf _ ha
  | panic msg k => exact .panic msg _
  | write st text k _ ih => exact .write st text _ ih
  | pick dom distr pred k _ ih => exact .pick dom distr pred _ ih

private theorem noPredExcept_pure {Prov α : Type} {P : α → Prop} {a : α} (ha : P a) :
    NoPredExcept (Prov := Prov) P (pure a) :=
  .ret ha

private theorem noPredExcept_bind {Prov α β : Type} {P : α → Prop} {Q : β → Prop}
    {m : NdResultM Prov α} {f : α → NdResultM Prov β}
    (hm : NoPredExcept P m) (hf : ∀ a, P a → NoPredExcept Q (f a)) :
    NoPredExcept Q (m >>= f) := by
  unfold NoPredExcept
  change NoPredWith _ (ITree.bind m.run (ExceptT.bindCont f))
  exact noPredWith_bind hm (fun | .error _ => fun _ => .ret trivial | .ok a => hf a)

private theorem noPredExcept_of_resultPanic {Prov α : Type} {P : α → Prop}
    (m : ResultPanicM α) (hp : ∀ a, m.run = .ret (.ok a) → P a) :
    NoPredExcept P (liftM m : NdResultM Prov α) := by
  unfold NoPredExcept
  change NoPredWith _ (ITree.liftPanic m.run)
  cases hm : m.run with
  | ret res =>
    cases res with
    | error e => exact .ret trivial
    | ok a => exact .ret (hp a hm)
  | vis q k =>
    cases q with
    | panic msg => exact .panic msg _

private theorem noPredExcept_of_panic {Prov α : Type} {P : α → Prop}
    (m : PanicM α) (hp : ∀ a, m = .ret a → P a) :
    NoPredExcept P (liftM m : NdResultM Prov α) := by
  unfold NoPredExcept
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    ExceptT.run, ExceptT.mk, Functor.map]
  cases hm : m with
  | ret a => exact .ret (hp a hm)
  | vis q k =>
    cases q with
    | panic msg =>
      change NoPredWith _ (.vis (.panic msg) _)
      exact .panic msg _

private theorem noPredictSteps_of_invariant {Prov S ERes : Type}
    (step : S → ExceptT ERes (SpecTree Prov) S) (Inv : S → Prop)
    (hstep : ∀ s, Inv s → NoPredWith (fun | .error _ => True | .ok s' => Inv s') (step s).run)
    {t : SpecTree Prov (Except ERes S)}
    (ht : NoPredWith (fun | .error _ => True | .ok s' => Inv s') t) :
    NoPredictSteps (fun s => (step s).run) t := by
  refine NoPredictSteps.coinduct (fun s => (step s).run)
    (fun u => NoPredWith (fun | .error _ => True | .ok s' => Inv s') u)
    (fun a ha => ?_) t ht
  cases ha with
  | ret hres =>
    rename_i res
    cases res with
    | error e => exact Or.inl ⟨e, rfl⟩
    | ok s' => exact Or.inr (Or.inl ⟨s', hstep s' hres, rfl⟩)
  | panic msg k => exact Or.inr (Or.inr (Or.inl ⟨msg, k, rfl⟩))
  | write st text k hk => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨st, text, k, hk, rfl⟩)))
  | pick dom distr pred k hk => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dom, distr, pred, k, hk, rfl⟩)))

private theorem noPredExcept_pickInt {Prov : Type} (distr : IntDistribution) (pred : Int → Bool) :
    NoPredExcept (fun _ => True) (liftM (pickInt (Prov := Prov) distr pred) : NdResultM Prov Int) := by
  unfold NoPredExcept pickInt
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    ExceptT.run, ExceptT.mk, Functor.map, ITree.bind]
  exact .pick .int (some distr) pred _ (fun _ => .ret trivial)

private theorem noPredExcept_writeStr {Prov : Type} (stream : DynWrite) (text : String) :
    NoPredExcept (fun _ => True) (liftM (DynWrite.writeStr (Prov := Prov) stream text) : NdResultM Prov Unit) := by
  unfold NoPredExcept DynWrite.writeStr
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    ExceptT.run, ExceptT.mk, Functor.map, ITree.bind]
  exact .write stream text _ (.ret trivial)

private theorem noPredExcept_throw {Prov α : Type} {P : α → Prop} (e : TerminationInfo) :
    NoPredExcept (Prov := Prov) P (ExceptT.mk (ITree.ret (.error e))) :=
  .ret trivial

private theorem noPredExcept_forIn_list {Prov α β : Type} (P : β → Prop)
    (xs : List α) (init : β) (f : α → β → NdResultM Prov (ForInStep β))
    (hinit : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b →
      NoPredExcept (fun | .yield b' => P b' | .done b' => P b') (f a b)) :
    NoPredExcept P (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact .ret hinit
  | cons x xs ih =>
    simp only [forIn, List.forIn'_cons]
    refine noPredExcept_bind (hf x List.mem_cons_self init hinit) (fun step hstep => ?_)
    cases step with
    | yield b' => exact ih b' hstep (fun a ha => hf a (List.mem_cons_of_mem x ha))
    | done b' => exact .ret hstep

private theorem noPredExcept_specMap_indexAtM {Prov K V : Type} [Ord K]
    (m : SpecMap K V) (k : K) :
    NoPredExcept (fun v => ∃ ek, (ek, v) ∈ m.entries)
      (liftM (m.indexAtM k) : NdResultM Prov V) := by
  refine noPredExcept_of_panic (m.indexAtM k) (fun v hv => ?_)
  unfold SpecMap.indexAtM SpecMap.get Option.unwrapM at hv
  cases hfind : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | none => rw [hfind] at hv; cases hv
  | some p =>
    rw [hfind] at hv; cases hv
    exact ⟨p.1, List.mem_of_find?_eq_some hfind⟩

private theorem noPredExcept_specList_indexAtM {Prov α : Type} (l : SpecList α) (i : Int) :
    NoPredExcept (fun x => x ∈ l) (liftM (l.indexAtM i) : NdResultM Prov α) := by
  refine noPredExcept_of_panic (l.indexAtM i) (fun x hx => ?_)
  unfold SpecList.indexAtM assertM Option.unwrapM at hx
  split at hx
  · simp only [Bind.bind, ITree.bind, Pure.pure, ITree.pure] at hx
    cases hget : l[i.toNat]? with
    | none => rw [hget] at hx; cases hx
    | some y => rw [hget] at hx; cases hx
                obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
                exact heq ▸ List.getElem_mem hlt
  · cases hx

private theorem noPredExcept_specList_mutateAtM {Prov T O : Type}
    (Inv : T → Prop) (P : O → Prop) (l : SpecList T) (i : Int)
    (f : T → NdResultM Prov (O × T))
    (hl : ∀ t ∈ l, Inv t)
    (hf : ∀ t, Inv t → NoPredExcept (fun (o, t') => P o ∧ Inv t') (f t)) :
    NoPredExcept (fun (o, l') => P o ∧ ∀ t ∈ l', Inv t)
      (SpecList.mutateAtM (m := NdResultM Prov) l i f) := by
  unfold SpecList.mutateAtM
  refine noPredExcept_bind (noPredExcept_specList_indexAtM l i) (fun cur hcur => ?_)
  refine noPredExcept_bind (hf cur (hl cur hcur)) (fun ⟨o, next⟩ ⟨ho, hnext⟩ => ?_)
  refine noPredExcept_pure ⟨ho, fun t ht => ?_⟩
  rcases List.mem_or_eq_of_mem_set ht with hmem | heq
  · exact hl t hmem
  · exact heq ▸ hnext

private theorem noPredExcept_basicMem_allocate {T : Type} [Target T] {Extra : Type}
    (mem : BasicMemory T Extra Extra) (kind : AllocationKind) (size : Size) (align : Align)
    (pe ae : Extra) :
    NoPredExcept (fun _ => True) (mem.allocate kind size align pe ae) := by
  unfold BasicMemory.allocate
  split
  · exact noPredExcept_throw _
  · refine noPredExcept_bind (noPredExcept_pickInt _ _) (fun _ _ => noPredExcept_pure trivial)

private theorem noPredExcept_concurrent_allocate {T : Type} [Target T]
    (mem : ConcurrentMemory (BasicMem T)) (kind : AllocationKind) (size : Size) (align : Align) :
    NoPredExcept (fun _ => True) (mem.allocate kind size align) := by
  unfold ConcurrentMemory.allocate
  exact noPredExcept_bind (noPredExcept_basicMem_allocate mem.memory kind size align () ())
    (fun _ _ => noPredExcept_pure trivial)

private def Thread.framesNoInt2Ptr {M : Type} [Memory M] (th : Thread M) : Prop :=
  ∀ fr ∈ th.stack, fr.func.noInt2Ptr = true

private def LangTreeNoInt2Ptr {M α : Type} [Memory M] (P : α → Prop) :
    ITree (LangStepSig M) (Except TerminationInfo α) → Prop
  | .ret (.ok a) => P a
  | .ret (.error _) => True
  | .vis (.inl (.inl (.predict _ _))) _ => False
  | .vis (.inl (.inl _)) k => ∀ r, LangTreeNoInt2Ptr P (k r)
  | .vis (.inl (.inr (.spawn initFrame))) k =>
    initFrame.func.noInt2Ptr = true ∧ ∀ r, LangTreeNoInt2Ptr P (k r)
  | .vis (.inl (.inr _)) k => ∀ r, LangTreeNoInt2Ptr P (k r)
  | .vis (.inr (.inl _)) k => ∀ r, LangTreeNoInt2Ptr P (k r)
  | .vis (.inr (.inr (.expose _))) k => ∀ r, LangTreeNoInt2Ptr P (k r)
  | .vis (.inr (.inr (.int2ptr _))) _ => False

private def RaceTreeNoInt2Ptr {M α : Type} [Memory M] (P : α → Prop) :
    ITree (RaceLangSig M) (Except TerminationInfo α) → Prop
  | .ret (.ok a) => P a
  | .ret (.error _) => True
  | .vis (.inl (.inl (.predict _ _))) _ => False
  | .vis (.inl (.inl _)) k => ∀ r, RaceTreeNoInt2Ptr P (k r)
  | .vis (.inl (.inr .yield)) k => ∀ r, RaceTreeNoInt2Ptr P (k r)
  | .vis (.inl (.inr (.base (.spawn initFrame)))) k =>
    initFrame.func.noInt2Ptr = true ∧ ∀ r, RaceTreeNoInt2Ptr P (k r)
  | .vis (.inl (.inr (.base _))) k => ∀ r, RaceTreeNoInt2Ptr P (k r)
  | .vis (.inr (.inl _)) k => ∀ r, RaceTreeNoInt2Ptr P (k r)
  | .vis (.inr (.inr (.expose _))) k => ∀ r, RaceTreeNoInt2Ptr P (k r)
  | .vis (.inr (.inr (.int2ptr _))) _ => False

private def PendingListNoInt2Ptr {M : Type} [Memory M] (ps : List (Option (PendingStep M))) : Prop :=
  ∀ k, some k ∈ ps → RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr k

private theorem pendingListNoInt2Ptr_push_none {M : Type} [Memory M]
    {ps : List (Option (PendingStep M))} (hps : PendingListNoInt2Ptr ps) :
    PendingListNoInt2Ptr (SpecList.push ps none) := by
  intro k hk
  simp only [SpecList.push, List.mem_append, List.mem_singleton] at hk
  rcases hk with hk | hk
  · exact hps k hk
  · cases hk

private theorem pendingListNoInt2Ptr_set_none {M : Type} [Memory M]
    {ps : List (Option (PendingStep M))} {i : Nat} (hps : PendingListNoInt2Ptr ps) :
    PendingListNoInt2Ptr (ps.set i none) := by
  intro k hk
  rcases List.mem_or_eq_of_mem_set hk with hmem | heq
  · exact hps k hmem
  · cases heq

private theorem pendingListNoInt2Ptr_set_some {M : Type} [Memory M]
    {ps : List (Option (PendingStep M))} {i : Nat} {k' : PendingStep M}
    (hps : PendingListNoInt2Ptr ps) (hk' : RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr k') :
    PendingListNoInt2Ptr (ps.set i (some k')) := by
  intro k hk
  rcases List.mem_or_eq_of_mem_set hk with hmem | heq
  · exact hps k hmem
  · cases heq; exact hk'

private def Machine.framesNoInt2Ptr {M : Type} [Memory M] (m : Machine M) : Prop :=
  m.prog.noInt2Ptr = true ∧
  (∀ th ∈ m.threads, Thread.framesNoInt2Ptr th) ∧
  PendingListNoInt2Ptr m.pending

private theorem prog_noInt2Ptr_mem {prog : Program} (hprog : prog.noInt2Ptr = true)
    {k : FnName} {fn : Function} (hmem : (k, fn) ∈ prog.functions.entries) :
    fn.noInt2Ptr = true := by
  unfold Program.noInt2Ptr at hprog
  rw [List.all_eq_true] at hprog
  exact hprog (k, fn) hmem

private theorem fn_noInt2Ptr_mem {fn : Function} (hfn : fn.noInt2Ptr = true)
    {k : BbName} {bb : BasicBlock} (hmem : (k, bb) ∈ fn.blocks.entries) :
    bb.noInt2Ptr = true := by
  unfold Function.noInt2Ptr at hfn
  rw [List.all_eq_true] at hfn
  exact hfn (k, bb) hmem

private theorem resultPanicM_bind_ok {α β : Type} {m : ResultPanicM α} {f : α → ResultPanicM β} {b : β}
    (h : (m >>= f).run = .ret (.ok b)) :
    ∃ a, m.run = .ret (.ok a) ∧ (f a).run = .ret (.ok b) := by
  change ITree.bind m.run (ExceptT.bindCont f) = .ret (.ok b) at h
  cases hm : m.run with
  | vis q _ => cases q with | panic _ => rw [hm] at h; cases h
  | ret res =>
    cases res with
    | error e => rw [hm] at h; cases h
    | ok a => rw [hm] at h; exact ⟨a, rfl, h⟩

private theorem noPredExcept_throwUb_bind {Prov α β : Type} {P : β → Prop} (msg : String)
    (k : α → NdResultM Prov β) :
    NoPredExcept P (throwUb msg >>= k) :=
  .ret trivial

private theorem noPredExcept_throwIllFormed_bind {Prov α β : Type} {P : β → Prop} (msg : String)
    (k : α → NdResultM Prov β) :
    NoPredExcept P (throwIllFormed msg >>= k) :=
  .ret trivial

private theorem stackFrame_storageDead_func {M : Type} [Memory M]
    (frame frame' : StackFrame M) (mem mem' : ConcurrentMemory M) (loc : LocalName)
    (h : (frame.storageDead mem loc).run = .ret (.ok (frame', mem'))) :
    frame'.func = frame.func := by
  unfold StackFrame.storageDead at h
  obtain ⟨_, _, h⟩ := resultPanicM_bind_ok h
  obtain ⟨_, _, h⟩ := resultPanicM_bind_ok h
  obtain ⟨_, _, h⟩ := resultPanicM_bind_ok h
  obtain ⟨_, _, h⟩ := resultPanicM_bind_ok h
  dsimp only at h
  cases hrm : (frame.locals.remove loc).1 with
  | some ptr =>
    rw [hrm] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := resultPanicM_bind_ok h
    cases h; rfl
  | none =>
    rw [hrm] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := resultPanicM_bind_ok h
    cases h; rfl

private theorem noPredExcept_stackFrame_storageLive {T : Type} [Target T]
    (frame : StackFrame (BasicMem T)) (mem : ConcurrentMemory (BasicMem T)) (loc : LocalName) :
    NoPredExcept (fun p => p.1.func = frame.func) (frame.storageLive mem loc) := by
  unfold StackFrame.storageLive
  refine noPredExcept_bind (noPredExcept_of_resultPanic (frame.storageDead mem loc)
      (fun p h => stackFrame_storageDead_func frame p.1 mem p.2 loc h)) (fun p hp => ?_)
  refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
  refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
  refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
  refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
  refine noPredExcept_bind (noPredExcept_concurrent_allocate p.2 .Stack _ _) (fun _ _ => ?_)
  exact noPredExcept_pure hp

private theorem noPredExcept_createFrame {T : Type} [Target T]
    (env : GlobalEnv (BasicMem T)) (mem0 : ConcurrentMemory (BasicMem T))
    (func : Function) (spa : StackPopAction (BasicProvenance Unit))
    (cc : CallingConvention) (rty : Ty) (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hfn : func.noInt2Ptr = true) :
    NoPredExcept (fun p => p.1.func.noInt2Ptr = true)
      (env.createFrame mem0 func spa cc rty args) := by
  unfold GlobalEnv.createFrame
  let f0 : StackFrame (BasicMem T) := {
    func := func, locals := SpecMap.empty, stack_pop_action := spa,
    next_block := func.start, next_stmt := 0, extra := () }
  refine noPredExcept_bind (noPredExcept_stackFrame_storageLive f0 mem0 func.ret) (fun p1 hp1 => ?_)
  have h1 : p1.1.func.noInt2Ptr = true := hp1.symm ▸ hfn
  refine noPredExcept_bind (noPredExcept_forIn_list (fun (p : StackFrame (BasicMem T) × ConcurrentMemory (BasicMem T)) => p.1.func.noInt2Ptr = true)
      func.args p1 _ h1 (fun _ _ p hp => ?_)) (fun p2 hp2 => ?_)
  · refine noPredExcept_bind (noPredExcept_stackFrame_storageLive p.1 p.2 _) (fun p' hp' => ?_)
    refine noPredExcept_pure ?_
    dsimp only; rw [hp']; exact hp
  · dsimp only
    split
    · exact noPredExcept_throwUb_bind _ _
    · refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
      refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
      split
      · exact noPredExcept_throwUb_bind _ _
      · split
        · exact noPredExcept_throwUb_bind _ _
        · refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) _ p2.2 _ trivial
              (fun _ _ _ _ => ?_)) (fun _ _ => ?_)
          · refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
            refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
            split
            · exact noPredExcept_throwUb_bind _ _
            · refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
              refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
              refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
              refine noPredExcept_bind (noPredExcept_of_resultPanic _ (fun _ _ => trivial)) (fun _ _ => ?_)
              exact noPredExcept_pure trivial
          · exact noPredExcept_pure hp2

private theorem noPredExcept_machine_createFrame {T : Type} [Target T]
    (self : Machine (BasicMem T)) (func : Function)
    (spa : StackPopAction (BasicProvenance Unit))
    (cc : CallingConvention) (rty : Ty) (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hm : self.framesNoInt2Ptr) (hfn : func.noInt2Ptr = true) :
    NoPredExcept (fun (fr, m') => fr.func.noInt2Ptr = true ∧ m'.framesNoInt2Ptr)
      (self.createFrame func spa cc rty args) := by
  unfold Machine.createFrame
  refine noPredExcept_bind (noPredExcept_createFrame _ _ func spa cc rty args hfn) (fun p hp => ?_)
  exact noPredExcept_pure ⟨hp, hm⟩

private theorem noPredExcept_machine_newThread {T : Type} [Target T]
    (self : Machine (BasicMem T)) (func : Function) (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hm : self.framesNoInt2Ptr) (hfn : func.noInt2Ptr = true) :
    NoPredExcept (fun (_, m') => m'.framesNoInt2Ptr) (self.newThread func args) := by
  unfold Machine.newThread
  refine noPredExcept_bind (noPredExcept_machine_createFrame self func .BottomOfStack .C unitTy args hm hfn)
      (fun (initFrame, self1) ⟨hfr, hm1⟩ => ?_)
  refine noPredExcept_pure ⟨hm1.1, ?_, pendingListNoInt2Ptr_push_none hm1.2.2⟩
  intro th hth
  simp only [SpecList.push, List.mem_append, List.mem_singleton] at hth
  rcases hth with hth | hth
  · exact hm1.2.1 th hth
  · rw [hth]; intro fr hfr'; cases hfr' with | head => exact hfr | tail _ h => cases h

private theorem noPredExcept_machine_new {T : Type} [Target T]
    (prog : Program) (hprog : prog.noInt2Ptr = true) :
    NoPredExcept (Machine.framesNoInt2Ptr (M := BasicMem T))
      (Machine.new (BasicMem T) prog () .Stdout .Stderr) := by
  unfold Machine.new
  split
  · exact noPredExcept_throwIllFormed_bind _ _
  · refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) _ _ _ trivial (fun _ _ _ _ => ?_))
        (fun gRes _ => ?_)
    · refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
      refine noPredExcept_bind (noPredExcept_concurrent_allocate _ .Global _ _) (fun _ _ => ?_)
      exact noPredExcept_pure trivial
    · refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) _ _ _ trivial (fun _ _ _ _ => ?_))
          (fun _ _ => ?_)
      · refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) _ _ _ trivial (fun _ _ _ _ => ?_))
            (fun _ _ => ?_)
        · refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
          refine noPredExcept_bind (noPredExcept_of_resultPanic _ (fun _ _ => trivial)) (fun _ _ => ?_)
          refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
          exact noPredExcept_pure trivial
        · refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
          refine noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial)) (fun _ _ => ?_)
          exact noPredExcept_pure trivial
      · refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) _ _ _ trivial (fun _ _ _ _ => ?_))
            (fun fRes _ => ?_)
        · exact noPredExcept_bind (noPredExcept_concurrent_allocate _ .Function _ _) (fun _ _ => noPredExcept_pure trivial)
        · refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) _ _ _ trivial (fun _ _ _ _ => ?_))
              (fun vRes _ => ?_)
          · exact noPredExcept_bind (noPredExcept_concurrent_allocate _ .VTable _ _) (fun _ _ => noPredExcept_pure trivial)
          · refine noPredExcept_bind (noPredExcept_specMap_indexAtM prog.functions prog.start)
                (fun startFn ⟨_, hmem⟩ => ?_)
            have hminit : Machine.framesNoInt2Ptr ({
                prog := prog, mem := vRes.1, intptrcast := IntPtrCast.new,
                global_ptrs := gRes.2, fn_ptrs := fRes.2, vtable_ptrs := vRes.2,
                threads := [], pending := [], locks := [], active_thread := 0,
                stdout := DynWrite.Stdout, stderr := DynWrite.Stderr } : Machine (BasicMem T)) :=
              ⟨hprog, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            refine noPredExcept_bind (noPredExcept_machine_newThread _ startFn []
                hminit (prog_noInt2Ptr_mem hprog hmem)) (fun (_, m') hm' => ?_)
            exact noPredExcept_pure hm'


private theorem panicM_bind_ret {α β : Type} {m : PanicM α} {f : α → PanicM β} {b : β}
    (h : (m >>= f) = .ret b) : ∃ a, m = .ret a ∧ f a = .ret b := by
  cases hm : m with
  | ret a => rw [hm] at h; exact ⟨a, rfl, h⟩
  | vis q _ => cases q with | panic _ => rw [hm] at h; cases h

private theorem panicM_indexAtM_mem {α : Type} {l : SpecList α} {i : Int} {x : α}
    (h : l.indexAtM i = .ret x) : x ∈ l := by
  unfold SpecList.indexAtM assertM Option.unwrapM at h
  split at h
  · simp only [Bind.bind, ITree.bind, Pure.pure, ITree.pure] at h
    cases hget : l[i.toNat]? with
    | none => rw [hget] at h; cases h
    | some y =>
      rw [hget] at h; cases h
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
      exact heq ▸ List.getElem_mem hlt
  · cases h

private theorem panicM_mutateAtM_preserves {α O : Type} (Inv : α → Prop)
    (l : SpecList α) (i : Int) (f : α → PanicM (O × α))
    (hl : ∀ x ∈ l, Inv x)
    (hf : ∀ x, Inv x → ∀ o x', f x = .ret (o, x') → Inv x')
    {o : O} {l' : SpecList α}
    (h : SpecList.mutateAtM (m := PanicM) l i f = .ret (o, l')) :
    ∀ y ∈ l', Inv y := by
  unfold SpecList.mutateAtM at h
  obtain ⟨cur, hidx, h⟩ := panicM_bind_ret h
  obtain ⟨⟨o', next⟩, hfc, hp⟩ := panicM_bind_ret h
  cases hp
  have hcur : cur ∈ l := panicM_indexAtM_mem hidx
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with hmem | heq
  · exact hl y hmem
  · exact heq ▸ hf cur (hl cur hcur) o next hfc

private theorem thread_mutateCurFrame_panic_preserves {M O : Type} [Memory M]
    (th : Thread M) (f : StackFrame M → PanicM (O × StackFrame M))
    (hth : th.framesNoInt2Ptr)
    (hf : ∀ fr, fr.func.noInt2Ptr = true → ∀ o fr', f fr = .ret (o, fr') → fr'.func.noInt2Ptr = true)
    {o : O} {th' : Thread M}
    (h : th.mutateCurFrame (m := PanicM) f = .ret (o, th')) :
    th'.framesNoInt2Ptr := by
  unfold Thread.mutateCurFrame at h
  split at h
  · simp [specPanic] at h
  · obtain ⟨⟨o', st'⟩, hm, hp⟩ := panicM_bind_ret h
    cases hp
    exact panicM_mutateAtM_preserves (fun (fr : StackFrame M) => fr.func.noInt2Ptr = true) th.stack _ f hth hf hm

private theorem thread_jumpToBlock_preserves {M : Type} [Memory M]
    (th : Thread M) (blk : BbName) (hth : th.framesNoInt2Ptr)
    {th' : Thread M} (h : th.jumpToBlock blk = .ret th') :
    th'.framesNoInt2Ptr := by
  unfold Thread.jumpToBlock at h
  obtain ⟨⟨_, th1⟩, hm, hp⟩ := panicM_bind_ret h
  cases hp
  exact thread_mutateCurFrame_panic_preserves th _ hth
    (fun fr hfr _ fr' hf => by cases hf; exact hfr) hm

private theorem thread_curFrame_noInt2Ptr {M : Type} [Memory M] (th : Thread M)
    (hth : th.framesNoInt2Ptr) {fr : StackFrame M} (hfr : th.curFrame = .ret fr) :
    fr.func.noInt2Ptr = true := by
  unfold Thread.curFrame SpecList.last at hfr
  cases hlast : th.stack.getLast? with
  | none => rw [hlast] at hfr; simp [Option.unwrapM, specPanic] at hfr
  | some fr' =>
    rw [hlast] at hfr; simp [Option.unwrapM, Pure.pure, ITree.pure] at hfr
    subst hfr; exact hth fr' (List.mem_of_getLast? hlast)

private theorem specMap_indexAtM_mem {K V : Type} [Ord K] (m : SpecMap K V) (k : K) {v : V}
    (hv : m.indexAtM k = .ret v) : ∃ ek, (ek, v) ∈ m.entries := by
  unfold SpecMap.indexAtM SpecMap.get Option.unwrapM at hv
  cases hfind : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | none => rw [hfind] at hv; cases hv
  | some p => rw [hfind] at hv; cases hv; exact ⟨p.1, List.mem_of_find?_eq_some hfind⟩

private theorem globalEnv_fnFromPtr_mem {M : Type} [Memory M] (env : GlobalEnv M)
    (ptr : Value (Memory.Provenance M)) {fn : Function} (h : (env.fnFromPtr ptr).run = .ret (.ok fn)) :
    ∃ k, (k, fn) ∈ env.prog.functions.entries := by
  unfold GlobalEnv.fnFromPtr at h
  cases ptr with
  | Ptr p =>
    dsimp only at h
    split at h
    · obtain ⟨_, h1, _⟩ := resultPanicM_bind_ok h; cases h1
    · split at h
      · rename_i func_name _ _
        simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
          ExceptT.run, ExceptT.mk] at h
        unfold SpecMap.indexAtM SpecMap.get at h
        cases hm : env.prog.functions.entries.find? (fun x => match x with | (ek, _) => compare ek func_name == Ordering.eq) with
        | none =>
          rw [hm] at h
          simp [Option.unwrapM, specPanic, Functor.map, ITree.bind] at h
        | some kv =>
          rw [hm] at h
          simp [Option.unwrapM, Pure.pure, ITree.pure, Functor.map] at h
          cases h
          exact ⟨kv.1, List.mem_of_find?_eq_some hm⟩
      · cases h
  | _ => cases h

/-! ### `LangTreeNoInt2Ptr` Combinators & `Thread.stepLang` Soundness -/

private theorem langTreeNoInt2Ptr_mono {M α : Type} [Memory M] {P Q : α → Prop}
    (h : ∀ a, P a → Q a) {t : ITree (LangStepSig M) (Except TerminationInfo α)}
    (ht : LangTreeNoInt2Ptr P t) : LangTreeNoInt2Ptr Q t := by
  induction t with
  | ret res => cases res with | ok a => exact h a ht | error _ => trivial
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | caq⟩)
    · cases bq with
      | predict _ _ => exact ht
      | panic _ | write _ _ | pick _ _ _ => intro r; exact ih r (ht r)
    · cases cq with
      | spawn _ => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
      | join _ | lockCreate | lockAcquire _ | lockRelease _ | finishBottomFrame =>
        intro r; exact ih r (ht r)
    · intro r; exact ih r (ht r)
    · cases caq with
      | expose _ => intro r; exact ih r (ht r)
      | int2ptr _ => exact ht

private theorem langTreeNoInt2Ptr_pure {M α : Type} [Memory M] {P : α → Prop} {a : α} (ha : P a) :
    LangTreeNoInt2Ptr P (Pure.pure a : LangStepM M α).run := ha

private theorem langTreeNoInt2Ptr_pure_any {M α : Type} [Memory M] (a : α) :
    LangTreeNoInt2Ptr (fun _ => True) (Pure.pure a : LangStepM M α).run := trivial

private theorem langTreeNoInt2Ptr_throwUb {M α : Type} [Memory M] {P : α → Prop} (msg : String) :
    LangTreeNoInt2Ptr P (MiniRust.throwUb msg : LangStepM M α).run := trivial

private theorem langTreeNoInt2Ptr_throw {M α : Type} [Memory M] {P : α → Prop} (e : TerminationInfo) :
    LangTreeNoInt2Ptr P (ExceptT.mk (ITree.ret (.error e)) : LangStepM M α).run := trivial

private theorem langTreeNoInt2Ptr_ensureElseUb {M : Type} [Memory M] (b : Bool) (msg : String) :
    LangTreeNoInt2Ptr (fun _ => True) (ensureElseUb b msg : LangStepM M Unit).run := by
  unfold ensureElseUb; cases b <;> trivial

private theorem langTreeNoInt2Ptr_bind {M α β : Type} [Memory M] {P : α → Prop} {Q : β → Prop}
    (m : LangStepM M α) (f : α → LangStepM M β)
    (hm : LangTreeNoInt2Ptr P m.run) (hf : ∀ a, P a → LangTreeNoInt2Ptr Q (f a).run) :
    LangTreeNoInt2Ptr Q (m >>= f).run := by
  change LangTreeNoInt2Ptr Q (ITree.bind m.run (ExceptT.bindCont f))
  revert hm
  generalize m.run = t
  induction t with
  | ret res => intro hm; cases res with | ok a => exact hf a hm | error _ => trivial
  | vis q k ih =>
    intro hm
    rcases q with (⟨bq | cq⟩ | ⟨mq | caq⟩)
    · cases bq with
      | predict _ _ => exact hm
      | panic _ | write _ _ | pick _ _ _ => intro r; exact ih r (hm r)
    · cases cq with
      | spawn _ => exact ⟨hm.1, fun r => ih r (hm.2 r)⟩
      | join _ | lockCreate | lockAcquire _ | lockRelease _ | finishBottomFrame =>
        intro r; exact ih r (hm r)
    · intro r; exact ih r (hm r)
    · cases caq with
      | expose _ => intro r; exact ih r (hm r)
      | int2ptr _ => exact hm

private theorem langTreeNoInt2Ptr_bind_any {M α β : Type} [Memory M] {Q : β → Prop}
    (m : LangStepM M α) (f : α → LangStepM M β)
    (hm : LangTreeNoInt2Ptr (fun _ => True) m.run) (hf : ∀ a, LangTreeNoInt2Ptr Q (f a).run) :
    LangTreeNoInt2Ptr Q (m >>= f).run :=
  langTreeNoInt2Ptr_bind m f hm (fun a _ => hf a)

private theorem langTreeNoInt2Ptr_liftM_panic_of {M α : Type} [Memory M] {P : α → Prop}
    (m : PanicM α) (hp : ∀ a, m = .ret a → P a) :
    LangTreeNoInt2Ptr P (liftM m : LangStepM M α).run := by
  simp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift, ExceptT.lift,
    ExceptT.run, ExceptT.mk, Functor.map]
  cases hm : m with
  | ret a => exact hp a hm
  | vis q _ => cases q; intro r; exact Empty.elim r

private theorem langTreeNoInt2Ptr_liftM_panic {M α : Type} [Memory M] (m : PanicM α) :
    LangTreeNoInt2Ptr (fun _ => True) (liftM m : LangStepM M α).run :=
  langTreeNoInt2Ptr_liftM_panic_of m (fun _ _ => trivial)

private theorem langTreeNoInt2Ptr_liftM_resultPanic_of {M α : Type} [Memory M] {P : α → Prop}
    (m : ResultPanicM α) (hp : ∀ a, m.run = .ret (.ok a) → P a) :
    LangTreeNoInt2Ptr P (liftM m : LangStepM M α).run := by
  change LangTreeNoInt2Ptr P (ITree.liftPanic m.run)
  cases hm : m.run with
  | ret res => cases res with | ok a => exact hp a hm | error _ => trivial
  | vis q _ => cases q; intro r; exact Empty.elim r

private theorem langTreeNoInt2Ptr_liftM_resultPanic {M α : Type} [Memory M] (m : ResultPanicM α) :
    LangTreeNoInt2Ptr (fun _ => True) (liftM m : LangStepM M α).run :=
  langTreeNoInt2Ptr_liftM_resultPanic_of m (fun _ _ => trivial)

private theorem langTreeNoInt2Ptr_specPanic {M α : Type} [Memory M] {P : α → Prop} (msg : String) :
    LangTreeNoInt2Ptr P (liftM (specPanic msg) : LangStepM M α).run :=
  fun r => Empty.elim r

private theorem langTreeNoInt2Ptr_liftSpecLang {M α : Type} [inst : Memory M] {P : α → Prop}
    (m : NdResultM inst.Provenance α) (hm : NoPredExcept P m) :
    LangTreeNoInt2Ptr P (liftSpecLang (M := M) m).run := by
  unfold NoPredExcept at hm
  change LangTreeNoInt2Ptr P (ITree.inl (ITree.inl m.run))
  generalize m.run = t at hm ⊢
  induction hm with
  | ret ha =>
    rename_i res
    cases res with | ok _ => exact ha | error _ => trivial
  | panic _ _ => intro r; exact Empty.elim r
  | write _ _ _ _ ih => intro (); exact ih
  | pick _ _ _ _ _ ih => intro x; exact ih x

private theorem langTreeNoInt2Ptr_evalPrint {M : Type} [inst : Memory M]
    (st : DynWrite) (args : SpecList (Value inst.Provenance × Ty)) :
    LangTreeNoInt2Ptr (fun _ => True) (liftSpecLang (M := M) (GlobalEnv.evalPrint st args)).run := by
  refine langTreeNoInt2Ptr_liftSpecLang _ ?_
  unfold GlobalEnv.evalPrint
  refine noPredExcept_bind (noPredExcept_forIn_list (fun _ => True) args PUnit.unit _ trivial
      (fun ⟨arg, _⟩ _ _ _ => ?_)) (fun _ _ => noPredExcept_pure trivial)
  cases arg with
  | Int _ | Bool _ => exact noPredExcept_bind (noPredExcept_writeStr _ _) (fun _ _ => noPredExcept_pure trivial)
  | _ => exact noPredExcept_throwUb_bind _ _

private theorem langTreeNoInt2Ptr_triggerMem {M : Type} [inst : Memory M]
    (q : MemReq inst.Provenance inst.FrameExtra) :
    LangTreeNoInt2Ptr (fun _ => True) (triggerMem (M := M) q).run := fun _ => trivial

private theorem langTreeNoInt2Ptr_triggerCast_expose {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) :
    LangTreeNoInt2Ptr (fun _ => True) (triggerCast (M := M) (.expose ptr)).run := fun _ => trivial

private theorem langTreeNoInt2Ptr_triggerConcLang {M : Type} [Memory M]
    (q : ConcReq M)
    (hq : match q with | .spawn fr => fr.func.noInt2Ptr = true | _ => True) :
    LangTreeNoInt2Ptr (fun _ => True) (triggerConcLang (M := M) q).run := by
  cases q with
  | spawn _ => exact ⟨hq, fun _ => trivial⟩
  | join _ | lockCreate | lockAcquire _ | lockRelease _ | finishBottomFrame => exact fun _ => trivial

private theorem langTreeNoInt2Ptr_list_forIn_inv {M α σ : Type} [Memory M] (Inv : σ → Prop)
    (xs : List α) (init : σ) (body : α → σ → LangStepM M (ForInStep σ))
    (hinit : Inv init)
    (hbody : ∀ a s, Inv s → LangTreeNoInt2Ptr (fun | .yield s' => Inv s' | .done s' => Inv s') (body a s).run) :
    LangTreeNoInt2Ptr Inv (ForIn.forIn xs init body).run := by
  dsimp only [ForIn.forIn, List.forIn']
  have hloop : ∀ (l : List α) (b : σ) (hl : ∃ bs, bs ++ l = xs), Inv b →
      LangTreeNoInt2Ptr Inv (List.forIn'.loop xs (fun a _ s => body a s) l b hl).run := by
    intro l
    induction l with
    | nil => intro _ _ hb; exact hb
    | cons a rest ih =>
      intro b hl hb
      dsimp only [List.forIn'.loop]
      refine langTreeNoInt2Ptr_bind _ _ (hbody a b hb) fun step hstep => ?_
      cases step with
      | done _ => exact hstep
      | yield b' => exact ih b' _ hstep
  exact hloop xs init ⟨[], rfl⟩ hinit

private theorem langTreeNoInt2Ptr_list_forIn {M α σ : Type} [Memory M]
    (xs : List α) (init : σ) (body : α → σ → LangStepM M (ForInStep σ))
    (hbody : ∀ a s, LangTreeNoInt2Ptr (fun _ => True) (body a s).run) :
    LangTreeNoInt2Ptr (fun _ => True) (ForIn.forIn xs init body).run :=
  langTreeNoInt2Ptr_list_forIn_inv (fun _ => True) xs init body trivial (fun a s _ =>
    langTreeNoInt2Ptr_mono (fun step _ => by cases step <;> trivial) (hbody a s))

private theorem langTreeNoInt2Ptr_specList_mapStateM_inv {M S A B : Type} [Memory M]
    (Inv : S → Prop) (xs : SpecList A) (s : S) (f : A → S → LangStepM M (B × S))
    (hs : Inv s) (hf : ∀ a s0, Inv s0 → LangTreeNoInt2Ptr (fun p => Inv p.2) (f a s0).run) :
    LangTreeNoInt2Ptr (fun p => Inv p.2) (SpecList.mapStateM xs s f).run := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a rest ih =>
    unfold SpecList.mapStateM
    refine langTreeNoInt2Ptr_bind _ _ (hf a s hs) fun (_, s1) hs1 =>
      langTreeNoInt2Ptr_bind _ _ (ih s1 hs1) fun (_, s2) hs2 => hs2

private theorem langTreeNoInt2Ptr_decodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → Size → LangStepM M (SpecList (AbstractByte inst.Provenance)))
    (hacc : ∀ o s, LangTreeNoInt2Ptr (fun _ => True) (accessor o s).run) :
    ∀ d, LangTreeNoInt2Ptr (fun _ => True) (decodeDiscriminant T accessor d).run
  | .Known _ => by unfold decodeDiscriminant; trivial
  | .Invalid => by unfold decodeDiscriminant; trivial
  | .Branch offset value_type fallback children => by
    rw [decodeDiscriminant.eq_3]
    refine langTreeNoInt2Ptr_bind_any _ _ (hacc offset value_type.size) fun _ =>
      langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun res => ?_
    cases res with
    | none => trivial
    | some val =>
      dsimp only
      cases hfind : children.entries.find? (fun ((start, «end»), _) => start ≤ val && val < «end») with
      | none => exact langTreeNoInt2Ptr_decodeDiscriminant T accessor hacc fallback
      | some p =>
        cases p with
        | mk rng child =>
          have _hent := SpecMap.entries_sizeOf_lt children
          have _hlt : sizeOf (rng, child) < sizeOf children.entries :=
            List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some hfind)
          exact langTreeNoInt2Ptr_decodeDiscriminant T accessor hacc child
termination_by d => sizeOf d
decreasing_by
  all_goals
    try simp only [Prod.mk.sizeOf_spec] at *
    simp_wf; omega

private theorem langTreeNoInt2Ptr_encodeDiscriminant (T : Type) [Target T] {M : Type} [inst : Memory M]
    (accessor : Offset → SpecList (AbstractByte inst.Provenance) → LangStepM M Unit)
    (hacc : ∀ o bs, LangTreeNoInt2Ptr (fun _ => True) (accessor o bs).run)
    (tagger : SpecMap Offset (IntType × Int)) :
    LangTreeNoInt2Ptr (fun _ => True) (encodeDiscriminant T accessor tagger).run := by
  unfold encodeDiscriminant
  refine langTreeNoInt2Ptr_bind_any _ _ ?_ (fun _ => trivial)
  apply langTreeNoInt2Ptr_list_forIn
  intro ⟨o, vt, v⟩ _
  refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun bytes =>
    langTreeNoInt2Ptr_bind_any _ _ (hacc o bytes) fun () => trivial

local macro "prove_ni" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | assumption
    | apply langTreeNoInt2Ptr_pure_any
    | apply langTreeNoInt2Ptr_bind_any
    | apply langTreeNoInt2Ptr_evalPrint
    | apply langTreeNoInt2Ptr_specPanic
    | apply langTreeNoInt2Ptr_liftM_panic
    | apply langTreeNoInt2Ptr_liftM_resultPanic
    | apply langTreeNoInt2Ptr_throwUb
    | apply langTreeNoInt2Ptr_throw
    | apply langTreeNoInt2Ptr_ensureElseUb
    | apply langTreeNoInt2Ptr_triggerMem
    | apply langTreeNoInt2Ptr_triggerCast_expose
    | (apply langTreeNoInt2Ptr_triggerConcLang; exact trivial)
    | apply langTreeNoInt2Ptr_list_forIn
    | split
    | intro _))

private theorem langTreeNoInt2Ptr_signedDereferenceableLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Int) :
    LangTreeNoInt2Ptr (fun _ => True) (signedDereferenceableLang (M := M) ptr len).run := by
  unfold signedDereferenceableLang; prove_ni

private theorem langTreeNoInt2Ptr_deinitLang {M : Type} [inst : Memory M]
    (ptr : ThinPointer inst.Provenance) (len : Size) (align : Align) :
    LangTreeNoInt2Ptr (fun _ => True) (deinitLang (M := M) ptr len align).run := by
  unfold deinitLang; prove_ni

private theorem langTreeNoInt2Ptr_storageDeadLang {M : Type} [Memory M]
    (self : StackFrame M) (loc : LocalName) :
    LangTreeNoInt2Ptr (fun fr' => fr'.func = self.func) (self.storageDeadLang loc).run := by
  unfold StackFrame.storageDeadLang
  have hrf : self.func = self.func := rfl
  prove_ni

private theorem langTreeNoInt2Ptr_storageLiveLang {M : Type} [Memory M]
    (self : StackFrame M) (loc : LocalName) :
    LangTreeNoInt2Ptr (fun fr' => fr'.func = self.func) (self.storageLiveLang loc).run := by
  unfold StackFrame.storageLiveLang
  refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_storageDeadLang self loc) fun fr1 hfr1 => ?_
  prove_ni

private theorem langTreeNoInt2Ptr_teardownLocalsLang {M : Type} [Memory M]
    (frame : StackFrame M) :
    LangTreeNoInt2Ptr (fun _ => True) frame.teardownLocalsLang.run := by
  unfold StackFrame.teardownLocalsLang
  refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_list_forIn _ _ _ fun _ _ =>
    langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_storageDeadLang _ _) fun _ _ => trivial) fun _ =>
    langTreeNoInt2Ptr_triggerMem _

private theorem langTreeNoInt2Ptr_checkPtrDerefLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    LangTreeNoInt2Ptr (fun _ => True) (self.checkPtrDerefLang ptr ptr_ty).run := by
  unfold GlobalEnv.checkPtrDerefLang; cases ptr_ty <;> prove_ni

mutual
  private theorem langTreeNoInt2Ptr_checkValueDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) (value : Value inst.Provenance) (ty : Ty) :
      LangTreeNoInt2Ptr (fun _ => True) (self.checkValueDerefLang value ty).run := by
    cases ty with
    | PatternedPrim innerTy _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;>
        exact langTreeNoInt2Ptr_checkValueDerefLang self _ innerTy
    | Ptr ptr_ty =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langTreeNoInt2Ptr_checkPtrDerefLang self _ _ | exact langTreeNoInt2Ptr_liftM_panic _
    | Tuple sized_fields _ unsized_opt =>
      cases value <;> cases unsized_opt <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langTreeNoInt2Ptr_checkTupleFieldsDerefLang self _ _ | exact langTreeNoInt2Ptr_liftM_panic _
    | Array elem _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact langTreeNoInt2Ptr_checkArrayValsDerefLang self _ _ | exact langTreeNoInt2Ptr_liftM_panic _
    | Enum variants _ _ _ _ =>
      cases value with
      | Variant d data =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; dsimp only
        cases hvar : variants.get d with
        | none => exact langTreeNoInt2Ptr_throwUb _
        | some v =>
          cases v with
          | mk vty _ =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact langTreeNoInt2Ptr_checkValueDerefLang self data vty
      | Ptr _ | Tuple _ | Int _ | Bool | Union _ =>
        rw [GlobalEnv.checkValueDerefLang.eq_def]; exact langTreeNoInt2Ptr_liftM_panic _
    | Int _ | Bool | Union _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> dsimp only <;>
        first | exact trivial | exact langTreeNoInt2Ptr_liftM_panic _
    | Slice _ | TraitObject _ =>
      cases value <;> rw [GlobalEnv.checkValueDerefLang.eq_def] <;> exact langTreeNoInt2Ptr_liftM_panic _
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoInt2Ptr_checkTupleFieldsDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)),
        LangTreeNoInt2Ptr (fun _ => True) (self.checkTupleFieldsDerefLang vals fields).run
    | [], _ => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | _ :: _, [] => by rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; trivial
    | v :: vs, (_, fty) :: rest => by
      rw [GlobalEnv.checkTupleFieldsDerefLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_checkValueDerefLang self v fty) fun _ =>
        langTreeNoInt2Ptr_checkTupleFieldsDerefLang self vs rest
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoInt2Ptr_checkArrayValsDerefLang {M : Type} [inst : Memory M]
      (self : GlobalEnv M) (elem : Ty) (vals : List (Value inst.Provenance)) :
      LangTreeNoInt2Ptr (fun _ => True) (self.checkArrayValsDerefLang elem vals).run := by
    cases vals <;> rw [GlobalEnv.checkArrayValsDerefLang.eq_def] <;> prove_ni
    · exact langTreeNoInt2Ptr_checkValueDerefLang self _ elem
    · exact langTreeNoInt2Ptr_checkArrayValsDerefLang self elem _
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

private theorem langTreeNoInt2Ptr_typedStoreLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangTreeNoInt2Ptr (fun _ => True) (self.typedStoreLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreLang; prove_ni

private theorem langTreeNoInt2Ptr_typedStoreUnwrapLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (val : Value inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangTreeNoInt2Ptr (fun _ => True) (self.typedStoreUnwrapLang ptr val ty align atomicity).run := by
  unfold GlobalEnv.typedStoreUnwrapLang; prove_ni

private theorem langTreeNoInt2Ptr_typedLoadLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance)
    (ty : Ty) (align : Align) (atomicity : Atomicity) :
    LangTreeNoInt2Ptr (fun _ => True) (self.typedLoadLang ptr ty align atomicity).run := by
  unfold GlobalEnv.typedLoadLang; prove_ni
  exact langTreeNoInt2Ptr_checkValueDerefLang self _ _

private theorem langTreeNoInt2Ptr_transmuteLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (val : Value inst.Provenance) (type1 type2 : Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.transmuteLang val type1 type2).run := by
  unfold GlobalEnv.transmuteLang; prove_ni
  exact langTreeNoInt2Ptr_checkValueDerefLang self _ _

private theorem langTreeNoInt2Ptr_ptrOffsetInboundsLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (offset : Int) :
    LangTreeNoInt2Ptr (fun _ => True) (self.ptrOffsetInboundsLang ptr offset).run := by
  unfold GlobalEnv.ptrOffsetInboundsLang
  refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_signedDereferenceableLang ptr offset) fun _ => ?_
  prove_ni

local macro "prove_ni_env" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | assumption
    | apply langTreeNoInt2Ptr_pure_any
    | apply langTreeNoInt2Ptr_bind_any
    | apply langTreeNoInt2Ptr_evalPrint
    | apply langTreeNoInt2Ptr_specPanic
    | apply langTreeNoInt2Ptr_liftM_panic
    | apply langTreeNoInt2Ptr_liftM_resultPanic
    | apply langTreeNoInt2Ptr_throwUb
    | apply langTreeNoInt2Ptr_throw
    | apply langTreeNoInt2Ptr_ensureElseUb
    | apply langTreeNoInt2Ptr_triggerMem
    | apply langTreeNoInt2Ptr_triggerCast_expose
    | (apply langTreeNoInt2Ptr_triggerConcLang; exact trivial)
    | apply langTreeNoInt2Ptr_list_forIn
    | apply langTreeNoInt2Ptr_signedDereferenceableLang
    | apply langTreeNoInt2Ptr_deinitLang
    | apply langTreeNoInt2Ptr_teardownLocalsLang
    | apply langTreeNoInt2Ptr_checkPtrDerefLang
    | apply langTreeNoInt2Ptr_checkValueDerefLang
    | apply langTreeNoInt2Ptr_typedStoreLang
    | apply langTreeNoInt2Ptr_typedStoreUnwrapLang
    | apply langTreeNoInt2Ptr_typedLoadLang
    | apply langTreeNoInt2Ptr_transmuteLang
    | apply langTreeNoInt2Ptr_ptrOffsetInboundsLang
    | split
    | intro _))

private theorem langTreeNoInt2Ptr_evalCastOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : CastOp) (x : Value inst.Provenance × Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.evalCastOpLang op x).run := by
  unfold GlobalEnv.evalCastOpLang; cases op <;> dsimp only <;> prove_ni_env

private theorem langTreeNoInt2Ptr_evalUnOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : UnOp) (x : Value inst.Provenance × Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.evalUnOpLang op x).run := by
  unfold GlobalEnv.evalUnOpLang
  cases op <;> dsimp only <;> first | exact langTreeNoInt2Ptr_evalCastOpLang self _ _ | prove_ni_env

private theorem langTreeNoInt2Ptr_evalBinOpLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (op : BinOp) (x y : Value inst.Provenance × Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.evalBinOpLang op x y).run := by
  unfold GlobalEnv.evalBinOpLang; cases op <;> dsimp only <;> prove_ni_env

private theorem langTreeNoInt2Ptr_placeLoadLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.placeLoadLang place ty).run := by
  unfold GlobalEnv.placeLoadLang; prove_ni_env

private theorem langTreeNoInt2Ptr_placeStoreLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (val : Value inst.Provenance) (ty : Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.placeStoreLang place val ty).run := by
  unfold GlobalEnv.placeStoreLang; prove_ni_env

private theorem langTreeNoInt2Ptr_prepareForInplacePassingLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (place : Place inst.Provenance) (ty : Ty) :
    LangTreeNoInt2Ptr (fun _ => True) (self.prepareForInplacePassingLang place ty).run := by
  unfold GlobalEnv.prepareForInplacePassingLang; prove_ni_env

private theorem langTreeNoInt2Ptr_createFrameLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (func : Function) (pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty))
    (hfn : func.noInt2Ptr = true) :
    LangTreeNoInt2Ptr (fun fr => fr.func.noInt2Ptr = true)
      (self.createFrameLang func pop_action caller_conv caller_ret_ty caller_args).run := by
  unfold GlobalEnv.createFrameLang
  refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_storageLiveLang _ _) fun fr1 hfr1 => ?_
  have h1 : fr1.func.noInt2Ptr = true := hfr1.symm ▸ hfn
  refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_list_forIn_inv (fun fr => fr.func.noInt2Ptr = true)
    func.args fr1 _ h1 fun _ fr hfr =>
      langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_storageLiveLang fr _) fun fr' hfr' =>
        show fr'.func.noInt2Ptr = true from hfr'.symm ▸ hfr) fun fr2 hfr2 => ?_
  dsimp only; prove_ni_env

private theorem langTreeNoInt2Ptr_loadRawDataLang {M : Type} [inst : Memory M]
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    LangTreeNoInt2Ptr (fun _ => True) (GlobalEnv.loadRawDataLang (M := M) ptr ptr_ty).run := by
  unfold GlobalEnv.loadRawDataLang; prove_ni

local macro "prove_ni_fast" : tactic =>
  `(tactic| repeat' (first
    | exact trivial
    | apply langTreeNoInt2Ptr_pure_any
    | apply langTreeNoInt2Ptr_bind_any
    | apply langTreeNoInt2Ptr_liftM_panic
    | apply langTreeNoInt2Ptr_liftM_resultPanic
    | apply langTreeNoInt2Ptr_throwUb
    | apply langTreeNoInt2Ptr_throw
    | apply langTreeNoInt2Ptr_triggerMem
    | apply langTreeNoInt2Ptr_triggerCast_expose
    | apply langTreeNoInt2Ptr_typedStoreLang
    | apply langTreeNoInt2Ptr_typedLoadLang
    | split
    | intro _))

private theorem langTreeNoInt2Ptr_evalSharedIntrinsicLang {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (intrinsic : IntrinsicOp)
    (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty)
    (hop : intrinsic ≠ .PointerWithExposedProvenance) :
    LangTreeNoInt2Ptr (fun _ => True) (self.evalSharedIntrinsicLang intrinsic arguments ret_ty).run := by
  unfold GlobalEnv.evalSharedIntrinsicLang
  cases intrinsic
  case PointerWithExposedProvenance => exact absurd rfl hop
  case Exit => unfold GlobalEnv.exitLang; prove_ni
  case Abort => unfold MiniRust.throwAbort; prove_ni
  case PrintStdout => dsimp only; prove_ni
  case PrintStderr => dsimp only; prove_ni
  case AtomicCompareExchange =>
    dsimp only
    split; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; rotate_left; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; · exact trivial
    split; rotate_left; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_triggerMem _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun o => ?_
    cases o with
    | none => dsimp only; exact langTreeNoInt2Ptr_liftM_panic _
    | some _ => exact trivial
  case AtomicFetchAndOp _ =>
    dsimp only
    split; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; rotate_left; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; · exact trivial
    split; rotate_left; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    split; · exact trivial
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_triggerMem _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun o => ?_
    cases o with
    | none => dsimp only; exact langTreeNoInt2Ptr_liftM_panic _
    | some _ => exact trivial
  all_goals
    dsimp only; prove_ni_fast <;>
      first
      | exact langTreeNoInt2Ptr_loadRawDataLang _ _
      | exact langTreeNoInt2Ptr_checkValueDerefLang self _ _

private theorem langTreeNoInt2Ptr_specList_mutateAtM {M T O : Type} [Memory M]
    (Inv : T → Prop) (P : O → Prop) (l : SpecList T) (i : Int) (f : T → LangStepM M (O × T))
    (hl : ∀ x ∈ l, Inv x)
    (hf : ∀ x, Inv x → LangTreeNoInt2Ptr (fun p => P p.1 ∧ Inv p.2) (f x).run) :
    LangTreeNoInt2Ptr (fun p => P p.1 ∧ ∀ y ∈ p.2, Inv y) (SpecList.mutateAtM l i f).run := by
  unfold SpecList.mutateAtM
  refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_liftM_panic_of (l.indexAtM i) (fun _ h => panicM_indexAtM_mem h))
    fun cur hcur => ?_
  refine langTreeNoInt2Ptr_bind _ _ (hf cur (hl cur hcur)) fun ⟨o, next⟩ ⟨ho, hnext⟩ => ?_
  refine ⟨ho, fun y hy => ?_⟩
  rcases List.mem_or_eq_of_mem_set hy with hmem | heq
  · exact hl y hmem
  · exact heq ▸ hnext

private theorem langTreeNoInt2Ptr_mutateCurStack {M α : Type} [Memory M]
    (self : Thread M) (P : α → Prop)
    (f : SpecList (StackFrame M) → LangStepM M (α × SpecList (StackFrame M)))
    (hself : self.framesNoInt2Ptr)
    (hf : ∀ s, (∀ fr ∈ s, fr.func.noInt2Ptr = true) →
      LangTreeNoInt2Ptr (fun p => P p.1 ∧ ∀ fr ∈ p.2, fr.func.noInt2Ptr = true) (f s).run) :
    LangTreeNoInt2Ptr (fun p => P p.1 ∧ p.2.framesNoInt2Ptr) (self.mutateCurStack f).run := by
  unfold Thread.mutateCurStack
  exact langTreeNoInt2Ptr_bind _ _ (hf self.stack hself) fun ⟨_, _⟩ h => h

private theorem langTreeNoInt2Ptr_mutateCurFrame {M α : Type} [Memory M]
    (self : Thread M) (P : α → Prop) (f : StackFrame M → LangStepM M (α × StackFrame M))
    (hself : self.framesNoInt2Ptr)
    (hf : ∀ fr, fr.func.noInt2Ptr = true →
      LangTreeNoInt2Ptr (fun p => P p.1 ∧ p.2.func.noInt2Ptr = true) (f fr).run) :
    LangTreeNoInt2Ptr (fun p => P p.1 ∧ p.2.framesNoInt2Ptr) (self.mutateCurFrame f).run := by
  unfold Thread.mutateCurFrame
  split
  · exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
  · exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_specList_mutateAtM
      (fun (fr : StackFrame M) => fr.func.noInt2Ptr = true) P self.stack _ f hself hf) fun ⟨_, _⟩ h => h

private theorem langTreeNoInt2Ptr_evalPlaceIndexTail {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (thin_ptr : ThinPointer inst.Provenance)
    (metaOpt : Option (PointerMeta inst.Provenance)) (aligned : Bool)
    (ty : Ty) (index : Int) (self2 : Thread M) (hself2 : self2.framesNoInt2Ptr)
    (elem_ty : Ty) (count : Int) :
    LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (ExceptT.run (do
      if decide (index < 0) || decide (index ≥ count) then
        throwUb "access to out-of-bounds index"
      let elemLay ← liftM (elem_ty.layout inst.T)
      let elem_size ← liftM (elemLay.expectSize "WF ensures array & slice elements are sized")
      let offset ← liftM (elem_size.mulM index)
      let tyLay ← liftM (ty.layout inst.T)
      let totalSize ← liftM (env.computeSize tyLay metaOpt)
      liftM (assertM (offset ≤ totalSize)
        "sanity check: the indexed offset should not be outside what the type allows.")
      let ptr ← env.ptrOffsetInboundsLang thin_ptr offset.bytes
      Pure.pure (({ ptr := ptr.widen none, aligned := aligned }, elem_ty), self2) :
        LangStepM M ((Place inst.Provenance × Ty) × Thread M))) := by
  split
  · exact langTreeNoInt2Ptr_throwUb _
  · prove_ni_env

mutual
  private theorem langTreeNoInt2Ptr_evalValueLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : ValueExpr) (hself : self.framesNoInt2Ptr) :
      LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.evalValueLang env val).run := by
    cases val with
    | Constant _ _ => rw [Thread.evalValueLang.eq_def]; dsimp only; prove_ni_env
    | Tuple exprs _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueListLang self env exprs hself) fun (_, _) h => h
    | Union _ expr _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      split; rotate_left; · exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env expr hself) fun (_, self') hself' => ?_
      prove_ni_env
    | Variant _ data _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env data hself) fun (_, _) h => h
    | GetDiscriminant placeExpr =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env placeExpr hself) fun ((place, ty), self1) hself1 => ?_
      cases ty with
      | Enum _ _ discriminator _ _ =>
        dsimp only; split
        · exact langTreeNoInt2Ptr_throwUb _
        · refine langTreeNoInt2Ptr_bind_any _ _
            (langTreeNoInt2Ptr_decodeDiscriminant inst.T _ (fun _ _ => by prove_ni_env) discriminator) fun discOpt => ?_
          cases discOpt with
          | none => exact trivial
          | some _ => exact hself1
      | Int _ | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ | Slice _ | TraitObject _ | PatternedPrim _ _ =>
        exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | Load source =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env source hself) fun ((place, ty), _) hself1 =>
        langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_placeLoadLang env place ty) fun _ => hself1
    | AddrOf target _ =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env target hself) fun ((place, _), self1) hself1 => ?_
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_resultPanic _) fun _ => ?_
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_checkPtrDerefLang env _ _) fun _ => ?_
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_mutateCurFrame self1 (fun _ => True) _ hself1
        fun fr hfr => langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_triggerMem _) fun _ => ⟨trivial, hfr⟩)
        fun (_, _) ⟨_, h2⟩ => h2
    | UnOp op operand =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env operand hself) fun (v, _) hself1 =>
        langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_evalUnOpLang env op v) fun _ => hself1
    | BinOp op left right =>
      rw [Thread.evalValueLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env left hself) fun (lv, self1) hself1 =>
        langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self1 env right hself1) fun (rv, _) hself2 =>
          langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_evalBinOpLang env op lv rv) fun _ => hself2

  private theorem langTreeNoInt2Ptr_evalValueListLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (exprs : List ValueExpr), self.framesNoInt2Ptr →
        LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.evalValueListLang env exprs).run
    | [], hself => by rw [Thread.evalValueListLang.eq_def]; exact hself
    | e :: rest, hself => by
      rw [Thread.evalValueListLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env e hself) fun (_, self1) hself1 =>
        langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueListLang self1 env rest hself1) fun (_, _) h => h

  private theorem langTreeNoInt2Ptr_evalPlaceLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (place : PlaceExpr) (hself : self.framesNoInt2Ptr) :
      LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.evalPlaceLang env place).run := by
    cases place with
    | Local _ => rw [Thread.evalPlaceLang.eq_def]; dsimp only; prove_ni_env
    | Deref operand _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env operand hself) fun ((_, _), self1) hself1 => ?_
      prove_ni_env
    | Field rootExpr _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env rootExpr hself) fun ((_, _), self1) hself1 => ?_
      prove_ni_env
    | Index rootExpr indexExpr =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env rootExpr hself) fun ((root, ty), self1) hself1 => ?_
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self1 env indexExpr hself1) fun ((idxVal, _), self2) hself2 => ?_
      cases idxVal with
      | Int index =>
        dsimp only
        cases ty with
        | Array elem count =>
          exact langTreeNoInt2Ptr_evalPlaceIndexTail env root.ptr.thin_pointer root.ptr.metadata
            root.aligned (elem.Array count) index self2 hself2 elem count
        | Slice elem =>
          dsimp only
          cases root.ptr.metadata with
          | none => intro r; exact Empty.elim r
          | some m =>
            cases m with
            | ElementCount count =>
              exact langTreeNoInt2Ptr_evalPlaceIndexTail env root.ptr.thin_pointer
                (some (.ElementCount count)) root.aligned elem.Slice index self2 hself2 elem count
            | VTablePointer _ => intro r; exact Empty.elim r
        | Int _ | Bool | Ptr _ | Tuple _ _ _ | Union _ | Enum _ _ _ _ _ | TraitObject _ | PatternedPrim _ _ =>
          intro r; exact Empty.elim r
      | Bool | Union _ | Ptr _ | Tuple _ | Variant _ _ =>
        exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | Downcast rootExpr _ =>
      rw [Thread.evalPlaceLang.eq_def]; dsimp only
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env rootExpr hself) fun ((_, _), self1) hself1 => ?_
      prove_ni_env
end

mutual
  private theorem langTreeNoInt2Ptr_retagValLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (val : Value inst.Provenance) (ty : Ty) (fn_entry : Bool)
      (hself : self.framesNoInt2Ptr) :
      LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.retagValLang env val ty fn_entry).run := by
    cases ty with
    | Int _ | Bool | Union _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact hself | exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | Ptr _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | exact hself
        | exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
        | (exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_mutateCurFrame self (fun _ => True) _ hself
            fun fr hfr => langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_triggerMem _) fun _ => ⟨trivial, hfr⟩)
            fun (_, _) ⟨_, h⟩ => h)
    | PatternedPrim innerTy _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact hself | exact langTreeNoInt2Ptr_retagValLang self env _ innerTy fn_entry hself
    | Tuple sized_fields _ _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | (exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagTupleFieldsLang self env _ sized_fields fn_entry hself) fun (_, _) h => h)
        | exact hself
        | exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | Array elem _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first
        | (exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagArrayValsLang self env _ elem fn_entry hself) fun (_, _) h => h)
        | exact hself
        | exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | Enum variants _ _ _ _ =>
      cases val with
      | Variant d data =>
        rw [Thread.retagValLang.eq_def]; dsimp only
        cases hvar : variants.get d with
        | none => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
        | some v =>
          cases v with
          | mk vty _ =>
            have _hlt := SpecMap.get_sizeOf_lt variants d hvar
            exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagValLang self env data vty fn_entry hself) fun (_, _) h => h
      | Int _ | Bool | Union _ =>
        rw [Thread.retagValLang.eq_def]; dsimp only; exact hself
      | Ptr _ | Tuple _ =>
        rw [Thread.retagValLang.eq_def]; dsimp only
        exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | Slice _ | TraitObject _ =>
      cases val <;> rw [Thread.retagValLang.eq_def] <;> dsimp only <;>
        first | exact hself | exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
  termination_by (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoInt2Ptr_retagTupleFieldsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) :
      ∀ (vals : List (Value inst.Provenance)) (fields : List (Offset × Ty)) (fn_entry : Bool),
        self.framesNoInt2Ptr →
        LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.retagTupleFieldsLang env vals fields fn_entry).run
    | [], _, _, hself => by rw [Thread.retagTupleFieldsLang.eq_def]; exact hself
    | _ :: _, [], _, hself => by rw [Thread.retagTupleFieldsLang.eq_def]; exact hself
    | v :: vs, (_, fty) :: fs, fn_entry, hself => by
      rw [Thread.retagTupleFieldsLang.eq_def]; dsimp only
      exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagValLang self env v fty fn_entry hself) fun (_, self1) hself1 =>
        langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagTupleFieldsLang self1 env vs fs fn_entry hself1) fun (_, _) h => h
  termination_by _ fields _ _ => (sizeOf fields, 0)
  decreasing_by
    all_goals
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  private theorem langTreeNoInt2Ptr_retagArrayValsLang {M : Type} [inst : Memory M]
      (self : Thread M) (env : GlobalEnv M) (vals : List (Value inst.Provenance)) (elem : Ty)
      (fn_entry : Bool) (hself : self.framesNoInt2Ptr) :
      LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.retagArrayValsLang env vals elem fn_entry).run := by
    cases vals <;> rw [Thread.retagArrayValsLang.eq_def] <;> dsimp only
    · exact hself
    · exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagValLang self env _ elem fn_entry hself) fun (_, self1) hself1 =>
        langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagArrayValsLang self1 env _ elem fn_entry hself1) fun (_, _) h => h
  termination_by (sizeOf elem, sizeOf vals)
  decreasing_by
    all_goals
      apply Prod.Lex.right; simp_wf; omega
end

private theorem langTreeNoInt2Ptr_evalStatementLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (stmt : Statement) (hself : self.framesNoInt2Ptr) :
    LangTreeNoInt2Ptr Thread.framesNoInt2Ptr (self.evalStatementLang env stmt).run := by
  unfold Thread.evalStatementLang
  cases stmt with
  | Assign dst src =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env dst hself) fun ((place, ty), self1) hself1 =>
      langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self1 env src hself1) fun ((val, _), _) hself2 =>
        langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_placeStoreLang env place val ty) fun _ => hself2
  | PlaceMention p =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env p hself) fun (_, _) h => h
  | SetDiscriminant dst value =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env dst hself) fun ((place, ty), self1) hself1 => ?_
    cases ty with
    | Enum variants _ _ _ _ =>
      dsimp only; split
      · exact langTreeNoInt2Ptr_throwUb _
      · cases variants.get value with
        | none => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
        | some variant =>
          exact langTreeNoInt2Ptr_bind_any _ _
            (langTreeNoInt2Ptr_encodeDiscriminant inst.T _ (fun _ _ => by prove_ni_env) variant.tagger) fun _ => hself1
    | Int _ | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ | Slice _ | TraitObject _ | PatternedPrim _ _ =>
      exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
  | Validate place fn_entry =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env place hself) fun ((p, ty), self1) hself1 =>
      langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_placeLoadLang env p ty) fun val0 =>
        langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_retagValLang self1 env val0 ty fn_entry hself1) fun (val1, _) hself2 =>
          langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_placeStoreLang env p val1 ty) fun _ => hself2
  | Deinit place =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env place hself) fun ((_, _), self1) hself1 => ?_
    dsimp only; prove_ni_env
  | StorageLive loc =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_mutateCurFrame self (fun _ => True) _ hself
      fun fr hfr => langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_storageLiveLang fr loc) fun fr' hfr' =>
        ⟨trivial, hfr'.symm ▸ hfr⟩) fun (_, _) ⟨_, h⟩ => h
  | StorageDead loc =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_mutateCurFrame self (fun _ => True) _ hself
      fun fr hfr => langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_storageDeadLang fr loc) fun fr' hfr' =>
        ⟨trivial, hfr'.symm ▸ hfr⟩) fun (_, _) ⟨_, h⟩ => h

private theorem langTreeNoInt2Ptr_evalIntrinsicLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (intrinsic : IntrinsicOp)
    (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty)
    (hself : self.framesNoInt2Ptr) (hprog : env.prog.noInt2Ptr = true)
    (hop : intrinsic ≠ .PointerWithExposedProvenance) :
    LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.evalIntrinsicLang env intrinsic arguments ret_ty).run := by
  unfold Thread.evalIntrinsicLang
  cases intrinsic
  case Lock lk =>
    cases lk with
    | Create => dsimp only; prove_ni
    | Acquire => dsimp only; prove_ni
    | Release => dsimp only; prove_ni
  case Spawn =>
    dsimp only; split
    · exact langTreeNoInt2Ptr_throwUb _
    · refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun (fn_ptr, _) => ?_
      refine langTreeNoInt2Ptr_bind _ _
        (langTreeNoInt2Ptr_liftM_resultPanic_of (env.fnFromPtr fn_ptr) (fun _ h => globalEnv_fnFromPtr_mem env fn_ptr h))
        fun func ⟨_, hmem⟩ => ?_
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun (_, data_ptr_ty) => ?_
      cases data_ptr_ty <;> dsimp only
      all_goals try exact langTreeNoInt2Ptr_throwUb _
      cases ret_ty <;> dsimp only
      all_goals try exact langTreeNoInt2Ptr_throwUb _
      refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_createFrameLang env func _ _ _ _
        (prog_noInt2Ptr_mem hprog hmem)) fun init_frame hfr => ?_
      exact langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_triggerConcLang (.spawn init_frame) hfr) fun _ => hself
  case Join => dsimp only; prove_ni
  case GetUnwindPayload => dsimp only; prove_ni
  case PointerWithExposedProvenance => exact absurd rfl hop
  all_goals
    exact langTreeNoInt2Ptr_bind_any _ _
      (langTreeNoInt2Ptr_evalSharedIntrinsicLang env _ arguments ret_ty (by intro h; cases h))
      fun _ => hself

private theorem langTreeNoInt2Ptr_evalArgumentLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (arg : ArgumentExpr) (hself : self.framesNoInt2Ptr) :
    LangTreeNoInt2Ptr (fun p => p.2.framesNoInt2Ptr) (self.evalArgumentLang env arg).run := by
  unfold Thread.evalArgumentLang
  cases arg with
  | ByValue v => exact langTreeNoInt2Ptr_evalValueLang self env v hself
  | InPlace p =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env p hself) fun ((place, ty), _) hself1 =>
      langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_placeLoadLang env place ty) fun _ =>
        langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_prepareForInplacePassingLang env place ty) fun _ => hself1

private theorem langTreeNoInt2Ptr_evalCallLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value inst.Provenance × Ty))
    (caller_ret : Place inst.Provenance × Ty) (next_block unwind_block : Option BbName)
    (hself : self.framesNoInt2Ptr) (hcal : callee.noInt2Ptr = true) :
    LangTreeNoInt2Ptr Thread.framesNoInt2Ptr
      (self.evalCallLang env callee caller_conv arguments caller_ret next_block unwind_block).run := by
  unfold Thread.evalCallLang
  refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_createFrameLang env callee _ caller_conv _ arguments hcal)
    fun frame hfr => ?_
  refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_mutateCurStack self (fun _ => True) _ hself fun st hst => ?_)
    fun (_, _) ⟨_, h⟩ => h
  refine ⟨trivial, fun f hf => ?_⟩
  simp only [SpecList.push, List.mem_append, List.mem_singleton] at hf
  rcases hf with hf | hf
  · exact hst f hf
  · exact hf ▸ hfr

private theorem langTreeNoInt2Ptr_popStack {M : Type} [Memory M]
    (self : Thread M) (hself : self.framesNoInt2Ptr) (msg : String) :
    LangTreeNoInt2Ptr (fun p : StackFrame M × Thread M => True ∧ p.2.framesNoInt2Ptr)
      (self.mutateCurStack (m := LangStepM M) fun stack =>
        match stack.pop with
        | (popped, rest) => do
          let fr ← liftM (popped.unwrapM msg : PanicM (StackFrame M))
          pure (fr, rest)).run := by
  refine langTreeNoInt2Ptr_mutateCurStack self (fun _ => True) _ hself fun st hst => ?_
  unfold SpecList.pop
  cases st.getLast? with
  | none =>
    exact langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_liftM_panic_of (P := fun _ => False) _ (fun _ h => by cases h))
      fun _ h => False.elim h
  | some _ =>
    exact ⟨trivial, fun f hf => hst f ((List.dropLast_prefix st).subset hf)⟩

private theorem langTreeNoInt2Ptr_evalTerminatorLang {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (term : Terminator)
    (hself : self.framesNoInt2Ptr) (hprog : env.prog.noInt2Ptr = true)
    (hterm : term.noInt2Ptr = true) :
    LangTreeNoInt2Ptr Thread.framesNoInt2Ptr (self.evalTerminatorLang env term).run := by
  unfold Thread.evalTerminatorLang
  cases term with
  | Goto blk =>
    exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => thread_jumpToBlock_preserves self blk hself h)
  | Switch val _ _ =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env val hself) fun ((v, _), self1) hself1 => ?_
    cases v with
    | Int _ =>
      dsimp only
      exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => thread_jumpToBlock_preserves self1 _ hself1 h)
    | Bool | Ptr _ | Tuple _ | Union _ | Variant _ _ =>
      exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
  | Unreachable => exact langTreeNoInt2Ptr_throwUb _
  | Call callee caller_conv arguments ret_expr next_block unwind_block =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env ret_expr hself) fun ((ret_place, ret_ty), self1) hself1 => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_prepareForInplacePassingLang env ret_place ret_ty) fun _ => ?_
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self1 env callee hself1) fun ((callee_val, _), self2) hself2 => ?_
    refine langTreeNoInt2Ptr_bind _ _
      (langTreeNoInt2Ptr_liftM_resultPanic_of (env.fnFromPtr callee_val) (fun _ h => globalEnv_fnFromPtr_mem env callee_val h))
      fun callee_fn ⟨_, hmem⟩ => ?_
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_specList_mapStateM_inv Thread.framesNoInt2Ptr
      arguments self2 _ hself2 fun arg th hth => langTreeNoInt2Ptr_evalArgumentLang th env arg hth)
      fun (evalArgs, self3) hself3 => ?_
    exact langTreeNoInt2Ptr_evalCallLang self3 env callee_fn caller_conv evalArgs (ret_place, ret_ty)
      next_block unwind_block hself3 (prog_noInt2Ptr_mem hprog hmem)
  | Return =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_popStack self hself "evalTerminator Return: empty stack")
      fun (frame, self1) ⟨_, hself1⟩ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_typedLoadLang env _ _ _ _) fun _ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_teardownLocalsLang frame) fun _ => ?_
    cases frame.stack_pop_action with
    | BottomOfStack =>
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_triggerConcLang .finishBottomFrame trivial) fun _ => ?_
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => hself1
    | BackToCaller next_block _ _ =>
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun _ => ?_
      refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_typedStoreLang env _ _ _ _ _) fun _ => ?_
      cases next_block with
      | some nb => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => thread_jumpToBlock_preserves self1 nb hself1 h)
      | none => exact langTreeNoInt2Ptr_throwUb _
  | StartUnwind payload ublk =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalValueLang self env payload hself) fun ((pv, pty), self1) hself1 => ?_
    cases pv with
    | Ptr pp =>
      cases pty with
      | Ptr pt =>
        cases pt with
        | Raw mk =>
          cases mk with
          | None =>
            dsimp only
            exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h =>
              thread_jumpToBlock_preserves { self1 with unwind_payloads := SpecList.push self1.unwind_payloads pp.thin_pointer } ublk hself1 h)
          | _ => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
        | _ => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
      | _ => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
    | _ => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => by cases h)
  | StopUnwind blk =>
    dsimp only
    cases (SpecList.pop self.unwind_payloads).1 with
    | none => exact langTreeNoInt2Ptr_throwUb _
    | some _ =>
      dsimp only
      exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h =>
        thread_jumpToBlock_preserves { self with unwind_payloads := (SpecList.pop self.unwind_payloads).2 } blk hself h)
  | ResumeUnwind =>
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_popStack self hself "evalTerminator ResumeUnwind: empty stack")
      fun (frame, self1) ⟨_, hself1⟩ => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_teardownLocalsLang frame) fun _ => ?_
    cases frame.stack_pop_action with
    | BottomOfStack => exact langTreeNoInt2Ptr_throwUb _
    | BackToCaller _ unwind_block _ =>
      cases unwind_block with
      | some ub => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => thread_jumpToBlock_preserves self1 ub hself1 h)
      | none => exact langTreeNoInt2Ptr_throwUb _
  | Intrinsic intrinsic arguments ret_expr next_block =>
    have hop : intrinsic ≠ .PointerWithExposedProvenance := by
      intro h; rw [h] at hterm; cases hterm
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalPlaceLang self env ret_expr hself) fun ((ret_place, ret_ty), self1) hself1 => ?_
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_specList_mapStateM_inv Thread.framesNoInt2Ptr
      arguments self1 _ hself1 fun arg th hth => langTreeNoInt2Ptr_evalValueLang th env arg hth)
      fun (evalArgs, self2) hself2 => ?_
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalIntrinsicLang self2 env intrinsic evalArgs ret_ty hself2 hprog hop)
      fun (val, self3) hself3 => ?_
    refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_placeStoreLang env ret_place val ret_ty) fun _ => ?_
    cases next_block with
    | some nb => exact langTreeNoInt2Ptr_liftM_panic_of _ (fun _ h => thread_jumpToBlock_preserves self3 nb hself3 h)
    | none => exact langTreeNoInt2Ptr_throwUb _

private theorem stepLang_noInt2Ptr {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (hself : self.framesNoInt2Ptr) (hprog : env.prog.noInt2Ptr = true) :
    LangTreeNoInt2Ptr Thread.framesNoInt2Ptr (self.stepLang env).run := by
  unfold Thread.stepLang
  refine langTreeNoInt2Ptr_bind _ _
    (langTreeNoInt2Ptr_liftM_panic_of self.curFrame (fun _ h => thread_curFrame_noInt2Ptr self hself h))
    fun frame hframe => ?_
  refine langTreeNoInt2Ptr_bind _ _
    (langTreeNoInt2Ptr_liftM_panic_of (frame.func.blocks.indexAtM frame.next_block)
      (fun _ h => specMap_indexAtM_mem _ _ h))
    fun block ⟨_, hbb⟩ => ?_
  split
  · exact langTreeNoInt2Ptr_evalTerminatorLang self env block.terminator hself hprog
      (fn_noInt2Ptr_mem hframe hbb)
  · refine langTreeNoInt2Ptr_bind_any _ _ (langTreeNoInt2Ptr_liftM_panic _) fun stmt => ?_
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_evalStatementLang self env stmt hself) fun self1 hself1 => ?_
    refine langTreeNoInt2Ptr_bind _ _ (langTreeNoInt2Ptr_liftM_panic_of
      (P := fun p : PUnit × Thread M => p.2.framesNoInt2Ptr) _ (fun ⟨_, th'⟩ h =>
        thread_mutateCurFrame_panic_preserves self1 _ hself1
          (fun fr hfr _ fr' hf => by cases hf; exact hfr) h))
      fun (_, _) h => h

/-! ### Split-Step Expansion, Handlers, & `Machine.step` Soundness -/

private theorem expandNonAtomic_noInt2Ptr {M α : Type} [inst : Memory M] {P : α → Prop}
    {t : ITree (LangStepSig M) (Except TerminationInfo α)}
    (ht : LangTreeNoInt2Ptr P t) : RaceTreeNoInt2Ptr P (expandNonAtomic t) := by
  induction t with
  | ret res => cases res <;> exact ht
  | vis q k ih =>
    rcases q with (⟨bq | cq⟩ | ⟨mq | caq⟩)
    · cases bq with
      | predict _ _ => exact ht
      | panic _ | write _ _ | pick _ _ _ => intro r; exact ih r (ht r)
    · cases cq with
      | spawn _ => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
      | join _ | lockCreate | lockAcquire _ | lockRelease _ | finishBottomFrame =>
        intro r; exact ih r (ht r)
    · cases mq with
      | store _ _ _ atom =>
        cases atom with
        | None =>
          intro tokOpt
          cases tokOpt with
          | none => exact ih () (ht ())
          | some _ => intro () (); exact ih () (ht ())
        | Atomic => intro r; exact ih r (ht r)
      | storeUnwrap _ _ _ atom =>
        cases atom with
        | None =>
          intro tokOpt
          cases tokOpt with
          | none => exact ih () (ht ())
          | some _ => intro () (); exact ih () (ht ())
        | Atomic => intro r; exact ih r (ht r)
      | load _ _ _ atom =>
        cases atom with
        | None =>
          intro (bs, tokOpt)
          cases tokOpt with
          | none => exact ih bs (ht bs)
          | some _ => intro () (); exact ih bs (ht bs)
        | Atomic => intro r; exact ih r (ht r)
      | allocate _ _ _ | deallocate _ _ _ _ | atomicRmw _ _ _ _ | isDereferenceable _ _
      | dereferenceable _ _ | retagPtr _ _ _ _ _ _ | endCall _ | leakCheck =>
        intro r; exact ih r (ht r)
    · cases caq with
      | expose _ => intro r; exact ih r (ht r)
      | int2ptr _ => exact ht

private def PoolNoInt2Ptr {M : Type} [Memory M] (pool : SchedulerPool M) : Prop :=
  (∀ th ∈ pool.threads, th.framesNoInt2Ptr) ∧ PendingListNoInt2Ptr pool.pending

private theorem wakeJoinersAux_preserves_frames {M : Type} [Memory M]
    (finished : ThreadId) (xs : List (Thread M))
    (hxs : ∀ th ∈ xs, th.framesNoInt2Ptr) :
    ∀ th ∈ wakeJoinersAux finished xs, th.framesNoInt2Ptr := by
  induction xs with
  | nil => intro th hth; cases hth
  | cons t ts ih =>
    intro th hth
    have ht : t.framesNoInt2Ptr := hxs t List.mem_cons_self
    have hts : ∀ t' ∈ ts, t'.framesNoInt2Ptr := fun t' hm => hxs t' (List.mem_cons_of_mem _ hm)
    dsimp only [wakeJoinersAux] at hth
    split at hth <;> simp only [List.mem_cons] at hth
    · rcases hth with rfl | hth
      · exact ht
      · exact ih hts th hth
    · rcases hth with rfl | hth
      · exact ht
      · exact ih hts th hth

private theorem handleMemReq_noPredExcept {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (q : MemReq (BasicProvenance Unit) Unit) :
    NoPredExcept (fun _ => True) (shared.handleMemReq q) := by
  cases q with
  | allocate kind size align =>
    exact noPredExcept_bind (noPredExcept_concurrent_allocate shared.mem kind size align)
      (fun _ _ => noPredExcept_pure trivial)
  | deallocate _ _ _ _ | store _ _ _ _ | load _ _ _ _ | atomicRmw _ _ _ _
  | dereferenceable _ _ | retagPtr _ _ _ _ _ _ | endCall _ | leakCheck =>
    exact noPredExcept_bind (noPredExcept_of_resultPanic _ (fun _ _ => trivial))
      (fun _ _ => noPredExcept_pure trivial)
  | storeUnwrap _ _ _ _ | isDereferenceable _ _ =>
    exact noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial))
      (fun _ _ => noPredExcept_pure trivial)

private def raceMemCastReqNoInt2Ptr {M : Type} [Memory M] : (RaceMemCastSig M).Req → Prop
  | .inr (.int2ptr _) => False
  | _ => True

private def concReqNoInt2Ptr {M : Type} [Memory M] : ConcReq M → Prop
  | .spawn fr => fr.func.noInt2Ptr = true
  | _ => True

private theorem handleRaceMemCastReq_noPredExcept {T : Type} [Target T]
    (shared : SharedMem (BasicMem T)) (q : (RaceMemCastSig (BasicMem T)).Req)
    (hq : raceMemCastReqNoInt2Ptr q) :
    NoPredExcept (fun _ => True) (shared.handleRaceMemCastReq q) := by
  rcases q with (rq | cq)
  · cases rq with
    | beginNaStore _ _ _ | beginNaLoad _ _ _ | endAccess _ =>
      exact noPredExcept_bind (noPredExcept_of_resultPanic _ (fun _ _ => trivial))
        (fun _ _ => noPredExcept_pure trivial)
    | beginNaStoreUnwrap _ _ _ =>
      exact noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial))
        (fun _ _ => noPredExcept_pure trivial)
    | base mq => exact handleMemReq_noPredExcept shared mq
  · cases cq with
    | expose _ => exact noPredExcept_pure trivial
    | int2ptr _ => exact False.elim hq

private theorem handleConcReq_noPredExcept {T : Type} [Target T]
    (pool : SchedulerPool (BasicMem T)) (hpool : PoolNoInt2Ptr pool)
    (q : ConcReq (BasicMem T)) (hq : concReqNoInt2Ptr q) :
    NoPredExcept (fun (_, pool') => PoolNoInt2Ptr pool') (pool.handleConcReq q) := by
  cases q with
  | spawn initFrame =>
    unfold SchedulerPool.handleConcReq; dsimp only
    refine noPredExcept_pure ⟨?_, pendingListNoInt2Ptr_push_none hpool.2⟩
    intro th hth
    simp only [SpecList.push, List.mem_append, List.mem_singleton] at hth
    rcases hth with hth | hth
    · exact hpool.1 th hth
    · rw [hth]; intro fr hfr; cases hfr with | head => exact hq | tail _ h => cases h
  | join target =>
    unfold SchedulerPool.handleConcReq; dsimp only
    cases SpecList.get? pool.threads target with
    | none => exact noPredExcept_throw _
    | some th => dsimp only; cases th.state <;> exact noPredExcept_pure hpool
  | lockCreate =>
    unfold SchedulerPool.handleConcReq; dsimp only
    exact noPredExcept_pure hpool
  | lockAcquire lockId =>
    unfold SchedulerPool.handleConcReq; dsimp only
    cases SpecList.get? pool.locks lockId with
    | none => exact noPredExcept_throw _
    | some lk =>
      cases lk with
      | Unlocked =>
        exact noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial))
          (fun _ _ => noPredExcept_pure hpool)
      | LockedBy _ => exact noPredExcept_pure hpool
  | lockRelease lockId =>
    unfold SchedulerPool.handleConcReq; dsimp only
    cases SpecList.get? pool.locks lockId with
    | none => exact noPredExcept_throw _
    | some lk =>
      cases lk with
      | Unlocked => exact noPredExcept_throw _
      | LockedBy tid =>
        dsimp only; split
        · exact noPredExcept_throwUb_bind _ _
        · split
          · refine noPredExcept_bind (noPredExcept_pickInt _ _) fun acq _ => ?_
            refine noPredExcept_bind (noPredExcept_of_panic
                (P := fun p : PUnit × SpecList (Thread (BasicMem T)) => ∀ th ∈ p.2, th.framesNoInt2Ptr)
                _ (fun ⟨_, ths'⟩ h => panicM_mutateAtM_preserves Thread.framesNoInt2Ptr pool.threads acq _ hpool.1
                  (fun th hth _ th' hf => by cases hf; exact hth) h))
              fun ⟨_, ths'⟩ hths' => ?_
            exact noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial))
              (fun _ _ => noPredExcept_pure ⟨hths', hpool.2⟩)
          · exact noPredExcept_bind (noPredExcept_of_panic _ (fun _ _ => trivial))
              (fun _ _ => noPredExcept_pure hpool)
  | finishBottomFrame =>
    unfold SchedulerPool.handleConcReq; dsimp only
    split
    · exact noPredExcept_throwUb_bind _ _
    · exact noPredExcept_pure ⟨wakeJoinersAux_preserves_frames pool.active_thread pool.threads hpool.1, hpool.2⟩

private theorem stepUntilYield_noPredExcept {T : Type} [Target T]
    (tr : PendingStep (BasicMem T)) (htr : RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr tr)
    (shared : SharedMem (BasicMem T)) (pool : SchedulerPool (BasicMem T))
    (hpool : PoolNoInt2Ptr pool) :
    NoPredExcept (fun p =>
      PoolNoInt2Ptr p.2.2 ∧
      match p.1 with
      | .inl th => th.framesNoInt2Ptr
      | .inr k' => RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr k')
      (ExceptT.mk (stepUntilYield tr shared pool)) := by
  unfold NoPredExcept
  dsimp only [ExceptT.run, ExceptT.mk]
  induction tr generalizing shared pool with
  | ret res =>
    cases res with
    | ok th => exact .ret ⟨hpool, htr⟩
    | error _ => exact .ret trivial
  | vis q k ih =>
    rcases q with (⟨bq | rcq⟩ | rq)
    · cases bq with
      | predict _ _ => exact False.elim htr
      | panic msg => exact .panic msg _
      | write st txt => exact .write st txt _ (ih () (htr ()) shared pool hpool)
      | pick dom distr pred => exact .pick dom distr pred _ (fun x => ih x (htr x) shared pool hpool)
    · cases rcq with
      | yield => exact .ret ⟨hpool, htr ()⟩
      | base cq =>
        have hsu : stepUntilYield (.vis (.inl (.inr (.base cq))) k) shared pool =
            (pool.handleConcReq cq).run >>= fun
              | .ok (resp, pool') => stepUntilYield (k resp) shared pool'
              | .error info => .ret (.error info) := by
          erw [stepUntilYield.eq_def]
          dsimp only
          change ITree.bind (pool.handleConcReq cq).run _ = ITree.bind (pool.handleConcReq cq).run _
          congr 1; funext x; cases x <;> rfl
        erw [hsu]
        have hcq : concReqNoInt2Ptr cq := by
          cases cq with | spawn _ => exact htr.1 | _ => exact trivial
        have hkr : ∀ r, RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr (k r) := by
          cases cq with | spawn _ => exact htr.2 | _ => exact htr
        exact noPredWith_bind (handleConcReq_noPredExcept pool hpool cq hcq) fun
          | .error _ => fun _ => .ret trivial
          | .ok (resp, pool') => fun hpool' => ih resp (hkr resp) shared pool' hpool'
    · have hsu : stepUntilYield (.vis (.inr rq) k) shared pool =
          (shared.handleRaceMemCastReq rq).run >>= fun
            | .ok (resp, shared') => stepUntilYield (k resp) shared' pool
            | .error info => .ret (.error info) := by
        erw [stepUntilYield.eq_def]
        dsimp only
        change ITree.bind (shared.handleRaceMemCastReq rq).run _ = ITree.bind (shared.handleRaceMemCastReq rq).run _
        congr 1; funext x; cases x <;> rfl
      erw [hsu]
      have hrq : raceMemCastReqNoInt2Ptr rq := by
        rcases rq with (_ | caq)
        · exact trivial
        · cases caq with | expose _ => exact trivial | int2ptr _ => exact htr
      have hkr : ∀ r, RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr (k r) := by
        rcases rq with (_ | caq)
        · exact htr
        · cases caq with | expose _ => exact htr | int2ptr _ => exact False.elim htr
      exact noPredWith_bind (handleRaceMemCastReq_noPredExcept shared rq hrq) fun
        | .error _ => fun _ => .ret trivial
        | .ok (resp, shared') => fun _ => ih resp (hkr resp) shared' pool hpool

private theorem noPredExcept_machine_step {T : Type} [Target T]
    (m : Machine (BasicMem T)) (hm : m.framesNoInt2Ptr) :
    NoPredExcept Machine.framesNoInt2Ptr m.step := by
  unfold Machine.step
  split
  · exact noPredExcept_bind (P := fun _ : PUnit => False) (noPredExcept_throw .Deadlock) (fun _ h => False.elim h)
  · refine noPredExcept_bind (noPredExcept_pickInt _ _) fun active _ => ?_
    let self1 : Machine (BasicMem T) := { m with active_thread := active }
    let env := self1.toGlobalEnv
    let shared0 : SharedMem (BasicMem T) := { mem := self1.mem, intptrcast := self1.intptrcast }
    let pool0 := self1.toSchedulerPool
    refine noPredExcept_bind (noPredExcept_specList_indexAtM self1.pending active) fun pendOpt hpend => ?_
    have hfinish : ∀ (outcome : Thread (BasicMem T) ⊕ PendingStep (BasicMem T))
        (pool1 : SchedulerPool (BasicMem T)),
        PoolNoInt2Ptr pool1 →
        (match outcome with
          | .inl th => th.framesNoInt2Ptr
          | .inr k' => RaceTreeNoInt2Ptr Thread.framesNoInt2Ptr k') →
        let pair := match outcome with
          | .inl thread1 =>
            (pool1.threads.set pool1.active_thread.toNat thread1,
             pool1.pending.set pool1.active_thread.toNat none)
          | .inr k' =>
            (pool1.threads,
             pool1.pending.set pool1.active_thread.toNat (some k'))
        (∀ th ∈ pair.1, th.framesNoInt2Ptr) ∧ PendingListNoInt2Ptr pair.2 := by
      intro outcome pool1 hpool1 hout
      cases outcome with
      | inl thread1 =>
        refine ⟨?_, pendingListNoInt2Ptr_set_none hpool1.2⟩
        intro th hth
        rcases List.mem_or_eq_of_mem_set hth with hmem | heq
        · exact hpool1.1 th hmem
        · exact heq ▸ hout
      | inr k' =>
        exact ⟨hpool1.1, pendingListNoInt2Ptr_set_some hpool1.2 hout⟩
    cases pendOpt with
    | some k =>
      refine noPredExcept_bind (noPredExcept_pure (hm.2.2 k hpend)) fun tr htr => ?_
      refine noPredExcept_bind (stepUntilYield_noPredExcept tr htr shared0 pool0 ⟨hm.2.1, hm.2.2⟩)
        fun ⟨outcome, _, pool1⟩ ⟨hpool1, hout⟩ => ?_
      cases outcome with
      | inl thread1 => exact noPredExcept_pure ⟨hm.1, hfinish (.inl thread1) pool1 hpool1 hout⟩
      | inr k' => exact noPredExcept_pure ⟨hm.1, hfinish (.inr k') pool1 hpool1 hout⟩
    | none =>
      refine noPredExcept_bind (noPredExcept_specList_indexAtM self1.threads active) fun thread0 hth0 => ?_
      refine noPredExcept_bind (noPredExcept_pure
        (expandNonAtomic_noInt2Ptr (stepLang_noInt2Ptr thread0 env (hm.2.1 thread0 hth0) hm.1))) fun tr htr => ?_
      refine noPredExcept_bind (stepUntilYield_noPredExcept tr htr shared0 pool0 ⟨hm.2.1, hm.2.2⟩)
        fun ⟨outcome, _, pool1⟩ ⟨hpool1, hout⟩ => ?_
      cases outcome with
      | inl thread1 => exact noPredExcept_pure ⟨hm.1, hfinish (.inl thread1) pool1 hpool1 hout⟩
      | inr k' => exact noPredExcept_pure ⟨hm.1, hfinish (.inr k') pool1 hpool1 hout⟩

/-- Any program with no `PointerWithExposedProvenance` (`prog.noInt2Ptr = true`) satisfies
`NoPredictSteps` for `Machine (BasicMem T)`. -/
theorem machine_noPredictSteps_of_noInt2Ptr {T : Type} [Target T]
    (prog : Program) (hprog : prog.noInt2Ptr = true) :
    NoPredictSteps (fun s => (Machine.step s).run)
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  noPredictSteps_of_invariant Machine.step (Machine.framesNoInt2Ptr (M := BasicMem T))
    (fun s hs => noPredWith_mono (fun | .error _ => fun _ => trivial | .ok _ => id)
      (noPredExcept_machine_step s hs))
    (noPredWith_mono (fun | .error _ => fun _ => trivial | .ok _ => id)
      (noPredExcept_machine_new (T := T) prog hprog))

/-- Any `BasicMem T` program without `PointerWithExposedProvenance` whose ITree satisfies
`SafeSteps` can never panic or terminate with an invalid outcome under `runBasicProgramPure`
for ANY `seed` and ANY `maxSteps`. -/
theorem runBasicProgramPure_no_ub_or_panic_of_safeSteps (T : Type) [Target T]
    (prog : Program) (hprog : prog.noInt2Ptr = true)
    {TermOk : TerminationInfo → Prop}
    (hsafe : SafeSteps (fun s => (Machine.step s).run) TermOk
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    let res := runBasicProgramPure T prog seed maxSteps
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → TermOk info) :=
  runProgramPure_no_ub_or_panic_of_safeSteps (BasicMem T) prog () _
    hsafe (machine_noPredictSteps_of_noInt2Ptr prog hprog) seed maxSteps

/-- Partial-correctness corollary for `BasicMem T`: any `BasicMem T` program without
`PointerWithExposedProvenance` whose ITree satisfies `SafeSteps` satisfies `RunOutcome.Safe`
under `runBasicProgramPure` for ANY `seed` and ANY `maxSteps`. -/
theorem runBasicProgramPure_safe_of_safeSteps (T : Type) [Target T]
    (prog : Program) (hprog : prog.noInt2Ptr = true)
    {TermOk : TerminationInfo → Prop}
    (hsafe : SafeSteps (fun s => (Machine.step s).run) TermOk
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    RunOutcome.Safe TermOk (runBasicProgramPure T prog seed maxSteps).outcome :=
  runProgramPure_safe_of_safeSteps (BasicMem T) prog () _
    hsafe (machine_noPredictSteps_of_noInt2Ptr prog hprog) seed maxSteps

/-- I/O-aware partial-correctness soundness for `runBasicProgramPure`: any `BasicMem T` program
without `PointerWithExposedProvenance` whose ITree satisfies `SafeStepsIO` (starting from `""`, `""`)
never hits a spec panic, and any `.Terminated info` satisfies `TermOk info res.stdout res.stderr`
for ANY `seed` and ANY `maxSteps`. -/
theorem runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO (T : Type) [Target T]
    (prog : Program) (hprog : prog.noInt2Ptr = true)
    {TermOk : TerminationInfo → String → String → Prop}
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    let res := runBasicProgramPure T prog seed maxSteps
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → TermOk info res.stdout res.stderr) :=
  runProgramPure_no_ub_or_panic_io_of_safeStepsIO (BasicMem T) prog () _
    hsafe (machine_noPredictSteps_of_noInt2Ptr prog hprog) seed maxSteps

/-- Partial-correctness `RunResult.SafeIO` corollary for `runBasicProgramPure`. -/
theorem runBasicProgramPure_safeIO_of_safeStepsIO (T : Type) [Target T]
    (prog : Program) (hprog : prog.noInt2Ptr = true)
    {TermOk : TerminationInfo → String → String → Prop}
    (hsafe : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run)
    (seed maxSteps : Nat) :
    (runBasicProgramPure T prog seed maxSteps).SafeIO TermOk :=
  runProgramPure_safeIO_of_safeStepsIO (BasicMem T) prog () _
    hsafe (machine_noPredictSteps_of_noInt2Ptr prog hprog) seed maxSteps

end NoInt2PtrPredict
