import Proofs.MiniRust.RunSoundness
import Proofs.MiniRust.Iris.HelloWorld

/-! # End-to-End Partial-Correctness Execution & I/O Soundness (`Iris-Lean` → `Run.lean`)

Connects the closed `Iris-Lean` WP + adequacy theorems (`helloWorldProg_itree_safe_io`,
`helloWorldProg_itree_safe`, `langWpShowcaseProg_iris_safe_step`,
`heapAndStackShowcaseProg_iris_safe_step`) directly to the pure executable interpreter
`runBasicProgramPure` via `MiniRust.RunSoundness`, with zero manual operational stepping of
`Machine.step`.

For **every** PRNG `seed : Nat` and **every** `maxSteps : Nat`:
- Execution never hits a spec panic (`.SpecPanic`);
- If execution terminates (`.Terminated info`), `Machine.TermOkModLeak info` holds, and for
  `helloWorldProg`, `res.stdout = helloWorldExpectedStdout` and `res.stderr = ""`!
-/

namespace MiniRust.Iris

open Specr MiniRust

section SmokeTests

#guard (let r := runBasicProgramPure X86_64 helloWorldProg 0 100
  r.outcome == .Terminated .MachineStop && r.stdout == helloWorldExpectedStdout && r.stderr == "")

#guard (let r := runBasicProgramPure X86_64 helloWorldProg 42 100
  r.outcome == .Terminated .MachineStop && r.stdout == helloWorldExpectedStdout && r.stderr == "")

#guard (let r := runBasicProgramPure X86_64 helloWorldProg 12345 100
  r.outcome == .Terminated .MachineStop && r.stdout == helloWorldExpectedStdout && r.stderr == "")

end SmokeTests

/-- `helloWorldProg` has no `PointerWithExposedProvenance`. -/
theorem helloWorldProg_noInt2Ptr : helloWorldProg.noInt2Ptr = true := by
  decide

/-- Standard Iris partial-correctness execution soundness for `helloWorldProg`:
for every `seed` and `maxSteps`, execution never panics and any termination satisfies
`Machine.TermOkModLeak`. -/
theorem helloWorldProg_exec_safe (seed maxSteps : Nat) :
    (runBasicProgramPure X86_64 helloWorldProg seed maxSteps).outcome.Safe Machine.TermOkModLeak :=
  runBasicProgramPure_safe_of_safeSteps X86_64 helloWorldProg
    helloWorldProg_noInt2Ptr helloWorldProg_itree_safe seed maxSteps

/-- Explicit non-panic / valid-termination form of `helloWorldProg_exec_safe`. -/
theorem helloWorldProg_exec_no_ub_or_panic (seed maxSteps : Nat) :
    let res := runBasicProgramPure X86_64 helloWorldProg seed maxSteps
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info → Machine.TermOkModLeak info) :=
  runBasicProgramPure_no_ub_or_panic_of_safeSteps X86_64 helloWorldProg
    helloWorldProg_noInt2Ptr helloWorldProg_itree_safe seed maxSteps

/-- End-to-end I/O partial-correctness soundness for `helloWorldProg`: for every `seed` and
`maxSteps`, execution never panics and any termination satisfies `helloWorldTermOk` (exact
`stdout = helloWorldExpectedStdout` and `stderr = ""`). -/
theorem helloWorldProg_exec_safe_io (seed maxSteps : Nat) :
    (runBasicProgramPure X86_64 helloWorldProg seed maxSteps).SafeIO helloWorldTermOk :=
  runBasicProgramPure_safeIO_of_safeStepsIO X86_64 helloWorldProg
    helloWorldProg_noInt2Ptr helloWorldProg_itree_safe_io seed maxSteps

/-- Explicit non-panic and exact stdout/stderr output theorem for `helloWorldProg` via Iris-Lean
WP + I/O adequacy (`helloWorldProg_itree_safe_io`) and `RunSoundness`. -/
theorem helloWorldProg_exec_prints_hello_world (seed maxSteps : Nat) :
    let res := runBasicProgramPure X86_64 helloWorldProg seed maxSteps
    (∀ msg, res.outcome ≠ .SpecPanic msg) ∧
    (∀ info, res.outcome = .Terminated info →
      Machine.TermOkModLeak info ∧
      res.stdout = helloWorldExpectedStdout ∧
      res.stderr = "") :=
  runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 helloWorldProg
    helloWorldProg_noInt2Ptr helloWorldProg_itree_safe_io seed maxSteps

/-- `langWpShowcaseProg` has no `PointerWithExposedProvenance`. -/
theorem langWpShowcaseProg_noInt2Ptr : langWpShowcaseProg.noInt2Ptr = true := by
  decide

/-- Partial-correctness execution soundness for `langWpShowcaseProg` via WP + adequacy. -/
theorem langWpShowcaseProg_exec_safe (seed maxSteps : Nat) :
    (runBasicProgramPure X86_64 langWpShowcaseProg seed maxSteps).outcome.Safe
      Machine.TermOkModLeak :=
  runBasicProgramPure_safe_of_safeSteps X86_64 langWpShowcaseProg
    langWpShowcaseProg_noInt2Ptr langWpShowcaseProg_iris_safe_step seed maxSteps

/-- `heapAndStackShowcaseProg` has no `PointerWithExposedProvenance`. -/
theorem heapAndStackShowcaseProg_noInt2Ptr : heapAndStackShowcaseProg.noInt2Ptr = true := by
  decide

/-- Partial-correctness execution soundness for `heapAndStackShowcaseProg` via adequacy. -/
theorem heapAndStackShowcaseProg_exec_safe (seed maxSteps : Nat) :
    (runBasicProgramPure X86_64 heapAndStackShowcaseProg seed maxSteps).outcome.Safe
      Machine.TermOkModLeak :=
  runBasicProgramPure_safe_of_safeSteps X86_64 heapAndStackShowcaseProg
    heapAndStackShowcaseProg_noInt2Ptr heapAndStackShowcaseProg_iris_safe_step seed maxSteps

end MiniRust.Iris
