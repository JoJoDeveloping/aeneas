import Proofs.MiniRust.Iris.ShowcaseCallsSlices
import Proofs.MiniRust.Iris.ShowcaseEnumUnion
import Proofs.MiniRust.Iris.ShowcaseAtomicLC
import Proofs.MiniRust.Iris.ShowcaseExposedProv

/-!
# Milestone 7B Complete Logic Audit (`CompleteLogicTests`)

Consolidates all five Milestone 7B end-to-end Iris-Lean showcase verifications into two
closed top-level audit theorems:

1. `completeLogicTests_all_safe_io`: Conjunction of all five `SafeStepsIO` adequacy theorems:
   - Showcase 1 (`recCallProg_safe_io`): recursive multi-function `sum_to` via `FnPointer`,
     `BinOp.Rel`, `BinOp.IntWithOverflow`, `PlaceExpr.Field`, and `Terminator.Call`.
   - Showcase 2 (`enumUnionProg_safe_io`): `MaybeUninit<i32>` `.Union` and `Option<i32>` `.Enum`
     (`Downcast`, `GetDiscriminant`, `SetDiscriminant`).
   - Showcase 3 (`sliceOpsProg_safe_io`): stack `[i32; 2]` slice indexing, `ConstructWidePointer`,
     `GetThinPointer`, `GetMetadata`, `ComputeSize`, and `ComputeAlign`.
   - Showcase 4 (`arcDropProg_safe_io`): 2-thread `Arc::drop` using `AtomicFetchAndOp .Sub`,
     custom `extendMiniRustParGF` CMRA, and genuine `£ 1` consumption (`lc_fupd_elim_later`).
   - Showcase 5 (`exposedProvProg_safe_io`): `PointerExposeProvenance` and
     `PointerWithExposedProvenance` round-trip.
2. `completeLogicTests_all_exec_safe`: Conjunction of the four `runBasicProgramPure`
   execution-soundness theorems (`recCallProg_exec_safe`, `enumUnionProg_exec_prints_42`,
   `sliceOpsProg_exec_safe`, `arcDropProg_exec_safe`) for all seeds and step budgets.
-/

open Specr MiniRust

namespace MiniRust.Iris

/-- Consolidated closed `SafeStepsIO` adequacy audit across all five Milestone 7B showcases. -/
theorem completeLogicTests_all_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) recCallTermOk "" ""
      (Machine.new (BasicMem X86_64) recCallProg () .Stdout .Stderr).run ∧
    SafeStepsIO (fun s => (Machine.step s).run) enumUnionTermOk "" ""
      (Machine.new (BasicMem X86_64) enumUnionProg () .Stdout .Stderr).run ∧
    SafeStepsIO (fun s => (Machine.step s).run) sliceOpsTermOk "" ""
      (Machine.new (BasicMem X86_64) sliceOpsProg () .Stdout .Stderr).run ∧
    SafeStepsIO (fun s => (Machine.step s).run) arcTermOk "" ""
      (Machine.new (BasicMem X86_64) arcDropProg () .Stdout .Stderr).run ∧
    SafeStepsIO (fun s => (Machine.step s).run) exposedProvTermOk "" ""
      (Machine.new (BasicMem X86_64) exposedProvProg () .Stdout .Stderr).run :=
  ⟨recCallProg_safe_io, enumUnionProg_safe_io, sliceOpsProg_safe_io,
   arcDropProg_safe_io, exposedProvProg_safe_io⟩

/-- Consolidated `runBasicProgramPure` execution-soundness audit across Showcases 1–4 for
every PRNG `seed` and step bound `maxSteps`. -/
theorem completeLogicTests_all_exec_safe (seed maxSteps : Nat) :
    (let r := runBasicProgramPure X86_64 recCallProg seed maxSteps
     (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
       (∀ info, r.outcome = .Terminated info → recCallTermOk info r.stdout r.stderr) ∧
       ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
         r.stdout = recCallExpectedStdout ∧ r.stderr = "")) ∧
    (let r := runBasicProgramPure X86_64 enumUnionProg seed maxSteps
     (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
       (∀ info, r.outcome = .Terminated info → enumUnionTermOk info r.stdout r.stderr) ∧
       ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
         r.stdout = enumUnionExpectedStdout ∧ r.stderr = "")) ∧
    (let r := runBasicProgramPure X86_64 sliceOpsProg seed maxSteps
     (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
       (∀ info, r.outcome = .Terminated info → sliceOpsTermOk info r.stdout r.stderr) ∧
       ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
         r.stdout = sliceOpsExpectedStdout ∧ r.stderr = "")) ∧
    (let r := runBasicProgramPure X86_64 arcDropProg seed maxSteps
     (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
       (∀ info, r.outcome = .Terminated info → arcTermOk info r.stdout r.stderr) ∧
       ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
         r.stdout = arcExpectedStdout ∧ r.stderr = "")) :=
  ⟨recCallProg_exec_safe seed maxSteps,
   enumUnionProg_exec_prints_42 seed maxSteps,
   sliceOpsProg_exec_safe seed maxSteps,
   arcDropProg_exec_safe seed maxSteps⟩

end MiniRust.Iris
