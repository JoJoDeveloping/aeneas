import Proofs.LLBC.Adequacy
import Proofs.LLBC.RawStepAdequacy

/-!
# End-to-End Adequacy for Charon-Imported MiniRust Programs (`LLBC.ImportedAdequacy`)

This module provides the final glue connecting verified LLBC function/program proofs
(`Proofs.LLBC.Adequacy`) to elementary, Iris-free 1-step operational safety statements over
`Machine.new (BasicMem T) prog () .Stdout .Stderr` and `Machine.step` (`Proofs.LLBC.RawStepAdequacy`).

## End-to-End Trust Story (`import_llbc` → Verified Raw Machine Safety)

1. **Trusted Computing Base (TCB — Charon, `tcb/`, and `import_llbc` elaboration):**
   * Charon (`charon rustc`) extracts Rust MIR into the `.llbc` JSON artifact.
   * `import_llbc "path.llbc" as foo` (`tcb/LLBC/Import/Meta.lean`) runs at Lean elaboration time
     (trusting the Lean compiler/interpreter, `extern`/`implemented_by` runtime code executed
     during elaboration, and `ToExpr` reflection of the resulting values):
     1. `IO.FS.readFile` reads the `.llbc` JSON artifact from disk.
     2. `Lean.Json.parse` and `MiniRust.LLBC.parseLlbcJson` parse the crate (failing closed
        if `krate.hasErrors = true`).
     3. `MiniRust.LLBC.importLlbcStrict? MiniRust.X86_64` lowers the LLBC crate and verifies
        its fixed layout oracle into `fooRustcBundle` (`fooBundle`).
     4. `MiniRust.Poly.monomorphizeWithWarnings? MiniRust.X86_64` monomorphizes `fooBundle` into
        `fooMonoProg : MiniRust.Program`, checking `Program.checkWf` and `checkBundleOracle`.
   * `import_llbc` defines `fooCrate`, `fooRustcBundle`, `fooBundle`, and `fooMonoProg` directly
     from the elaborator's compiled-code output; it does **not** emit a proof term or `#guard`
     equation for `monomorphize? X86_64 fooBundle = .ok fooMonoProg`. Because `monomorphize?`
     threads `Std.HashMap` (`MonoState.assignedByFun`, hashing via `USize` /
     `System.Platform.numBits`) and `partial` helpers, `monomorphize?` does **not** reduce inside
     the Lean kernel for any bundle containing a function.
   * The MiniRust operational semantics (`Machine.new`, `Machine.step`, `SpecTree`, and
     `ConcurrentMemory (BasicMem T)`) and the LLBC/Poly semantics in `tcb/` are part of the TCB.

2. **Kernel-Checked Proofs (`Proofs/` — `[propext, Classical.choice, Quot.sound]` only):**
   * Everything proved in `Proofs/` over the emitted definitions is checked directly by the Lean
     kernel with zero extra axioms:
     - For **monomorphic** entry points (Section 1): only `fooMonoProg.InitOk X86_64 = true`
       (e.g. `by decide +kernel`) plus the verified LLBC `lfn_spec` / whole-program `threadWP`
       proof are required — no oracle facts and no `monomorphize?` equality hypothesis are needed,
       yielding a **purely kernel-checked** proof over `fooMonoProg`.
     - For **polymorphic** entry points (Section 2): in addition to `InitOk`, they require
       `OracleValid T (traitsStubProgram bundle) bundle` (via `checkBundleOracle_sound`),
       `BundlePolyTysWf` (`pattern_wf` proved by `simp`/explicitly when patterns are present),
       `OracleDeclExactNonLegacy` (`of_no_adt` / `of_zero_traitClauses`), and `OracleNoCycleStubs`
       (by `decide`).
     - Because `hmono : monomorphize? T bundle fuel = .ok prog` does not reduce in the kernel for
       bundles with functions, `llbc_poly_verified_program_*` cannot be instantiated on concrete
       `import_llbc` outputs under the strict `[propext, Classical.choice, Quot.sound]` policy
       (they are intended for abstract/universal-oracle statements). The kernel-only polymorphic
       route for concrete bundles is `LLBC.llbc_poly_main_verify_io_step` (and its raw-trace
       corollaries `LLBC.llbc_poly_main_verified_program_no_ub_panic_abort` and
       `LLBC.llbc_poly_main_verified_program_raw_1step_safety` in Section 2) supplied with a
       hand-proven `MonoBundleSound` / `MonoBundleSoundSpec` witness.
     - Iris-to-`SafeStepsIO` adequacy (`Proofs.LLBC.Adequacy`) and pure `SafeStepsIO`-to-`RawMachineTrace`
       reduction (`Proofs.LLBC.RawStepAdequacy`), composed in this module.

3. **Memory-Model Scope & Partial Correctness:**
   * All theorems target `ConcurrentMemory (BasicMem T)` and prove **partial correctness** (not
     termination). Tree Borrows aliasing checks (`TreeBorrowsMemory`) are out of scope.
   * Spatial safety, temporal safety (use-after-free), validity safety, and SC-DRF data-race
     freedom hold specifically for the `*_no_ub_panic_abort*` theorems — or any `TermOk`-parametric
     theorem whose `TermOk` excludes `.Ub` (since `TermOk := fun _ _ _ => True` trivially admits
     `.Ub` terminations).
-/

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC.IrisExt

private theorem safeStepsIO_to_raw_no_ub_panic_abort (T : Type) [Target T]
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
          TermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              TermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  obtain ⟨angel, hraw⟩ := SafeStepsIO_to_raw_1step_safety T prog TermOk hsafe
  have hbad : ∀ info out err, TermOk info out err →
      (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg) := by
    intro info out err hok
    rcases hTermOk info out err hok with rfl | rfl | rfl <;>
      exact ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩
  refine ⟨angel, fun k res htrace => ?_⟩
  obtain ⟨hnp, hterm, hrun⟩ := hraw k res htrace
  refine ⟨hnp, fun d info out err ht => ?_, fun d m_k out_k err_k hr => ?_⟩
  · obtain ⟨hd, hok⟩ := hterm d info out err ht
    exact ⟨hd, hok, hbad info out err hok⟩
  · obtain ⟨hd, hnext⟩ := hrun d m_k out_k err_k hr
    refine ⟨hd, fun res1 hr1 => ?_⟩
    obtain ⟨hnp1, ht1⟩ := hnext res1 hr1
    refine ⟨hnp1, fun info out' err' ht' => ?_⟩
    have hok' := ht1 info out' err' ht'
    exact ⟨hok', hbad info out' err' hok'⟩

/-! ## Section 1: Monomorphic Raw Machine Adequacy (`prog : MiniRust.Program`) -/

section MonomorphicRawAdequacy

/-- **Open-`GF` No-UB / No-Panic / No-Abort + I/O Adequacy** for an arbitrary monomorphic
`prog : MiniRust.Program` (such as `fooMonoProg` emitted by `import_llbc`). -/
theorem llbc_verified_program_no_ub_panic_abort_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hTermOk : ∀ info out err, TermOk info out err →
      info = .MachineStop ∨ info = .MemoryLeak ∨ info = .Deadlock)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          TermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              TermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  safeStepsIO_to_raw_no_ub_panic_abort T prog TermOk hTermOk
    (llbc_par_verify_io_step_gen (GF := GF) prog hInit TermPost TermOk hTerm hWP)

/-- **Closed-`LLBCGF` No-UB / No-Panic / No-Abort + I/O Adequacy** for an arbitrary
`prog : MiniRust.Program` (such as `fooMonoProg` emitted by `import_llbc`).

Under the hypotheses of `llbc_par_verify_io_step` plus `hTermOk` ensuring `TermOk` rules out
`.Ub`/`.Abort`/`.IllFormed`, there exists an angelic `.predict` resolver such that for every
demonic schedule/allocation resolution and every `k`-step prefix of `Machine.step` starting from
`Machine.new (BasicMem T) prog () .Stdout .Stderr`:
1. Neither `Machine.new` nor any `Machine.step` transition ever hits a Specr spec-panic or stuck
   angelic choice (Rust panics appear as `.Abort`/`.Ub`, which clause 2–3 exclude).
2. Every terminated execution satisfies `TermOk info out err` (including any stdout/stderr
   guarantee) and never terminates with `.Ub`, `.Abort`, or `.IllFormed` (giving spatial,
   temporal, validity, and SC-DRF safety).
3. Every running state after `k` steps has a spec-panic-free next `Machine.step` whose terminations
   likewise satisfy `TermOk` and exclude `.Ub`, `.Abort`, and `.IllFormed`. -/
theorem llbc_verified_program_no_ub_panic_abort {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hTermOk : ∀ info out err, TermOk info out err →
      info = .MachineStop ∨ info = .MemoryLeak ∨ info = .Deadlock)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          TermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              TermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  llbc_verified_program_no_ub_panic_abort_gen (GF := LLBCGF)
    prog hInit TermPost TermOk hTerm hTermOk hWP

/-- `X86_64` specialization of `llbc_verified_program_no_ub_panic_abort`, directly matching
`import_llbc`'s target architecture. -/
theorem llbc_verified_program_no_ub_panic_abort_x86_64
    (prog : Program) (hInit : prog.InitOk X86_64 = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hTermOk : ∀ info out err, TermOk info out err →
      info = .MachineStop ∨ info = .MemoryLeak ∨ info = .Deadlock)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS X86_64 LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          TermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              TermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  llbc_verified_program_no_ub_panic_abort (T := X86_64)
    prog hInit TermPost TermOk hTerm hTermOk hWP

/-- **Open-`GF` Raw 1-Step Trace Safety** for an arbitrary monomorphic `prog : MiniRust.Program`. -/
theorem llbc_verified_program_raw_1step_safety_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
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
  SafeStepsIO_to_raw_1step_safety T prog TermOk
    (llbc_par_verify_io_step_gen (GF := GF) prog hInit TermPost TermOk hTerm hWP)

/-- **Closed-`LLBCGF` Raw 1-Step Trace Safety (`RawMachineTrace` form)** under the exact
hypotheses of `llbc_par_verify_io_step`.

For every finite number of steps `k` and every raw execution trace `RawMachineTrace` starting from
`Machine.new (BasicMem T) prog () .Stdout .Stderr` and taking `Machine.step` transitions (under
every demonic `.pick` choice), the machine never hits a Specr spec-panic (or stuck angelic choice),
every termination satisfies `TermOk`, and every running state at depth `k` has a spec-panic-free,
`TermOk`-respecting next `Machine.step`. Memory safety / data-race freedom hold whenever `TermOk`
excludes `.Ub` (see `llbc_verified_program_no_ub_panic_abort`). -/
theorem llbc_verified_program_raw_1step_safety {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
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
  llbc_verified_program_raw_1step_safety_gen (GF := LLBCGF) prog hInit TermPost TermOk hTerm hWP

/-- `X86_64` specialization of `llbc_verified_program_raw_1step_safety`. -/
theorem llbc_verified_program_raw_1step_safety_x86_64
    (prog : Program) (hInit : prog.InitOk X86_64 = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS X86_64 LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧ TermOk info out err) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) :=
  llbc_verified_program_raw_1step_safety (T := X86_64) prog hInit TermPost TermOk hTerm hWP

/-- **Concrete-Adversary 1-Step Safety** (`runRawMachineWith` form) under the exact hypotheses of
`llbc_par_verify_io_step`: for every `DemonicAdversary` resolving `.pick` choices and every `k`,
executing `runRawMachineWith` never hits a Specr spec-panic and preserves `TermOk` (note:
`.stuckPick` outcomes from an out-of-domain adversary choice are unconstrained; memory safety
holds when `TermOk` excludes `.Ub`). -/
theorem llbc_verified_program_adv_1step_safety {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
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
          (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) :=
  SafeStepsIO_to_adv_1step_safety T prog TermOk
    (llbc_par_verify_io_step prog hInit TermPost TermOk hTerm hWP)

/-- **Total-Adversary 1-Step Safety** (`runRawMachineWith` without `.stuckPick`), adding the
`TreePicksInhabited` reachability hypotheses of `SafeStepsIO_to_total_adv_1step_safety_of_all_angel`. -/
theorem llbc_verified_program_total_adv_1step_safety {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀)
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
  SafeStepsIO_to_total_adv_1step_safety_of_all_angel T prog TermOk
    (llbc_par_verify_io_step prog hInit TermPost TermOk hTerm hWP)
    hinitPicks hstepPicks

end MonomorphicRawAdequacy

/-! ## Section 2: Polymorphic Raw Machine Adequacy (`monomorphize?` & Kernel-Only `MonoBundleSound`) -/

section PolymorphicRawAdequacy

/-- **Polymorphic Raw 1-Step Trace Safety** via `llbc_poly_verify_io_monomorphize?`.

Note on `import_llbc` trust story: `monomorphize?` threads `Std.HashMap` and `partial` helpers, so
`hmono : monomorphize? X86_64 fooBundle 1000 = .ok fooMonoProg` does not reduce in the Lean kernel
(and `import_llbc` does not emit a proof term for it). Thus this theorem is intended for abstract
or universal-oracle statements; for a purely kernel-checked proof over `fooMonoProg`, use the
monomorphic theorems in Section 1 (or `llbc_poly_main_verify_io_step` with a proven
`MonoBundleSound` witness). Memory safety holds when `TermOk` excludes `.Ub`. -/
theorem llbc_poly_verified_program_raw_1step_safety {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (fuel : Nat) (prog : Program)
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle.withFreshClosures prog tbl mainId mainName →
      findFun? bundle.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle.withFreshClosures prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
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
  SafeStepsIO_to_raw_1step_safety T prog TermOk
    (llbc_poly_verify_io_monomorphize? (GF := GF) bundle hids fuel prog hmono hInit
      horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide TermPost TermOk hTerm hVerify)

/-- **Polymorphic No-UB / No-Panic / No-Abort + I/O Adequacy** via `llbc_poly_verify_io_monomorphize?`.

As in `llbc_poly_verified_program_raw_1step_safety`, `hmono` does not reduce in the kernel for
bundles with functions; use `llbc_verified_program_no_ub_panic_abort` for a kernel-only proof
over `fooMonoProg`. -/
theorem llbc_poly_verified_program_no_ub_panic_abort {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (fuel : Nat) (prog : Program)
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hTermOk : ∀ info out err, TermOk info out err →
      info = .MachineStop ∨ info = .MemoryLeak ∨ info = .Deadlock)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle.withFreshClosures prog tbl mainId mainName →
      findFun? bundle.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle.withFreshClosures prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          TermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              TermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  safeStepsIO_to_raw_no_ub_panic_abort T prog TermOk hTermOk
    (llbc_poly_verify_io_monomorphize? (GF := GF) bundle hids fuel prog hmono hInit
      horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide TermPost TermOk hTerm hVerify)

/-- **Polymorphic Concrete-Adversary 1-Step Safety** (`runRawMachineWith` form) via
`llbc_poly_verify_io_monomorphize?`. -/
theorem llbc_poly_verified_program_adv_1step_safety {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF] [LLBCBasePreG GF]
    {T : Type} [Target T]
    (bundle : PolyBundle) (hids : PolyBundle.IdsWf bundle)
    (fuel : Nat) (prog : Program)
    (hmono : monomorphize? T bundle fuel = .ok prog)
    (hInit : prog.InitOk T = true)
    (horacle : OracleValid T (traitsStubProgram bundle) bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle.withFreshClosures)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + bundle.globals.foldl (fun m g => max m g.id) 0 + prog.globals.entries.length < UInt32.size)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hVerify : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle.withFreshClosures →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle.withFreshClosures prog tbl mainId mainName →
      findFun? bundle.withFreshClosures mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle.withFreshClosures prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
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
          (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) :=
  SafeStepsIO_to_adv_1step_safety T prog TermOk
    (llbc_poly_verify_io_monomorphize? (GF := GF) bundle hids fuel prog hmono hInit
      horacle hpolyWf hexact hOracle hfn_lt hvt_lt hglob_lt hwide TermPost TermOk hTerm hVerify)

/-- **Kernel-Only Polymorphic No-UB / No-Panic / No-Abort + I/O Adequacy** via
`llbc_poly_main_verify_io_step` and an explicit `MonoBundleSound` witness (no `hmono` hypothesis,
so concrete polymorphic bundles can be verified strictly under `[propext, Classical.choice, Quot.sound]`).
Memory safety / data-race freedom hold because `hTermOk` excludes `.Ub`/`.Abort`/`.IllFormed`. -/
theorem llbc_poly_main_verified_program_no_ub_panic_abort {T : Type} [Target T]
    (bundle : PolyBundle) (prog : Program)
    (hInit : prog.InitOk T = true)
    (hsound : MonoBundleSound T bundle prog)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hTermOk : ∀ info out err, TermOk info out err →
      info = .MachineStop ∨ info = .MemoryLeak ∨ info = .Deadlock)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle prog tbl mainId mainName →
      findFun? bundle mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec LLBCGF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          TermOk info out err ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              TermOk info out' err' ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  safeStepsIO_to_raw_no_ub_panic_abort T prog TermOk hTermOk
    (llbc_poly_main_verify_io_step bundle prog hInit hsound horacle hpolyWf hexact hOracle
      hwide TermPost TermOk hTerm hWP)

/-- **Kernel-Only Polymorphic Raw 1-Step Trace Safety** via `llbc_poly_main_verify_io_step`
and an explicit `MonoBundleSound` witness. Memory safety holds when `TermOk` excludes `.Ub`. -/
theorem llbc_poly_main_verified_program_raw_1step_safety {T : Type} [Target T]
    (bundle : PolyBundle) (prog : Program)
    (hInit : prog.InitOk T = true)
    (hsound : MonoBundleSound T bundle prog)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hwide : Target.WidePtrWf T)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS T LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (pc : ProgCtx T)
        (tbl : MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle →
      pc.env.prog = prog →
      (hpc_stdout : pc.env.stdout = .Stdout) →
      (hpc_stderr : pc.env.stderr = .Stderr) →
      MonoBundleSoundSpec T bundle prog tbl mainId mainName →
      findFun? bundle mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      FunInstFull T bundle prog tbl pf { tyArgs := [], constArgs := [], traitArgs := [] } mainFn →
      ∃ (mainSpec : LFnSpec LLBCGF),
        ⊢ NaPool γt ⊤ -∗
          listSep (global_init_res T pc.env) prog.globals.entries -∗
          listSep (fn_init_res T pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            NaPool γt ⊤ ∗
            lfn_spec pc TermPost mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) :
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
  SafeStepsIO_to_raw_1step_safety T prog TermOk
    (llbc_poly_main_verify_io_step bundle prog hInit hsound horacle hpolyWf hexact hOracle
      hwide TermPost TermOk hTerm hWP)

end PolymorphicRawAdequacy

/-! ## Section 3: Parametric Instantiation Smoke Examples (`X86_64`)

Closed end-to-end instances over concrete and Charon-imported programs live in
`Proofs/LLBC/Showcases/`. -/

section SmokeExamples

/-- Smoke check: instantiating `llbc_verified_program_no_ub_panic_abort` at `X86_64` for an
abstract `prog : Program` (the shape emitted by `import_llbc` as `fooMonoProg`) with a concrete
expected stdout string and empty stderr. -/
example (prog : Program) (hInit : prog.InitOk X86_64 = true)
    (expectedOut : String)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=>
        ⌜(info = .MachineStop ∨ info = .MemoryLeak) ∧ out = expectedOut ∧ err = ""⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS X86_64 LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = expectedOut ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = expectedOut ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  llbc_verified_program_no_ub_panic_abort prog hInit TermPost
    (fun info out err => (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = expectedOut ∧ err = "")
    hTerm
    (fun _ _ _ h => by rcases h with ⟨rfl | rfl, _⟩ <;> simp)
    hWP

/-- Smoke check: instantiating `llbc_verified_program_raw_1step_safety` at `X86_64` for an
abstract `prog : Program`. -/
example (prog : Program) (hInit : prog.InitOk X86_64 = true)
    (TermPost : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
      [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF], TerminationInfo → IProp LLBCGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS LLBCGF] [OutputGS LLBCGF]
        [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS LLBCGF] [BasicMemGS X86_64 LLBCGF]
        [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
        (γt : LLBCThreadId) (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ NaPool γt ⊤ -∗
        ⌜MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources X86_64 m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧ TermOk info out err) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' → TermOk info out' err')) :=
  llbc_verified_program_raw_1step_safety prog hInit TermPost TermOk hTerm hWP

end SmokeExamples

end LLBC
