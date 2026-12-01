import MiniRust.Iris.BasicMemLogic
import MiniRust.Iris.LangWP
import MiniRust.Iris.Adequacy

/-! # Top-Level Closed `Iris-Lean` Program Logic & Adequacy for `MiniRust`

Provides completely closed, parameter-free whole-program adequacy theorems for `BasicMem T`
by instantiating `Adequacy.lean` with `BasicMemLogic.basicMem_handler_sound_lang`, together
with closed adequacy proofs for both `heapAndStackShowcaseProg` and a `LangWP`-driven
stack/store/load/deallocate showcase program `langWpShowcaseProg`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section ClosedProgramAdequacy

/-- Open-functor, parameter-free `Iris-Lean` I/O adequacy into `Machine.step` (lock-free,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_program_adequacy_io_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout "" ∗ output_is .Stderr "") ⊢ |={⊤}=>
        ∃ (G : BasicMemGS T GF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost m₀.toGlobalEnv t₀))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_io_step_gen (hlc := hlc) (GF := GF) prog TermPost TermOk hTerm
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] =>
      raceMem_handler_sound T TermPost)
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] H_conc _ t Φ =>
      iwp_expandNonAtomic T H_conc (TermPost .MemoryLeak) TermPost t Φ)
    hWP

/-- Closed, parameter-free `Iris-Lean` I/O adequacy into `Machine.step` (lock-free). -/
theorem minirust_iris_program_adequacy_io_step {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      TerminationInfo → IProp MiniRustFullGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      iprop(output_is .Stdout "" ∗ output_is .Stderr "") ⊢ |={⊤}=>
        ∃ (G : BasicMemGS T MiniRustFullGF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost m₀.toGlobalEnv t₀))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_program_adequacy_io_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog TermPost TermOk hTerm hWP

/-- Open-functor, parameter-free `Iris-Lean` I/O adequacy into `Machine.step` (lock-enabled,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_program_adequacy_io_locks_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      iprop(output_is .Stdout "" ∗ output_is .Stderr "") ⊢ |={⊤}=>
        ∃ (G : BasicMemGS T GF) (_ : SeqLockGS GF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              seqConc_state_interp m₀.toSchedulerPool ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost m₀.toGlobalEnv t₀))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_io_locks_step_gen (hlc := hlc) (GF := GF) prog TermPost TermOk hTerm
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] =>
      raceMem_handler_sound T TermPost)
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] H_conc _ t Φ =>
      iwp_expandNonAtomic T H_conc (TermPost .MemoryLeak) TermPost t Φ)
    hWP

/-- Closed, parameter-free `Iris-Lean` I/O adequacy into `Machine.step` (lock-enabled). -/
theorem minirust_iris_program_adequacy_io_locks_step {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      TerminationInfo → IProp MiniRustFullGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      iprop(output_is .Stdout "" ∗ output_is .Stderr "") ⊢ |={⊤}=>
        ∃ (G : BasicMemGS T MiniRustFullGF) (_ : SeqLockGS MiniRustFullGF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              seqConc_state_interp m₀.toSchedulerPool ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost m₀.toGlobalEnv t₀))) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_program_adequacy_io_locks_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog TermPost TermOk hTerm hWP

/-- Open-functor, parameter-free `Iris-Lean` adequacy into `Machine.SafeProgramModLeak` (lock-free,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_program_adequacy_modLeak_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (G : BasicMemGS T GF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    Machine.SafeProgramModLeak (BasicMem T) prog () :=
  minirust_iris_adequacy_modLeak_gen (hlc := hlc) (GF := GF) prog
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] =>
      raceMem_handler_sound T TermOkModLeakPost)
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] H_conc _ t Φ =>
      iwp_expandNonAtomic T H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)
    hWP

/-- Closed, parameter-free `Iris-Lean` adequacy into `Machine.SafeProgramModLeak` (lock-free). -/
theorem minirust_iris_program_adequacy_modLeak {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      ⊢@{IProp MiniRustFullGF} |={⊤}=>
        ∃ (G : BasicMemGS T MiniRustFullGF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    Machine.SafeProgramModLeak (BasicMem T) prog () :=
  minirust_iris_program_adequacy_modLeak_gen (hlc := .hasNoLC) (GF := MiniRustFullGF) prog hWP

/-- Open-functor, parameter-free `Iris-Lean` adequacy into `Machine.step` (lock-free,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_program_adequacy_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (G : BasicMemGS T GF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_step_gen (hlc := hlc) (GF := GF) prog
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] =>
      raceMem_handler_sound T TermOkModLeakPost)
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] H_conc _ t Φ =>
      iwp_expandNonAtomic T H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)
    hWP

/-- Closed, parameter-free `Iris-Lean` adequacy into `Machine.step` (lock-free). -/
theorem minirust_iris_program_adequacy_step {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      ⊢@{IProp MiniRustFullGF} |={⊤}=>
        ∃ (G : BasicMemGS T MiniRustFullGF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqNoLockConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_program_adequacy_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF) prog hWP

/-- Open-functor, parameter-free `Iris-Lean` adequacy into `Machine.SafeProgramModLeak` (lock-enabled,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_program_adequacy_locks_modLeak_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (G : BasicMemGS T GF) (_ : SeqLockGS GF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              seqConc_state_interp m₀.toSchedulerPool ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    Machine.SafeProgramModLeak (BasicMem T) prog () :=
  minirust_iris_adequacy_locks_modLeak_gen (hlc := hlc) (GF := GF) prog
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] =>
      raceMem_handler_sound T TermOkModLeakPost)
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] H_conc _ t Φ =>
      iwp_expandNonAtomic T H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)
    hWP

/-- Closed, parameter-free `Iris-Lean` adequacy into `Machine.SafeProgramModLeak` (lock-enabled). -/
theorem minirust_iris_program_adequacy_locks_modLeak {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      ⊢@{IProp MiniRustFullGF} |={⊤}=>
        ∃ (G : BasicMemGS T MiniRustFullGF) (_ : SeqLockGS MiniRustFullGF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              seqConc_state_interp m₀.toSchedulerPool ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    Machine.SafeProgramModLeak (BasicMem T) prog () :=
  minirust_iris_program_adequacy_locks_modLeak_gen (hlc := .hasNoLC) (GF := MiniRustFullGF) prog hWP

/-- Open-functor, parameter-free `Iris-Lean` adequacy into `Machine.step` (lock-enabled,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_program_adequacy_locks_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      ⊢@{IProp GF} |={⊤}=>
        ∃ (G : BasicMemGS T GF) (_ : SeqLockGS GF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              seqConc_state_interp m₀.toSchedulerPool ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_adequacy_locks_step_gen (hlc := hlc) (GF := GF) prog
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] =>
      raceMem_handler_sound T TermOkModLeakPost)
    (fun [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] H_conc _ t Φ =>
      iwp_expandNonAtomic T H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)
    hWP

/-- Closed, parameter-free `Iris-Lean` adequacy into `Machine.step` (lock-enabled). -/
theorem minirust_iris_program_adequacy_locks_step {T : Type} [Target T] (prog : Program)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      ⊢@{IProp MiniRustFullGF} |={⊤}=>
        ∃ (G : BasicMemGS T MiniRustFullGF) (_ : SeqLockGS MiniRustFullGF),
          iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
            (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
            (fun m₀ => iprop(∃ t₀,
              ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
              seqConc_state_interp m₀.toSchedulerPool ∗
              basicMemInterp (G := G) T ⟨m₀.mem, m₀.intptrcast⟩ ∗
              iwp_thread_steps (seqConc_iHandler (BasicMem T))
                (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))
                TermOkModLeakPost m₀.toGlobalEnv t₀))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_program_adequacy_locks_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF) prog hWP

/-- Closed, parameter-free `Iris-Lean` adequacy for `heapAndStackShowcaseProg` (`Machine.SafeProgramModLeak`). -/
theorem heapAndStackShowcaseProg_iris_safe_modLeak :
    Machine.SafeProgramModLeak (BasicMem X86_64) heapAndStackShowcaseProg () :=
  heapAndStackShowcase_safe_modLeak
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF] =>
      raceMem_handler_sound X86_64 TermOkModLeakPost)
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF] H_conc _ t Φ =>
      iwp_expandNonAtomic X86_64 H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)

/-- Closed, parameter-free `Iris-Lean` adequacy for `heapAndStackShowcaseProg` (`Machine.step`). -/
theorem heapAndStackShowcaseProg_iris_safe_step :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem X86_64) heapAndStackShowcaseProg () .Stdout .Stderr).run :=
  heapAndStackShowcase_safe_step
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF] =>
      raceMem_handler_sound X86_64 TermOkModLeakPost)
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF] H_conc _ t Φ =>
      iwp_expandNonAtomic X86_64 H_conc (TermOkModLeakPost .MemoryLeak) TermOkModLeakPost t Φ)

end ClosedProgramAdequacy

section LangWpShowcase

private def lwFnName : FnName := ⟨⟨0⟩⟩
private def lwRetLoc : LocalName := ⟨⟨0⟩⟩
private def lwXLoc : LocalName := ⟨⟨1⟩⟩
private def lwYLoc : LocalName := ⟨⟨2⟩⟩
private def lwBb0 : BbName := ⟨⟨0⟩⟩
private def lwI32Ty : Ty := .Int IntType.I32
private abbrev lwSz4 : Size := Size.fromBytesConst 4
private abbrev lwAl4 : Align := ⟨2⟩

private def lwBb0Block : BasicBlock := {
  statements := [
    .StorageLive lwXLoc,
    .Assign (.Local lwXLoc) (.Constant (.Int 42) lwI32Ty),
    .StorageLive lwYLoc,
    .Assign (.Local lwYLoc) (.Load (.Local lwXLoc)),
    .StorageDead lwXLoc
  ]
  terminator := .Intrinsic .Exit [] (.Local lwRetLoc) (some lwBb0)
  kind := .Regular
}

private def lwMainFn : Function := {
  locals := { entries := [
    (lwRetLoc, unitTy),
    (lwXLoc, lwI32Ty),
    (lwYLoc, lwI32Ty)
  ] }
  args := []
  ret := lwRetLoc
  calling_convention := .C
  blocks := { entries := [(lwBb0, lwBb0Block)] }
  start := lwBb0
  implicit_writes := false
}

/-- State-manipulating showcase program verified directly using `LangWP` statement/load/store/exit rules. -/
def langWpShowcaseProg : Program := {
  functions := { entries := [(lwFnName, lwMainFn)] }
  start := lwFnName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

private theorem lw_except_isOk_unit {e : Except String Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | ok u => cases u; rfl
  | error _ => cases h

private theorem lw_unitTy_wf : unitTy.checkWf X86_64 langWpShowcaseProg = .ok () :=
  lw_except_isOk_unit (by decide)

private theorem lw_i32Ty_wf_check : lwI32Ty.checkWf X86_64 langWpShowcaseProg = .ok () :=
  lw_except_isOk_unit (by decide)

private theorem lw_i32Ty_wf : lwI32Ty.Wf X86_64 langWpShowcaseProg := by
  unfold Ty.Wf; rw [lw_i32Ty_wf_check]; rfl

private theorem lw_i32_beq : (lwI32Ty == lwI32Ty) = true := by
  change Ty.beq lwI32Ty lwI32Ty = true; dsimp only [lwI32Ty]; rw [Ty.beq.eq_1]; rfl

private theorem lw_assign_wf :
    (Statement.checkWf X86_64
      (.Assign (.Local lwXLoc) (.Constant (.Int 42) lwI32Ty))
      lwMainFn langWpShowcaseProg = .ok ()) ∧
    (Statement.checkWf X86_64
      (.Assign (.Local lwYLoc) (.Load (.Local lwXLoc)))
      lwMainFn langWpShowcaseProg = .ok ()) := by
  have hx : lwMainFn.locals.get lwXLoc = some lwI32Ty := rfl
  have hy : lwMainFn.locals.get lwYLoc = some lwI32Ty := rfl
  have hc42 : Constant.checkWf X86_64 (.Int 42) lwI32Ty langWpShowcaseProg = .ok () :=
    lw_except_isOk_unit (by decide)
  have hli32 : (lwI32Ty.layout? X86_64).map (·.isSized) = some true := by decide
  rcases Option.map_eq_some_iff.mp hli32 with ⟨lay, hlay, hsz⟩
  constructor
  · unfold Statement.checkWf; dsimp only
    rw [PlaceExpr.checkWf, ValueExpr.checkWf]
    simp only [hx, lw_i32Ty_wf_check, hc42, lw_i32_beq, hlay, hsz, ensureWfPure,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · unfold Statement.checkWf; dsimp only
    rw [PlaceExpr.checkWf, ValueExpr.checkWf, PlaceExpr.checkWf]
    simp only [hx, hy, lw_i32_beq, hlay, hsz, ensureWfPure,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem lwMainFn_wf : lwMainFn.checkWf X86_64 langWpShowcaseProg = .ok () := by
  refine lw_except_isOk_unit ?_
  have hret_n : SpecSet.tryInsert SpecSet.empty lwRetLoc =
      .ok (SpecSet.empty.insert lwRetLoc) := rfl
  have hblocks : lwMainFn.blocks.values = [lwBb0Block] := rfl
  have hlocals : lwMainFn.locals.values = [unitTy, lwI32Ty, lwI32Ty] := rfl
  unfold Function.checkWf
  rw [hlocals, hblocks]
  simp only [show lwMainFn.args = [] from rfl, show lwMainFn.ret = lwRetLoc from rfl,
    ForIn.forIn, List.forIn'_nil, List.forIn'_cons, lw_unitTy_wf,
    lw_i32Ty_wf_check, hret_n,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  dsimp only [lwBb0Block]
  simp only [List.forIn'_nil, List.forIn'_cons, lw_assign_wf.1, lw_assign_wf.2]
  decide

/-- `langWpShowcaseProg` passes `Program.checkWf X86_64` via `decide` (0 `native_decide`). -/
theorem langWpShowcaseProg_wf : langWpShowcaseProg.checkWf X86_64 = .ok () := by
  refine lw_except_isOk_unit ?_
  unfold Program.checkWf
  rw [show langWpShowcaseProg.functions = { entries := [(lwFnName, lwMainFn)] } from rfl,
    show langWpShowcaseProg.start = lwFnName from rfl,
    show langWpShowcaseProg.vtables = { entries := [] } from rfl,
    show langWpShowcaseProg.globals = { entries := [] } from rfl]
  have hfns : ({ entries := [(lwFnName, lwMainFn)] } : SpecMap FnName Function).values = [lwMainFn] := rfl
  rw [hfns]
  simp only [ForIn.forIn, List.forIn'_nil, List.forIn'_cons, lwMainFn_wf,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  decide

private abbrev LwPtr := ThinPointer (BasicProvenance Unit)

private def mkLwLocs1 (retPtr : LwPtr) : SpecMap LocalName LwPtr :=
  { entries := [(lwRetLoc, retPtr)] }

private def mkLwLocs2 (retPtr p1 : LwPtr) : SpecMap LocalName LwPtr :=
  { entries := [(lwRetLoc, retPtr), (lwXLoc, p1)] }

private def mkLwLocs3 (retPtr p1 p2 : LwPtr) : SpecMap LocalName LwPtr :=
  { entries := [(lwRetLoc, retPtr), (lwXLoc, p1), (lwYLoc, p2)] }

private def mkLwLocs1Y (retPtr p2 : LwPtr) : SpecMap LocalName LwPtr :=
  { entries := [(lwRetLoc, retPtr), (lwYLoc, p2)] }

private def mkLwFrame (stmt : Int) (locals : SpecMap LocalName LwPtr) : StackFrame (BasicMem X86_64) := {
  func := lwMainFn
  locals := locals
  stack_pop_action := .BottomOfStack
  next_block := lwBb0
  next_stmt := stmt
  extra := ()
}

private def mkLwThread (stmt : Int) (locals : SpecMap LocalName LwPtr) : Thread (BasicMem X86_64) := {
  stack := [mkLwFrame stmt locals]
  state := .Enabled
  unwind_payloads := []
}

private def lwPlace (ptr : LwPtr) : Place (BasicProvenance Unit) :=
  { ptr := ptr.widen none, aligned := true }

private def lwXDeadRes {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (_env : GlobalEnv (BasicMem X86_64)) (xId : AllocId) (xPtr : LwPtr) : IProp GF :=
  iprop(⌜xPtr.provenance = some (xId, ()) ∧ lwAl4.isAligned xPtr.addr = true⌝ ∗
    alloc_info (T := X86_64) xId .Stack xPtr.addr lwSz4 lwAl4 ∗
    alloc_alive (T := X86_64) xId .Stack lwSz4 (.own 1))

private def LwInv {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (t : Thread (BasicMem X86_64)) : IProp GF :=
  iprop((∃ retPtr, ⌜t = mkLwThread 0 (mkLwLocs1 retPtr)⌝) ∨
    (∃ retPtr xPtr xId, ⌜t = mkLwThread 1 (mkLwLocs2 retPtr xPtr)⌝ ∗
      lwXDeadRes env xId xPtr ∗
      place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty) ∨
    (∃ retPtr xPtr xId, ⌜t = mkLwThread 2 (mkLwLocs2 retPtr xPtr)⌝ ∗
      lwXDeadRes env xId xPtr ∗
      place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty) ∨
    (∃ retPtr xPtr xId yPtr, ⌜t = mkLwThread 3 (mkLwLocs3 retPtr xPtr yPtr)⌝ ∗
      lwXDeadRes env xId xPtr ∗
      place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ∗
      place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty) ∨
    (∃ retPtr xPtr xId yPtr, ⌜t = mkLwThread 4 (mkLwLocs3 retPtr xPtr yPtr)⌝ ∗
      lwXDeadRes env xId xPtr ∗
      place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty) ∨
    (∃ retPtr yPtr, ⌜t = mkLwThread 5 (mkLwLocs1Y retPtr yPtr)⌝))

private theorem lw_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP
  iapply fupd_mask_intro
  · simp
  iintro Hclose
  imodintro
  imod Hclose
  imodintro
  iexact HP

private theorem lw_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy
  rfl

private theorem lw_i32Ty_wf_any (prog : Program) : lwI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf lwI32Ty Ty.checkWf IntType.checkWf
  rfl

private theorem lw_valValid_42 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int 42) lwI32Ty := by
  iintro _
  unfold val_valid lwI32Ty
  ipureintro
  decide

private theorem lw_iwp_frame_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) (R : IProp GF) :
    R ⊢ iwp_itree H TermPost t (fun x => iprop(Φ x ∗ R)) := by
  iintro HR
  iapply (iwp_itree_frame_r H TermPost t Φ R) $$ HR
  iapply ht
  itrivial

private theorem lw_iwp_step_0
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : LwPtr) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost
        ((mkLwThread 0 (mkLwLocs1 retPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t'))) := by
  iintro Hemp
  dsimp only [mkLwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc TermOkModLeakPost
    (mkLwFrame 0 (mkLwLocs1 retPtr)) .Enabled [] env lwBb0Block (.StorageLive lwXLoc)
    rfl rfl rfl
    (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t')))
    (iprop(emp)) ?_)
  · iintro Hemp'
    ihave Hsl := iwp_evalStatement_storageLive H_conc NoErrPost
      { stack := [mkLwFrame 0 (mkLwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkLwFrame 0 (mkLwLocs1 retPtr))
      lwXLoc lwI32Ty lwSz4 lwAl4 (mkLwLocs1 retPtr) rfl rfl rfl rfl (by decide) $$ Hemp'
    iapply iwp_itree_mono $$ Hsl
    intro th1; iintro ⟨%xId, %xAddr, ⟨%hgt, %hal, %hinb, %hth⟩, #HxInfo, HxFree, HxSlice⟩
    subst hth
    iexists []; iexists (mkLwFrame 0 (mkLwLocs2 retPtr { addr := xAddr, provenance := some (xId, ()) }))
    isplitr; · ipureintro; rfl
    iapply lw_step_fupd_intro
    isplitr; · ipureintro; rfl
    unfold LwInv; iright; ileft
    iexists retPtr; iexists { addr := xAddr, provenance := some (xId, ()) }; iexists xId
    isplitr; · ipureintro; rfl
    isplitl [HxFree]
    · unfold lwXDeadRes
      isplitr; · ipureintro; exact ⟨rfl, hal⟩
      isplitr; · iexact HxInfo
      iexact HxFree
    unfold place_pts_uninit place_pts_raw lwPlace
    iexists (List.replicate lwSz4.bytesNat .Uninit)
    iexists xId; iexists .Stack; iexists xAddr; iexists lwSz4; iexists lwAl4; iexists ⟨0⟩; iexists lwSz4; iexists lwAl4
    isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], rfl, rfl, hal, List.length_replicate⟩
    isplitr; · iexact HxInfo
    iexact HxSlice
  iexact Hemp

private theorem lw_iwp_step_1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr xPtr : LwPtr) (xId : AllocId) :
    lwXDeadRes env xId xPtr ∗ place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost
        ((mkLwThread 1 (mkLwLocs2 retPtr xPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t'))) := by
  iintro ⟨Hdead, HxUninit⟩
  dsimp only [mkLwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc TermOkModLeakPost
    (mkLwFrame 1 (mkLwLocs2 retPtr xPtr)) .Enabled [] env lwBb0Block
    (.Assign (.Local lwXLoc) (.Constant (.Int 42) lwI32Ty)) rfl rfl rfl
    (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t')))
    (iprop(lwXDeadRes env xId xPtr ∗ place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty)) ?_)
  · iapply (iwp_evalStatement_assign H_conc NoErrPost _ env (.Local lwXLoc) (.Constant (.Int 42) lwI32Ty) _
      (iprop(lwXDeadRes env xId xPtr ∗ place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty)) ?_)
    iintro ⟨Hdead', HxU⟩
    ihave HplF := lw_iwp_frame_emp (iwp_evalPlace_local H_conc NoErrPost
      { stack := [mkLwFrame 1 (mkLwLocs2 retPtr xPtr)], state := .Enabled, unwind_payloads := [] }
      env lwXLoc (mkLwFrame 1 (mkLwLocs2 retPtr xPtr)) lwI32Ty xPtr rfl rfl rfl)
      (iprop(lwXDeadRes env xId xPtr ∗ place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty)) $$ [Hdead' HxU]
    · isplitl [Hdead']; · iexact Hdead'
      iexact HxU
    iapply iwp_itree_mono $$ HplF
    intro ((p, ty_dst), th1); iintro ⟨%hp, Hdead'', HxU'⟩
    injection hp with hpt hth1
    injection hpt with hp_eq hty_eq
    subst hp_eq hty_eq hth1
    ihave HvalF := lw_iwp_frame_emp (iwp_evalValue_constant_int H_conc NoErrPost
      { stack := [mkLwFrame 1 (mkLwLocs2 retPtr xPtr)], state := .Enabled, unwind_payloads := [] }
      env 42 lwI32Ty)
      (iprop(lwXDeadRes env xId xPtr ∗ place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty)) $$ [Hdead'' HxU']
    · isplitl [Hdead'']; · iexact Hdead''
      iexact HxU'
    iapply iwp_itree_mono $$ HvalF
    intro ((v, ty_src), th2); iintro ⟨%hv, Hdead''', HxU''⟩
    injection hv with hvt hth2
    injection hvt with hv_eq hty_eq
    subst hv_eq hty_eq hth2
    isplitr; · ipureintro; exact ⟨rfl, lw_widePtrWf, lw_i32Ty_wf_any env.prog⟩
    isplitl [HxU'']; · dsimp only [lwPlace]; iexact HxU''
    isplitr; · iapply lw_valValid_42; itrivial
    iintro HxPts
    iexists []; iexists (mkLwFrame 1 (mkLwLocs2 retPtr xPtr))
    isplitr; · ipureintro; rfl
    iapply lw_step_fupd_intro
    isplitr; · ipureintro; rfl
    unfold LwInv; iright; iright; ileft
    iexists retPtr; iexists xPtr; iexists xId
    isplitr; · ipureintro; rfl
    isplitl [Hdead''']; · iexact Hdead'''
    dsimp only [lwPlace]; iexact HxPts
  · isplitl [Hdead]; · iexact Hdead
    iexact HxUninit

private theorem lw_iwp_step_2
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr xPtr : LwPtr) (xId : AllocId) :
    lwXDeadRes env xId xPtr ∗ place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost
        ((mkLwThread 2 (mkLwLocs2 retPtr xPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t'))) := by
  iintro ⟨Hdead, HxPts⟩
  dsimp only [mkLwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc TermOkModLeakPost
    (mkLwFrame 2 (mkLwLocs2 retPtr xPtr)) .Enabled [] env lwBb0Block
    (.StorageLive lwYLoc) rfl rfl rfl
    (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t')))
    (iprop(lwXDeadRes env xId xPtr ∗ place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty)) ?_)
  · iintro ⟨Hdead', HxPts'⟩
    ihave HslF := lw_iwp_frame_emp (iwp_evalStatement_storageLive_place_pts_uninit H_conc NoErrPost
      { stack := [mkLwFrame 2 (mkLwLocs2 retPtr xPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkLwFrame 2 (mkLwLocs2 retPtr xPtr)) lwYLoc lwI32Ty lwSz4 lwAl4
      (mkLwLocs2 retPtr xPtr) rfl rfl rfl rfl (by decide))
      (iprop(lwXDeadRes env xId xPtr ∗ place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty))
      $$ [Hdead' HxPts']
    · isplitl [Hdead']; · iexact Hdead'
      iexact HxPts'
    iapply iwp_itree_mono $$ HslF
    intro th1; iintro ⟨⟨%yId, %yAddr, ⟨%hgt, %hal, %hinb, %hth⟩, _, HyU⟩, Hdead'', HxPts''⟩
    subst hth
    iexists []; iexists (mkLwFrame 2 (mkLwLocs3 retPtr xPtr { addr := yAddr, provenance := some (yId, ()) }))
    isplitr; · ipureintro; rfl
    iapply lw_step_fupd_intro
    isplitr; · ipureintro; rfl
    unfold LwInv; iright; iright; iright; ileft
    iexists retPtr; iexists xPtr; iexists xId; iexists { addr := yAddr, provenance := some (yId, ()) }
    isplitr; · ipureintro; rfl
    isplitl [Hdead'']; · iexact Hdead''
    isplitl [HxPts'']; · iexact HxPts''
    dsimp only [lwPlace]; iexact HyU
  · isplitl [Hdead]; · iexact Hdead
    iexact HxPts

private theorem lw_iwp_step_3
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr xPtr yPtr : LwPtr) (xId : AllocId) :
    lwXDeadRes env xId xPtr ∗
      place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ∗
      place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost
        ((mkLwThread 3 (mkLwLocs3 retPtr xPtr yPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t'))) := by
  iintro ⟨Hdead, HxPts, HyUninit⟩
  dsimp only [mkLwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc TermOkModLeakPost
    (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)) .Enabled [] env lwBb0Block
    (.Assign (.Local lwYLoc) (.Load (.Local lwXLoc))) rfl rfl rfl
    (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t')))
    (iprop(lwXDeadRes env xId xPtr ∗
      place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ∗
      place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty)) ?_)
  · iapply (iwp_evalStatement_assign H_conc NoErrPost _ env
      (.Local lwYLoc) (.Load (.Local lwXLoc)) _
      (iprop(lwXDeadRes env xId xPtr ∗
        place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ∗
        place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty)) ?_)
    iintro ⟨Hdead', HxP, HyU⟩
    ihave HplF := lw_iwp_frame_emp (iwp_evalPlace_local H_conc NoErrPost
      { stack := [mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled, unwind_payloads := [] }
      env lwYLoc (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)) lwI32Ty yPtr rfl rfl rfl)
      (iprop(lwXDeadRes env xId xPtr ∗
        place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ∗
        place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty)) $$ [Hdead' HxP HyU]
    · isplitl [Hdead']; · iexact Hdead'
      isplitl [HxP]; · iexact HxP
      iexact HyU
    iapply iwp_itree_mono $$ HplF
    intro ((p, ty_dst), th1); iintro ⟨%hp, Hdead'', HxP', HyU'⟩
    injection hp with hpt hth1
    injection hpt with hp_eq hty_eq
    subst hp_eq hty_eq hth1
    have hld : place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ⊢
        iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) NoErrPost
          (({ stack := [mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled,
              unwind_payloads := [] } : Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local lwXLoc))).run
          (fun res => iprop(⌜res = ((Value.Int 42, lwI32Ty),
              ({ stack := [mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled,
                 unwind_payloads := [] } : Thread (BasicMem X86_64)))⌝ ∗
            place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty)) :=
      iwp_evalValue_load_local_noSafePtrs H_conc NoErrPost
        { stack := [mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled, unwind_payloads := [] }
        env (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr)) lwXLoc lwI32Ty xPtr (.own 1) (.Int 42)
        rfl rfl rfl (lw_i32Ty_wf_any env.prog) (by unfold lwI32Ty Ty.hasNoSafePtrs; rfl)
    ihave Hld := hld $$ HxP'
    ihave HldF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) NoErrPost _ _
      (iprop(lwXDeadRes env xId xPtr ∗ place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty))
      $$ [Hdead'' HyU'] Hld
    · isplitl [Hdead'']; · iexact Hdead''
      iexact HyU'
    iapply iwp_itree_mono $$ HldF
    intro ((v, ty_src), th2); iintro ⟨⟨%hv, HxP''⟩, Hdead''', HyU''⟩
    injection hv with hvt hth2
    injection hvt with hv_eq hty_eq
    subst hv_eq hty_eq hth2
    isplitr; · ipureintro; exact ⟨rfl, lw_widePtrWf, lw_i32Ty_wf_any env.prog⟩
    isplitl [HyU'']; · dsimp only [lwPlace]; iexact HyU''
    isplitr; · iapply lw_valValid_42; itrivial
    iintro _
    iexists []; iexists (mkLwFrame 3 (mkLwLocs3 retPtr xPtr yPtr))
    isplitr; · ipureintro; rfl
    iapply lw_step_fupd_intro
    isplitr; · ipureintro; rfl
    unfold LwInv; iright; iright; iright; iright; ileft
    iexists retPtr; iexists xPtr; iexists xId; iexists yPtr
    isplitr; · ipureintro; rfl
    isplitl [Hdead''']; · iexact Hdead'''
    dsimp only [lwPlace]; iexact HxP''
  · isplitl [Hdead]; · iexact Hdead
    isplitl [HxPts]; · iexact HxPts
    iexact HyUninit

private theorem lw_iwp_step_4
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr xPtr yPtr : LwPtr) (xId : AllocId) :
    lwXDeadRes env xId xPtr ∗
      place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost
        ((mkLwThread 4 (mkLwLocs3 retPtr xPtr yPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t'))) := by
  iintro ⟨Hdead, HxPts⟩
  unfold lwXDeadRes place_pts place_pts_raw lwPlace
  icases Hdead with ⟨⟨%hxprov, %hxal⟩, #HxInfo, HxFree⟩
  icases HxPts with ⟨%bs, _, ⟨%id', %kind', %base_addr, %alloc_sz, %alloc_al, %off, %size, %align,
    ⟨_, %hprov, %hoff, %hlay_opt, _, _, %hlen⟩, #HxInfo', HxSlice⟩, _⟩
  dsimp only [ThinPointer.widen] at hprov
  rw [hxprov] at hprov
  injection hprov with hpair
  injection hpair with hid
  subst hid
  ihave %hieq := alloc_info_agree (T := X86_64) xId kind' .Stack base_addr xPtr.addr alloc_sz lwSz4 alloc_al lwAl4 $$ HxInfo' HxInfo
  rcases hieq with ⟨rfl, hba, _, _⟩
  dsimp only [ThinPointer.widen] at hoff
  rw [hba, Int.sub_self] at hoff
  have hoff0 : off = ⟨0⟩ := by cases off; simp [Size.bytes] at hoff; subst hoff; rfl
  subst hoff0
  have hsz4 : size = lwSz4 := by
    have hlo : lwI32Ty.layout? X86_64 = some (.Sized lwSz4 lwAl4) := rfl
    rw [hlo] at hlay_opt; injection hlay_opt with hs; injection hs with hsz _
    exact hsz.symm
  subst hsz4
  dsimp only [mkLwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc TermOkModLeakPost
    (mkLwFrame 4 (mkLwLocs3 retPtr xPtr yPtr)) .Enabled [] env lwBb0Block
    (.StorageDead lwXLoc) rfl rfl rfl
    (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t')))
    (iprop(alloc_info (T := X86_64) xId .Stack xPtr.addr lwSz4 lwAl4 ∗
      alloc_alive (T := X86_64) xId .Stack lwSz4 (.own 1) ∗
      alloc_slice_pts (T := X86_64) xId ⟨0⟩ (.own 1) bs)) ?_)
  · iintro Hres
    ihave Hsd := iwp_evalStatement_storageDead H_conc NoErrPost
      { stack := [mkLwFrame 4 (mkLwLocs3 retPtr xPtr yPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkLwFrame 4 (mkLwLocs3 retPtr xPtr yPtr))
      lwXLoc lwI32Ty lwSz4 lwAl4 xPtr (mkLwLocs1Y retPtr yPtr) xId bs
      rfl rfl rfl rfl hxprov hlen $$ Hres
    iapply iwp_itree_mono $$ Hsd
    intro th1; iintro %hth1; subst hth1
    iexists []; iexists (mkLwFrame 4 (mkLwLocs1Y retPtr yPtr))
    isplitr; · ipureintro; rfl
    iapply lw_step_fupd_intro
    isplitr; · ipureintro; rfl
    unfold LwInv; iright; iright; iright; iright; iright
    iexists retPtr; iexists yPtr; ipureintro; rfl
  · isplitr; · iexact HxInfo
    isplitl [HxFree]; · iexact HxFree
    iexact HxSlice

private theorem lw_iwp_step_5
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr yPtr : LwPtr) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost
        ((mkLwThread 5 (mkLwLocs1Y retPtr yPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t'))) := by
  iintro Hemp
  dsimp only [mkLwThread]
  iapply (iwp_stepLang_terminator_singleton H_conc TermOkModLeakPost
    (mkLwFrame 5 (mkLwLocs1Y retPtr yPtr)) .Enabled [] env lwBb0Block rfl rfl
    (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ LwInv env t')))
    (iprop(emp)) ?_)
  · iintro Hemp'
    dsimp only [lwBb0Block]
    rw [evalTerminatorLang_intrinsic]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost)
    ihave Hpl := iwp_evalPlace_local H_conc NoErrPost
      { stack := [mkLwFrame 5 (mkLwLocs1Y retPtr yPtr)], state := .Enabled, unwind_payloads := [] }
      env lwRetLoc (mkLwFrame 5 (mkLwLocs1Y retPtr yPtr)) unitTy retPtr rfl rfl rfl $$ Hemp'
    iapply iwp_itree_mono $$ Hpl
    intro ((p, ty), th1); iintro %hp
    injection hp with hpt hth1
    injection hpt with hp_eq hty_eq
    subst hp_eq hty_eq hth1
    dsimp only
    have hargs : (SpecList.mapStateM ([] : List ValueExpr) (mkLwThread 5 (mkLwLocs1Y retPtr yPtr))
        (fun arg th => th.evalValueLang env arg) :
        LangStepM (BasicMem X86_64) (SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem X86_64))) =
      Pure.pure ([], mkLwThread 5 (mkLwLocs1Y retPtr yPtr)) := rfl
    erw [hargs, pure_bind]
    dsimp only
    iapply iwp_itree_bind
    iapply (iwp_evalIntrinsic_exit H_conc TermOkModLeakPost (LeakPost := TermOkModLeakPost .MemoryLeak))
    isplit
    · dsimp only [TermOkModLeakPost, TermOkModLeakPred]; ipureintro; trivial
    · dsimp only [TermOkModLeakPost, TermOkModLeakPred]; ipureintro; trivial
  iexact Hemp

private theorem lw_thread_steps
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (t : Thread (BasicMem X86_64)) :
    LwInv env t ⊢
      iwp_thread_steps H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))
        TermOkModLeakPost env t := by
  refine iwp_thread_steps_coind_entails H_conc
    (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost env (LwInv env) ?_ t
  intro th
  dsimp only [Memory.Provenance]
  change _ ⊢ iwp_itree (lang_iHandler X86_64 H_conc (TermOkModLeakPost .MemoryLeak)) _ _ _
  iintro Hinv
  have hUnf : (LwInv (GF := GF) env th ⊢
      iprop((∃ retPtr, ⌜th = mkLwThread 0 (mkLwLocs1 retPtr)⌝) ∨
        (∃ retPtr xPtr xId, ⌜th = mkLwThread 1 (mkLwLocs2 retPtr xPtr)⌝ ∗
          lwXDeadRes env xId xPtr ∗
          place_pts_uninit X86_64 env (lwPlace xPtr) (.own 1) lwI32Ty) ∨
        (∃ retPtr xPtr xId, ⌜th = mkLwThread 2 (mkLwLocs2 retPtr xPtr)⌝ ∗
          lwXDeadRes env xId xPtr ∗
          place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty) ∨
        (∃ retPtr xPtr xId yPtr, ⌜th = mkLwThread 3 (mkLwLocs3 retPtr xPtr yPtr)⌝ ∗
          lwXDeadRes env xId xPtr ∗
          place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty ∗
          place_pts_uninit X86_64 env (lwPlace yPtr) (.own 1) lwI32Ty) ∨
        (∃ retPtr xPtr xId yPtr, ⌜th = mkLwThread 4 (mkLwLocs3 retPtr xPtr yPtr)⌝ ∗
          lwXDeadRes env xId xPtr ∗
          place_pts X86_64 env (lwPlace xPtr) (.own 1) (.Int 42) lwI32Ty) ∨
        (∃ retPtr yPtr, ⌜th = mkLwThread 5 (mkLwLocs1Y retPtr yPtr)⌝))) := .rfl
  icases hUnf $$ Hinv with
    (⟨%retPtr, %ht⟩ | ⟨%retPtr, %xPtr, %xId, %ht, Hdead, HxU⟩ |
     ⟨%retPtr, %xPtr, %xId, %ht, Hdead, HxPts⟩ |
     ⟨%retPtr, %xPtr, %xId, %yPtr, %ht, Hdead, HxPts, HyU⟩ |
     ⟨%retPtr, %xPtr, %xId, %yPtr, %ht, Hdead, HxPts⟩ |
     ⟨%retPtr, %yPtr, %ht⟩)
  all_goals subst ht
  · iapply (lw_iwp_step_0 H_conc env retPtr); itrivial
  · iapply (lw_iwp_step_1 H_conc env retPtr xPtr xId)
    isplitl [Hdead]; · iexact Hdead
    iexact HxU
  · iapply (lw_iwp_step_2 H_conc env retPtr xPtr xId)
    isplitl [Hdead]; · iexact Hdead
    iexact HxPts
  · iapply (lw_iwp_step_3 H_conc env retPtr xPtr yPtr xId)
    isplitl [Hdead]; · iexact Hdead
    isplitl [HxPts]; · iexact HxPts
    iexact HyU
  · iapply (lw_iwp_step_4 H_conc env retPtr xPtr yPtr xId)
    isplitl [Hdead]; · iexact Hdead
    iexact HxPts
  · iapply (lw_iwp_step_5 H_conc env retPtr yPtr); itrivial

private theorem lw_checkAbi_unitTy :
    checkAbiCompatibility unitTy unitTy = Pure.pure true := by
  dsimp only [unitTy]
  unfold checkAbiCompatibility
  simp only [assertM, Option.isNone, ↓reduceIte, pure_bind, checkFieldsAbi]
  rfl

private def lwInitMachine (fnPtr retPtr : LwPtr) (mem2 : ConcurrentMemory (BasicMem X86_64)) :
    Machine (BasicMem X86_64) := {
  prog := langWpShowcaseProg
  mem := mem2
  intptrcast := IntPtrCast.new
  global_ptrs := SpecMap.empty
  fn_ptrs := SpecMap.empty.insertOnly lwFnName fnPtr
  vtable_ptrs := SpecMap.empty
  threads := [mkLwThread 0 (mkLwLocs1 retPtr)]
  pending := [none]
  locks := []
  active_thread := 0
  stdout := .Stdout
  stderr := .Stderr
}

private theorem lw_storageDead_empty_eq (mem1 : ConcurrentMemory (BasicMem X86_64)) :
    (StackFrame.storageDead (mkLwFrame 0 SpecMap.empty) mem1 lwMainFn.ret : ResultPanicM _) =
      Pure.pure (mkLwFrame 0 SpecMap.empty, mem1) := by
  unfold StackFrame.storageDead
  have hty : (liftM (lwMainFn.locals.indexAtM lwMainFn.ret) : ResultPanicM Ty) = Pure.pure unitTy := rfl
  have hlay : (liftM (unitTy.layout X86_64) : ResultPanicM LayoutStrategy) =
      Pure.pure (.Sized Size.ZERO Align.ONE) := rfl
  dsimp only [Memory.T]
  erw [hty, pure_bind, hlay]
  rfl

private theorem machine_new_lw_eq :
    (Machine.new (BasicMem X86_64) langWpShowcaseProg () .Stdout .Stderr).run =
      (((ConcurrentMemory.new () : ConcurrentMemory (BasicMem X86_64)).allocate
          .Function Size.ZERO Align.ONE) >>= fun (fnPtr, mem1) =>
        (mem1.allocate .Stack Size.ZERO Align.ONE) >>= fun (retPtr, mem2) =>
        Pure.pure (lwInitMachine fnPtr retPtr mem2)).run := by
  unfold Machine.new
  dsimp only [Memory.T]
  rw [langWpShowcaseProg_wf]
  dsimp only [langWpShowcaseProg]
  simp only [forIn, List.forIn'_nil, List.forIn'_cons, pure_bind, bind_assoc]
  congr 1; congr 1; funext ⟨fnPtr, mem1⟩
  have hfn : (liftM (SpecMap.indexAtM { entries := [(lwFnName, lwMainFn)] } lwFnName) :
      NdResultM (BasicProvenance Unit) Function) = Pure.pure lwMainFn := rfl
  erw [hfn, pure_bind]
  dsimp only
  unfold Machine.newThread Machine.createFrame GlobalEnv.createFrame StackFrame.storageLive
  have hretTy : (liftM (lwMainFn.locals.indexAtM lwMainFn.ret) :
      NdResultM (BasicProvenance Unit) Ty) = Pure.pure unitTy := rfl
  dsimp only [Memory.new_call, Memory.T]
  simp only [bind_assoc, pure_bind]
  erw [lw_storageDead_empty_eq mem1, pure_bind]
  have hlayN : (liftM (unitTy.layout X86_64) : NdResultM (BasicProvenance Unit) LayoutStrategy) =
      Pure.pure (.Sized Size.ZERO Align.ONE) := rfl
  have hszN : (liftM (LayoutStrategy.expectSize (.Sized Size.ZERO Align.ONE)
      "WF ensures all locals are sized") : NdResultM (BasicProvenance Unit) Size) =
      Pure.pure Size.ZERO := rfl
  have halN : (liftM (LayoutStrategy.expectAlign (.Sized Size.ZERO Align.ONE)
      "WF ensures all locals are sized") : NdResultM (BasicProvenance Unit) Align) =
      Pure.pure Align.ONE := rfl
  erw [hretTy, pure_bind, hlayN, pure_bind, hszN, pure_bind, halN, pure_bind]
  congr 1; funext ⟨retPtr, mem2⟩
  dsimp only [lwMainFn]
  simp only [forIn, List.forIn'_nil, List.zip_nil_left, pure_bind]
  have hcompat : (liftM (checkAbiCompatibility unitTy unitTy) :
      NdResultM (BasicProvenance Unit) Bool) = Pure.pure true := by
    rw [lw_checkAbi_unitTy]; rfl
  erw [hcompat, pure_bind]
  rfl

private theorem lw_init_wp [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] :
    ⊢@{IProp MiniRustFullGF} |={⊤}=>
      ∃ (G : BasicMemGS X86_64 MiniRustFullGF),
        iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
          (Machine.new (BasicMem X86_64) langWpShowcaseProg () .Stdout .Stderr).run
          (fun m₀ => iprop(∃ t₀,
            ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
            basicMemInterp (G := G) X86_64 ⟨m₀.mem, m₀.intptrcast⟩ ∗
            iwp_thread_steps (seqNoLockConc_iHandler (BasicMem X86_64))
              (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))
              TermOkModLeakPost m₀.toGlobalEnv t₀)) := by
  imod (basicMemInterp_init X86_64 (GF := MiniRustFullGF)) with ⟨%G, Hinit⟩
  imodintro
  iexists G
  rw [machine_new_lw_eq]
  iapply iwp_itree_bind
  ihave H1 := iwp_basicMem_allocate_init X86_64
    ⟨ConcurrentMemory.new (), IntPtrCast.new⟩ .Function Size.ZERO Align.ONE
    TermOkModLeakPost (by decide) $$ Hinit
  iapply iwp_itree_mono $$ H1
  intro (fnPtr, mem1); iintro ⟨Hmem1, _⟩
  iapply iwp_itree_bind
  ihave H2 := iwp_basicMem_allocate_init X86_64
    ⟨mem1, IntPtrCast.new⟩ .Stack Size.ZERO Align.ONE
    TermOkModLeakPost (by decide) $$ Hmem1
  iapply iwp_itree_mono $$ H2
  intro (retPtr, mem2); iintro ⟨Hmem2, _⟩
  dsimp only [Pure.pure, ExceptT.pure, ITree.pure, ExceptT.run, ExceptT.mk, iwp_itree]
  imodintro
  iexists (mkLwThread 0 (mkLwLocs1 retPtr))
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  isplitl [Hmem2]; · dsimp only [lwInitMachine]; iexact Hmem2
  iapply lw_thread_steps
  unfold LwInv; ileft; iexists retPtr; ipureintro; rfl

end LangWpShowcase

/-- Closed, parameter-free `Iris-Lean` adequacy for `langWpShowcaseProg` (`Machine.SafeProgramModLeak`). -/
theorem langWpShowcaseProg_iris_safe_modLeak :
    Machine.SafeProgramModLeak (BasicMem X86_64) langWpShowcaseProg () :=
  minirust_iris_program_adequacy_modLeak langWpShowcaseProg
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] => lw_init_wp)

/-- Closed, parameter-free `Iris-Lean` adequacy for `langWpShowcaseProg` (`Machine.step`). -/
theorem langWpShowcaseProg_iris_safe_step :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem X86_64) langWpShowcaseProg () .Stdout .Stderr).run :=
  minirust_iris_program_adequacy_step langWpShowcaseProg
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] => lw_init_wp)

end MiniRust.Iris
