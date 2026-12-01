import MiniRust.Iris.ITreeWP
import MiniRust.Iris.ConcLogic
import MiniRust.Iris.BasicMemHeap
import MiniRust.Iris.StepLemmas

/-! # Closed Whole-Program Iris-Lean Adequacy & State-Manipulating Showcase

Wave 2 adequacy module bridging:
1. `FinitelyBranchingSpecTree` (`StepLemmas.lean`) → `FinitelyBranchingTree` (`ITreeWP.lean`).
2. `MiniRustFullGF` unifying `InvGpreS`, `BasicMemPreG`, and `SeqLockPreG`.
3. Closed whole-program adequacy theorems (`minirust_iris_adequacy_modLeak` and
   `minirust_iris_adequacy_step`, lock-free and lock-enabled) into `Machine.SafeProgramModLeak`
   and `SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak ...`.
4. A well-formed state-manipulating MiniRust program `heapAndStackShowcaseProg` exercising
   stack locals (`StorageLive`/`StorageDead`), heap allocation/store/load/deallocation, and
   clean termination (`Exit`), verified end-to-end via `iwp_thread_steps_coind_entails`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section FiniteBranchingBridge

/-- Convert `FinitelyBranchingSpecTree` (`StepLemmas.lean`) to `FinitelyBranchingTree` (`ITreeWP.lean`). -/
theorem finitelyBranchingTree_of_specTree {Prov R : Type} {t : SpecTree Prov R}
    (h : FinitelyBranchingSpecTree t) : FinitelyBranchingTree t := by
  induction h with
  | ret _ => trivial
  | panic _ _ => trivial
  | write _ _ _ _ ih => exact ih
  | pick _ _ _ _ _ ih => exact fun x => ih x
  | predict _ _ _ hfin _ ih => exact ⟨hfin, fun x => ih x⟩

/-- Convert `SpecTreePostSat` (`StepLemmas.lean`) to `TreePostSat` (`ITreeWP.lean`). -/
theorem treePostSat_of_specTreePostSat {Prov ERes S : Type} {Inv : S → Prop}
    {t : SpecTree Prov (Except ERes S)} (h : SpecTreePostSat Inv t) : TreePostSat Inv t := by
  induction t with
  | ret res => cases res <;> exact h
  | vis q k ih => cases q <;> exact fun r => ih r (h r)

theorem machine_new_basicMem_finitelyBranchingTree {T : Type} [Target T]
    (prog : Program) (stdout stderr : DynWrite) :
    FinitelyBranchingTree (Machine.new (BasicMem T) prog () stdout stderr).run :=
  finitelyBranchingTree_of_specTree (Machine.new_basicMem_finitelyBranching prog () stdout stderr)

theorem machine_new_basicMem_pendingNoPredict {T : Type} [Target T]
    (prog : Program) (stdout stderr : DynWrite) :
    TreePostSat Machine.PendingNoPredict (Machine.new (BasicMem T) prog () stdout stderr).run :=
  treePostSat_of_specTreePostSat (Machine.new_pendingNoPredict prog () stdout stderr)

theorem machine_step_basicMem_finitelyBranchingTree {T : Type} [Target T]
    (m : Machine (BasicMem T)) (hm : m.PendingNoPredict) :
    FinitelyBranchingTree (Machine.step m).run :=
  finitelyBranchingTree_of_specTree (Machine.step_basicMem_finitelyBranching m hm)

theorem machine_step_basicMem_pendingNoPredict {T : Type} [Target T]
    (m : Machine (BasicMem T)) (hm : m.PendingNoPredict) :
    TreePostSat Machine.PendingNoPredict (Machine.step m).run :=
  treePostSat_of_specTreePostSat (Machine.step_basicMem_pendingNoPredict m hm)

end FiniteBranchingBridge

section UnifiedGF

/-- Unified `BundledGFunctors` extending `MiniRustGF` with `SeqLockPreG`, `OutputPreG`, and active-access tickets. -/
noncomputable def MiniRustFullGF : BundledGFunctors := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView ByteKey (Agree (_root_.Iris.DiscreteO ByteVal)) ByteMap)⟩
  | 5 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO InfoVal)) AllocMap)⟩
  | 6 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO FreeVal)) AllocMap)⟩
  | 7 => ⟨constOF (HeapView AllocKey (Agree (_root_.Iris.DiscreteO Unit)) AllocMap)⟩
  | 8 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO LockState)) SeqLockMapF)⟩
  | 9 => ⟨TokenF⟩
  | 10 => ⟨constOF (HeapView DynWrite (Agree (_root_.Iris.DiscreteO String)) OutputMapF)⟩
  | 11 => ⟨constOF (HeapView AccessId (Agree (_root_.Iris.DiscreteO AccessTicket)) TicketMap)⟩
  | _ => ⟨constOF Unit⟩

instance : WsatGpreS MiniRustFullGF where
  inv := { τ := 0, transp := by unfold MiniRustFullGF; rfl }
  enabled := { τ := 1, transp := by unfold MiniRustFullGF; rfl }
  disabled := { τ := 2, transp := by unfold MiniRustFullGF; rfl }

instance : LcGpreS MiniRustFullGF where
  lc_elem := { τ := 3, transp := by unfold MiniRustFullGF; rfl }

instance : InvGpreS MiniRustFullGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance : BasicMemPreG MiniRustFullGF where
  bytesG := { elem := { τ := 4, transp := by unfold MiniRustFullGF; rfl } }
  infoG := { elem := { τ := 5, transp := by unfold MiniRustFullGF; rfl } }
  freeG := { elem := { τ := 6, transp := by unfold MiniRustFullGF; rfl } }
  expG := { elem := { τ := 7, transp := by unfold MiniRustFullGF; rfl } }
  ticketsG := { elem := { τ := 11, transp := by unfold MiniRustFullGF; rfl } }

instance : SeqLockPreG MiniRustFullGF where
  lock_map_pre := { elem := { τ := 8, transp := by unfold MiniRustFullGF; rfl } }
  lock_tok_pre := { elemG := { τ := 9, transp := by unfold MiniRustFullGF; rfl } }

instance : OutputPreG MiniRustFullGF where
  elem := { τ := 10, transp := by unfold MiniRustFullGF; rfl }

end UnifiedGF

section ClosedAdequacy

theorem termOkModLeakPost_sound {GF : BundledGFunctors} (info : TerminationInfo) :
    TermOkModLeakPost (GF := GF) info ⊢ ⌜Machine.TermOkModLeak info⌝ := by
  cases info <;> simp [TermOkModLeakPost, TermOkModLeakPred, Machine.TermOkModLeak]

/-- Open-functor Iris-Lean whole-program I/O adequacy into `Machine.step` (lock-free,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_adequacy_io_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hRaceMemSound : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF],
      StatefulHandlerSound (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermPost)
    (hExpand : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp GF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermPost .MemoryLeak))) TermPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermPost .MemoryLeak))) TermPost (expandNonAtomic t) Φ)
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
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  refine iwp_steps_io_adequacy_inv_gen (hlc := hlc) (GF := GF)
    "" "" TermPost TermOk hTerm
    (fun s => (Machine.step s).run)
    (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
    Machine.PendingNoPredict
    (machine_new_basicMem_finitelyBranchingTree prog .Stdout .Stderr)
    (machine_new_basicMem_pendingNoPredict prog .Stdout .Stderr)
    machine_step_basicMem_finitelyBranchingTree
    machine_step_basicMem_pendingNoPredict
    ?_
  intro Hinv Hout
  letI := Hinv
  letI := Hout
  iintro Hio
  ihave HinitM := hWP $$ Hio
  imod HinitM with ⟨%G, Hinit⟩
  imodintro
  iapply iwp_itree_mono $$ Hinit
  intro m₀
  iintro ⟨%t₀, ⟨%hth₀, %hpend₀, %hst₀, %hact₀⟩, Hmem, Hth⟩
  iapply (seqNoLockConc_step_iwp_bridge m₀.toGlobalEnv (basicMemInterp T)
    (basicMem_iHandler T (TermPost .MemoryLeak))
    (raceMem_iHandler T (TermPost .MemoryLeak)) TermPost
    hRaceMemSound
    (fun t Φ => hExpand (seqNoLockConc_iHandler (BasicMem T)) t Φ)
    m₀ t₀ rfl hth₀ hpend₀ hst₀ hact₀)
  isplitl [Hmem]; iexact Hmem; iexact Hth

/-- Closed Iris-Lean whole-program I/O adequacy into `Machine.step` (lock-free). -/
theorem minirust_iris_adequacy_io_step {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      TerminationInfo → IProp MiniRustFullGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem T)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermPost .MemoryLeak))) TermPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermPost .MemoryLeak))) TermPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_io_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog TermPost TermOk hTerm hRaceMemSound hExpand hWP

/-- Open-functor Iris-Lean whole-program I/O adequacy into `Machine.step` (lock-enabled,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_adequacy_io_locks_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hRaceMemSound : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF],
      StatefulHandlerSound (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermPost)
    (hExpand : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp GF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermPost .MemoryLeak))) TermPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermPost .MemoryLeak))) TermPost (expandNonAtomic t) Φ)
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
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  refine iwp_steps_io_adequacy_inv_gen (hlc := hlc) (GF := GF)
    "" "" TermPost TermOk hTerm
    (fun s => (Machine.step s).run)
    (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
    Machine.PendingNoPredict
    (machine_new_basicMem_finitelyBranchingTree prog .Stdout .Stderr)
    (machine_new_basicMem_pendingNoPredict prog .Stdout .Stderr)
    machine_step_basicMem_finitelyBranchingTree
    machine_step_basicMem_pendingNoPredict
    ?_
  intro Hinv Hout
  letI := Hinv
  letI := Hout
  iintro Hio
  ihave HinitM := hWP $$ Hio
  imod HinitM with ⟨%G, %GL, Hinit⟩
  imodintro
  iapply iwp_itree_mono $$ Hinit
  intro m₀
  iintro ⟨%t₀, ⟨%hth₀, %hpend₀, %hst₀, %hact₀⟩, Hpool, Hmem, Hth⟩
  iapply (seqConc_step_iwp_bridge m₀.toGlobalEnv (basicMemInterp T)
    (basicMem_iHandler T (TermPost .MemoryLeak))
    (raceMem_iHandler T (TermPost .MemoryLeak)) TermPost
    hRaceMemSound
    (fun t Φ => hExpand (seqConc_iHandler (BasicMem T)) t Φ)
    m₀ t₀ rfl hth₀ hpend₀ hst₀ hact₀)
  isplitl [Hpool]; iexact Hpool
  isplitl [Hmem]; iexact Hmem; iexact Hth

/-- Closed Iris-Lean whole-program I/O adequacy into `Machine.step` (lock-enabled). -/
theorem minirust_iris_adequacy_io_locks_step {T : Type} [Target T] (prog : Program)
    (TermPost : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF],
      TerminationInfo → IProp MiniRustFullGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] info out err,
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem T)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermPost .MemoryLeak))) TermPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermPost .MemoryLeak))) TermPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_io_locks_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog TermPost TermOk hTerm hRaceMemSound hExpand hWP

/-- Open-functor Iris-Lean whole-program adequacy into `Machine.step` (lock-free,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_adequacy_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF],
      StatefulHandlerSound (GF := GF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp GF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  SafeStepsIO.toSafeSteps <|
    minirust_iris_adequacy_io_step_gen (hlc := hlc) (GF := GF) prog
      (fun {_} {_} => TermOkModLeakPost)
      (fun info _ _ => Machine.TermOkModLeak info)
      (fun info _ _ => by
        iintro ⟨_, H⟩; imodintro; iapply (termOkModLeakPost_sound info) $$ H)
      hRaceMemSound hExpand
      (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout))

/-- Closed Iris-Lean whole-program adequacy into `Machine.step` (lock-free). -/
theorem minirust_iris_adequacy_step {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (GF := MiniRustFullGF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem T)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog hRaceMemSound hExpand hWP

/-- Open-functor Iris-Lean whole-program adequacy into `Machine.SafeProgramModLeak` (lock-free,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_adequacy_modLeak_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF],
      StatefulHandlerSound (GF := GF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp GF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_step_gen (hlc := hlc) (GF := GF) prog hRaceMemSound hExpand hWP

/-- Closed Iris-Lean whole-program adequacy into `Machine.SafeProgramModLeak` (lock-free). -/
theorem minirust_iris_adequacy_modLeak {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (GF := MiniRustFullGF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem T)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_modLeak_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog hRaceMemSound hExpand hWP

/-- Open-functor Iris-Lean whole-program adequacy into `Machine.step` (lock-enabled,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_adequacy_locks_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF],
      StatefulHandlerSound (GF := GF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp GF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  SafeStepsIO.toSafeSteps <|
    minirust_iris_adequacy_io_locks_step_gen (hlc := hlc) (GF := GF) prog
      (fun {_} {_} => TermOkModLeakPost)
      (fun info _ _ => Machine.TermOkModLeak info)
      (fun info _ _ => by
        iintro ⟨_, H⟩; imodintro; iapply (termOkModLeakPost_sound info) $$ H)
      hRaceMemSound hExpand
      (fun {Hinv} {Hout} => by iintro _; iapply (@hWP Hinv Hout))

/-- Closed Iris-Lean whole-program adequacy into `Machine.step` (lock-enabled). -/
theorem minirust_iris_adequacy_locks_step {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (GF := MiniRustFullGF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem T)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_locks_step_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog hRaceMemSound hExpand hWP

/-- Open-functor Iris-Lean whole-program adequacy into `Machine.SafeProgramModLeak` (lock-enabled,
generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_adequacy_locks_modLeak_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF] [SeqLockPreG GF]
    {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF],
      StatefulHandlerSound (GF := GF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
      [OutputGS GF] (H_conc : iHandler (ConcSig (BasicMem T)) GF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp GF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_locks_step_gen (hlc := hlc) (GF := GF) prog hRaceMemSound hExpand hWP

/-- Closed Iris-Lean whole-program adequacy into `Machine.SafeProgramModLeak` (lock-enabled). -/
theorem minirust_iris_adequacy_locks_modLeak {T : Type} [Target T] (prog : Program)
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (GF := MiniRustFullGF) (basicMemInterp T) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS T MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem T)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem T)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler T (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ)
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
  minirust_iris_adequacy_locks_modLeak_gen (hlc := .hasNoLC) (GF := MiniRustFullGF)
    prog hRaceMemSound hExpand hWP

end ClosedAdequacy

section HeapAndStackShowcase

private def showcaseFnName : FnName := ⟨⟨0⟩⟩
private def showcaseRetLoc : LocalName := ⟨⟨0⟩⟩
private def showcasePtrLoc : LocalName := ⟨⟨1⟩⟩
private def showcaseValLoc : LocalName := ⟨⟨2⟩⟩
private def showcaseBb0 : BbName := ⟨⟨0⟩⟩
private def showcaseBb1 : BbName := ⟨⟨1⟩⟩
private def showcaseBb2 : BbName := ⟨⟨2⟩⟩

private def rawPtrTy : Ty := .Ptr (.Raw .None)
private def i32Ty : Ty := .Int IntType.I32
private def usizeTy64 : Ty := .Int (IntType.usizeTy X86_64)

private def showcaseBb0Block : BasicBlock := {
  statements := [.StorageLive showcasePtrLoc, .StorageLive showcaseValLoc]
  terminator := .Intrinsic .Allocate
    [.Constant (.Int 4) usizeTy64, .Constant (.Int 4) usizeTy64]
    (.Local showcasePtrLoc) (some showcaseBb1)
  kind := .Regular
}

private def showcaseBb1Block : BasicBlock := {
  statements := [
    .Assign (.Deref (.Load (.Local showcasePtrLoc)) i32Ty) (.Constant (.Int 42) i32Ty),
    .Assign (.Local showcaseValLoc) (.Load (.Deref (.Load (.Local showcasePtrLoc)) i32Ty))
  ]
  terminator := .Intrinsic .Deallocate
    [.Load (.Local showcasePtrLoc), .Constant (.Int 4) usizeTy64, .Constant (.Int 4) usizeTy64]
    (.Local showcaseRetLoc) (some showcaseBb2)
  kind := .Regular
}

private def showcaseBb2Block : BasicBlock := {
  statements := [.StorageDead showcaseValLoc, .StorageDead showcasePtrLoc]
  terminator := .Intrinsic .Exit [] (.Local showcaseRetLoc) (some showcaseBb2)
  kind := .Regular
}

private def showcaseMainFn : Function := {
  locals := { entries := [
    (showcaseRetLoc, unitTy),
    (showcasePtrLoc, rawPtrTy),
    (showcaseValLoc, i32Ty)
  ] }
  args := []
  ret := showcaseRetLoc
  calling_convention := .C
  blocks := { entries := [
    (showcaseBb0, showcaseBb0Block),
    (showcaseBb1, showcaseBb1Block),
    (showcaseBb2, showcaseBb2Block)
  ] }
  start := showcaseBb0
  implicit_writes := false
}

/-- State-manipulating showcase MiniRust program exercising stack locals (`StorageLive`/`StorageDead`),
heap allocation (`Intrinsic.Allocate`), heap write & read via raw pointer deref (`Assign`/`Deref`/`Load`),
heap deallocation (`Intrinsic.Deallocate`), and clean termination (`Intrinsic.Exit`). -/
def heapAndStackShowcaseProg : Program := {
  functions := { entries := [(showcaseFnName, showcaseMainFn)] }
  start := showcaseFnName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

private theorem except_isOk_unit {e : Except String Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | ok u => cases u; rfl
  | error _ => cases h

private theorem showcase_unitTy_wf : unitTy.checkWf X86_64 heapAndStackShowcaseProg = .ok () :=
  except_isOk_unit (by decide)

private theorem showcase_rawPtrTy_wf : rawPtrTy.checkWf X86_64 heapAndStackShowcaseProg = .ok () :=
  except_isOk_unit (by decide)

private theorem showcase_i32Ty_wf : i32Ty.checkWf X86_64 heapAndStackShowcaseProg = .ok () :=
  except_isOk_unit (by decide)

private theorem showcase_usizeTy_wf : usizeTy64.checkWf X86_64 heapAndStackShowcaseProg = .ok () :=
  except_isOk_unit (by decide)

private theorem showcase_i32_beq : (i32Ty == i32Ty) = true := by
  change Ty.beq i32Ty i32Ty = true; dsimp only [i32Ty]; rw [Ty.beq.eq_1]; rfl

private theorem showcase_deref_wf :
    PlaceExpr.checkWf X86_64 showcaseMainFn.locals heapAndStackShowcaseProg
      (.Deref (.Load (.Local showcasePtrLoc)) i32Ty) = .ok i32Ty := by
  have hptr : showcaseMainFn.locals.get showcasePtrLoc = some rawPtrTy := rfl
  rw [PlaceExpr.checkWf, ValueExpr.checkWf, PlaceExpr.checkWf]
  simp only [hptr, showcase_i32Ty_wf, ensureWfPure,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

private theorem showcase_bb1_wf :
    (Statement.checkWf X86_64
      (.Assign (.Deref (.Load (.Local showcasePtrLoc)) i32Ty) (.Constant (.Int 42) i32Ty))
      showcaseMainFn heapAndStackShowcaseProg = .ok ()) ∧
    (Statement.checkWf X86_64
      (.Assign (.Local showcaseValLoc) (.Load (.Deref (.Load (.Local showcasePtrLoc)) i32Ty)))
      showcaseMainFn heapAndStackShowcaseProg = .ok ()) := by
  have hval : showcaseMainFn.locals.get showcaseValLoc = some i32Ty := rfl
  have hc42 : Constant.checkWf X86_64 (.Int 42) i32Ty heapAndStackShowcaseProg = .ok () :=
    except_isOk_unit (by decide)
  have hli32 : (i32Ty.layout? X86_64).map (·.isSized) = some true := by decide
  rcases Option.map_eq_some_iff.mp hli32 with ⟨lay, hlay, hsz⟩
  constructor
  · unfold Statement.checkWf; dsimp only
    rw [showcase_deref_wf, ValueExpr.checkWf]
    simp only [showcase_i32Ty_wf, hc42, showcase_i32_beq, hlay, hsz, ensureWfPure,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · unfold Statement.checkWf; dsimp only
    rw [PlaceExpr.checkWf]
    rw [ValueExpr.checkWf]
    rw [showcase_deref_wf]
    simp only [hval, showcase_i32_beq, hlay, hsz, ensureWfPure,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem showcaseMainFn_wf :
    showcaseMainFn.checkWf X86_64 heapAndStackShowcaseProg = .ok () := by
  refine except_isOk_unit ?_
  have hret_n : SpecSet.tryInsert SpecSet.empty showcaseRetLoc =
      .ok (SpecSet.empty.insert showcaseRetLoc) := rfl
  have hblocks :
      showcaseMainFn.blocks.values = [showcaseBb0Block, showcaseBb1Block, showcaseBb2Block] := rfl
  have hlocals :
      showcaseMainFn.locals.values = [unitTy, rawPtrTy, i32Ty] := rfl
  unfold Function.checkWf
  rw [hlocals, hblocks]
  simp only [show showcaseMainFn.args = [] from rfl, show showcaseMainFn.ret = showcaseRetLoc from rfl,
    ForIn.forIn, List.forIn'_nil, List.forIn'_cons, showcase_unitTy_wf, showcase_rawPtrTy_wf,
    showcase_i32Ty_wf, hret_n,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  dsimp only [showcaseBb0Block, showcaseBb1Block, showcaseBb2Block]
  simp only [List.forIn'_nil, List.forIn'_cons, showcase_bb1_wf.1, showcase_bb1_wf.2]
  decide

/-- `heapAndStackShowcaseProg` passes `Program.checkWf X86_64` via `decide` (0 `native_decide`). -/
theorem heapAndStackShowcaseProg_wf : heapAndStackShowcaseProg.checkWf X86_64 = .ok () := by
  refine except_isOk_unit ?_
  unfold Program.checkWf
  rw [show heapAndStackShowcaseProg.functions = { entries := [(showcaseFnName, showcaseMainFn)] } from rfl,
    show heapAndStackShowcaseProg.start = showcaseFnName from rfl,
    show heapAndStackShowcaseProg.vtables = { entries := [] } from rfl,
    show heapAndStackShowcaseProg.globals = { entries := [] } from rfl]
  simp only [ForIn.forIn, List.forIn'_nil, List.forIn'_cons, List.map, SpecMap.values,
    SpecMap.get, showcaseMainFn_wf, Bind.bind, Except.bind, Pure.pure, Except.pure, ensureWfPure]
  decide

section ShowcaseHelpers

private theorem iwp_triggerMem_showcase {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (H_mem : iHandler (MemCastSig (BasicMem X86_64)) GF)
    (q : MemReq (BasicProvenance Unit) Unit)
    (Φ : MemResp (BasicProvenance Unit) Unit q → IProp GF) :
    H_mem.handle (.inl q) Φ ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum H_mem)
        TermOkModLeakPost (triggerMem (M := BasicMem X86_64) q).run Φ := by
  rw [show (triggerMem (M := BasicMem X86_64) q).run =
    ITree.vis (Sum.inr (Sum.inl q)) (fun r => ITree.ret (.ok r)) from rfl]
  dsimp only [iwp_itree, iHandler.sum]
  exact (iHandler.mono_ext H_mem (Sum.inl q) (Φ := Φ) (Ψ := fun r => iprop(|={⊤}=> Φ r))
    (fun _ => fupd_intro)).trans fupd_intro

private theorem align_one_aligned (addr : Int) : Align.ONE.isAligned addr = true := by
  simp [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat]
  exact Int.emod_one addr

private theorem allocId_beq_eq :
    (@instBEqOfDecidableEq AllocId inferInstance) = instBEqAllocId := by
  change ({ beq := _ } : BEq AllocId) = { beq := _ }
  congr 1
  funext ⟨ia⟩ ⟨ib⟩
  change decide (({ id := ia } : AllocId) = { id := ib }) = (ia == ib)
  by_cases h : ia = ib
  · subst h; simp
  · have hne : ({ id := ia } : AllocId) ≠ { id := ib } := fun heq => by cases heq; exact h rfl
    simp [hne, h]

private theorem basicProv_beq_eq :
    @instBEqOfDecidableEq (Memory.Provenance (BasicMem X86_64)) (@Memory.provDecEq (BasicMem X86_64) _) =
      (@instBEqProd AllocId Unit (@instBEqOfDecidableEq AllocId inferInstance)
        (@instBEqOfDecidableEq Unit inferInstance)) := by
  have hfn :
      (@instBEqOfDecidableEq (Memory.Provenance (BasicMem X86_64)) (@Memory.provDecEq (BasicMem X86_64) _)).beq =
      (@instBEqProd AllocId Unit (@instBEqOfDecidableEq AllocId inferInstance)
        (@instBEqOfDecidableEq Unit inferInstance)).beq := by
    funext ⟨⟨ia⟩, ua⟩ ⟨⟨ib⟩, ub⟩
    cases ua; cases ub
    simp [BEq.beq]
    by_cases h : ia = ib
    · subst h; simp
    · simp [h]; intro heq; cases heq; exact h rfl
  cases hL : (@instBEqOfDecidableEq (Memory.Provenance (BasicMem X86_64)) (@Memory.provDecEq (BasicMem X86_64) _))
  cases hR : (@instBEqProd AllocId Unit (@instBEqOfDecidableEq AllocId inferInstance)
    (@instBEqOfDecidableEq Unit inferInstance))
  rw [hL, hR] at hfn
  cases hfn
  rfl

private theorem encode_rawPtr_ret (ptr : ThinPointer (BasicProvenance Unit))
    (hin : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      rawPtrTy.encode X86_64 (.Ptr (ptr.widen none)) = .ret bs ∧
      bs.length = 8 ∧
      OptionT.run (rawPtrTy.decode X86_64 bs) = .ret (some (.Ptr (ptr.widen none))) := by
  have hwide : (IntType.usizeTy X86_64).align X86_64 = .ret (Target.ptrAlign X86_64) := rfl
  have hwf : rawPtrTy.Wf X86_64 heapAndStackShowcaseProg := by decide
  have hv : ValueValid X86_64 heapAndStackShowcaseProg (.Ptr (ptr.widen none)) rawPtrTy := by
    unfold ValueValid
    exact ⟨hin, trivial, trivial⟩
  obtain ⟨bs, hbs⟩ :=
    ty_encode_exists_full hwide heapAndStackShowcaseProg rawPtrTy (.Ptr (ptr.widen none)) hwf hv
  have hlay : rawPtrTy.layout? X86_64 =
      some (.Sized (Size.fromBytesConst 8) (Target.ptrAlign X86_64)) := by decide
  have hlen := Ty.encode_length (T := X86_64) heapAndStackShowcaseProg rawPtrTy
    (.Ptr (ptr.widen none)) bs (Size.fromBytesConst 8) (Target.ptrAlign X86_64)
    hwf hlay ((runPanic_eq_ok_iff _ _).mpr hbs)
  have hdec := Ty.decode_encode_roundtrip_ret (T := X86_64) (Prov := BasicProvenance Unit)
    heapAndStackShowcaseProg rawPtrTy (.Ptr (ptr.widen none)) bs hwf hv
    ((runPanic_eq_ok_iff _ _).mpr hbs)
  exact ⟨bs, hbs, hlen, hdec⟩

private theorem encode_i32_42 :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      i32Ty.encode X86_64 (.Int 42) = .ret bs ∧
      bs.length = 4 ∧
      OptionT.run (i32Ty.decode X86_64 bs) = .ret (some (.Int 42)) := by
  have hwide : (IntType.usizeTy X86_64).align X86_64 = .ret (Target.ptrAlign X86_64) := rfl
  have hwf : i32Ty.Wf X86_64 heapAndStackShowcaseProg := by decide
  have hv : ValueValid X86_64 heapAndStackShowcaseProg
      (.Int 42 : Value (BasicProvenance Unit)) i32Ty := by
    unfold ValueValid
    change IntType.I32.canRepresent 42 = true
    decide
  obtain ⟨bs, hbs⟩ :=
    ty_encode_exists_full hwide heapAndStackShowcaseProg i32Ty (.Int 42) hwf hv
  have hlay : i32Ty.layout? X86_64 =
      some (.Sized (Size.fromBytesConst 4) ⟨2⟩) := by decide
  have hlen := Ty.encode_length (T := X86_64) heapAndStackShowcaseProg i32Ty
    (.Int 42) bs (Size.fromBytesConst 4) ⟨2⟩
    hwf hlay ((runPanic_eq_ok_iff _ _).mpr hbs)
  have hdec := Ty.decode_encode_roundtrip_ret (T := X86_64) (Prov := BasicProvenance Unit)
    heapAndStackShowcaseProg i32Ty (.Int 42) bs hwf hv
    ((runPanic_eq_ok_iff _ _).mpr hbs)
  exact ⟨bs, hbs, hlen, hdec⟩

private theorem iwp_typedStore_unit_showcase
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF] {LeakPost : IProp GF}
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (ptr : ThinPointer (BasicProvenance Unit))
    (Φ : Unit → IProp GF) :
    Φ () ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 LeakPost))
        TermOkModLeakPost (env.typedStoreLang ptr unitValue unitTy Align.ONE .None).run Φ := by
  iintro Hφ
  unfold GlobalEnv.typedStoreLang
  have hchk : (liftM (ResultPanicM.isOk (env.checkValue unitValue unitTy)) :
      LangStepM (BasicMem X86_64) Bool) = Pure.pure true := by
    unfold GlobalEnv.checkValue GlobalEnv.checkTupleFields ResultPanicM.isOk unitTy unitValue
    simp [ensureElseUb, SpecList.len]
    rfl
  have henc : (liftM (unitTy.encode X86_64 unitValue) :
      LangStepM (BasicMem X86_64) (SpecList (AbstractByte (BasicProvenance Unit)))) = Pure.pure [] := by
    unfold unitTy unitValue Ty.encode Ty.encodeTupleFields
    rfl
  have hp : (liftM (Pure.pure () : PanicM Unit) : LangStepM (BasicMem X86_64) Unit) = Pure.pure () := rfl
  rw [hchk, pure_bind]
  dsimp only [assertM, Memory.T]
  simp only [↓reduceIte, hp, pure_bind]
  rw [henc, pure_bind]
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 LeakPost) (.store ptr [] Align.ONE .None) Φ)
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr; · ipureintro; exact align_one_aligned ptr.addr
  ileft; isplitr; · ipureintro; rfl
  iexact Hφ

private theorem iwp_typedStore_rawPtr_showcase
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF] {LeakPost : IProp GF}
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (dstPtr valPtr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (baseAddr : Address) (allocSz : Size) (allocAl : Align)
    (oldBs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hin : SpecInt.inBounds valPtr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hdst : dstPtr.provenance = some (id, ()) ∧ dstPtr.addr = baseAddr)
    (hold : oldBs.length = 8)
    (Φ : Unit → IProp GF) :
    alloc_info (T := X86_64) id kind baseAddr allocSz allocAl ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) oldBs ∗
      (∀ bs, ⌜bs.length = 8 ∧ OptionT.run (rawPtrTy.decode X86_64 bs) =
          .ret (some (.Ptr (valPtr.widen none)))⌝ -∗
        alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) bs -∗ Φ ()) ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 LeakPost))
        TermOkModLeakPost
        (env.typedStoreLang dstPtr (.Ptr (valPtr.widen none)) rawPtrTy Align.ONE .None).run Φ := by
  iintro ⟨#Hinfo, Hsl, Hk⟩
  obtain ⟨bs, hbs, hlen, hdec⟩ := encode_rawPtr_ret valPtr hin
  unfold GlobalEnv.typedStoreLang
  have hchk : (liftM (ResultPanicM.isOk (env.checkValue (.Ptr (valPtr.widen none)) rawPtrTy)) :
      LangStepM (BasicMem X86_64) Bool) = Pure.pure true := by
    unfold GlobalEnv.checkValue GlobalEnv.checkPtr GlobalEnv.checkPtrMetadata
      ResultPanicM.isOk rawPtrTy ThinPointer.widen
    dsimp only [Memory.T]
    simp [ensureElseUb, PtrType.metaKind, PtrType.safePointee, hin]
    rfl
  have henc : (liftM (rawPtrTy.encode X86_64 (.Ptr (valPtr.widen none))) :
      LangStepM (BasicMem X86_64) (SpecList (AbstractByte (BasicProvenance Unit)))) = Pure.pure bs := by
    rw [hbs]; rfl
  have hp : (liftM (Pure.pure () : PanicM Unit) : LangStepM (BasicMem X86_64) Unit) = Pure.pure () := rfl
  rw [hchk, pure_bind]
  dsimp only [assertM, Memory.T]
  simp only [↓reduceIte, hp, pure_bind]
  rw [henc, pure_bind]
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 LeakPost) (.store dstPtr bs Align.ONE .None) Φ)
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr; · ipureintro; exact align_one_aligned dstPtr.addr
  iright; isplitr; · ipureintro; intro he; rw [he] at hlen; cases hlen
  iexists id; iexists kind; iexists baseAddr; iexists allocSz; iexists allocAl; iexists ⟨0⟩; iexists oldBs
  isplitr; · ipureintro; exact ⟨hdst.1, by simp [hdst.2, Size.bytes], by rw [hold, hlen]⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  have hret : bs.length = 8 ∧ OptionT.run (rawPtrTy.decode X86_64 bs) =
      .ret (some (.Ptr (valPtr.widen none))) :=
    ⟨hlen, hdec⟩
  iapply Hk $$ %bs %hret Hsl'

private theorem iwp_typedStore_42_showcase
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF] {LeakPost : IProp GF}
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (dstPtr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (baseAddr : Address) (allocSz : Size) (allocAl : Align)
    (oldBs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hdst : dstPtr.provenance = some (id, ()) ∧ dstPtr.addr = baseAddr)
    (hold : oldBs.length = 4)
    (Φ : Unit → IProp GF) :
    alloc_info (T := X86_64) id kind baseAddr allocSz allocAl ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) oldBs ∗
      (∀ bs, ⌜bs.length = 4 ∧ OptionT.run (i32Ty.decode X86_64 bs) =
          .ret (some (.Int 42))⌝ -∗
        alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) bs -∗ Φ ()) ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 LeakPost))
        TermOkModLeakPost
        (env.typedStoreLang dstPtr (.Int 42) i32Ty Align.ONE .None).run Φ := by
  iintro ⟨#Hinfo, Hsl, Hk⟩
  obtain ⟨bs, hbs, hlen, hdec⟩ := encode_i32_42
  unfold GlobalEnv.typedStoreLang
  have hchk : (liftM (ResultPanicM.isOk (env.checkValue (.Int 42) i32Ty)) :
      LangStepM (BasicMem X86_64) Bool) = Pure.pure true := by
    unfold GlobalEnv.checkValue ResultPanicM.isOk i32Ty
    have hrep : IntType.I32.canRepresent 42 = true := by decide
    simp [ensureElseUb, hrep]
    rfl
  have henc : (liftM (i32Ty.encode X86_64 (.Int 42)) :
      LangStepM (BasicMem X86_64) (SpecList (AbstractByte (BasicProvenance Unit)))) = Pure.pure bs := by
    rw [hbs]; rfl
  have hp : (liftM (Pure.pure () : PanicM Unit) : LangStepM (BasicMem X86_64) Unit) = Pure.pure () := rfl
  rw [hchk, pure_bind]
  dsimp only [assertM, Memory.T]
  simp only [↓reduceIte, hp, pure_bind]
  rw [henc, pure_bind]
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 LeakPost) (.store dstPtr bs Align.ONE .None) Φ)
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
  isplitr; · ipureintro; exact align_one_aligned dstPtr.addr
  iright; isplitr; · ipureintro; intro he; rw [he] at hlen; cases hlen
  iexists id; iexists kind; iexists baseAddr; iexists allocSz; iexists allocAl; iexists ⟨0⟩; iexists oldBs
  isplitr; · ipureintro; exact ⟨hdst.1, by simp [hdst.2, Size.bytes], by rw [hold, hlen]⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  have hret : bs.length = 4 ∧ OptionT.run (i32Ty.decode X86_64 bs) =
      .ret (some (.Int 42)) := ⟨hlen, hdec⟩
  iapply Hk $$ %bs %hret Hsl'

private theorem typedLoadLang_load_bind {M : Type} [inst : Memory M]
    (env : GlobalEnv M) (ptr : ThinPointer inst.Provenance) (ty : Ty) (sz : Size) (al : Align)
    (bs : SpecList (AbstractByte inst.Provenance)) (v : Value inst.Provenance)
    (hlay : ty.layout inst.T = .ret (.Sized sz al))
    (hdec : OptionT.run (ty.decode inst.T bs) = .ret (some v))
    (hchk : env.checkValue v ty = Pure.pure ())
    (hderef : env.checkValueDerefLang v ty = Pure.pure ()) :
    ∃ k : SpecList (AbstractByte inst.Provenance) → LangStepM M (Value inst.Provenance),
      env.typedLoadLang ptr ty Align.ONE .None =
        (triggerMem (.load ptr sz Align.ONE .None) >>= k) ∧
      k bs = Pure.pure v := by
  refine ⟨fun bytes => (do
    match ← liftM (OptionT.run (ty.decode inst.T bytes)) with
    | some val => do
      liftM (env.checkValue val ty)
      env.checkValueDerefLang val ty
      return val
    | none => throwUb s!"load at type {reprStr ty} but the data in memory violates the language invariant"),
    ?_, ?_⟩
  · unfold GlobalEnv.typedLoadLang
    have h1 : (liftM (ty.layout inst.T) : LangStepM M LayoutStrategy) = Pure.pure (.Sized sz al) := by
      rw [hlay]; rfl
    have h2 : (liftM ((LayoutStrategy.Sized sz al).expectSize "the callers ensure `ty` is sized") :
        LangStepM M Size) = Pure.pure sz := rfl
    rw [h1, pure_bind, h2, pure_bind]
    rfl
  · dsimp only
    have hl : (liftM (OptionT.run (ty.decode inst.T bs)) :
        LangStepM M (Option (Value inst.Provenance))) = Pure.pure (some v) := by
      rw [hdec]; rfl
    rw [hl, pure_bind]
    dsimp only
    have hchk' : (liftM (env.checkValue v ty) : LangStepM M Unit) = Pure.pure () := by
      rw [hchk]; rfl
    rw [hchk', pure_bind, hderef, pure_bind]

private theorem iwp_typedLoad_showcase
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF] {LeakPost : IProp GF}
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (ty : Ty) (sz : Size) (al : Align)
    (srcPtr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (kind : AllocationKind) (baseAddr : Address) (allocSz : Size) (allocAl : Align)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (v : Value (BasicProvenance Unit))
    (hlay : ty.layout X86_64 = .ret (.Sized sz al))
    (hnz : sz.isZero = false)
    (hsrc : srcPtr.provenance = some (id, ()) ∧ srcPtr.addr = baseAddr)
    (hlen : bs.length = sz.bytesNat)
    (hdec : OptionT.run (ty.decode X86_64 bs) = .ret (some v))
    (hchk : env.checkValue v ty = Pure.pure ())
    (hderef : env.checkValueDerefLang v ty = Pure.pure ())
    (Φ : Value (BasicProvenance Unit) → IProp GF) :
    alloc_info (T := X86_64) id kind baseAddr allocSz allocAl ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) bs ∗
      (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) bs -∗ Φ v) ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 LeakPost))
        TermOkModLeakPost (env.typedLoadLang srcPtr ty Align.ONE .None).run Φ := by
  have hdec' : OptionT.run (@Ty.decode (Memory.T (BasicMem X86_64))
      (@Memory.targetInst (BasicMem X86_64) _) (Memory.Provenance (BasicMem X86_64))
      (@instBEqOfDecidableEq (Memory.Provenance (BasicMem X86_64)) (@Memory.provDecEq (BasicMem X86_64) _))
      ty bs) = .ret (some v) := by
    dsimp only [Memory.T, Memory.Provenance]
    have hT : @Memory.targetInst (BasicMem X86_64) _ = instTargetX86_64 := rfl
    rw [hT, basicProv_beq_eq, allocId_beq_eq]
    exact hdec
  obtain ⟨k, hload_eq, hk⟩ := typedLoadLang_load_bind (M := BasicMem X86_64)
    env srcPtr ty sz al bs v hlay hdec' hchk hderef
  iintro ⟨#Hinfo, Hsl, Hk⟩
  rw [hload_eq]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 LeakPost) (.load srcPtr sz Align.ONE .None))
  dsimp only [basicMem_iHandler, basicMem_handle, basicMem_load_spec]
  isplitr; · ipureintro; exact align_one_aligned srcPtr.addr
  iright; isplitr; · ipureintro; exact hnz
  iexists id; iexists kind; iexists baseAddr; iexists allocSz; iexists allocAl
  iexists ⟨0⟩; iexists (.own 1); iexists bs
  isplitr; · ipureintro; exact ⟨hsrc.1, by simp [hsrc.2, Size.bytes], hlen⟩
  isplitr; · iexact Hinfo
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl'
  rw [hk]
  rw [show (ExceptT.run (Pure.pure v : LangStepM (BasicMem X86_64) (Value (BasicProvenance Unit)))) =
    ITree.ret (.ok v) from rfl]
  dsimp only [iwp_itree]
  imodintro
  iapply Hk $$ Hsl'

end ShowcaseHelpers

section ShowcaseProof

private abbrev ShowcasePtr := ThinPointer (BasicProvenance Unit)

private def mkLocs1 (retPtr : ShowcasePtr) : SpecMap LocalName ShowcasePtr :=
  { entries := [(showcaseRetLoc, retPtr)] }

private def mkLocs2 (retPtr ptrPtr : ShowcasePtr) : SpecMap LocalName ShowcasePtr :=
  { entries := [(showcaseRetLoc, retPtr), (showcasePtrLoc, ptrPtr)] }

private def mkLocs3 (retPtr ptrPtr valPtr : ShowcasePtr) : SpecMap LocalName ShowcasePtr :=
  { entries := [(showcaseRetLoc, retPtr), (showcasePtrLoc, ptrPtr), (showcaseValLoc, valPtr)] }

private def mkShowcaseThread (bb : BbName) (stmt : Int)
    (locals : SpecMap LocalName ShowcasePtr) : Thread (BasicMem X86_64) := {
  stack := [{
    func := showcaseMainFn
    locals := locals
    stack_pop_action := .BottomOfStack
    next_block := bb
    next_stmt := stmt
    extra := ()
  }]
  state := .Enabled
  unwind_payloads := []
}

private abbrev showcaseSz4 : Size := Size.fromBytesConst 4
private abbrev showcaseSz8 : Size := Size.fromBytesConst 8
private abbrev showcaseAl4 : Align := ⟨2⟩
private abbrev showcaseAl8 : Align := ⟨3⟩

private def showcaseFramePtrTok {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (ptrId : AllocId) (ptrPtr : ShowcasePtr) (bs : SpecList (AbstractByte (BasicProvenance Unit))) :
    IProp GF :=
  iprop(⌜ptrPtr.provenance = some (ptrId, ())⌝ ∗
    alloc_info (T := X86_64) ptrId .Stack ptrPtr.addr showcaseSz8 showcaseAl8 ∗
    alloc_alive (T := X86_64) ptrId .Stack showcaseSz8 (.own 1) ∗
    alloc_slice_pts (T := X86_64) ptrId ⟨0⟩ (.own 1) bs)

private def showcaseValTok {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (valId : AllocId) (valPtr : ShowcasePtr) (bs : SpecList (AbstractByte (BasicProvenance Unit))) :
    IProp GF :=
  iprop(⌜valPtr.provenance = some (valId, ())⌝ ∗
    alloc_info (T := X86_64) valId .Stack valPtr.addr showcaseSz4 showcaseAl4 ∗
    alloc_alive (T := X86_64) valId .Stack showcaseSz4 (.own 1) ∗
    alloc_slice_pts (T := X86_64) valId ⟨0⟩ (.own 1) bs)

private def showcaseHeapTok {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (heapId : AllocId) (heapPtr : ShowcasePtr) (bs : SpecList (AbstractByte (BasicProvenance Unit))) :
    IProp GF :=
  iprop(⌜heapPtr.provenance = some (heapId, ()) ∧ showcaseAl4.isAligned heapPtr.addr = true ∧
      SpecInt.inBounds heapPtr.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    alloc_info (T := X86_64) heapId .Heap heapPtr.addr showcaseSz4 showcaseAl4 ∗
    alloc_alive (T := X86_64) heapId .Heap showcaseSz4 (.own 1) ∗
    alloc_slice_pts (T := X86_64) heapId ⟨0⟩ (.own 1) bs)

private def ShowcaseInv {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (t : Thread (BasicMem X86_64)) : IProp GF :=
  iprop((∃ retPtr, ⌜t = mkShowcaseThread showcaseBb0 0 (mkLocs1 retPtr)⌝) ∨
    (∃ retPtr ptrPtr ptrId, ⌜t = mkShowcaseThread showcaseBb0 1 (mkLocs2 retPtr ptrPtr)⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr (List.replicate 8 .Uninit)) ∨
    (∃ retPtr ptrPtr ptrId valPtr valId,
      ⌜t = mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr (List.replicate 8 .Uninit) ∗
      showcaseValTok valId valPtr (List.replicate 4 .Uninit)) ∨
    (∃ retPtr ptrPtr ptrId bsPtr heapPtr heapId valPtr valId,
      ⌜t = mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr) ∧
        bsPtr.length = 8 ∧
        OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none)))⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr (List.replicate 4 .Uninit) ∗
      showcaseHeapTok heapId heapPtr (List.replicate 4 .Uninit)) ∨
    (∃ retPtr ptrPtr ptrId bsPtr heapPtr heapId bs42 valPtr valId,
      ⌜t = mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr) ∧
        bsPtr.length = 8 ∧
        OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none))) ∧
        bs42.length = 4 ∧
        OptionT.run (i32Ty.decode X86_64 bs42) = .ret (some (.Int 42))⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr (List.replicate 4 .Uninit) ∗
      showcaseHeapTok heapId heapPtr bs42) ∨
    (∃ retPtr ptrPtr ptrId bsPtr heapPtr heapId bs42 valPtr valId valBs,
      ⌜t = mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr) ∧
        bsPtr.length = 8 ∧
        OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none))) ∧
        bs42.length = 4 ∧
        valBs.length = 4⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr valBs ∗
      showcaseHeapTok heapId heapPtr bs42) ∨
    (∃ retPtr ptrPtr ptrId bsPtr valPtr valId valBs,
      ⌜t = mkShowcaseThread showcaseBb2 0 (mkLocs3 retPtr ptrPtr valPtr) ∧
        bsPtr.length = 8 ∧ valBs.length = 4⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr valBs) ∨
    (∃ retPtr ptrPtr ptrId bsPtr,
      ⌜t = mkShowcaseThread showcaseBb2 1 (mkLocs2 retPtr ptrPtr) ∧ bsPtr.length = 8⌝ ∗
      showcaseFramePtrTok ptrId ptrPtr bsPtr) ∨
    (∃ retPtr, ⌜t = mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr)⌝))

private theorem inBounds_unsigned_add4 (addr : Int) (hpos : addr > 0)
    (hadd : SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have h1 := (canRepresent_iff_bounds (IntType.usizeTy X86_64) (addr + 4)).mp hadd
  refine (canRepresent_iff_bounds (IntType.usizeTy X86_64) addr).mpr ⟨h1.1, ?_⟩
  simp [intTypeBounds, IntType.usizeTy] at h1 ⊢
  omega

private theorem showcase_lift_mutate_nextStmt (fr : StackFrame (BasicMem X86_64)) :
    (do
      let x ← liftM ((Thread.mk [fr] .Enabled ([] : SpecList ShowcasePtr)).mutateCurFrame
        (m := PanicM) fun fr' => Pure.pure ((), { fr' with next_stmt := fr'.next_stmt + 1 }))
      Pure.pure x.snd : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))) =
      Pure.pure (Thread.mk [{ fr with next_stmt := fr.next_stmt + 1 }] .Enabled []) := by
  rw [Thread.mutateCurFrame_singleton_panic]; rfl

private theorem showcase_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    P ⊢@{IProp GF} |={⊤}=> |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP
  imodintro
  iapply fupd_mask_intro
  · simp
  iintro Hclose
  imodintro
  imod Hclose
  imodintro
  iexact HP

private theorem basicMem_handle_eq {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] {LeakPost : IProp GF} :
    (basicMem_iHandler X86_64 LeakPost (GF := GF)).handle = basicMem_handle X86_64 LeakPost := rfl

private theorem showcase_step_bb0_0
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : ShowcasePtr) :
    ⊢ iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb0 0 (mkLocs1 retPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_stmt_singleton _ _ _ env showcaseBb0Block (.StorageLive showcasePtrLoc) rfl rfl rfl]
  have hlive := evalStatementLang_storageLive_singleton
    (M := BasicMem X86_64) ⟨showcaseMainFn, mkLocs1 retPtr, .BottomOfStack, showcaseBb0, 0, ()⟩
    .Enabled [] env showcasePtrLoc rawPtrTy (.Sized showcaseSz8 showcaseAl8) showcaseSz8 showcaseAl8
    (mkLocs1 retPtr) rfl rfl rfl rfl rfl
  erw [hlive]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) (.allocate .Stack showcaseSz8 showcaseAl8))
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle]
  isplitr; · ipureintro; decide
  iintro %ptrId %ptrAddr %hp Hinfo Hfree Hsl
  rw [pure_bind]
  erw [showcase_lift_mutate_nextStmt]
  rw [show (ExceptT.run (Pure.pure (Thread.mk [{
        func := showcaseMainFn
        locals := (mkLocs1 retPtr).insertOnly showcasePtrLoc { addr := ptrAddr, provenance := some (ptrId, ()) }
        stack_pop_action := .BottomOfStack
        next_block := showcaseBb0
        next_stmt := 0 + 1
        extra := ()
      }] .Enabled []) : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb0 1 (mkLocs2 retPtr { addr := ptrAddr, provenance := some (ptrId, ()) }))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; ileft
  iexists retPtr; iexists { addr := ptrAddr, provenance := some (ptrId, ()) }; iexists ptrId
  isplitr; · ipureintro; rfl
  unfold showcaseFramePtrTok
  isplitr; · ipureintro; rfl
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  dsimp only [showcaseSz8, Size.fromBytesConst, Size.bytesNat]
  iexact Hsl

private theorem showcase_step_bb0_1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr ptrPtr : ShowcasePtr) (ptrId : AllocId) :
    showcaseFramePtrTok ptrId ptrPtr (List.replicate 8 .Uninit) ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb0 1 (mkLocs2 retPtr ptrPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  iintro Hptr
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_stmt_singleton _ _ _ env showcaseBb0Block (.StorageLive showcaseValLoc) rfl rfl rfl]
  have hlive := evalStatementLang_storageLive_singleton
    (M := BasicMem X86_64) ⟨showcaseMainFn, mkLocs2 retPtr ptrPtr, .BottomOfStack, showcaseBb0, 1, ()⟩
    .Enabled [] env showcaseValLoc i32Ty (.Sized showcaseSz4 showcaseAl4) showcaseSz4 showcaseAl4
    (mkLocs2 retPtr ptrPtr) rfl rfl rfl rfl rfl
  erw [hlive]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) (.allocate .Stack showcaseSz4 showcaseAl4))
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle]
  isplitr; · ipureintro; decide
  iintro %valId %valAddr %hv Hinfo Hfree Hsl
  rw [pure_bind]
  erw [showcase_lift_mutate_nextStmt]
  rw [show (ExceptT.run (Pure.pure (Thread.mk [{
        func := showcaseMainFn
        locals := (mkLocs2 retPtr ptrPtr).insertOnly showcaseValLoc { addr := valAddr, provenance := some (valId, ()) }
        stack_pop_action := .BottomOfStack
        next_block := showcaseBb0
        next_stmt := 1 + 1
        extra := ()
      }] .Enabled []) : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr { addr := valAddr, provenance := some (valId, ()) }))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; ileft
  iexists retPtr; iexists ptrPtr; iexists ptrId
  iexists { addr := valAddr, provenance := some (valId, ()) }; iexists valId
  isplitr; · ipureintro; rfl
  isplitl [Hptr]; · iexact Hptr
  unfold showcaseValTok
  isplitr; · ipureintro; rfl
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  dsimp only [showcaseSz4, Size.fromBytesConst, Size.bytesNat]
  iexact Hsl

private theorem showcase_step_bb0_2
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr ptrPtr valPtr : ShowcasePtr) (ptrId valId : AllocId) :
    showcaseFramePtrTok ptrId ptrPtr (List.replicate 8 .Uninit) ∗
      showcaseValTok valId valPtr (List.replicate 4 .Uninit) ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [showcaseFramePtrTok]
  iintro ⟨⟨%hptrp, #HptrInfo, HptrFree, HptrSl⟩, Hval⟩
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_terminator_singleton _ _ _ env showcaseBb0Block rfl rfl]
  dsimp only [showcaseBb0Block]
  rw [evalTerminatorLang_intrinsic]
  have hplace : (Thread.mk [⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack,
      showcaseBb0, 2, ()⟩] .Enabled ([] : SpecList ShowcasePtr)).evalPlaceLang env (.Local showcasePtrLoc) =
      Pure.pure (({ ptr := ptrPtr.widen none, aligned := true }, rawPtrTy),
        mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)) :=
    evalPlaceLang_local _ env showcasePtrLoc _ rawPtrTy ptrPtr rfl rfl rfl
  have hargs : SpecList.mapStateM
      [ValueExpr.Constant (.Int 4) usizeTy64, ValueExpr.Constant (.Int 4) usizeTy64]
      (mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr))
      (fun arg th => th.evalValueLang env arg) =
      Pure.pure ([(.Int 4, usizeTy64), (.Int 4, usizeTy64)],
        mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)) := by
    simp [SpecList.mapStateM, evalValueLang_constant_int]
  rw [hplace, pure_bind]; dsimp only
  rw [hargs, pure_bind]; dsimp only
  dsimp only [rawPtrTy]
  rw [evalIntrinsicLang_allocate _ env 4 4 usizeTy64 usizeTy64 (.Raw .None) showcaseSz4 showcaseAl4
    rfl (by decide) rfl]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) (.allocate .Heap showcaseSz4 showcaseAl4))
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle]
  isplitr; · ipureintro; decide
  iintro %heapId %heapAddr %hh HheapInfo HheapFree HheapSl
  rw [pure_bind]; dsimp only
  rw [placeStoreLang_aligned _ _ _ _ rfl]
  rw [show ({ ptr := ptrPtr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer = ptrPtr from rfl,
    show Ty.Ptr (PtrType.Raw PointerMetaKind.None) = rawPtrTy from rfl]
  iapply iwp_itree_bind
  iapply (iwp_typedStore_rawPtr_showcase H_conc env ptrPtr { addr := heapAddr, provenance := some (heapId, ()) }
    ptrId .Stack ptrPtr.addr showcaseSz8 showcaseAl8 (List.replicate 8 .Uninit)
    (inBounds_unsigned_add4 heapAddr hh.1 hh.2.2) ⟨hptrp, rfl⟩ (by simp)
    (Φ := fun _ => iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
      TermOkModLeakPost
      ((liftM ((mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)).jumpToBlock showcaseBb1) :
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))).run)
      fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))))
  isplitl [HptrInfo]; · iexact HptrInfo
  isplitl [HptrSl]; · iexact HptrSl
  iintro %bsPtr %hbs HptrSl'
  have hjmp : (liftM ((mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)).jumpToBlock showcaseBb1) :
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))) =
      Pure.pure (mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr)) := by
    dsimp only [mkShowcaseThread]
    rw [Thread.jumpToBlock_singleton]; rfl
  erw [hjmp]
  rw [show (ExceptT.run (Pure.pure (mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr)) :
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; iright; ileft
  iexists retPtr; iexists ptrPtr; iexists ptrId; iexists bsPtr
  iexists { addr := heapAddr, provenance := some (heapId, ()) }; iexists heapId; iexists valPtr; iexists valId
  isplitr; · ipureintro; exact ⟨rfl, hbs.1, hbs.2⟩
  isplitl [HptrFree HptrSl']
  · unfold showcaseFramePtrTok
    isplitr; · ipureintro; exact hptrp
    isplitl [HptrInfo]; · iexact HptrInfo
    isplitl [HptrFree]; · iexact HptrFree
    iexact HptrSl'
  isplitl [Hval]; · iexact Hval
  unfold showcaseHeapTok
  isplitr; · ipureintro; exact ⟨rfl, hh.2.1, inBounds_unsigned_add4 heapAddr hh.1 hh.2.2⟩
  isplitl [HheapInfo]; · iexact HheapInfo
  isplitl [HheapFree]; · iexact HheapFree
  dsimp only [showcaseSz4, Size.fromBytesConst, Size.bytesNat]
  iexact HheapSl

private theorem checkValue_rawPtr_pure (env : GlobalEnv (BasicMem X86_64))
    (ptr : ShowcasePtr) (hin : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    env.checkValue (.Ptr (ptr.widen none)) rawPtrTy = Pure.pure () := by
  unfold GlobalEnv.checkValue GlobalEnv.checkPtr GlobalEnv.checkPtrMetadata
    rawPtrTy ThinPointer.widen
  dsimp only [Memory.T]
  simp [ensureElseUb, PtrType.metaKind, PtrType.safePointee, hin]

private theorem checkValueDerefLang_rawPtr_pure (env : GlobalEnv (BasicMem X86_64))
    (ptr : ShowcasePtr) :
    env.checkValueDerefLang (.Ptr (ptr.widen none)) rawPtrTy = Pure.pure () := by
  unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang rawPtrTy PtrType.safePointee
  rfl

private theorem checkValue_i32_42_pure (env : GlobalEnv (BasicMem X86_64)) :
    env.checkValue (.Int 42) i32Ty = Pure.pure () := by
  unfold GlobalEnv.checkValue i32Ty
  have hrep : IntType.I32.canRepresent 42 = true := by decide
  simp [ensureElseUb, hrep]

private theorem checkValueDerefLang_i32_42_pure (env : GlobalEnv (BasicMem X86_64)) :
    env.checkValueDerefLang (.Int 42) i32Ty = Pure.pure () := by
  unfold GlobalEnv.checkValueDerefLang i32Ty
  rfl

private theorem showcase_step_bb1_0
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr ptrPtr heapPtr valPtr : ShowcasePtr) (ptrId heapId valId : AllocId)
    (bsPtr : SpecList (AbstractByte (BasicProvenance Unit)))
    (hbslen : bsPtr.length = 8)
    (hbsdec : OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none)))) :
    showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr (List.replicate 4 .Uninit) ∗
      showcaseHeapTok heapId heapPtr (List.replicate 4 .Uninit) ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [showcaseFramePtrTok, showcaseHeapTok]
  iintro ⟨⟨%hptrp, #HptrInfo, HptrFree, HptrSl⟩, Hval, ⟨%hheapp, %hheapal, %hheapin⟩, #HheapInfo, HheapFree, HheapSl⟩
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_stmt_singleton _ _ _ env showcaseBb1Block
    (.Assign (.Deref (.Load (.Local showcasePtrLoc)) i32Ty) (.Constant (.Int 42) i32Ty)) rfl rfl rfl]
  unfold Thread.evalStatementLang; dsimp only
  rw [Thread.evalPlaceLang.eq_2]
  have hloadPtr := evalValueLang_load (mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr))
    (mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr)) env (.Local showcasePtrLoc)
    { ptr := ptrPtr.widen none, aligned := true } rawPtrTy
    (evalPlaceLang_local (mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr)) env showcasePtrLoc
      ⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack, showcaseBb1, 0, ()⟩
      rawPtrTy ptrPtr rfl rfl rfl) rfl
  erw [hloadPtr]
  rw [show ({ ptr := ThinPointer.widen ptrPtr none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer = ptrPtr from rfl]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_typedLoad_showcase H_conc env rawPtrTy showcaseSz8 showcaseAl8 ptrPtr ptrId .Stack
    ptrPtr.addr showcaseSz8 showcaseAl8 bsPtr (.Ptr (heapPtr.widen none)) rfl rfl ⟨hptrp, rfl⟩ hbslen hbsdec
    (checkValue_rawPtr_pure env heapPtr hheapin) (checkValueDerefLang_rawPtr_pure env heapPtr))
  isplitl [HptrInfo]; · iexact HptrInfo
  isplitl [HptrSl]; · iexact HptrSl
  iintro HptrSl'
  have hl1 : (liftM (i32Ty.layout (Memory.T (BasicMem X86_64))) : LangStepM (BasicMem X86_64) LayoutStrategy) =
      Pure.pure (.Sized showcaseSz4 showcaseAl4) := rfl
  have hl2 : (liftM (env.computeAlign (.Sized showcaseSz4 showcaseAl4) none) :
      LangStepM (BasicMem X86_64) Align) = Pure.pure showcaseAl4 := rfl
  simp only [rawPtrTy, PtrType.safePointee, ThinPointer.widen, hl1, hl2, pure_bind]
  rw [evalValueLang_constant_int, pure_bind]; dsimp only
  rw [placeStoreLang_aligned _ _ _ _ hheapal]
  dsimp only [Pointer.thin_pointer]
  iapply iwp_itree_bind
  iapply (iwp_typedStore_42_showcase H_conc env heapPtr heapId .Heap heapPtr.addr showcaseSz4 showcaseAl4
    (List.replicate 4 .Uninit) ⟨hheapp, rfl⟩ (by simp))
  isplitl [HheapInfo]; · iexact HheapInfo
  isplitl [HheapSl]; · iexact HheapSl
  iintro %bs42 %hbs42 HheapSl'
  erw [showcase_lift_mutate_nextStmt]
  rw [show (ExceptT.run (Pure.pure (Thread.mk [{
        func := showcaseMainFn
        locals := mkLocs3 retPtr ptrPtr valPtr
        stack_pop_action := .BottomOfStack
        next_block := showcaseBb1
        next_stmt := 0 + 1
        extra := ()
      }] .Enabled []) : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; iright; iright; ileft
  iexists retPtr; iexists ptrPtr; iexists ptrId; iexists bsPtr
  iexists heapPtr; iexists heapId; iexists bs42; iexists valPtr; iexists valId
  isplitr; · ipureintro; exact ⟨rfl, hbslen, hbsdec, hbs42.1, hbs42.2⟩
  isplitl [HptrFree HptrSl']
  · unfold showcaseFramePtrTok
    isplitr; · ipureintro; exact hptrp
    isplitl [HptrInfo]; · iexact HptrInfo
    isplitl [HptrFree]; · iexact HptrFree
    iexact HptrSl'
  isplitl [Hval]; · iexact Hval
  unfold showcaseHeapTok
  isplitr; · ipureintro; exact ⟨hheapp, hheapal, hheapin⟩
  isplitl [HheapInfo]; · iexact HheapInfo
  isplitl [HheapFree]; · iexact HheapFree
  iexact HheapSl'

private theorem showcase_step_bb1_1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr ptrPtr heapPtr valPtr : ShowcasePtr) (ptrId heapId valId : AllocId)
    (bsPtr bs42 : SpecList (AbstractByte (BasicProvenance Unit)))
    (hbslen : bsPtr.length = 8)
    (hbsdec : OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none))))
    (h42len : bs42.length = 4)
    (h42dec : OptionT.run (i32Ty.decode X86_64 bs42) = .ret (some (.Int 42))) :
    showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr (List.replicate 4 .Uninit) ∗
      showcaseHeapTok heapId heapPtr bs42 ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [showcaseFramePtrTok, showcaseValTok, showcaseHeapTok]
  iintro ⟨⟨%hptrp, #HptrInfo, HptrFree, HptrSl⟩, ⟨%hvalp, #HvalInfo, HvalFree, HvalSl⟩, ⟨%hheapp, %hheapal, %hheapin⟩, #HheapInfo, HheapFree, HheapSl⟩
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_stmt_singleton _ _ _ env showcaseBb1Block
    (.Assign (.Local showcaseValLoc) (.Load (.Deref (.Load (.Local showcasePtrLoc)) i32Ty))) rfl rfl rfl]
  unfold Thread.evalStatementLang; dsimp only
  have hdest : (Thread.mk [⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack,
      showcaseBb1, 1, ()⟩] .Enabled ([] : SpecList ShowcasePtr)).evalPlaceLang env (.Local showcaseValLoc) =
      Pure.pure (({ ptr := valPtr.widen none, aligned := true }, i32Ty),
        mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr)) :=
    evalPlaceLang_local _ env showcaseValLoc
      ⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack, showcaseBb1, 1, ()⟩
      i32Ty valPtr rfl rfl rfl
  erw [hdest, pure_bind]; dsimp only
  unfold Thread.evalValueLang; dsimp only
  rw [Thread.evalPlaceLang.eq_2]
  have hloadPtr := evalValueLang_load (mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr))
    (mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr)) env (.Local showcasePtrLoc)
    { ptr := ptrPtr.widen none, aligned := true } rawPtrTy
    (evalPlaceLang_local (mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr)) env showcasePtrLoc
      ⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack, showcaseBb1, 1, ()⟩
      rawPtrTy ptrPtr rfl rfl rfl) rfl
  erw [hloadPtr]
  rw [show ({ ptr := ThinPointer.widen ptrPtr none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer = ptrPtr from rfl]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_typedLoad_showcase H_conc env rawPtrTy showcaseSz8 showcaseAl8 ptrPtr ptrId .Stack
    ptrPtr.addr showcaseSz8 showcaseAl8 bsPtr (.Ptr (heapPtr.widen none)) rfl rfl ⟨hptrp, rfl⟩ hbslen hbsdec
    (checkValue_rawPtr_pure env heapPtr hheapin) (checkValueDerefLang_rawPtr_pure env heapPtr))
  isplitl [HptrInfo]; · iexact HptrInfo
  isplitl [HptrSl]; · iexact HptrSl
  iintro HptrSl'
  have hl1 : (liftM (i32Ty.layout (Memory.T (BasicMem X86_64))) : LangStepM (BasicMem X86_64) LayoutStrategy) =
      Pure.pure (.Sized showcaseSz4 showcaseAl4) := rfl
  have hl2 : (liftM (env.computeAlign (.Sized showcaseSz4 showcaseAl4) none) :
      LangStepM (BasicMem X86_64) Align) = Pure.pure showcaseAl4 := rfl
  simp only [rawPtrTy, PtrType.safePointee, ThinPointer.widen, hl1, hl2, pure_bind]
  rw [placeLoadLang_aligned _ _ _ hheapal]
  dsimp only [Pointer.thin_pointer]
  iapply iwp_itree_bind
  iapply (iwp_typedLoad_showcase H_conc env i32Ty showcaseSz4 showcaseAl4 heapPtr heapId .Heap
    heapPtr.addr showcaseSz4 showcaseAl4 bs42 (.Int 42) rfl rfl ⟨hheapp, rfl⟩ h42len h42dec
    (checkValue_i32_42_pure env) (checkValueDerefLang_i32_42_pure env))
  isplitl [HheapInfo]; · iexact HheapInfo
  isplitl [HheapSl]; · iexact HheapSl
  iintro HheapSl'
  rw [placeStoreLang_aligned _ _ _ _ rfl]
  dsimp only [Place.ptr, Pointer.thin_pointer]
  iapply iwp_itree_bind
  iapply (iwp_typedStore_42_showcase H_conc env valPtr valId .Stack valPtr.addr showcaseSz4 showcaseAl4
    (List.replicate 4 .Uninit) ⟨hvalp, rfl⟩ (by simp))
  isplitl [HvalInfo]; · iexact HvalInfo
  isplitl [HvalSl]; · iexact HvalSl
  iintro %valBs %hvalBs HvalSl'
  erw [showcase_lift_mutate_nextStmt]
  rw [show (ExceptT.run (Pure.pure (Thread.mk [{
        func := showcaseMainFn
        locals := mkLocs3 retPtr ptrPtr valPtr
        stack_pop_action := .BottomOfStack
        next_block := showcaseBb1
        next_stmt := 1 + 1
        extra := ()
      }] .Enabled []) : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; iright; iright; iright; ileft
  iexists retPtr; iexists ptrPtr; iexists ptrId; iexists bsPtr
  iexists heapPtr; iexists heapId; iexists bs42; iexists valPtr; iexists valId; iexists valBs
  isplitr; · ipureintro; exact ⟨rfl, hbslen, hbsdec, h42len, hvalBs.1⟩
  isplitl [HptrFree HptrSl']
  · unfold showcaseFramePtrTok
    isplitr; · ipureintro; exact hptrp
    isplitl [HptrInfo]; · iexact HptrInfo
    isplitl [HptrFree]; · iexact HptrFree
    iexact HptrSl'
  isplitl [HvalFree HvalSl']
  · unfold showcaseValTok
    isplitr; · ipureintro; exact hvalp
    isplitl [HvalInfo]; · iexact HvalInfo
    isplitl [HvalFree]; · iexact HvalFree
    iexact HvalSl'
  unfold showcaseHeapTok
  isplitr; · ipureintro; exact ⟨hheapp, hheapal, hheapin⟩
  isplitl [HheapInfo]; · iexact HheapInfo
  isplitl [HheapFree]; · iexact HheapFree
  iexact HheapSl'

private theorem showcase_step_bb1_2
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr ptrPtr heapPtr valPtr : ShowcasePtr) (ptrId heapId valId : AllocId)
    (bsPtr bs42 valBs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hbslen : bsPtr.length = 8)
    (hbsdec : OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none))))
    (h42len : bs42.length = 4)
    (hvallen : valBs.length = 4) :
    showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
      showcaseValTok valId valPtr valBs ∗
      showcaseHeapTok heapId heapPtr bs42 ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [showcaseFramePtrTok, showcaseHeapTok]
  iintro ⟨⟨%hptrp, #HptrInfo, HptrFree, HptrSl⟩, Hval, ⟨%hheapp, %hheapal, %hheapin⟩, #HheapInfo, HheapFree, HheapSl⟩
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_terminator_singleton _ _ _ env showcaseBb1Block rfl rfl]
  dsimp only [showcaseBb1Block]
  rw [evalTerminatorLang_intrinsic]
  have hplace : (Thread.mk [⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack,
      showcaseBb1, 2, ()⟩] .Enabled ([] : SpecList ShowcasePtr)).evalPlaceLang env (.Local showcaseRetLoc) =
      Pure.pure (({ ptr := retPtr.widen none, aligned := true }, unitTy),
        mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr)) :=
    evalPlaceLang_local _ env showcaseRetLoc
      ⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack, showcaseBb1, 2, ()⟩
      unitTy retPtr rfl rfl rfl
  have hloadPtr := evalValueLang_load (mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr))
    (mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr)) env (.Local showcasePtrLoc)
    { ptr := ptrPtr.widen none, aligned := true } rawPtrTy
    (evalPlaceLang_local (mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr)) env showcasePtrLoc
      ⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack, showcaseBb1, 2, ()⟩
      rawPtrTy ptrPtr rfl rfl rfl) rfl
  have hargs : SpecList.mapStateM
      [ValueExpr.Load (.Local showcasePtrLoc), ValueExpr.Constant (.Int 4) usizeTy64,
        ValueExpr.Constant (.Int 4) usizeTy64]
      (mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr))
      (fun arg th => th.evalValueLang env arg) =
      (do
        let v0 ← env.typedLoadLang ptrPtr rawPtrTy Align.ONE .None
        Pure.pure ([(v0, rawPtrTy), (.Int 4, usizeTy64), (.Int 4, usizeTy64)],
          mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr))) := by
    unfold SpecList.mapStateM
    erw [hloadPtr]
    simp only [bind_assoc, pure_bind]
    rfl
  rw [hplace, pure_bind]; dsimp only
  rw [hargs, bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_typedLoad_showcase H_conc env rawPtrTy showcaseSz8 showcaseAl8 ptrPtr ptrId .Stack
    ptrPtr.addr showcaseSz8 showcaseAl8 bsPtr (.Ptr (heapPtr.widen none)) rfl rfl ⟨hptrp, rfl⟩ hbslen hbsdec
    (checkValue_rawPtr_pure env heapPtr hheapin) (checkValueDerefLang_rawPtr_pure env heapPtr))
  isplitl [HptrInfo]; · iexact HptrInfo
  isplitl [HptrSl]; · iexact HptrSl
  iintro HptrSl'
  rw [pure_bind]; dsimp only
  rw [evalIntrinsicLang_deallocate _ env heapPtr 4 4 rawPtrTy usizeTy64 usizeTy64 showcaseSz4 showcaseAl4
    rfl (by decide)]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) (.deallocate heapPtr .Heap showcaseSz4 showcaseAl4))
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle]
  iexists heapId; iexists bs42
  isplitr; · ipureintro; exact ⟨hheapp, h42len⟩
  isplitl [HheapInfo]; · iexact HheapInfo
  isplitl [HheapFree]; · iexact HheapFree
  isplitl [HheapSl]; · iexact HheapSl
  rw [pure_bind]; dsimp only
  rw [placeStoreLang_aligned _ _ _ _ rfl]
  rw [show ({ ptr := retPtr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer = retPtr from rfl]
  iapply iwp_itree_bind
  iapply (iwp_typedStore_unit_showcase H_conc env retPtr
    (Φ := fun _ => iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
      TermOkModLeakPost
      ((liftM ((mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr)).jumpToBlock showcaseBb2) :
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))).run)
      fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))))
  have hjmp : (liftM ((mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr)).jumpToBlock showcaseBb2) :
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))) =
      Pure.pure (mkShowcaseThread showcaseBb2 0 (mkLocs3 retPtr ptrPtr valPtr)) := by
    dsimp only [mkShowcaseThread]
    rw [Thread.jumpToBlock_singleton]; rfl
  erw [hjmp]
  rw [show (ExceptT.run (Pure.pure (mkShowcaseThread showcaseBb2 0 (mkLocs3 retPtr ptrPtr valPtr)) :
      LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb2 0 (mkLocs3 retPtr ptrPtr valPtr))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; iright; iright; iright; iright; ileft
  iexists retPtr; iexists ptrPtr; iexists ptrId; iexists bsPtr; iexists valPtr; iexists valId; iexists valBs
  isplitr; · ipureintro; exact ⟨rfl, hbslen, hvallen⟩
  isplitl [HptrFree HptrSl']
  · unfold showcaseFramePtrTok
    isplitr; · ipureintro; exact hptrp
    isplitl [HptrInfo]; · iexact HptrInfo
    isplitl [HptrFree]; · iexact HptrFree
    iexact HptrSl'
  iexact Hval

private theorem showcase_step_bb2_0
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr ptrPtr valPtr : ShowcasePtr) (ptrId valId : AllocId)
    (bsPtr valBs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hbslen : bsPtr.length = 8) (hvallen : valBs.length = 4) :
    showcaseFramePtrTok ptrId ptrPtr bsPtr ∗ showcaseValTok valId valPtr valBs ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb2 0 (mkLocs3 retPtr ptrPtr valPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [showcaseValTok]
  iintro ⟨Hptr, %hvalp, #HvalInfo, HvalFree, HvalSl⟩
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_stmt_singleton _ _ _ env showcaseBb2Block (.StorageDead showcaseValLoc) rfl rfl rfl]
  have hdead := evalStatementLang_storageDead_singleton
    (M := BasicMem X86_64) ⟨showcaseMainFn, mkLocs3 retPtr ptrPtr valPtr, .BottomOfStack, showcaseBb2, 0, ()⟩
    .Enabled [] env showcaseValLoc i32Ty (.Sized showcaseSz4 showcaseAl4) showcaseSz4 showcaseAl4
    valPtr (mkLocs2 retPtr ptrPtr) rfl rfl rfl rfl rfl
  erw [hdead]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) (.deallocate valPtr .Stack showcaseSz4 showcaseAl4))
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle]
  iexists valId; iexists valBs
  isplitr; · ipureintro; exact ⟨hvalp, hvallen⟩
  isplitl [HvalInfo]; · iexact HvalInfo
  isplitl [HvalFree]; · iexact HvalFree
  isplitl [HvalSl]; · iexact HvalSl
  rw [pure_bind]
  erw [showcase_lift_mutate_nextStmt]
  rw [show (ExceptT.run (Pure.pure (Thread.mk [{
        func := showcaseMainFn
        locals := mkLocs2 retPtr ptrPtr
        stack_pop_action := .BottomOfStack
        next_block := showcaseBb2
        next_stmt := 0 + 1
        extra := ()
      }] .Enabled []) : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb2 1 (mkLocs2 retPtr ptrPtr))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; iright; iright; iright; iright; iright; ileft
  iexists retPtr; iexists ptrPtr; iexists ptrId; iexists bsPtr
  isplitr; · ipureintro; exact ⟨rfl, hbslen⟩
  iexact Hptr

private theorem showcase_step_bb2_1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr ptrPtr : ShowcasePtr) (ptrId : AllocId)
    (bsPtr : SpecList (AbstractByte (BasicProvenance Unit))) (hbslen : bsPtr.length = 8) :
    showcaseFramePtrTok ptrId ptrPtr bsPtr ⊢
      iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb2 1 (mkLocs2 retPtr ptrPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [showcaseFramePtrTok]
  iintro ⟨%hptrp, #HptrInfo, HptrFree, HptrSl⟩
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_stmt_singleton _ _ _ env showcaseBb2Block (.StorageDead showcasePtrLoc) rfl rfl rfl]
  have hdead := evalStatementLang_storageDead_singleton
    (M := BasicMem X86_64) ⟨showcaseMainFn, mkLocs2 retPtr ptrPtr, .BottomOfStack, showcaseBb2, 1, ()⟩
    .Enabled [] env showcasePtrLoc rawPtrTy (.Sized showcaseSz8 showcaseAl8) showcaseSz8 showcaseAl8
    ptrPtr (mkLocs1 retPtr) rfl rfl rfl rfl rfl
  erw [hdead]
  simp only [bind_assoc]
  iapply iwp_itree_bind
  iapply (iwp_triggerMem_showcase H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) (.deallocate ptrPtr .Stack showcaseSz8 showcaseAl8))
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle]
  iexists ptrId; iexists bsPtr
  isplitr; · ipureintro; exact ⟨hptrp, hbslen⟩
  isplitl [HptrInfo]; · iexact HptrInfo
  isplitl [HptrFree]; · iexact HptrFree
  isplitl [HptrSl]; · iexact HptrSl
  rw [pure_bind]
  erw [showcase_lift_mutate_nextStmt]
  rw [show (ExceptT.run (Pure.pure (Thread.mk [{
        func := showcaseMainFn
        locals := mkLocs1 retPtr
        stack_pop_action := .BottomOfStack
        next_block := showcaseBb2
        next_stmt := 1 + 1
        extra := ()
      }] .Enabled []) : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))) =
    ITree.ret (.ok (mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr))) from rfl]
  dsimp only [iwp_itree]
  iapply showcase_step_fupd_intro
  isplitr; · ipureintro; rfl
  unfold ShowcaseInv; iright; iright; iright; iright; iright; iright; iright; iright
  iexists retPtr; ipureintro; rfl

private theorem showcase_step_bb2_2
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : ShowcasePtr) :
    ⊢ iwp_itree (((base_iHandler (BasicProvenance Unit)).sum H_conc).sum (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)))
        TermOkModLeakPost ((mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr)).stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗ ShowcaseInv t'))) := by
  dsimp only [mkShowcaseThread]
  rw [Thread.stepLang_terminator_singleton _ _ _ env showcaseBb2Block rfl rfl]
  dsimp only [showcaseBb2Block]
  rw [evalTerminatorLang_intrinsic]
  have hplace : (Thread.mk [⟨showcaseMainFn, mkLocs1 retPtr, .BottomOfStack, showcaseBb2, 2, ()⟩]
      .Enabled ([] : SpecList ShowcasePtr)).evalPlaceLang env (.Local showcaseRetLoc) =
      Pure.pure (({ ptr := retPtr.widen none, aligned := true }, unitTy),
        mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr)) :=
    evalPlaceLang_local _ env showcaseRetLoc
      ⟨showcaseMainFn, mkLocs1 retPtr, .BottomOfStack, showcaseBb2, 2, ()⟩
      unitTy retPtr rfl rfl rfl
  rw [hplace, pure_bind]; dsimp only
  rw [show SpecList.mapStateM ([] : List ValueExpr) (mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr))
      (fun arg th => th.evalValueLang env arg) =
    Pure.pure ([], mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr)) from rfl, pure_bind]
  dsimp only
  have hexit : ((do
      let (value, self3) ←
        (mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr)).evalIntrinsicLang env .Exit [] unitTy
      env.placeStoreLang { ptr := retPtr.widen none, aligned := true } value unitTy
      liftM (self3.jumpToBlock showcaseBb2) :
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))).run) =
      ITree.vis (Sum.inr (Sum.inl (MemReq.leakCheck : MemReq (BasicProvenance Unit) Unit)))
        (fun _ => ITree.ret (.error .MachineStop)) := by
    rw [evalIntrinsicLang_exit]
    unfold GlobalEnv.exitLang throwMachineStop
    rfl
  rw [hexit]
  dsimp only [iwp_itree, iHandler.sum]
  rw [basicMem_handle_eq]
  dsimp only [basicMem_handle, iwp_itree, TermOkModLeakPost, TermOkModLeakPred]
  imodintro
  isplit
  · imodintro; ipureintro; trivial
  · ipureintro; trivial

private theorem showcase_thread_steps
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [G : BasicMemGS X86_64 GF]
    [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (t : Thread (BasicMem X86_64)) :
    ShowcaseInv t ⊢
      iwp_thread_steps H_conc (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))
        TermOkModLeakPost env t := by
  refine iwp_thread_steps_coind_entails H_conc
    (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak)) TermOkModLeakPost env ShowcaseInv ?_ t
  intro th
  iintro Hinv
  have hUnf : (ShowcaseInv (GF := GF) th ⊢
      iprop((∃ retPtr, ⌜th = mkShowcaseThread showcaseBb0 0 (mkLocs1 retPtr)⌝) ∨
        (∃ retPtr ptrPtr ptrId, ⌜th = mkShowcaseThread showcaseBb0 1 (mkLocs2 retPtr ptrPtr)⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr (List.replicate 8 .Uninit)) ∨
        (∃ retPtr ptrPtr ptrId valPtr valId,
          ⌜th = mkShowcaseThread showcaseBb0 2 (mkLocs3 retPtr ptrPtr valPtr)⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr (List.replicate 8 .Uninit) ∗
          showcaseValTok valId valPtr (List.replicate 4 .Uninit)) ∨
        (∃ retPtr ptrPtr ptrId bsPtr heapPtr heapId valPtr valId,
          ⌜th = mkShowcaseThread showcaseBb1 0 (mkLocs3 retPtr ptrPtr valPtr) ∧
            bsPtr.length = 8 ∧
            OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none)))⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
          showcaseValTok valId valPtr (List.replicate 4 .Uninit) ∗
          showcaseHeapTok heapId heapPtr (List.replicate 4 .Uninit)) ∨
        (∃ retPtr ptrPtr ptrId bsPtr heapPtr heapId bs42 valPtr valId,
          ⌜th = mkShowcaseThread showcaseBb1 1 (mkLocs3 retPtr ptrPtr valPtr) ∧
            bsPtr.length = 8 ∧
            OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none))) ∧
            bs42.length = 4 ∧
            OptionT.run (i32Ty.decode X86_64 bs42) = .ret (some (.Int 42))⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
          showcaseValTok valId valPtr (List.replicate 4 .Uninit) ∗
          showcaseHeapTok heapId heapPtr bs42) ∨
        (∃ retPtr ptrPtr ptrId bsPtr heapPtr heapId bs42 valPtr valId valBs,
          ⌜th = mkShowcaseThread showcaseBb1 2 (mkLocs3 retPtr ptrPtr valPtr) ∧
            bsPtr.length = 8 ∧
            OptionT.run (rawPtrTy.decode X86_64 bsPtr) = .ret (some (.Ptr (heapPtr.widen none))) ∧
            bs42.length = 4 ∧
            valBs.length = 4⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
          showcaseValTok valId valPtr valBs ∗
          showcaseHeapTok heapId heapPtr bs42) ∨
        (∃ retPtr ptrPtr ptrId bsPtr valPtr valId valBs,
          ⌜th = mkShowcaseThread showcaseBb2 0 (mkLocs3 retPtr ptrPtr valPtr) ∧
            bsPtr.length = 8 ∧ valBs.length = 4⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr bsPtr ∗
          showcaseValTok valId valPtr valBs) ∨
        (∃ retPtr ptrPtr ptrId bsPtr,
          ⌜th = mkShowcaseThread showcaseBb2 1 (mkLocs2 retPtr ptrPtr) ∧ bsPtr.length = 8⌝ ∗
          showcaseFramePtrTok ptrId ptrPtr bsPtr) ∨
        (∃ retPtr, ⌜th = mkShowcaseThread showcaseBb2 2 (mkLocs1 retPtr)⌝))) := .rfl
  icases hUnf $$ Hinv with
    (⟨%retPtr, %ht⟩ | ⟨%retPtr, %ptrPtr, %ptrId, %ht, Hptr⟩ |
    ⟨%retPtr, %ptrPtr, %ptrId, %valPtr, %valId, %ht, Hptr, Hval⟩ |
    ⟨%retPtr, %ptrPtr, %ptrId, %bsPtr, %heapPtr, %heapId, %valPtr, %valId, ⟨%ht, %hbslen, %hbsdec⟩, Hptr, Hval, Hheap⟩ |
    ⟨%retPtr, %ptrPtr, %ptrId, %bsPtr, %heapPtr, %heapId, %bs42, %valPtr, %valId, ⟨%ht, %hbslen, %hbsdec, %h42len, %h42dec⟩, Hptr, Hval, Hheap⟩ |
    ⟨%retPtr, %ptrPtr, %ptrId, %bsPtr, %heapPtr, %heapId, %bs42, %valPtr, %valId, %valBs, ⟨%ht, %hbslen, %hbsdec, %h42len, %hvallen⟩, Hptr, Hval, Hheap⟩ |
    ⟨%retPtr, %ptrPtr, %ptrId, %bsPtr, %valPtr, %valId, %valBs, ⟨%ht, %hbslen, %hvallen⟩, Hptr, Hval⟩ |
    ⟨%retPtr, %ptrPtr, %ptrId, %bsPtr, ⟨%ht, %hbslen⟩, Hptr⟩ |
    ⟨%retPtr, %ht⟩)
  all_goals subst ht
  · iapply showcase_step_bb0_0
  · iapply (showcase_step_bb0_1 H_conc env retPtr ptrPtr ptrId); iexact Hptr
  · iapply (showcase_step_bb0_2 H_conc env retPtr ptrPtr valPtr ptrId valId)
    isplitl [Hptr]; · iexact Hptr
    iexact Hval
  · iapply (showcase_step_bb1_0 H_conc env retPtr ptrPtr heapPtr valPtr ptrId heapId valId bsPtr hbslen hbsdec)
    isplitl [Hptr]; · iexact Hptr
    isplitl [Hval]; · iexact Hval
    iexact Hheap
  · iapply (showcase_step_bb1_1 H_conc env retPtr ptrPtr heapPtr valPtr ptrId heapId valId bsPtr bs42 hbslen hbsdec h42len h42dec)
    isplitl [Hptr]; · iexact Hptr
    isplitl [Hval]; · iexact Hval
    iexact Hheap
  · iapply (showcase_step_bb1_2 H_conc env retPtr ptrPtr heapPtr valPtr ptrId heapId valId bsPtr bs42 valBs hbslen hbsdec h42len hvallen)
    isplitl [Hptr]; · iexact Hptr
    isplitl [Hval]; · iexact Hval
    iexact Hheap
  · iapply (showcase_step_bb2_0 H_conc env retPtr ptrPtr valPtr ptrId valId bsPtr valBs hbslen hvallen)
    isplitl [Hptr]; · iexact Hptr
    iexact Hval
  · iapply (showcase_step_bb2_1 H_conc env retPtr ptrPtr ptrId bsPtr hbslen); iexact Hptr
  · iapply showcase_step_bb2_2

private def showcaseAllocDistr : IntDistribution := {
  start := 1
  «end» := (2 : Int) ^ (Target.ptrSize X86_64).bits.toNat
  divisor := Align.ONE.bytes
}

private def showcaseFnAlloc (addr : Int) : Allocation Unit Unit := {
  data := List.replicate Size.ZERO.bytesNat .Uninit
  addr := addr
  align := Align.ONE
  kind := .Function
  live := true
  extra := ()
}

private def showcaseRetAlloc (addr : Int) : Allocation Unit Unit := {
  data := List.replicate Size.ZERO.bytesNat .Uninit
  addr := addr
  align := Align.ONE
  kind := .Stack
  live := true
  extra := ()
}

private def showcaseInitMem (fnAddr retAddr : Int) : ConcurrentMemory (BasicMem X86_64) := {
  memory := { allocations := [showcaseFnAlloc fnAddr, showcaseRetAlloc retAddr] }
  active_accesses := []
  next_access_id := 0
}

private def showcaseInitMachine (fnAddr retAddr : Int) : Machine (BasicMem X86_64) :=
  let fnPtr : ShowcasePtr := { addr := fnAddr, provenance := some (⟨0⟩, ()) }
  let retPtr : ShowcasePtr := { addr := retAddr, provenance := some (⟨1⟩, ()) }
  {
    prog := heapAndStackShowcaseProg
    mem := showcaseInitMem fnAddr retAddr
    intptrcast := IntPtrCast.new
    global_ptrs := SpecMap.empty
    fn_ptrs := SpecMap.empty.insertOnly showcaseFnName fnPtr
    vtable_ptrs := SpecMap.empty
    threads := [mkShowcaseThread showcaseBb0 0 (mkLocs1 retPtr)]
    pending := [none]
    locks := []
    active_thread := 0
    stdout := .Stdout
    stderr := .Stderr
  }

private def showcasePickPred (allocs : List (Allocation Unit Unit)) (addr : Int) : Bool :=
  if addr ≤ 0 then false
  else if !(Align.ONE.isAligned addr) then false
  else if !(SpecInt.inBounds (addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64)) then false
  else if allocs.any (fun a => a.live && a.overlaps addr Size.ZERO) then false
  else true

private theorem showcase_alloc_fn_eq :
    ((ConcurrentMemory.new () : ConcurrentMemory (BasicMem X86_64)).allocate
      .Function Size.ZERO Align.ONE).run =
      ITree.vis (E := MiniRustSig (BasicProvenance Unit))
          (MiniRustReq.pick .int (some showcaseAllocDistr) (showcasePickPred []))
        (fun fnResp => ITree.ret (.ok
          ({ addr := fnResp.val, provenance := some (⟨0⟩, ()) },
            { memory := { allocations := [showcaseFnAlloc fnResp.val] }, active_accesses := [], next_access_id := 0 }))) := by
  rfl

private theorem showcase_alloc_ret_eq (fnAddr : Int) :
    (({ memory := { allocations := [showcaseFnAlloc fnAddr] },
         active_accesses := [], next_access_id := 0 } : ConcurrentMemory (BasicMem X86_64)).allocate
      .Stack Size.ZERO Align.ONE).run =
      ITree.vis (E := MiniRustSig (BasicProvenance Unit))
          (MiniRustReq.pick .int (some showcaseAllocDistr)
            (showcasePickPred [showcaseFnAlloc fnAddr]))
        (fun retResp => ITree.ret (.ok
          ({ addr := retResp.val, provenance := some (⟨1⟩, ()) },
            showcaseInitMem fnAddr retResp.val))) := by
  rfl

private theorem showcase_checkAbi_unitTy :
    checkAbiCompatibility unitTy unitTy = Pure.pure true := by
  dsimp only [unitTy]
  unfold checkAbiCompatibility
  simp only [assertM, Option.isNone, ↓reduceIte, pure_bind, checkFieldsAbi]
  rfl

private theorem showcase_storageLive_ret_eq (fnAddr : Int) :
    (StackFrame.storageLive
        ({ func := showcaseMainFn, locals := SpecMap.empty, stack_pop_action := .BottomOfStack,
           next_block := showcaseMainFn.start, next_stmt := 0, extra := () } : StackFrame (BasicMem X86_64))
        ({ memory := { allocations := [showcaseFnAlloc fnAddr] }, active_accesses := [], next_access_id := 0 } :
          ConcurrentMemory (BasicMem X86_64))
        showcaseRetLoc).run =
      ITree.vis (E := MiniRustSig (BasicProvenance Unit))
          (MiniRustReq.pick .int (some showcaseAllocDistr) (showcasePickPred [showcaseFnAlloc fnAddr]))
        (fun retResp => ITree.ret (.ok (
          { func := showcaseMainFn,
            locals := { entries := [(showcaseRetLoc,
              { addr := retResp.val, provenance := some (⟨1⟩, ()) })] },
            stack_pop_action := .BottomOfStack,
            next_block := showcaseMainFn.start,
            next_stmt := 0,
            extra := () },
          showcaseInitMem fnAddr retResp.val))) := by
  have hdead : (StackFrame.storageDead
      ({ func := showcaseMainFn, locals := SpecMap.empty, stack_pop_action := .BottomOfStack,
         next_block := showcaseMainFn.start, next_stmt := 0, extra := () } : StackFrame (BasicMem X86_64))
      ({ memory := { allocations := [showcaseFnAlloc fnAddr] }, active_accesses := [], next_access_id := 0 } :
        ConcurrentMemory (BasicMem X86_64))
      showcaseRetLoc : ResultPanicM _) = Pure.pure
        ({ func := showcaseMainFn, locals := SpecMap.empty, stack_pop_action := .BottomOfStack,
           next_block := showcaseMainFn.start, next_stmt := 0, extra := () },
         ({ memory := { allocations := [showcaseFnAlloc fnAddr] },
            active_accesses := [], next_access_id := 0 } : ConcurrentMemory (BasicMem X86_64))) := by
    unfold StackFrame.storageDead
    have hty : (liftM (showcaseMainFn.locals.indexAtM showcaseRetLoc) : ResultPanicM Ty) =
        Pure.pure unitTy := rfl
    have hlay : (liftM (unitTy.layout X86_64) : ResultPanicM LayoutStrategy) =
        Pure.pure (.Sized Size.ZERO Align.ONE) := rfl
    dsimp only [Memory.T]
    erw [hty, pure_bind, hlay]
    rfl
  unfold StackFrame.storageLive
  dsimp only [Memory.T]
  erw [hdead, pure_bind]
  have hty : (liftM (showcaseMainFn.locals.indexAtM showcaseRetLoc) :
      NdResultM (BasicProvenance Unit) Ty) = Pure.pure unitTy := rfl
  have hlay : (liftM (unitTy.layout X86_64) :
      NdResultM (BasicProvenance Unit) LayoutStrategy) = Pure.pure (.Sized Size.ZERO Align.ONE) := rfl
  have hsz : (liftM (LayoutStrategy.expectSize (.Sized Size.ZERO Align.ONE)
      "WF ensures all locals are sized") : NdResultM (BasicProvenance Unit) Size) =
      Pure.pure Size.ZERO := rfl
  have hal : (liftM (LayoutStrategy.expectAlign (.Sized Size.ZERO Align.ONE)
      "WF ensures all locals are sized") : NdResultM (BasicProvenance Unit) Align) =
      Pure.pure Align.ONE := rfl
  erw [hty, pure_bind, hlay, pure_bind, hsz, pure_bind, hal, pure_bind]
  change (ExceptT.run _) = _
  erw [ExceptT.run_bind]
  rw [showcase_alloc_ret_eq fnAddr]
  rfl

private theorem showcase_newThread_eq (fnAddr : Int) :
    (Machine.newThread (M := BasicMem X86_64)
        ({ prog := heapAndStackShowcaseProg
           mem := { memory := { allocations := [showcaseFnAlloc fnAddr] }, active_accesses := [], next_access_id := 0 }
           intptrcast := IntPtrCast.new
           global_ptrs := SpecMap.empty
           fn_ptrs := SpecMap.empty.insertOnly showcaseFnName { addr := fnAddr, provenance := some (⟨0⟩, ()) }
           vtable_ptrs := SpecMap.empty
           threads := []
           pending := []
           locks := []
           active_thread := 0
           stdout := .Stdout
           stderr := .Stderr } : Machine (BasicMem X86_64))
        showcaseMainFn ([] : SpecList (Value (BasicProvenance Unit) × Ty))).run =
      ITree.vis (E := MiniRustSig (BasicProvenance Unit))
          (MiniRustReq.pick .int (some showcaseAllocDistr) (showcasePickPred [showcaseFnAlloc fnAddr]))
        (fun retResp => ITree.ret (.ok (0, showcaseInitMachine fnAddr retResp.val))) := by
  unfold Machine.newThread Machine.createFrame GlobalEnv.createFrame
  dsimp only [Memory.new_call, Memory.T]
  erw [ExceptT.run_bind]
  erw [ExceptT.run_bind]
  erw [ExceptT.run_bind]
  erw [showcase_storageLive_ret_eq fnAddr]
  dsimp only [Bind.bind, Monad.toBind, ITree.bind]
  congr 1; funext retResp
  dsimp only [showcaseMainFn]
  simp only [forIn, List.forIn'_nil, List.zip_nil_left]
  have hretTy : (liftM (SpecMap.indexAtM ({ entries := [(showcaseRetLoc, unitTy),
      (showcasePtrLoc, rawPtrTy), (showcaseValLoc, i32Ty)] } : SpecMap LocalName Ty) showcaseRetLoc) :
      NdResultM (BasicProvenance Unit) Ty) = Pure.pure unitTy := rfl
  have hcompat : (liftM (checkAbiCompatibility unitTy unitTy) :
      NdResultM (BasicProvenance Unit) Bool) = Pure.pure true := by
    rw [showcase_checkAbi_unitTy]; rfl
  erw [hretTy]
  dsimp only [Pure.pure, ExceptT.pure, ExceptT.bind, ExceptT.mk, ExceptT.run,
    Bind.bind, Monad.toBind, ITree.pure, ITree.bind, ExceptT.bindCont]
  erw [hcompat]
  rfl

private theorem machine_new_showcase_eq :
    (Machine.new (BasicMem X86_64) heapAndStackShowcaseProg () .Stdout .Stderr).run =
      ITree.vis (E := MiniRustSig (BasicProvenance Unit))
          (MiniRustReq.pick .int (some showcaseAllocDistr) (showcasePickPred []))
        (fun fnResp =>
          ITree.vis (E := MiniRustSig (BasicProvenance Unit))
              (MiniRustReq.pick .int (some showcaseAllocDistr)
                (showcasePickPred [showcaseFnAlloc fnResp.val]))
            (fun retResp =>
              ITree.ret (.ok (showcaseInitMachine fnResp.val retResp.val)))) := by
  unfold Machine.new
  dsimp only [Memory.T]
  rw [heapAndStackShowcaseProg_wf]
  dsimp only [heapAndStackShowcaseProg]
  simp only [forIn, List.forIn'_nil, List.forIn'_cons, pure_bind, bind_assoc]
  erw [ExceptT.run_bind]
  rw [showcase_alloc_fn_eq]
  dsimp only [Bind.bind, Monad.toBind, ITree.bind]
  congr 1; funext fnResp
  have hfn : (liftM (SpecMap.indexAtM { entries := [(showcaseFnName, showcaseMainFn)] } showcaseFnName) :
      NdResultM (BasicProvenance Unit) Function) = Pure.pure showcaseMainFn := rfl
  erw [ExceptT.run_bind, hfn]
  dsimp only [Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run, ITree.pure, ITree.bind, ExceptT.bindCont]
  change (ExceptT.run _) = _
  erw [ExceptT.run_bind, showcase_newThread_eq fnResp.val]
  rfl

private theorem showcasePickPred_props (allocs : List (Allocation Unit Unit)) (addr : Int)
    (h : showcasePickPred allocs addr = true) :
    0 < addr ∧ Align.ONE.isAligned addr = true ∧
    SpecInt.inBounds (addr + 0) .Unsigned (Target.ptrSize X86_64) = true := by
  unfold showcasePickPred Size.ZERO Size.bytes at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hnpos
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hnin
        have hin : SpecInt.inBounds (addr + 0) .Unsigned (Target.ptrSize X86_64) = true := by
          cases hb : SpecInt.inBounds (addr + 0) .Unsigned (Target.ptrSize X86_64)
          · erw [hb] at hnin; contradiction
          · rfl
        refine ⟨by omega, ?_, hin⟩
        simp [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat]
        exact Int.emod_one addr

private theorem basicMemWf_showcaseInit (fnAddr retAddr : Int)
    (hfn : showcasePickPred [] fnAddr = true)
    (hret : showcasePickPred [showcaseFnAlloc fnAddr] retAddr = true) :
    BasicMemWf X86_64 (showcaseInitMem fnAddr retAddr).memory := by
  have h0 := showcasePickPred_props [] fnAddr hfn
  have h1 := showcasePickPred_props [showcaseFnAlloc fnAddr] retAddr hret
  intro i hi
  rcases i with _ | _ | k
  · dsimp only [showcaseInitMem, showcaseFnAlloc, Size.ZERO, Size.bytesNat, List.replicate,
      Allocation.size, Size.fromBytesConst, List.length_nil]
    exact ⟨h0.1, h0.2.1, Int.le_refl 0, rfl, h0.2.2⟩
  · dsimp only [showcaseInitMem, showcaseRetAlloc, Size.ZERO, Size.bytesNat, List.replicate,
      Allocation.size, Size.fromBytesConst, List.length_nil]
    exact ⟨h1.1, h1.2.1, Int.le_refl 0, rfl, h1.2.2⟩
  · exfalso; simp [showcaseInitMem] at hi; omega

private theorem basicMemInterp_two_zero_allocs
    {GF : BundledGFunctors} (G : BasicMemGS X86_64 GF) (fnAddr retAddr : Int)
    (hfn : showcasePickPred [] fnAddr = true)
    (hret : showcasePickPred [showcaseFnAlloc fnAddr] retAddr = true) :
    basicMemInterp (G := G) X86_64 ⟨ConcurrentMemory.new (), IntPtrCast.new⟩ ⊢
      |==> basicMemInterp (G := G) X86_64 ⟨showcaseInitMem fnAddr retAddr, IntPtrCast.new⟩ := by
  unfold basicMemInterp
  dsimp only [ConcurrentMemory.new, Memory.new, BasicMemory.new, SpecList.empty, showcaseInitMem]
  iintro ⟨%_, Hbytes, Hinfo, Hfree, Hexp, #HexpFrags, %tickets, %hmatch, Htickets, HtkOwned⟩
  have hb0 : allocsBytesMap ([] : List (Allocation Unit Unit)) = ∅ := rfl
  have hb2 : allocsBytesMap [showcaseFnAlloc fnAddr, showcaseRetAlloc retAddr] = ∅ := rfl
  have hi0 : allocsInfoMap ([] : List (Allocation Unit Unit)) = ∅ := rfl
  have hi2 : allocsInfoMap [showcaseFnAlloc fnAddr, showcaseRetAlloc retAddr] =
      Iris.Std.insert (Iris.Std.insert (∅ : AllocMap InfoVal) (1 : Int)
        (.Stack, retAddr, (showcaseRetAlloc retAddr).size, Align.ONE))
        (0 : Int) (.Function, fnAddr, (showcaseFnAlloc fnAddr).size, Align.ONE) := rfl
  have hf0 : allocsFreeMap ([] : List (Allocation Unit Unit)) = ∅ := rfl
  have hf2 : allocsFreeMap [showcaseFnAlloc fnAddr, showcaseRetAlloc retAddr] =
      Iris.Std.insert (Iris.Std.insert (∅ : AllocMap FreeVal) (1 : Int)
        (some (.Stack, (showcaseRetAlloc retAddr).size)))
        (0 : Int) (some (.Function, (showcaseFnAlloc fnAddr).size)) := rfl
  rw [hb0, hi0, hf0]
  imod ghost_map_insert (1 : Int) (.Stack, retAddr, (showcaseRetAlloc retAddr).size, Align.ONE)
    (LawfulPartialMap.get?_empty (M := AllocMap) 1) $$ Hinfo with ⟨Hinfo, _⟩
  imod ghost_map_insert (0 : Int) (.Function, fnAddr, (showcaseFnAlloc fnAddr).size, Align.ONE)
    (by rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (by decide),
      LawfulPartialMap.get?_empty]) $$ Hinfo with ⟨Hinfo, _⟩
  imod ghost_map_insert (1 : Int) (some (.Stack, (showcaseRetAlloc retAddr).size))
    (LawfulPartialMap.get?_empty (M := AllocMap) 1) $$ Hfree with ⟨Hfree, _⟩
  imod ghost_map_insert (0 : Int) (some (.Function, (showcaseFnAlloc fnAddr).size))
    (by rw [LawfulPartialMap.get?_insert_ne (M := AllocMap) (by decide),
      LawfulPartialMap.get?_empty]) $$ Hfree with ⟨Hfree, _⟩
  imodintro
  rw [hb2, hi2, hf2]
  isplitr; · ipureintro; exact basicMemWf_showcaseInit fnAddr retAddr hfn hret
  isplitl [Hbytes]; · iexact Hbytes
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  isplitl [Hexp]; · iexact Hexp
  isplitr [Htickets HtkOwned]; · iexact HexpFrags
  iexists tickets
  isplitr; · ipureintro; exact ⟨(fun _ _ h => nomatch h), hmatch.2⟩
  isplitl [Htickets]; · iexact Htickets
  iexact HtkOwned

private theorem showcase_init_wp [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] :
    ⊢@{IProp MiniRustFullGF} |={⊤}=>
      ∃ (G : BasicMemGS X86_64 MiniRustFullGF),
        iwp_itree (base_iHandler (BasicProvenance Unit)) TermOkModLeakPost
          (Machine.new (BasicMem X86_64) heapAndStackShowcaseProg () .Stdout .Stderr).run
          (fun m₀ => iprop(∃ t₀,
            ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧ m₀.active_thread = 0⌝ ∗
            basicMemInterp (G := G) X86_64 ⟨m₀.mem, m₀.intptrcast⟩ ∗
            iwp_thread_steps (seqNoLockConc_iHandler (BasicMem X86_64))
              (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))
              TermOkModLeakPost m₀.toGlobalEnv t₀)) := by
  imod (basicMemInterp_init X86_64 (GF := MiniRustFullGF)) with ⟨%G, Hinit⟩
  imodintro
  iexists G
  rw [machine_new_showcase_eq]
  dsimp only [iwp_itree, base_iHandler]
  imodintro; iintro %fnResp
  imodintro; iintro %retResp
  imod basicMemInterp_two_zero_allocs G fnResp.val retResp.val
    fnResp.property retResp.property $$ Hinit with Hmem
  imodintro
  iexists (mkShowcaseThread showcaseBb0 0
    (mkLocs1 { addr := retResp.val, provenance := some (⟨1⟩, ()) }))
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  isplitl [Hmem]; · dsimp only [showcaseInitMachine]; iexact Hmem
  iapply showcase_thread_steps
  unfold ShowcaseInv
  ileft
  iexists { addr := retResp.val, provenance := some (⟨1⟩, ()) }
  ipureintro; rfl

end ShowcaseProof

/-- Whole-program adequacy showcase (`Machine.SafeProgramModLeak`) for `heapAndStackShowcaseProg`. -/
theorem heapAndStackShowcase_safe_modLeak
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (GF := MiniRustFullGF) (basicMemInterp X86_64) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit))
        TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem X86_64)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ) :
    Machine.SafeProgramModLeak (BasicMem X86_64) heapAndStackShowcaseProg () :=
  minirust_iris_adequacy_modLeak heapAndStackShowcaseProg hRaceMemSound hExpand
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] => showcase_init_wp)

/-- Whole-program adequacy showcase (`Machine.step`) for `heapAndStackShowcaseProg`. -/
theorem heapAndStackShowcase_safe_step
    (hRaceMemSound : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF],
      StatefulHandlerSound (GF := MiniRustFullGF) (basicMemInterp X86_64) SharedMem.handleRaceMemCastReq
        (raceMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))
        (base_iHandler (BasicProvenance Unit))
        TermOkModLeakPost)
    (hExpand : ∀ [InvGS_gen .hasNoLC MiniRustFullGF] [BasicMemGS X86_64 MiniRustFullGF]
      [OutputGS MiniRustFullGF] (H_conc : iHandler (ConcSig (BasicMem X86_64)) MiniRustFullGF)
      {α : Type} (t : ITree (LangStepSig (BasicMem X86_64)) (Except TerminationInfo α))
      (Φ : α → IProp MiniRustFullGF),
      iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) H_conc)
          (basicMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost t Φ ⊢
        iwp_itree (iHandler.sum (iHandler.sum (base_iHandler (BasicProvenance Unit)) (raceConc_iHandler H_conc))
          (raceMem_iHandler X86_64 (TermOkModLeakPost .MemoryLeak))) TermOkModLeakPost (expandNonAtomic t) Φ) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem X86_64) heapAndStackShowcaseProg () .Stdout .Stderr).run :=
  minirust_iris_adequacy_step heapAndStackShowcaseProg hRaceMemSound hExpand
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] => showcase_init_wp)

end HeapAndStackShowcase

end MiniRust.Iris
