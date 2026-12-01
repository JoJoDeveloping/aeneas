import MiniRust.Iris.MachineInit
import MiniRust.Iris.ParConc
import MiniRust.Iris.ConcLangWP

/-!
# Closed Multi-Threaded Iris Adequacy (`MiniRust.Iris.ParAdequacy`)

Provides the unified ghost-functor bundle `MiniRustParGF` (extending `MiniRustFullGF`
with `ThreadStatusPreG` and `ParLockPreG`) and closed, parameter-free user-facing
multi-threaded adequacy theorems:
- `minirust_iris_par_verify_io_step` (full I/O-tracking safety over `Machine.step`)
- `minirust_iris_par_verify_step` (non-IO corollary into `Machine.TermOkModLeakAndDeadlock`)

Callers never see `Machine.new`, `basicMemInterp`, or `parConc_state_interp`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section UnifiedParGF

/-- Unified `BundledGFunctors` extending `MiniRustFullGF` (slots 0–10) with
`ThreadStatusPreG` (slots 11, 16) and `ParLockPreG` (slots 12–16). -/
noncomputable def MiniRustParGF : BundledGFunctors := fun n =>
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
  | 11 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO ThreadStatus)) SeqLockMapF)⟩
  | 12 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO LockState)) SeqLockMapF)⟩
  | 13 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO LockState)) SeqLockMapF)⟩
  | 14 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO (Option ThreadId))) SeqLockMapF)⟩
  | 15 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO (Option ThreadId))) SeqLockMapF)⟩
  | 16 => ⟨constOF (HeapView Nat (Agree (_root_.Iris.DiscreteO Nat)) SeqLockMapF)⟩
  | 17 => ⟨constOF (HeapView AccessId (Agree (_root_.Iris.DiscreteO AccessTicket)) TicketMap)⟩
  | _ => ⟨constOF Unit⟩

instance : WsatGpreS MiniRustParGF where
  inv := { τ := 0, transp := by unfold MiniRustParGF; rfl }
  enabled := { τ := 1, transp := by unfold MiniRustParGF; rfl }
  disabled := { τ := 2, transp := by unfold MiniRustParGF; rfl }

instance : LcGpreS MiniRustParGF where
  lc_elem := { τ := 3, transp := by unfold MiniRustParGF; rfl }

instance : InvGpreS MiniRustParGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance : BasicMemPreG MiniRustParGF where
  bytesG := { elem := { τ := 4, transp := by unfold MiniRustParGF; rfl } }
  infoG := { elem := { τ := 5, transp := by unfold MiniRustParGF; rfl } }
  freeG := { elem := { τ := 6, transp := by unfold MiniRustParGF; rfl } }
  expG := { elem := { τ := 7, transp := by unfold MiniRustParGF; rfl } }
  ticketsG := { elem := { τ := 17, transp := by unfold MiniRustParGF; rfl } }

instance : TokenG MiniRustParGF where
  elemG := { τ := 9, transp := by unfold MiniRustParGF; rfl }

instance : SeqLockPreG MiniRustParGF where
  lock_map_pre := { elem := { τ := 8, transp := by unfold MiniRustParGF; rfl } }
  lock_tok_pre := inferInstance

instance : OutputPreG MiniRustParGF where
  elem := { τ := 10, transp := by unfold MiniRustParGF; rfl }

instance : ThreadStatusPreG MiniRustParGF where
  status_pre := { elem := { τ := 11, transp := by unfold MiniRustParGF; rfl } }
  count_pre := { elem := { τ := 16, transp := by unfold MiniRustParGF; rfl } }

instance : ParLockPreG MiniRustParGF where
  phys_lock_pre := { elem := { τ := 12, transp := by unfold MiniRustParGF; rfl } }
  logical_lock_pre := { elem := { τ := 13, transp := by unfold MiniRustParGF; rfl } }
  woken_tok_pre := { elem := { τ := 14, transp := by unfold MiniRustParGF; rfl } }
  owner_tok_pre := { elem := { τ := 15, transp := by unfold MiniRustParGF; rfl } }
  lock_count_pre := { elem := { τ := 16, transp := by unfold MiniRustParGF; rfl } }

/-- Extensible `BundledGFunctors` matching `MiniRustParGF` on slots `0..17` and delegating
slots `18 + k` to user-supplied `extra k`. -/
noncomputable def extendMiniRustParGF (extra : Nat → GFunctor) : BundledGFunctors := fun n =>
  if n < 18 then MiniRustParGF n else extra (n - 18)

/-- Build an `ElemG (extendMiniRustParGF extra) F` instance for user functor slot `18 + k`. -/
@[instance_reducible]
def extendMiniRustParGF_extra (extra : Nat → GFunctor) (k : Nat)
    {F : OFunctorPre} [RFunctorContractive F] [RFunctorAffine F]
    (h : extra k = ⟨F⟩) :
    ElemG (extendMiniRustParGF extra) F where
  τ := 18 + k
  transp := by
    have hnot : ¬ (18 + k < 18) := by omega
    simp [extendMiniRustParGF, hnot, h]

instance {extra : Nat → GFunctor} : WsatGpreS (extendMiniRustParGF extra) where
  inv := { τ := 0, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }
  enabled := { τ := 1, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }
  disabled := { τ := 2, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : LcGpreS (extendMiniRustParGF extra) where
  lc_elem := { τ := 3, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : InvGpreS (extendMiniRustParGF extra) where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance {extra : Nat → GFunctor} : BasicMemPreG (extendMiniRustParGF extra) where
  bytesG := { elem := { τ := 4, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  infoG := { elem := { τ := 5, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  freeG := { elem := { τ := 6, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  expG := { elem := { τ := 7, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  ticketsG := { elem := { τ := 17, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }

instance {extra : Nat → GFunctor} : TokenG (extendMiniRustParGF extra) where
  elemG := { τ := 9, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : SeqLockPreG (extendMiniRustParGF extra) where
  lock_map_pre := { elem := { τ := 8, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  lock_tok_pre := inferInstance

instance {extra : Nat → GFunctor} : OutputPreG (extendMiniRustParGF extra) where
  elem := { τ := 10, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl }

instance {extra : Nat → GFunctor} : ThreadStatusPreG (extendMiniRustParGF extra) where
  status_pre := { elem := { τ := 11, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  count_pre := { elem := { τ := 16, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }

instance {extra : Nat → GFunctor} : ParLockPreG (extendMiniRustParGF extra) where
  phys_lock_pre := { elem := { τ := 12, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  logical_lock_pre := { elem := { τ := 13, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  woken_tok_pre := { elem := { τ := 14, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  owner_tok_pre := { elem := { τ := 15, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }
  lock_count_pre := { elem := { τ := 16, transp := by unfold extendMiniRustParGF MiniRustParGF; rfl } }

end UnifiedParGF

section TermPostHelpers

private theorem iwp_itree_mono_term {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (H : iHandler E GF) (TermPost₁ TermPost₂ : TerminationInfo → IProp GF)
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info) :
    ∀ (t : ITree E (Except TerminationInfo α)) (Φ : α → IProp GF),
      iwp_itree H TermPost₁ t Φ ⊢ iwp_itree H TermPost₂ t Φ := by
  intro t
  induction t with
  | ret res =>
    intro Φ
    cases res with
    | ok a => dsimp only [iwp_itree]; exact .rfl
    | error info =>
      dsimp only [iwp_itree]
      exact BIFUpdate.mono (hTerm info)
  | vis q k ih =>
    intro Φ
    dsimp only [iwp_itree]
    iintro Hw
    imod Hw
    imodintro
    iapply H.mono $$ [] Hw
    iintro %r Hk
    iapply (ih r Φ)
    iexact Hk

private theorem iwp_steps_mono_term {E : EffectSig} {S : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (H : iHandler E GF) (TermPost₁ TermPost₂ : TerminationInfo → IProp GF)
    (step : S → ITree E (Except TerminationInfo S))
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info) (s : S) :
    iwp_steps H TermPost₁ step s ⊢ iwp_steps H TermPost₂ step s := by
  refine iwp_steps_coind_entails H TermPost₂ step (fun s => iwp_steps H TermPost₁ step s) ?_ s
  intro s'
  refine (iwp_steps_unfold H TermPost₁ step s').trans ?_
  exact iwp_itree_mono_term H TermPost₁ TermPost₂ hTerm (step s') _

private theorem termOkModLeakAndDeadlockPost_sound {GF : BundledGFunctors} (info : TerminationInfo) :
    TermOkModLeakAndDeadlockPost (GF := GF) info ⊢ ⌜Machine.TermOkModLeakAndDeadlock info⌝ :=
  .rfl

end TermPostHelpers

section ParVerifyAdequacy

/-- Open-functor, parameter-free user-facing multi-threaded Iris adequacy theorem with full I/O
tracking into `Machine.step` (generic over `hlc : HasLC` and `GF : BundledGFunctors`). Users never
mention `Machine.new`, `basicMemInterp`, or `parConc_state_interp`. -/
theorem minirust_iris_par_verify_io_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hDeadlock : ∀ [InvGS_gen hlc GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF],
      ⊢ TermPost .Deadlock)
    (hWP : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        par_thread_steps m₀.toGlobalEnv (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  let TermPost' : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      TerminationInfo → IProp GF :=
    fun [InvGS_gen hlc GF] [OutputGS GF] info =>
      iprop(∃ (Gts : ThreadStatusGS GF) (Gpl : ParLockGS GF),
        @TermPost _ _ Gts Gpl info)
  refine iwp_steps_io_adequacy_inv_gen (hlc := hlc) (GF := GF) "" "" TermPost' TermOk ?_
    (fun s => (Machine.step s).run)
    (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
    Machine.PendingNoPredict
    (machine_new_basicMem_finitelyBranchingTree prog .Stdout .Stderr)
    (machine_new_basicMem_pendingNoPredict prog .Stdout .Stderr)
    machine_step_basicMem_finitelyBranchingTree
    machine_step_basicMem_pendingNoPredict
    ?_
  · intro Hinv Hout info out err
    letI := Hinv
    letI := Hout
    iintro ⟨Hauth, %Gts, %Gpl, Ht⟩
    iapply (@hTerm Hinv Hout Gts Gpl info out err)
    isplitl [Hauth]; · iexact Hauth
    iexact Ht
  · intro Hinv Hout
    letI := Hinv
    letI := Hout
    iintro ⟨Hout0, Herr0⟩
    imod (@thread_status_init GF _) with ⟨%Gts, Hauth, Hstatus0, Htc⟩
    have hsplit :=
      letI : GhostMapG GF Nat ThreadStatus SeqLockMapF := Gts.status_pre
      (ghost_map_elem_fractional (GF := GF) (H := SeqLockMapF)
        Gts.thread_status_name 0 ThreadStatus.Running).fractional (Qp.half 1) (Qp.half 1)
    rw [Qp.half_add_half] at hsplit
    have hsplit_ts : @thread_status GF Gts 0 (.own 1) .Running ⊢
        @thread_status GF Gts 0 (.own (Qp.half 1)) .Running ∗
        @thread_status GF Gts 0 (.own (Qp.half 1)) .Running := by
      unfold thread_status
      exact hsplit.mp
    ihave ⟨Hhalf0, _⟩ := hsplit_ts $$ Hstatus0
    imod (@par_lock_init GF _) with ⟨%Gpl, Hlocks, Hlc⟩
    letI := Gts
    letI := Gpl
    let TP : TerminationInfo → IProp GF := @TermPost Hinv Hout Gts Gpl
    have hweak : ∀ info, TP info ⊢ @TermPost' Hinv Hout info := by
      intro info
      iintro Ht
      iexists Gts, Gpl
      iexact Ht
    ihave Hnew := iwp_machine_new (GF := GF) T prog .Stdout .Stderr TP hInit
      (fun [Gmem : BasicMemGS T GF] m₀ =>
        letI := Gmem
        iwp_steps (base_iHandler (BasicProvenance Unit)) (@TermPost' Hinv Hout)
          (fun s => (Machine.step s).run) m₀) $$ [Hout0 Herr0 Hauth Hhalf0 Hlocks Htc Hlc]
    · iintro %Gmem %m₀ %start_fn %ret_ty %t₀ %retPtr %retId %hpost Hmem Hres
      iapply (iwp_steps_mono_term (base_iHandler (BasicProvenance Unit)) TP (@TermPost' Hinv Hout)
        (fun s => (Machine.step s).run) hweak m₀)
      iapply (parConc_step_iwp_bridge m₀.toGlobalEnv (basicMemInterp T)
        (basicMem_iHandler T (TP .MemoryLeak))
        (raceMem_iHandler T (TP .MemoryLeak)) TP
        (raceMem_handler_sound T TP)
        (fun H_conc => iwp_expandNonAtomic T H_conc (TP .MemoryLeak) TP)
        (@hDeadlock Hinv Hout Gts Gpl)
        m₀ t₀ rfl hpost.threads_eq hpost.pending_eq hpost.t0_state_eq hpost.locks_eq)
      isplitl [Hmem]; · iexact Hmem
      isplitl [Hauth]; · iexact Hauth
      isplitl [Hhalf0]; · iexact Hhalf0
      isplitl [Hlocks]; · iexact Hlocks
      ihave Hsteps := @hWP Hinv Gmem Hout Gts Gpl m₀ start_fn ret_ty t₀ retPtr retId
        $$ [] Hres Htc Hlc Hout0 Herr0
      · ipureintro; exact hpost
      iexact Hsteps
    imod Hnew with ⟨%Gmem, Hitree⟩
    imodintro
    iapply (iwp_itree_mono_term (base_iHandler (BasicProvenance Unit)) TP (@TermPost' Hinv Hout)
      hweak _ _)
    iexact Hitree

/-- Open-functor, parameter-free user-facing multi-threaded Iris adequacy theorem with full I/O
tracking into `Machine.step` and `lcInit` initial later credits (generic over `hlc : HasLC` and
`GF : BundledGFunctors`). -/
theorem minirust_iris_par_verify_io_step_lc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true) (lcInit : Nat)
    (TermPost : ∀ [InvGS_gen hlc GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen hlc GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hDeadlock : ∀ [InvGS_gen hlc GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF],
      ⊢ TermPost .Deadlock)
    (hWP : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ £ lcInit -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        par_thread_steps m₀.toGlobalEnv (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  let TermPost' : ∀ [InvGS_gen hlc GF] [OutputGS GF],
      TerminationInfo → IProp GF :=
    fun [InvGS_gen hlc GF] [OutputGS GF] info =>
      iprop(∃ (Gts : ThreadStatusGS GF) (Gpl : ParLockGS GF),
        @TermPost _ _ Gts Gpl info)
  refine iwp_steps_io_adequacy_inv_lc (hlc := hlc) (GF := GF) lcInit "" "" TermPost' TermOk ?_
    (fun s => (Machine.step s).run)
    (Machine.new (BasicMem T) prog () .Stdout .Stderr).run
    Machine.PendingNoPredict
    (machine_new_basicMem_finitelyBranchingTree prog .Stdout .Stderr)
    (machine_new_basicMem_pendingNoPredict prog .Stdout .Stderr)
    machine_step_basicMem_finitelyBranchingTree
    machine_step_basicMem_pendingNoPredict
    ?_
  · intro Hinv Hout info out err
    letI := Hinv
    letI := Hout
    iintro ⟨Hauth, %Gts, %Gpl, Ht⟩
    iapply (@hTerm Hinv Hout Gts Gpl info out err)
    isplitl [Hauth]; · iexact Hauth
    iexact Ht
  · intro Hinv Hout
    letI := Hinv
    letI := Hout
    iintro ⟨HlcInit, Hout0, Herr0⟩
    imod (@thread_status_init GF _) with ⟨%Gts, Hauth, Hstatus0, Htc⟩
    have hsplit :=
      letI : GhostMapG GF Nat ThreadStatus SeqLockMapF := Gts.status_pre
      (ghost_map_elem_fractional (GF := GF) (H := SeqLockMapF)
        Gts.thread_status_name 0 ThreadStatus.Running).fractional (Qp.half 1) (Qp.half 1)
    rw [Qp.half_add_half] at hsplit
    have hsplit_ts : @thread_status GF Gts 0 (.own 1) .Running ⊢
        @thread_status GF Gts 0 (.own (Qp.half 1)) .Running ∗
        @thread_status GF Gts 0 (.own (Qp.half 1)) .Running := by
      unfold thread_status
      exact hsplit.mp
    ihave ⟨Hhalf0, _⟩ := hsplit_ts $$ Hstatus0
    imod (@par_lock_init GF _) with ⟨%Gpl, Hlocks, Hlc⟩
    letI := Gts
    letI := Gpl
    let TP : TerminationInfo → IProp GF := @TermPost Hinv Hout Gts Gpl
    have hweak : ∀ info, TP info ⊢ @TermPost' Hinv Hout info := by
      intro info
      iintro Ht
      iexists Gts, Gpl
      iexact Ht
    ihave Hnew := iwp_machine_new (GF := GF) T prog .Stdout .Stderr TP hInit
      (fun [Gmem : BasicMemGS T GF] m₀ =>
        letI := Gmem
        iwp_steps (base_iHandler (BasicProvenance Unit)) (@TermPost' Hinv Hout)
          (fun s => (Machine.step s).run) m₀) $$ [HlcInit Hout0 Herr0 Hauth Hhalf0 Hlocks Htc Hlc]
    · iintro %Gmem %m₀ %start_fn %ret_ty %t₀ %retPtr %retId %hpost Hmem Hres
      iapply (iwp_steps_mono_term (base_iHandler (BasicProvenance Unit)) TP (@TermPost' Hinv Hout)
        (fun s => (Machine.step s).run) hweak m₀)
      iapply (parConc_step_iwp_bridge m₀.toGlobalEnv (basicMemInterp T)
        (basicMem_iHandler T (TP .MemoryLeak))
        (raceMem_iHandler T (TP .MemoryLeak)) TP
        (raceMem_handler_sound T TP)
        (fun H_conc => iwp_expandNonAtomic T H_conc (TP .MemoryLeak) TP)
        (@hDeadlock Hinv Hout Gts Gpl)
        m₀ t₀ rfl hpost.threads_eq hpost.pending_eq hpost.t0_state_eq hpost.locks_eq)
      isplitl [Hmem]; · iexact Hmem
      isplitl [Hauth]; · iexact Hauth
      isplitl [Hhalf0]; · iexact Hhalf0
      isplitl [Hlocks]; · iexact Hlocks
      ihave Hsteps := @hWP Hinv Gmem Hout Gts Gpl m₀ start_fn ret_ty t₀ retPtr retId
        $$ HlcInit [] Hres Htc Hlc Hout0 Herr0
      · ipureintro; exact hpost
      iexact Hsteps
    imod Hnew with ⟨%Gmem, Hitree⟩
    imodintro
    iapply (iwp_itree_mono_term (base_iHandler (BasicProvenance Unit)) TP (@TermPost' Hinv Hout)
      hweak _ _)
    iexact Hitree

/-- Closed, parameter-free user-facing multi-threaded Iris adequacy theorem with full I/O tracking
into `Machine.step`. Users never mention `Machine.new`, `basicMemInterp`, or `parConc_state_interp`. -/
theorem minirust_iris_par_verify_io_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
      [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF], TerminationInfo → IProp MiniRustParGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
        [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hDeadlock : ∀ [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
        [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF],
      ⊢ TermPost .Deadlock)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS T MiniRustParGF]
        [OutputGS MiniRustParGF] [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        par_thread_steps m₀.toGlobalEnv (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (hlc := .hasNoLC) (GF := MiniRustParGF)
    prog hInit TermPost TermOk hTerm hDeadlock hWP

/-- Open-functor, parameter-free non-IO multi-threaded adequacy corollary into
`Machine.TermOkModLeakAndDeadlock` (generic over `hlc : HasLC` and `GF : BundledGFunctors`). -/
theorem minirust_iris_par_verify_step_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS_gen hlc GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources (GF := GF) T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        par_thread_steps m₀.toGlobalEnv
          (basicMem_iHandler T (TermOkModLeakAndDeadlockPost (GF := GF) .MemoryLeak))
          (TermOkModLeakAndDeadlockPost (GF := GF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  SafeStepsIO.toSafeSteps <|
    minirust_iris_par_verify_io_step_gen (hlc := hlc) (GF := GF) prog hInit
      (fun {_ _ _ _} => TermOkModLeakAndDeadlockPost (GF := GF))
      (fun info _ _ => Machine.TermOkModLeakAndDeadlock info)
      (fun info _ _ => by
        iintro ⟨_, H⟩; imodintro; iapply (termOkModLeakAndDeadlockPost_sound info) $$ H)
      (by
        intro _ _ _ _
        change ⊢ iprop(⌜Machine.TermOkModLeakAndDeadlock .Deadlock⌝ : IProp GF)
        ipureintro; trivial)
      (fun {Hinv Hmem Hout Gts Gpl} m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro %hpost Hres Htc Hlc _ _
        ihave Hsteps := @hWP Hinv Hmem Hout Gts Gpl m₀ start_fn ret_ty t₀ retPtr retId
          $$ [] Hres Htc Hlc
        · ipureintro; exact hpost
        iexact Hsteps)

/-- Closed, parameter-free non-IO multi-threaded adequacy corollary into
`Machine.TermOkModLeakAndDeadlock`. -/
theorem minirust_iris_par_verify_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS T MiniRustParGF]
        [OutputGS MiniRustParGF] [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources (GF := MiniRustParGF) T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        par_thread_steps m₀.toGlobalEnv
          (basicMem_iHandler T (TermOkModLeakAndDeadlockPost (GF := MiniRustParGF) .MemoryLeak))
          (TermOkModLeakAndDeadlockPost (GF := MiniRustParGF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_step_gen (hlc := .hasNoLC) (GF := MiniRustParGF) prog hInit hWP

end ParVerifyAdequacy

section ExtendHasLCSmoke

private noncomputable def smokeExtraGF : Nat → GFunctor
  | 0 => ⟨TokenF⟩
  | _ => ⟨constOF Unit⟩

/-- Sanity-check theorem verifying `minirust_iris_par_verify_io_step_gen` instantiates cleanly
with `hlc := .hasLC` and `extendMiniRustParGF` carrying a custom extra functor slot. -/
theorem extendMiniRustParGF_hasLC_smoke {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS_gen .hasLC (extendMiniRustParGF smokeExtraGF)]
      [OutputGS (extendMiniRustParGF smokeExtraGF)]
      [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
      [ParLockGS (extendMiniRustParGF smokeExtraGF)],
      TerminationInfo → IProp (extendMiniRustParGF smokeExtraGF))
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS_gen .hasLC (extendMiniRustParGF smokeExtraGF)]
        [OutputGS (extendMiniRustParGF smokeExtraGF)]
        [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
        [ParLockGS (extendMiniRustParGF smokeExtraGF)]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hDeadlock : ∀ [InvGS_gen .hasLC (extendMiniRustParGF smokeExtraGF)]
        [OutputGS (extendMiniRustParGF smokeExtraGF)]
        [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
        [ParLockGS (extendMiniRustParGF smokeExtraGF)],
      ⊢ TermPost .Deadlock)
    (hWP : ∀ [InvGS_gen .hasLC (extendMiniRustParGF smokeExtraGF)]
        [BasicMemGS T (extendMiniRustParGF smokeExtraGF)]
        [OutputGS (extendMiniRustParGF smokeExtraGF)]
        [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
        [ParLockGS (extendMiniRustParGF smokeExtraGF)]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      (let _ : ElemG (extendMiniRustParGF smokeExtraGF) TokenF :=
        extendMiniRustParGF_extra smokeExtraGF 0 rfl;
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        par_thread_steps m₀.toGlobalEnv (basicMem_iHandler T (TermPost .MemoryLeak)) TermPost 0 t₀)) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (hlc := .hasLC) (GF := extendMiniRustParGF smokeExtraGF)
    prog hInit TermPost TermOk hTerm hDeadlock
    (fun {Hinv Hmem Hout Gts Gpl} m₀ start_fn ret_ty t₀ retPtr retId =>
      @hWP Hinv Hmem Hout Gts Gpl m₀ start_fn ret_ty t₀ retPtr retId)

end ExtendHasLCSmoke

end MiniRust.Iris
