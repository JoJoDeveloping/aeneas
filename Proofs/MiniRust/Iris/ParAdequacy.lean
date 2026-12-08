import Proofs.MiniRust.Iris.MachineAdequacy
import Proofs.MiniRust.Iris.MachineInit
import Proofs.MiniRust.Iris.ConcLangWP

/-!
# Closed Multi-Threaded & Single-Threaded `IrisITree` Adequacy (`MiniRust.Iris.ParAdequacy`)

Provides parameter-free user-facing adequacy theorems built directly on
`MachineAdequacy.minirust_iris_machine_adequacy_io_lc` and `MachineInit.iwp_machine_new`:
- `minirust_iris_par_verify_io_step_lc` (open-functor I/O adequacy with `numLC` user later credits)
- `minirust_iris_par_verify_io_step_gen` / `minirust_iris_par_verify_io_step` (0-LC I/O adequacy)
- `minirust_iris_par_verify_step_gen` / `minirust_iris_par_verify_step` (non-IO into `TermOkModLeakAndDeadlock`)
- `minirust_iris_verify_io_step_gen` / `minirust_iris_verify_io_step` / `minirust_iris_verify_step_gen` /
  `minirust_iris_verify_step` (single-threaded convenience wrappers into `TermOkModLeak`)

Callers never mention `Machine.new`, `basicMemInterp`, `concInv`, or `BottomOfStackOnlyAtZero`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Iris.Std _root_.IrisITree
open Specr MiniRust

section ParVerifyAdequacy

/-- Open-functor, parameter-free multi-threaded `IrisITree` adequacy theorem with full I/O
tracking and `numLC` user later credits into `Machine.step`. -/
theorem minirust_iris_par_verify_io_step_lc {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (numLC : Nat)
    (TermPost : ∀ [InvGS GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS GF] [OutputGS GF]
        [ThreadStatusGS GF] [ParLockGS GF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ £ numLC -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run := by
  refine minirust_iris_machine_adequacy_io_lc (GF := GF) prog numLC TermPost TermOk hTerm ?_
  intro Hinv Hout Hts Hlk
  letI := Hinv
  letI := Hout
  letI := Hts
  letI := Hlk
  let TP : TerminationInfo → IProp GF := @TermPost Hinv Hout Hts Hlk
  iintro ⟨Hlc, Hout0, Herr0, Htc, _Hts0, Hlk_cnt⟩
  iapply (iwp_machine_new (hlc := .hasLC) (GF := GF) T prog .Stdout .Stderr TP hInit
    (fun [Gmem : BasicMemGS T GF] m₀ =>
      letI := Gmem
      iprop(∃ t₀,
        ⌜m₀.threads = [t₀] ∧ m₀.pending = [none] ∧ t₀.state = .Enabled ∧
         m₀.locks = [] ∧ BottomOfStackOnlyAtZero t₀⌝ ∗
        @basicMemInterp T _ GF Gmem ⟨m₀.mem, m₀.intptrcast⟩ ∗
        @threadWP T _ .hasLC GF Hinv Gmem Hout Hts Hlk m₀.toGlobalEnv TP 0 t₀)))
  iintro %Gmem %m₀ %start_fn %ret_ty %t₀ %retPtr %retId %hpost Hmem Hres
  iexists t₀
  isplitr
  · ipureintro
    refine ⟨hpost.threads_eq, hpost.pending_eq, hpost.t0_state_eq, hpost.locks_eq, ?_⟩
    intro idx hlt hpos _
    rw [hpost.t0_stack_eq] at hlt
    simp at hlt
    omega
  isplitl [Hmem]; · iexact Hmem
  ihave Hth := @hWP Hinv Gmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId
    $$ Hlc [] Hres Htc Hlk_cnt Hout0 Herr0
  · ipureintro; exact hpost
  iexact Hth

/-- Open-functor, parameter-free multi-threaded `IrisITree` adequacy theorem with full I/O
tracking (`numLC := 0`). -/
theorem minirust_iris_par_verify_io_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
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
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_lc (GF := GF) prog hInit 0 TermPost TermOk hTerm
    (fun {Hinv Hmem Hout Hts Hlk} m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro _ %hpost Hres Htc Hlk Hout0 Herr0
      ihave Hth := @hWP Hinv Hmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId
        $$ [] Hres Htc Hlk Hout0 Herr0
      · ipureintro; exact hpost
      iexact Hth)

/-- Closed, parameter-free multi-threaded `IrisITree` adequacy theorem with full I/O tracking
into `Machine.step`. -/
theorem minirust_iris_par_verify_io_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (TermPost : ∀ [InvGS MiniRustParGF] [OutputGS MiniRustParGF]
      [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF],
      TerminationInfo → IProp MiniRustParGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS MiniRustParGF] [OutputGS MiniRustParGF]
        [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS MiniRustParGF] [BasicMemGS T MiniRustParGF]
        [OutputGS MiniRustParGF] [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (GF := MiniRustParGF) prog hInit TermPost TermOk hTerm hWP

/-- Open-functor, parameter-free non-IO multi-threaded adequacy corollary into
`Machine.TermOkModLeakAndDeadlock`. -/
theorem minirust_iris_par_verify_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources (GF := GF) T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        threadWP m₀.toGlobalEnv (TermOkModLeakAndDeadlockPost (GF := GF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  SafeStepsIO.toSafeSteps <|
    minirust_iris_par_verify_io_step_gen (GF := GF) prog hInit
      (fun {_ _ _ _} => TermOkModLeakAndDeadlockPost (GF := GF))
      (fun info _ _ => Machine.TermOkModLeakAndDeadlock info)
      (fun info _ _ => by
        unfold TermOkModLeakAndDeadlockPost
        iintro ⟨_, %h⟩; imodintro; ipureintro; exact h)
      (fun {Hinv Hmem Hout Hts Hlk} m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro %hpost Hres Htc Hlk _ _
        ihave Hth := @hWP Hinv Hmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId
          $$ [] Hres Htc Hlk
        · ipureintro; exact hpost
        iexact Hth)

/-- Closed, parameter-free non-IO multi-threaded adequacy corollary into
`Machine.TermOkModLeakAndDeadlock`. -/
theorem minirust_iris_par_verify_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS MiniRustParGF] [BasicMemGS T MiniRustParGF]
        [OutputGS MiniRustParGF] [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      ⊢ ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources (GF := MiniRustParGF) T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        threadWP m₀.toGlobalEnv (TermOkModLeakAndDeadlockPost (GF := MiniRustParGF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeakAndDeadlock
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_step_gen (GF := MiniRustParGF) prog hInit hWP

/-- Open-functor single-threaded/lock-free I/O adequacy wrapper (dropping `thread_count`/`par_lock_count`). -/
theorem minirust_iris_verify_io_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program)
    (TermPost : ∀ [InvGS GF] [OutputGS GF], TerminationInfo → IProp GF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hInit : prog.InitOk T = true)
    (hTerm : ∀ [InvGS GF] [OutputGS GF] (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        output_is .Stdout "" ∗ output_is .Stderr "" ∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (GF := GF) prog hInit
    (fun {_ _ _ _} => TermPost) TermOk
    (fun {_ _ _ _} info out err => hTerm info out err)
    (fun {Hinv Hmem Hout Hts Hlk} m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres _ _ Hout0 Herr0
      iapply (@hWP Hinv Hmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId)
      isplitr; · ipureintro; exact hpost
      isplitl [Hout0]; · iexact Hout0
      isplitl [Herr0]; · iexact Herr0
      iexact Hres)

/-- Closed single-threaded/lock-free I/O adequacy wrapper. -/
theorem minirust_iris_verify_io_step {T : Type} [Target T]
    (prog : Program)
    (TermPost : ∀ [InvGS MiniRustParGF] [OutputGS MiniRustParGF],
      TerminationInfo → IProp MiniRustParGF)
    (TermOk : TerminationInfo → String → String → Prop)
    (hInit : prog.InitOk T = true)
    (hTerm : ∀ [InvGS MiniRustParGF] [OutputGS MiniRustParGF]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS MiniRustParGF] [BasicMemGS T MiniRustParGF]
        [OutputGS MiniRustParGF] [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        output_is .Stdout "" ∗ output_is .Stderr "" ∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        threadWP m₀.toGlobalEnv TermPost 0 t₀) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_verify_io_step_gen (GF := MiniRustParGF) prog TermPost TermOk hInit hTerm hWP

/-- Open-functor single-threaded non-IO adequacy wrapper into `Machine.TermOkModLeak`. -/
theorem minirust_iris_verify_step_gen {GF : BundledGFunctors}
    [InvGpreS GF] [BasicMemPreG GF] [OutputPreG GF]
    [ThreadStatusPreG GF] [ParLockPreG GF] [TokenG GF]
    {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        prog_init_resources (GF := GF) T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        threadWP m₀.toGlobalEnv (TermOkModLeakPost (GF := GF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  SafeStepsIO.toSafeSteps <|
    minirust_iris_verify_io_step_gen (GF := GF) prog
      (fun {_ _} => TermOkModLeakPost (GF := GF))
      (fun info _ _ => Machine.TermOkModLeak info)
      hInit
      (fun info _ _ => by
        unfold TermOkModLeakPost
        iintro ⟨_, %h⟩; imodintro; ipureintro; exact h)
      (fun {Hinv Hmem Hout Hts Hlk} m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro ⟨%hpost, _, _, Hres⟩
        iapply (@hWP Hinv Hmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId)
        isplitr; · ipureintro; exact hpost
        iexact Hres)

/-- Closed single-threaded non-IO adequacy wrapper into `Machine.TermOkModLeak`. -/
theorem minirust_iris_verify_step {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (hWP : ∀ [InvGS MiniRustParGF] [BasicMemGS T MiniRustParGF]
        [OutputGS MiniRustParGF] [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      iprop(⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ ∗
        prog_init_resources (GF := MiniRustParGF) T m₀.toGlobalEnv ret_ty retPtr retId) ⊢
        threadWP m₀.toGlobalEnv (TermOkModLeakPost (GF := MiniRustParGF)) 0 t₀) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_verify_step_gen (GF := MiniRustParGF) prog hInit hWP

end ParVerifyAdequacy

section ExtendHasLCSmoke

private noncomputable def smokeExtraGF : Nat → GFunctor
  | 0 => ⟨TokenF⟩
  | _ => ⟨constOF Unit⟩

/-- Sanity-check theorem verifying `minirust_iris_par_verify_io_step_lc` instantiates cleanly
with `extendMiniRustParGF` carrying a custom extra functor slot and user later credits. -/
theorem extendMiniRustParGF_hasLC_smoke {T : Type} [Target T]
    (prog : Program) (hInit : prog.InitOk T = true)
    (numLC : Nat)
    (TermPost : ∀ [InvGS (extendMiniRustParGF smokeExtraGF)]
      [OutputGS (extendMiniRustParGF smokeExtraGF)]
      [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
      [ParLockGS (extendMiniRustParGF smokeExtraGF)],
      TerminationInfo → IProp (extendMiniRustParGF smokeExtraGF))
    (TermOk : TerminationInfo → String → String → Prop)
    (hTerm : ∀ [InvGS (extendMiniRustParGF smokeExtraGF)]
        [OutputGS (extendMiniRustParGF smokeExtraGF)]
        [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
        [ParLockGS (extendMiniRustParGF smokeExtraGF)]
        (info : TerminationInfo) (out err : String),
      iprop(output_interp out err ∗ TermPost info) ⊢ |={⊤}=> ⌜TermOk info out err⌝)
    (hWP : ∀ [InvGS (extendMiniRustParGF smokeExtraGF)]
        [BasicMemGS T (extendMiniRustParGF smokeExtraGF)]
        [OutputGS (extendMiniRustParGF smokeExtraGF)]
        [ThreadStatusGS (extendMiniRustParGF smokeExtraGF)]
        [ParLockGS (extendMiniRustParGF smokeExtraGF)]
        (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : Ty)
        (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId),
      (let _ : ElemG (extendMiniRustParGF smokeExtraGF) TokenF :=
        extendMiniRustParGF_extra smokeExtraGF 0 rfl;
      ⊢ £ numLC -∗
        ⌜MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId⌝ -∗
        prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
        thread_count 1 -∗
        par_lock_count 0 -∗
        output_is .Stdout "" -∗
        output_is .Stderr "" -∗
        threadWP m₀.toGlobalEnv TermPost 0 t₀)) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem T) prog () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_lc (GF := extendMiniRustParGF smokeExtraGF)
    prog hInit numLC TermPost TermOk hTerm
    (fun {Hinv Hmem Hout Hts Hlk} m₀ start_fn ret_ty t₀ retPtr retId =>
      @hWP Hinv Hmem Hout Hts Hlk m₀ start_fn ret_ty t₀ retPtr retId)

end ExtendHasLCSmoke

end MiniRust.Iris
