import Proofs.LLBC.IrisExt.UnwindExtWP
import Proofs.LLBC.IrisExt.DivergingCallWP
import Proofs.LLBC.LivePlaceExtWP

/-! # Unwind-Aware Function Specifications & Compositional Call WP Rules (`LLBC.IrisExt.UnwindCallWP`)

Extends `MiniRust.Iris.CallWP`, `MiniRust.Iris.CfgWP`, `LLBC.IrisExt.UnwindExtWP`, and
`LLBC.LivePlaceWP` with modular cross-frame unwinding specifications and call/resume rules:

1. **Section 1 — `unwind_fn_wp` & `unwind_fn_spec` (plus `unwind_diverging_fn_spec`,
   `live_unwind_fn_wp` / `live_unwind_fn_spec`, and `live_unwind_diverging_fn_wp` / `live_unwind_diverging_fn_spec`):**
   - Stack- and thread-polymorphic specification parameterized by `(Pre, Post, UwPost)`,
     supporting both normal return (`next_block = some nb`, writing to `caller_ret_ptr`) and
     unwind return (`ub = some uwBb`, updated `unwind_payloads := up ++ [p]`, leaving
     `caller_ret_ptr` uninit), with `Persistent`, Löb recursion (`unwind_fn_spec_loeb`,
     `unwind_prog_fn_specs_sound`, `live_unwind_fn_spec_loeb`, `live_unwind_prog_fn_specs_sound`),
     monotonicity, and bidirectional conversions with standard `fn_spec` and `live_fn_spec`.
2. **Section 2 — Call Rules (`threadWP_call_unwind*`, `cfg_region_wp_call_unwind*`,
   `structured_wp_call_unwind*`, including `_diverging`, `_no_unwind`, and `_live` variants):**
   - Compositional call rules discharging both the normal-return continuation at `nb` and the
     unwind continuation at `uwBb` (using additive Iris conjunction `∧` so caller resources and
     CFG exit continuations are preserved in both mutually exclusive branches), plus diverging
     unwinding calls (`next_block = none, ub = some uwBb`) and `nounwind` calls (`UwPost _ ⊢ False`).
3. **Section 3 — Callee-Side `ResumeUnwind` Bridge (`unwind_fn_wp_resumeUnwind*`,
   `cfg_region_wp_unwind_fn_resumeUnwind*`, `structured_wp_unwind_fn_resumeUnwind*`):**
   - Discharges `unwind_fn_wp` / `live_unwind_fn_wp`'s unwind continuation directly when a callee
     frame executes `Terminator.ResumeUnwind`, plus a self-contained end-to-end unwinding test suite
     (`StartUnwind` → `ResumeUnwind` → caller `uwBb` → `GetUnwindPayload` → `StopUnwind` → `Return`).
-/

local stepindex Nat

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

/-! ## Section 1: `unwind_fn_wp` & `unwind_fn_spec` -/

section UnwindFnSpecs

/-- Entry bundling a MiniRust `Function` with its unwind-aware Iris pre-, normal-post-,
    and unwind-postconditions. -/
structure UnwindFnSpecEntry (GF : BundledGFunctors) where
  func : Function
  Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF
  Post : (Value (BasicProvenance Unit) × Ty) → IProp GF
  UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF

/-- Stack- and thread-polymorphic weakest precondition for an unwinding-capable MiniRust function
    frame pushed onto an arbitrary caller frame `caller_fr` and call stack `callers` on thread
    `tid`.

    Both `next_block : Option BbName` and `ub : Option BbName` are parameterized explicitly:
    - Normal return to `next_block = some nb` delivers `Post (ret_val, callee_ret_ty)` and
      requires `next_block = some nb` with initialized `caller_ret_ptr` and preserved `up`.
    - Unwind return to `ub = some uwBb` delivers `UwPost up'` with `∃ p, up' = up ++ [p]` and
      requires `ub = some uwBb` with updated `unwind_payloads := up'` and uninitialized
      `caller_ret_ptr`.
    - When `ub = none`, a callee that never unwinds (`UwPost _ ⊢ False`) succeeds trivially,
      while a callee that actually unwinds witnesses `False` from `UwPost up'`.
    - Additive conjunction `∧` combines the two mutually exclusive exit continuations so caller
      resources are available in whichever branch executes. -/
def unwind_fn_wp {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ callee_fr ret_ptr arg_ptrs args callee_ret_ty,
    ⌜st = .Enabled ∧
      func.locals.get func.ret = some callee_ret_ty ∧
      callee_fr.func = func ∧
      callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
      callee_fr.next_block = func.start ∧
      callee_fr.next_stmt = 0 ∧
      callee_fr.extra = () ∧
      List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
      func.args.length = args.length ∧
      arg_ptrs.length = args.length⌝ -∗
    Pre args -∗
    frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
    frame_args_pts T env callee_fr func.args arg_ptrs args -∗
    place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
    ((∀ ret_val,
        Post (ret_val, callee_ret_ty) -∗
        ∃ nb caller_th',
          ⌜next_block = some nb ∧
            ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ ∗
          (place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
            threadWP env TermPost tid caller_th')) ∧
      (∀ up',
        ⌜∃ p, up' = up ++ [p]⌝ -∗
        UwPost up' -∗
        ∃ uwBb caller_th',
          ⌜ub = some uwBb ∧
            ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up' } :
              Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
          (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
            threadWP env TermPost tid caller_th'))) -∗
    threadWP env TermPost tid
      { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up })

/-- Persistent, stack- and thread-polymorphic unwind-aware function specification over `threadWP`
    for returning/unwinding callees (`next_block = some nb`, arbitrary `ub : Option BbName`). -/
def unwind_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr (nb : BbName) (ub : Option BbName) caller_ret_ptr st up,
    unwind_fn_wp env TermPost func Pre Post UwPost tid callers caller_fr (some nb) ub caller_ret_ptr st up)

/-- Persistent unwind-aware specification for functions that never return normally (`Post := fun _ => False`),
    quantified over arbitrary `next_block : Option BbName` (including `none`) and `ub : Option BbName`. -/
def unwind_diverging_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr (next_block ub : Option BbName) caller_ret_ptr st up,
    unwind_fn_wp env TermPost func Pre (fun _ => iprop(False)) UwPost
      tid callers caller_fr next_block ub caller_ret_ptr st up)

instance unwind_fn_spec_persistent {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    Persistent (unwind_fn_spec env TermPost func Pre Post UwPost) := by
  unfold unwind_fn_spec; infer_instance

instance unwind_diverging_fn_spec_persistent {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    Persistent (unwind_diverging_fn_spec env TermPost func Pre UwPost) := by
  unfold unwind_diverging_fn_spec; infer_instance

/-- Löb induction principle for a single (possibly recursive) unwind-aware function. -/
theorem unwind_fn_spec_loeb {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    □ (▷ unwind_fn_spec env TermPost func Pre Post UwPost -∗
      ∀ tid callers caller_fr (nb : BbName) (ub : Option BbName) caller_ret_ptr st up,
        unwind_fn_wp env TermPost func Pre Post UwPost tid callers caller_fr (some nb) ub caller_ret_ptr st up) ⊢
      unwind_fn_spec env TermPost func Pre Post UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := unwind_fn_spec env TermPost func Pre Post UwPost))
  imodintro; iintro #Hlater; unfold unwind_fn_spec; imodintro; iapply Hbody $$ Hlater

/-- Löb induction principle for a single (possibly recursive) unwind-only function. -/
theorem unwind_diverging_fn_spec_loeb {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    □ (▷ unwind_diverging_fn_spec env TermPost func Pre UwPost -∗
      ∀ tid callers caller_fr (next_block ub : Option BbName) caller_ret_ptr st up,
        unwind_fn_wp env TermPost func Pre (fun _ => iprop(False)) UwPost
          tid callers caller_fr next_block ub caller_ret_ptr st up) ⊢
      unwind_diverging_fn_spec env TermPost func Pre UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := unwind_diverging_fn_spec env TermPost func Pre UwPost))
  imodintro; iintro #Hlater; unfold unwind_diverging_fn_spec; imodintro; iapply Hbody $$ Hlater

/-- Mutual Löb induction for a family of mutually recursive unwind-aware functions. -/
theorem unwind_prog_fn_specs_sound {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    {ι : Type} (specs : ι → UnwindFnSpecEntry GF) :
    □ (▷ (∀ i, unwind_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost) -∗
      ∀ i tid callers caller_fr (nb : BbName) (ub : Option BbName) caller_ret_ptr st up,
        unwind_fn_wp env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost
          tid callers caller_fr (some nb) ub caller_ret_ptr st up) ⊢
      ∀ i, unwind_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := iprop(∀ i, unwind_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost)))
  imodintro; iintro #Hlater %i; unfold unwind_fn_spec; imodintro
  ihave Hall := Hbody $$ Hlater; iapply (Iris.BI.forall_elim (PROP := IProp GF) i) $$ Hall

/-- Specialize an `unwind_diverging_fn_spec` to `unwind_fn_spec` with `Post := fun _ => False`. -/
theorem unwind_diverging_fn_spec_to_unwind_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    unwind_diverging_fn_spec env TermPost func Pre UwPost ⊢
      unwind_fn_spec env TermPost func Pre (fun _ => iprop(False)) UwPost := by
  iintro #Hdiv; unfold unwind_fn_spec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ieval (unfold unwind_diverging_fn_spec) at Hdiv
  iapply Hdiv $$ %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up

/-- Any standard `fn_spec` lifts to `unwind_fn_spec` with `UwPost := fun _ => False`. -/
theorem unwind_fn_spec_of_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) :
    fn_spec env TermPost func Pre Post ⊢
      unwind_fn_spec env TermPost func Pre (fun (v, _) => Post v) (fun _ => iprop(False)) := by
  iintro #Hfn; unfold unwind_fn_spec unwind_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  ieval (unfold fn_spec fn_wp) at Hfn
  iapply Hfn $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact hp
  · iintro %ret_val %caller_th' %hjmp Hpost Hpts
    ihave Hret_cont := BI.and_elim_l $$ Hcont
    ihave ⟨%nb', %caller_th'', %⟨hnb_eq, hjmp'⟩, Hk⟩ := Hret_cont $$ %ret_val Hpost
    have hnb : nb' = nb := (Option.some.inj hnb_eq).symm; subst hnb
    have hth : caller_th'' = caller_th' := Specr.ITree.ret.inj (hjmp'.symm.trans hjmp); subst hth
    iapply Hk $$ Hpts

/-- Any `unwind_fn_spec` whose `UwPost` entails `False` recovers standard `fn_spec`. -/
theorem unwind_fn_spec_to_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up, UwPost up ⊢ iprop(False)) :
    unwind_fn_spec env TermPost func Pre Post UwPost ⊢
      fn_spec env TermPost func Pre (fun v => iprop(∃ ty, ⌜func.locals.get func.ret = some ty⌝ ∗ Post (v, ty))) := by
  iintro #Huw; unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  ieval (unfold unwind_fn_spec unwind_fn_wp) at Huw
  iapply Huw $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact hp
  · isplit
    · iintro %ret_val Hpost
      have hjmp := Thread.jumpToBlock_append_singleton callers caller_fr st up nb
      iexists nb, { stack := callers ++ [caller_fr.jumpToBlock nb], state := st, unwind_payloads := up }
      isplitr [Hpost Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hpts
      iapply Hcont $$ [] [Hpost] Hpts
      · ipureintro; exact hjmp
      · iexists callee_ret_ty; isplitr; · ipureintro; exact hp.2.1
        iexact Hpost
    · iintro %up' %_ Huw_post; ihave Hf := hUw up' $$ Huw_post; iexfalso; iexact Hf

/-- Specialized `unwind_fn_spec_to_fn_spec` when the return type `ret_ty` of `func` is known. -/
theorem unwind_fn_spec_to_fn_spec_of_ret {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (ret_ty : Ty) (hret : func.locals.get func.ret = some ret_ty)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up, UwPost up ⊢ iprop(False)) :
    unwind_fn_spec env TermPost func Pre Post UwPost ⊢
      fn_spec env TermPost func Pre (fun v => Post (v, ret_ty)) := by
  iintro #Huw
  ihave Hfn := unwind_fn_spec_to_fn_spec env TermPost func Pre Post UwPost hUw $$ Huw
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  iapply Hfn $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact hp
  · iintro %ret_val %caller_th' %hjmp ⟨%ty', %hret', Hpost⟩ Hpts
    have hty_eq : ty' = ret_ty := by rw [hret] at hret'; cases hret'; rfl
    subst hty_eq; iapply Hcont $$ [] Hpost Hpts; ipureintro; exact hjmp

/-- Monotonicity of `unwind_fn_spec` in `Pre`, `Post`, and `UwPost`. -/
theorem unwind_fn_spec_mono {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre₁ Pre₂ : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post₁ Post₂ : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost₁ UwPost₂ : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hPre : ∀ args, Pre₂ args ⊢ Pre₁ args) (hPost : ∀ res, Post₁ res ⊢ Post₂ res)
    (hUw : ∀ up, UwPost₁ up ⊢ UwPost₂ up) :
    unwind_fn_spec env TermPost func Pre₁ Post₁ UwPost₁ ⊢
      unwind_fn_spec env TermPost func Pre₂ Post₂ UwPost₂ := by
  iintro #Hspec; unfold unwind_fn_spec unwind_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre2 Hret Hargs Hdst Hcont
  ihave Hpre1 := hPre args $$ Hpre2
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre1 Hret Hargs Hdst
  · ipureintro; exact hp
  · isplit
    · iintro %ret_val Hpost1; ihave Hret_cont := BI.and_elim_l $$ Hcont
      ihave Hpost2 := hPost (ret_val, callee_ret_ty) $$ Hpost1; iapply Hret_cont $$ %ret_val Hpost2
    · iintro %up' %hup Huw1; ihave Huw_cont := BI.and_elim_r $$ Hcont
      ihave Huw2 := hUw up' $$ Huw1; iapply Huw_cont $$ %up' [] Huw2; ipureintro; exact hup

/-- Live-place weakest precondition for an unwinding-capable MiniRust function frame over
    `threadWP`, using `live_frame_ret_pts`, `live_frame_args_pts`, `live_place_pts_uninit`,
    and `live_place_pts`. -/
def live_unwind_fn_wp {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ callee_fr ret_ptr arg_ptrs args callee_ret_ty,
    ⌜st = .Enabled ∧
      func.locals.get func.ret = some callee_ret_ty ∧
      callee_fr.func = func ∧
      callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
      callee_fr.next_block = func.start ∧
      callee_fr.next_stmt = 0 ∧
      callee_fr.extra = () ∧
      List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
      func.args.length = args.length ∧
      arg_ptrs.length = args.length ∧
      LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
    Pre args -∗
    LLBC.live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty -∗
    LLBC.live_frame_args_pts T env callee_fr func.args arg_ptrs args -∗
    LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
    ((∀ ret_val,
        Post (ret_val, callee_ret_ty) -∗
        ∃ nb caller_th',
          ⌜next_block = some nb ∧
            ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ ∗
          (LLBC.live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
            threadWP env TermPost tid caller_th')) ∧
      (∀ up',
        ⌜∃ p, up' = up ++ [p]⌝ -∗
        UwPost up' -∗
        ∃ uwBb caller_th',
          ⌜ub = some uwBb ∧
            ({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up' } :
              Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
          (LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
            threadWP env TermPost tid caller_th'))) -∗
    threadWP env TermPost tid
      { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up })

/-- Entry bundling a MiniRust `Function` with its live-place unwind-aware Iris pre-,
    normal-post-, and unwind-postconditions. -/
structure LiveUnwindFnSpecEntry (GF : BundledGFunctors) where
  func : Function
  Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF
  Post : (Value (BasicProvenance Unit) × Ty) → IProp GF
  UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF

/-- Persistent live-place unwind-aware function specification over `live_unwind_fn_wp`. -/
def live_unwind_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr (nb : BbName) (ub : Option BbName) caller_ret_ptr st up,
    live_unwind_fn_wp env TermPost func Pre Post UwPost
      tid callers caller_fr (some nb) ub caller_ret_ptr st up)

/-- Live-place weakest precondition for an unwinding-only (never normally returning) MiniRust
    function frame over `threadWP`, quantified over arbitrary `next_block ub : Option BbName`. -/
abbrev live_unwind_diverging_fn_wp {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  live_unwind_fn_wp env TermPost func Pre (fun _ => iprop(False)) UwPost
    tid callers caller_fr next_block ub caller_ret_ptr st up

/-- Persistent live-place unwind-aware specification for functions that never return normally
    (`Post := fun _ => False`), quantified over arbitrary `next_block ub : Option BbName`. -/
def live_unwind_diverging_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr (next_block ub : Option BbName) caller_ret_ptr st up,
    live_unwind_diverging_fn_wp env TermPost func Pre UwPost
      tid callers caller_fr next_block ub caller_ret_ptr st up)

instance live_unwind_fn_spec_persistent {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    Persistent (live_unwind_fn_spec env TermPost func Pre Post UwPost) := by
  unfold live_unwind_fn_spec; infer_instance

instance live_unwind_diverging_fn_spec_persistent {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    Persistent (live_unwind_diverging_fn_spec env TermPost func Pre UwPost) := by
  unfold live_unwind_diverging_fn_spec; infer_instance

/-- Löb induction principle for a single (possibly recursive) `live_unwind_fn_spec`. -/
theorem live_unwind_fn_spec_loeb {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    □ (▷ live_unwind_fn_spec env TermPost func Pre Post UwPost -∗
      ∀ tid callers caller_fr (nb : BbName) (ub : Option BbName) caller_ret_ptr st up,
        live_unwind_fn_wp env TermPost func Pre Post UwPost
          tid callers caller_fr (some nb) ub caller_ret_ptr st up) ⊢
      live_unwind_fn_spec env TermPost func Pre Post UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := live_unwind_fn_spec env TermPost func Pre Post UwPost))
  imodintro; iintro #Hlater
  unfold live_unwind_fn_spec; imodintro; iapply Hbody $$ Hlater

/-- Löb induction principle for a single (possibly recursive) `live_unwind_diverging_fn_spec`. -/
theorem live_unwind_diverging_fn_spec_loeb {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    □ (▷ live_unwind_diverging_fn_spec env TermPost func Pre UwPost -∗
      ∀ tid callers caller_fr (next_block ub : Option BbName) caller_ret_ptr st up,
        live_unwind_diverging_fn_wp env TermPost func Pre UwPost
          tid callers caller_fr next_block ub caller_ret_ptr st up) ⊢
      live_unwind_diverging_fn_spec env TermPost func Pre UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := live_unwind_diverging_fn_spec env TermPost func Pre UwPost))
  imodintro; iintro #Hlater
  unfold live_unwind_diverging_fn_spec; imodintro; iapply Hbody $$ Hlater

/-- Mutual Löb induction for a family of mutually recursive `live_unwind_fn_spec` entries. -/
theorem live_unwind_prog_fn_specs_sound {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    {ι : Type} (specs : ι → LiveUnwindFnSpecEntry GF) :
    □ (▷ (∀ i, live_unwind_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost) -∗
      ∀ i tid callers caller_fr (nb : BbName) (ub : Option BbName) caller_ret_ptr st up,
        live_unwind_fn_wp env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost
          tid callers caller_fr (some nb) ub caller_ret_ptr st up) ⊢
      ∀ i, live_unwind_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := iprop(∀ i, live_unwind_fn_spec env TermPost (specs i).func (specs i).Pre (specs i).Post (specs i).UwPost)))
  imodintro; iintro #Hlater %i
  unfold live_unwind_fn_spec; imodintro
  ihave Hall := Hbody $$ Hlater
  iapply (Iris.BI.forall_elim (PROP := IProp GF) i) $$ Hall

/-- Specialize a `live_unwind_diverging_fn_spec` to `live_unwind_fn_spec` with `Post := fun _ => False`. -/
theorem live_unwind_diverging_fn_spec_to_live_unwind_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    live_unwind_diverging_fn_spec env TermPost func Pre UwPost ⊢
      live_unwind_fn_spec env TermPost func Pre (fun _ => iprop(False)) UwPost := by
  iintro #Hdiv
  unfold live_unwind_fn_spec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ieval (unfold live_unwind_diverging_fn_spec) at Hdiv
  iapply Hdiv $$ %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up

private theorem unwind_fn_wp_to_live_unwind_fn_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit))) :
    unwind_fn_wp env TermPost func Pre Post UwPost
      tid callers caller_fr next_block ub caller_ret_ptr st up ⊢
    live_unwind_fn_wp env TermPost func Pre Post UwPost
      tid callers caller_fr next_block ub caller_ret_ptr st up := by
  unfold unwind_fn_wp live_unwind_fn_wp
  iintro Hwp
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
  icases LLBC.live_place_pts_uninit_acc_write env
      { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty $$ Hdst with
    ⟨Hdst_un, Hdst_close⟩
  iapply Hwp $$ %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre [Hret] [Hargs] [Hdst_un] [Hcont Hdst_close]
  · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · iapply (LLBC.live_frame_ret_pts_iff env callee_fr ret_ptr callee_ret_ty).mp; iexact Hret
  · iapply (LLBC.live_frame_args_pts_iff env callee_fr func.args arg_ptrs args).mp; iexact Hargs
  · iexact Hdst_un
  · isplit
    · iintro %ret_val Hpost
      ihave Hret_cont := BI.and_elim_l $$ Hcont
      ihave ⟨%nb', %caller_th', %⟨hnb, hjmp⟩, Hk⟩ := Hret_cont $$ %ret_val Hpost
      iexists nb', caller_th'
      isplitr [Hk Hdst_close]; · ipureintro; exact ⟨hnb, hjmp⟩
      iintro Hpts
      ihave Hw := BI.and_elim_l $$ Hdst_close
      iapply Hk; iapply Hw $$ %ret_val Hpts
    · iintro %up' %hup Huw
      ihave Huw_cont := BI.and_elim_r $$ Hcont
      ihave ⟨%uwBb, %caller_th', %⟨hub, hjmp⟩, Hk⟩ := Huw_cont $$ %up' [] Huw
      · ipureintro; exact hup
      iexists uwBb, caller_th'
      isplitr [Hk Hdst_close]; · ipureintro; exact ⟨hub, hjmp⟩
      iintro Hpts_un
      ihave Hw := BI.and_elim_r $$ Hdst_close
      iapply Hk; iapply Hw $$ Hpts_un

/-- Convert any `unwind_fn_spec` directly into a `live_unwind_fn_spec` (framing the caller's
    proportional `alloc_alive` across both the normal-return and unwind-return branches). -/
theorem unwind_fn_spec_to_live_unwind_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    unwind_fn_spec env TermPost func Pre Post UwPost ⊢
      live_unwind_fn_spec env TermPost func Pre Post UwPost := by
  unfold unwind_fn_spec live_unwind_fn_spec
  iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply unwind_fn_wp_to_live_unwind_fn_wp
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up

/-- Convert any `unwind_diverging_fn_spec` directly into a `live_unwind_diverging_fn_spec`. -/
theorem unwind_diverging_fn_spec_to_live_unwind_diverging_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) :
    unwind_diverging_fn_spec env TermPost func Pre UwPost ⊢
      live_unwind_diverging_fn_spec env TermPost func Pre UwPost := by
  unfold unwind_diverging_fn_spec live_unwind_diverging_fn_spec live_unwind_diverging_fn_wp
  iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
  iapply unwind_fn_wp_to_live_unwind_fn_wp
  iapply Hspec $$ %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up

/-- Lift any `live_fn_spec` directly into `live_unwind_fn_spec` with `UwPost := fun _ => False`. -/
theorem live_unwind_fn_spec_of_live_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF) :
    LLBC.live_fn_spec env TermPost func Pre Post ⊢
      live_unwind_fn_spec env TermPost func Pre (fun (v, _) => Post v) (fun _ => iprop(False)) := by
  iintro #Hfn; unfold live_unwind_fn_spec live_unwind_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  ieval (unfold LLBC.live_fn_spec LLBC.live_fn_wp) at Hfn
  iapply Hfn $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact hp
  · iintro %ret_val %caller_th' %hjmp Hpost Hpts
    ihave Hret_cont := BI.and_elim_l $$ Hcont
    ihave ⟨%nb', %caller_th'', %⟨hnb_eq, hjmp'⟩, Hk⟩ := Hret_cont $$ %ret_val Hpost
    have hnb : nb' = nb := (Option.some.inj hnb_eq).symm; subst hnb
    have hth : caller_th'' = caller_th' := Specr.ITree.ret.inj (hjmp'.symm.trans hjmp); subst hth
    iapply Hk $$ Hpts

/-- Any `live_unwind_fn_spec` whose `UwPost` entails `False` recovers `LLBC.live_fn_spec`. -/
theorem live_unwind_fn_spec_to_live_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up, UwPost up ⊢ iprop(False)) :
    live_unwind_fn_spec env TermPost func Pre Post UwPost ⊢
      LLBC.live_fn_spec env TermPost func Pre
        (fun v => iprop(∃ ty, ⌜func.locals.get func.ret = some ty⌝ ∗ Post (v, ty))) := by
  iintro #Huw; unfold LLBC.live_fn_spec LLBC.live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  ieval (unfold live_unwind_fn_spec live_unwind_fn_wp) at Huw
  iapply Huw $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact hp
  · isplit
    · iintro %ret_val Hpost
      have hjmp := Thread.jumpToBlock_append_singleton callers caller_fr st up nb
      iexists nb, { stack := callers ++ [caller_fr.jumpToBlock nb], state := st, unwind_payloads := up }
      isplitr [Hpost Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hpts
      iapply Hcont $$ [] [Hpost] Hpts
      · ipureintro; exact hjmp
      · iexists callee_ret_ty; isplitr; · ipureintro; exact hp.2.1
        iexact Hpost
    · iintro %up' %_ Huw_post; ihave Hf := hUw up' $$ Huw_post; iexfalso; iexact Hf

/-- Specialized `live_unwind_fn_spec_to_live_fn_spec` when the return type `ret_ty` of `func` is known. -/
theorem live_unwind_fn_spec_to_live_fn_spec_of_ret {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (ret_ty : Ty) (hret : func.locals.get func.ret = some ret_ty)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up, UwPost up ⊢ iprop(False)) :
    live_unwind_fn_spec env TermPost func Pre Post UwPost ⊢
      LLBC.live_fn_spec env TermPost func Pre (fun v => Post (v, ret_ty)) := by
  iintro #Huw
  ihave Hfn := live_unwind_fn_spec_to_live_fn_spec env TermPost func Pre Post UwPost hUw $$ Huw
  unfold LLBC.live_fn_spec LLBC.live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre Hret Hargs Hdst Hcont
  iapply Hfn $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact hp
  · iintro %ret_val %caller_th' %hjmp ⟨%ty', %hret', Hpost⟩ Hpts
    have hty_eq : ty' = ret_ty := by rw [hret] at hret'; cases hret'; rfl
    subst hty_eq; iapply Hcont $$ [] Hpost Hpts; ipureintro; exact hjmp

/-- Monotonicity of `live_unwind_fn_spec` in `Pre`, `Post`, and `UwPost`. -/
theorem live_unwind_fn_spec_mono {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre₁ Pre₂ : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post₁ Post₂ : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost₁ UwPost₂ : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hPre : ∀ args, Pre₂ args ⊢ Pre₁ args) (hPost : ∀ res, Post₁ res ⊢ Post₂ res)
    (hUw : ∀ up, UwPost₁ up ⊢ UwPost₂ up) :
    live_unwind_fn_spec env TermPost func Pre₁ Post₁ UwPost₁ ⊢
      live_unwind_fn_spec env TermPost func Pre₂ Post₂ UwPost₂ := by
  iintro #Hspec; unfold live_unwind_fn_spec live_unwind_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre2 Hret Hargs Hdst Hcont
  ihave Hpre1 := hPre args $$ Hpre2
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre1 Hret Hargs Hdst
  · ipureintro; exact hp
  · isplit
    · iintro %ret_val Hpost1; ihave Hret_cont := BI.and_elim_l $$ Hcont
      ihave Hpost2 := hPost (ret_val, callee_ret_ty) $$ Hpost1; iapply Hret_cont $$ %ret_val Hpost2
    · iintro %up' %hup Huw1; ihave Huw_cont := BI.and_elim_r $$ Hcont
      ihave Huw2 := hUw up' $$ Huw1; iapply Huw_cont $$ %up' [] Huw2; ipureintro; exact hup

end UnwindFnSpecs

/-! ## Section 2: Unwind-Aware Call Rules (`threadWP`, `cfg_region_wp`, `structured_wp`, & `_live`) -/

section UnwindCallRules

private theorem evalArgsWP_wand {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T))
    (args : SpecList ArgumentExpr) (th : Thread (BasicMem T))
    {Φ Ψ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF} :
    evalArgsWP SpawnOblig tid env args th Φ -∗
      (∀ res, Φ res -∗ Ψ res) -∗
      evalArgsWP SpawnOblig tid env args th Ψ := by
  iintro Hargs Hw
  iapply (evalArgsWP_mono SpawnOblig tid env args th Φ Ψ)
  isplitl [Hw]; · iexact Hw
  · iexact Hargs

/-- Core step-evaluation WP premise for unwind-aware `place_pts` call rules, parameterized by
    the callee specification `CalleeSpec` and the post-call continuation `Cont`. -/
abbrev unwindCallEvalWPCore {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (CalleeSpec : IProp GF)
    (Cont : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  WPi (embedLangStep tid (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤
    {{ fun ((ret_place, ret_ty), th1) => iprop(
      place_pts_uninit T env ret_place (.own 1) ret_ty ∗
      (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
        WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ fun ((callee_val, _), th2) => iprop(
          ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
          evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
            iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
              ⌜Function.Wf T callee_fn env.prog ∧ Function.localsValidSize T callee_fn = true ∧
                caller_conv = callee_fn.calling_convention ∧
                callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                callee_fn.args.length = evalArgs.length ∧
                (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
                th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
              listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗ CalleeSpec ∗ Pre evalArgs ∗
              place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
              Cont callee_ret_ty caller_ret_ptr callers' caller_fr' up'))) }})) }}

/-- Step-evaluation WP premise for `unwind_fn_spec` call rules. -/
abbrev unwindCallEvalWP {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (callee_expr : ValueExpr)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (callee_fn : Function) (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (Cont : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  unwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre (unwind_fn_spec env TermPost callee_fn Pre Post UwPost) Cont

/-- Step-evaluation WP premise for `unwind_diverging_fn_spec` call rules (`next_block = none`). -/
abbrev unwindDivergingCallEvalWP {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (callee_expr : ValueExpr)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (callee_fn : Function) (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (Cont : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  unwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre (unwind_diverging_fn_spec env TermPost callee_fn Pre UwPost) Cont

/-- Normal-only post-call continuation (`place_pts`) for calls where `UwPost _ ⊢ False`. -/
abbrev unwindCallRetCont {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (nb : BbName)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF) (K : Thread (BasicMem T) → IProp GF)
    (callee_ret_ty : Ty) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callers' : SpecList (StackFrame (BasicMem T))) (caller_fr' : StackFrame (BasicMem T))
    (up' : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock (M := BasicMem T) { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } nb = .ret caller_th'⌝ -∗
    Post (ret_val, callee_ret_ty) -∗
    place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
    K caller_th')

/-- Unwind-only post-call continuation (`place_pts_uninit`) for `ub = some uwBb`. -/
abbrev unwindCallUwCont {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (uwBb : BbName)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (K : Thread (BasicMem T) → IProp GF)
    (callee_ret_ty : Ty) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callers' : SpecList (StackFrame (BasicMem T))) (caller_fr' : StackFrame (BasicMem T))
    (up' : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ p caller_th',
    ⌜Thread.jumpToBlock (M := BasicMem T) { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' ++ [p] } uwBb = .ret caller_th'⌝ -∗
    UwPost (up' ++ [p]) -∗
    place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty -∗
    K caller_th')

/-- Normal + unwind two-branch post-call continuation (`place_pts`) for `nb` and `uwBb`. -/
abbrev unwindCallBothCont {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (nb uwBb : BbName)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (K : Thread (BasicMem T) → IProp GF)
    (callee_ret_ty : Ty) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callers' : SpecList (StackFrame (BasicMem T))) (caller_fr' : StackFrame (BasicMem T))
    (up' : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(unwindCallRetCont env nb Post K callee_ret_ty caller_ret_ptr callers' caller_fr' up' ∧
    unwindCallUwCont env uwBb UwPost K callee_ret_ty caller_ret_ptr callers' caller_fr' up')

/-- Monotonicity + framing helper for `unwindCallEvalWPCore`. -/
private theorem unwindCallEvalWPCore_wand {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (callee_expr : ValueExpr)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (callee_fn : Function) (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (CalleeSpec K : IProp GF)
    (Cont₁ Cont₂ : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hCont : ∀ crty crp cs cfr up', Cont₁ crty crp cs cfr up' -∗ K -∗ Cont₂ crty crp cs cfr up') :
    unwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
      arguments ret_expr callee_fn Pre CalleeSpec Cont₁ -∗ K -∗
      unwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
        arguments ret_expr callee_fn Pre CalleeSpec Cont₂ := by
  iintro H1 HK; iapply wpi_wand $$ H1
  iintro %res1 ⟨Huninit, Hwand⟩; rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'; ihave H2 := Hwand $$ Huninit'; iapply wpi_wand $$ H2
  iintro %res2 ⟨%hfn, Hargs⟩; rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  isplitr; · ipureintro; exact hfn
  ihave Hargs' := evalArgsWP_frame_r (threadWP env TermPost) tid env arguments th2 _ K $$ [HK Hargs]
  · isplitl [HK]
    · iexact HK
    · iexact Hargs
  iapply (evalArgsWP_wand (threadWP env TermPost) tid env arguments th2) $$ Hargs'
  iintro %res3 ⟨⟨%crty, %crp, %cs, %cfr, %up', %hp, Hvals, Hspec, Hpre, Hdst, Hcont⟩, HK3⟩
  rcases res3 with ⟨evalArgs, th3⟩; iexists crty, crp, cs, cfr, up'
  isplitr [Hvals Hspec Hpre Hdst Hcont HK3]; { ipureintro; exact hp }
  isplitl [Hvals]; { iexact Hvals }; isplitl [Hspec]; { iexact Hspec }
  isplitl [Hpre]; { iexact Hpre }; isplitl [Hdst]; { iexact Hdst }
  iapply hCont $$ Hcont HK3

private theorem threadWP_call_unwind_core {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (next_block ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (CalleeSpec P : IProp GF)
    (hspec : ∀ cs cfr crp up', CalleeSpec ⊢ unwind_fn_wp env TermPost callee_fn Pre Post UwPost tid cs cfr next_block ub crp .Enabled up')
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr next_block ub)
    (hstep : P ⊢ unwindCallEvalWPCore env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre CalleeSpec
      (fun callee_ret_ty caller_ret_ptr callers' caller_fr' up' => iprop(
        (∀ ret_val, Post (ret_val, callee_ret_ty) -∗
          ∃ nb caller_th', ⌜next_block = some nb ∧
              ({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ ∗
            (place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗ threadWP env TermPost tid caller_th')) ∧
        (∀ up_uw, ⌜∃ p, up_uw = up' ++ [p]⌝ -∗ UwPost up_uw -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up_uw } : Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty -∗ threadWP env TermPost tid caller_th'))))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP; iapply threadWP_step; inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤) callers caller_fr .Enabled up env blk hbb hlen_stmts)
  rw [hterm]
  iapply (iwp_evalTerminator_call_complete hwide (threadWP env TermPost) TermPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    env callee_expr caller_conv arguments ret_expr next_block ub _ P ?_) $$ HP
  iintro HP; ihave H1 := hstep $$ HP; iapply wpi_wand $$ H1
  iintro %res1 ⟨Huninit, Hwand⟩; rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'; ihave H2 := Hwand $$ Huninit'; iapply wpi_wand $$ H2
  iintro %res2 ⟨%hfn, Hargs⟩; rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iexists callee_fn; isplitr; · ipureintro; exact hfn
  iapply (evalArgsWP_wand (threadWP env TermPost) tid env arguments th2) $$ Hargs
  iintro %res ⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
    %⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat, hth3, hret_eq⟩,
    Hvals, Hspec, Hpre, Hdst, Hcont⟩
  rcases res with ⟨evalArgs, th3⟩; iexists callee_ret_ty
  isplitr [Hvals Hspec Hpre Hdst Hcont]; · ipureintro; exact ⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat⟩
  isplitl [Hvals]; · iexact Hvals
  iintro %callee_fr %ret_ptr %arg_ptrs %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm⟩ Hret Hargs
  subst hth3 hret_eq; dsimp only; simp only [List.append_assoc, List.cons_append, List.nil_append]
  ihave Hwp := hspec callers' caller_fr' caller_ret_ptr up' $$ Hspec
  ieval (unfold unwind_fn_wp) at Hwp
  iapply Hwp $$ %callee_fr %ret_ptr %arg_ptrs %evalArgs %callee_ret_ty [] Hpre Hret Hargs Hdst
  · ipureintro; exact ⟨rfl, hret_ty, hf, hspa, hnb, hns, hex, hperm, hlen, hlen_ap⟩
  · iexact Hcont

/-- General step-and-call rule for `threadWP` on `Terminator.Call ... (some nb) ub` with
    arbitrary `ub : Option BbName`, discharging the callee via `unwind_fn_spec`. -/
theorem threadWP_call_unwind_opt {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (fun callee_ret_ty caller_ret_ptr callers' caller_fr' up' => iprop(
        unwindCallRetCont env nb Post (threadWP env TermPost tid) callee_ret_ty caller_ret_ptr callers' caller_fr' up' ∧
        (∀ up_uw, ⌜∃ p, up_uw = up' ++ [p]⌝ -∗ UwPost up_uw -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              Thread.jumpToBlock (M := BasicMem T) { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up_uw } uwBb = .ret caller_th'⌝ ∗
            (place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty -∗ threadWP env TermPost tid caller_th'))))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_core hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr (some nb) ub callee_fn Pre Post UwPost
    (unwind_fn_spec env TermPost callee_fn Pre Post UwPost) P
    (by intro cs cfr crp up'; unfold unwind_fn_spec; iintro #Hspec; iapply Hspec $$ %tid %cs %cfr %nb %ub %crp %ThreadState.Enabled %up')
    hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (unwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Hcont _
    isplit
    · iintro %ret_val Hpost
      have hjmp := Thread.jumpToBlock_append_singleton cs cfr .Enabled up' nb
      iexists nb, { stack := cs ++ [cfr.jumpToBlock nb], state := .Enabled, unwind_payloads := up' }
      isplitr [Hpost Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hpts; ihave Hret_cont := BI.and_elim_l $$ Hcont
      iapply Hret_cont $$ [] Hpost Hpts; ipureintro; exact hjmp
    · iapply BI.and_elim_r; iexact Hcont
  · itrivial

/-- Step-and-call rule for `threadWP` on `Terminator.Call ... (some nb) (some uwBb)` with an
    explicit unwind block `uwBb`, giving the caller both the normal continuation at `nb` and the
    unwind continuation at `uwBb`. -/
theorem threadWP_call_unwind {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (unwindCallBothCont env nb uwBb Post UwPost (threadWP env TermPost tid))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_opt hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb (some uwBb) callee_fn Pre Post UwPost P hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (unwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Hcont _
    isplit
    · iapply BI.and_elim_l; iexact Hcont
    · iintro %up_uw %⟨p, hup_uw⟩ Huw; subst hup_uw
      have hjmp := Thread.jumpToBlock_append_singleton cs cfr .Enabled (up' ++ [p]) uwBb
      iexists uwBb, { stack := cs ++ [cfr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up' ++ [p] }
      isplitr [Huw Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hdst'; ihave Huw_cont := BI.and_elim_r $$ Hcont
      iapply Huw_cont $$ %p %_ [] Huw Hdst'; ipureintro; exact hjmp
  · itrivial

/-- Step-and-call rule for `threadWP` on a call with `next_block = some nb` and arbitrary `ub`
    (including `ub = none`) when the callee never unwinds (`∀ up', UwPost up' ⊢ False`). -/
theorem threadWP_call_unwind_no_unwind {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up', UwPost up' ⊢ iprop(False)) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (unwindCallRetCont env nb Post (threadWP env TermPost tid))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_opt hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post UwPost P hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (unwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Hret_cont _
    isplit; · iexact Hret_cont
    · iintro %up_uw %_ Huw; ihave Hf := hUw up_uw $$ Huw; iexfalso; iexact Hf
  · itrivial

/-- Step-and-call rule for `threadWP` on a diverging unwinding call
    (`Terminator.Call ... none (some uwBb)`), discharging the callee via
    `unwind_diverging_fn_spec` and giving the caller the unwind continuation at `uwBb`. -/
theorem threadWP_call_unwind_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢ unwindDivergingCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre UwPost
      (unwindCallUwCont env uwBb UwPost (threadWP env TermPost tid))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_core hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr none (some uwBb) callee_fn Pre (fun _ => iprop(False)) UwPost
    (unwind_diverging_fn_spec env TermPost callee_fn Pre UwPost) P
    (by intro cs cfr crp up'; unfold unwind_diverging_fn_spec; iintro #Hspec
        iapply Hspec $$ %tid %cs %cfr %none %(some uwBb) %crp %ThreadState.Enabled %up')
    hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (unwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Huw_cont _
    isplit
    · iintro %_ Hfalse; iexfalso; iexact Hfalse
    · iintro %up_uw %⟨p, hup_uw⟩ Huw; subst hup_uw
      have hjmp := Thread.jumpToBlock_append_singleton cs cfr .Enabled (up' ++ [p]) uwBb
      iexists uwBb, { stack := cs ++ [cfr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up' ++ [p] }
      isplitr [Huw Huw_cont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hdst'; iapply Huw_cont $$ %p %_ [] Huw Hdst'; ipureintro; exact hjmp
  · itrivial

private theorem cfg_region_wp_of_unwind_call {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (CalleeSpec P : IProp GF)
    (Cont_reg Cont_th : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hth : ∀ Q, (Q ⊢ unwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
        arguments ret_expr callee_fn Pre CalleeSpec Cont_th) →
      ▷ Q ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up })
    (hstep : P ⊢ unwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
      arguments ret_expr callee_fn Pre CalleeSpec Cont_reg)
    (hCont : ∀ crty crp cs cfr up',
      Cont_reg crty crp cs cfr up' -∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗ threadWP env TermPost tid th') -∗
      Cont_th crty crp cs cfr up') :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP HK
  iapply (hth iprop(P ∗ (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
      threadWP env TermPost tid th')) ?_)
  · iintro ⟨HP', HK'⟩
    ihave H1 := hstep $$ HP'
    iapply (unwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
      arguments ret_expr callee_fn Pre CalleeSpec _ _ _ hCont) $$ H1 HK'
  · inext
    isplitl [HP]; · iexact HP
    · iexact HK

/-- `cfg_region_wp` rule for `Terminator.Call ... (some nb) (some uwBb)` with `unwind_fn_spec`.
    Both the normal-return continuation at `nb` and the unwind continuation at `uwBb` return
    `cfg_region_wp env TermPost tid exits`. -/
theorem cfg_region_wp_call_unwind {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (unwindCallBothCont env nb uwBb Post UwPost (cfg_region_wp env TermPost tid exits))) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_of_unwind_call env TermPost tid exits callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ P _ _
    (fun Q hQ => threadWP_call_unwind hwide env TermPost tid callers caller_fr up blk
      callee_expr caller_conv arguments ret_expr nb uwBb callee_fn Pre Post UwPost Q hbb hlen_stmts hterm hQ)
    hstep ?_
  iintro %crty %crp %cs %cfr %up' Hcont HK3
  isplit
  · iintro %ret_val %caller_th' %hjmp Hpost Hpts
    ihave Hret_cont := BI.and_elim_l $$ Hcont
    iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
    isplitr [HK3]; · iapply Hret_cont $$ [] Hpost Hpts; ipureintro; exact hjmp
    · iexact HK3
  · iintro %p %caller_th' %hjmp Huw Hdst'
    ihave Huw_cont := BI.and_elim_r $$ Hcont
    iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
    isplitr [HK3]; · iapply Huw_cont $$ [] Huw Hdst'; ipureintro; exact hjmp
    · iexact HK3

/-- `cfg_region_wp` rule for `Terminator.Call ... (some nb) ub` when the callee never unwinds
    (`∀ up', UwPost up' ⊢ False`). -/
theorem cfg_region_wp_call_unwind_no_unwind {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up', UwPost up' ⊢ iprop(False)) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (unwindCallRetCont env nb Post (cfg_region_wp env TermPost tid exits))) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_of_unwind_call env TermPost tid exits callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ P _ _
    (fun Q hQ => threadWP_call_unwind_no_unwind hwide env TermPost tid callers caller_fr up blk
      callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post UwPost hUw Q hbb hlen_stmts hterm hQ)
    hstep ?_
  iintro %crty %crp %cs %cfr %up' Hret_cont HK3 %ret_val %caller_th' %hjmp Hpost Hpts
  iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
  isplitr [HK3]; · iapply Hret_cont $$ [] Hpost Hpts; ipureintro; exact hjmp
  · iexact HK3

/-- `cfg_region_wp` rule for a diverging unwinding call (`Terminator.Call ... none (some uwBb)`)
    with `unwind_diverging_fn_spec`. -/
theorem cfg_region_wp_call_unwind_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢ unwindDivergingCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre UwPost
      (unwindCallUwCont env uwBb UwPost (cfg_region_wp env TermPost tid exits))) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_of_unwind_call env TermPost tid exits callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ P _ _
    (fun Q hQ => threadWP_call_unwind_diverging hwide env TermPost tid callers caller_fr up blk
      callee_expr caller_conv arguments ret_expr uwBb callee_fn Pre UwPost Q hbb hlen_stmts hterm hQ)
    hstep ?_
  iintro %crty %crp %cs %cfr %up' Huw_cont HK3 %p %caller_th' %hjmp Huw Hdst'
  iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
  isplitr [HK3]; · iapply Huw_cont $$ [] Huw Hdst'; ipureintro; exact hjmp
  · iexact HK3

/-- `structured_wp` corollary for `Terminator.Call ... (some nb) (some uwBb)` with `unwind_fn_spec`. -/
theorem structured_wp_call_unwind {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (unwindCallBothCont env nb uwBb Post UwPost (structured_wp env TermPost tid exits post))) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_unwind hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb uwBb callee_fn Pre Post UwPost P
    hbb hlen_stmts hterm hstep

/-- `structured_wp` corollary for `Terminator.Call ... (some nb) ub` when `UwPost _ ⊢ False`. -/
theorem structured_wp_call_unwind_no_unwind {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up', UwPost up' ⊢ iprop(False)) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ unwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (unwindCallRetCont env nb Post (structured_wp env TermPost tid exits post))) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_unwind_no_unwind hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post UwPost hUw P
    hbb hlen_stmts hterm hstep

/-- `structured_wp` corollary for a diverging unwinding call (`Terminator.Call ... none (some uwBb)`)
    with `unwind_diverging_fn_spec`. -/
theorem structured_wp_call_unwind_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢ unwindDivergingCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre UwPost
      (unwindCallUwCont env uwBb UwPost (structured_wp env TermPost tid exits post))) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_unwind_diverging hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr uwBb callee_fn Pre UwPost P
    hbb hlen_stmts hterm hstep

/-- Core step-evaluation WP premise for live-place unwind-aware call rules, parameterized by
    the callee specification `CalleeSpec` and the post-call continuation `Cont`. -/
abbrev liveUnwindCallEvalWPCore {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (CalleeSpec : IProp GF)
    (Cont : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  WPi (embedLangStep tid (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤
    {{ fun ((ret_place, ret_ty), th1) => iprop(
      LLBC.live_place_pts_uninit T env ret_place (.own 1) ret_ty ∗
      (LLBC.live_place_pts_uninit T env ret_place (.own 1) ret_ty -∗
        WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ fun ((callee_val, _), th2) => iprop(
          ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
          evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
            iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
              ⌜Function.Wf T callee_fn env.prog ∧ Function.localsValidSize T callee_fn = true ∧
                caller_conv = callee_fn.calling_convention ∧
                callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                callee_fn.args.length = evalArgs.length ∧
                (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility cty aty = .ret true ∧ cty.Wf T env.prog) ∧
                th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
              listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗ CalleeSpec ∗ Pre evalArgs ∗
              LLBC.live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
              Cont callee_ret_ty caller_ret_ptr callers' caller_fr' up'))) }})) }}

/-- Step-evaluation WP premise for `live_unwind_fn_spec` call rules. -/
abbrev liveUnwindCallEvalWP {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (callee_expr : ValueExpr)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (callee_fn : Function) (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (Cont : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre (live_unwind_fn_spec env TermPost callee_fn Pre Post UwPost) Cont

/-- Step-evaluation WP premise for `live_unwind_diverging_fn_spec` call rules (`next_block = none`). -/
abbrev liveUnwindDivergingCallEvalWP {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (callee_expr : ValueExpr)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (callee_fn : Function) (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (Cont : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre (live_unwind_diverging_fn_spec env TermPost callee_fn Pre UwPost) Cont

/-- Normal-only post-call continuation (`live_place_pts`) for calls where `UwPost _ ⊢ False`. -/
abbrev liveUnwindCallRetCont {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (nb : BbName)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF) (K : Thread (BasicMem T) → IProp GF)
    (callee_ret_ty : Ty) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callers' : SpecList (StackFrame (BasicMem T))) (caller_fr' : StackFrame (BasicMem T))
    (up' : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock (M := BasicMem T) { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } nb = .ret caller_th'⌝ -∗
    Post (ret_val, callee_ret_ty) -∗
    LLBC.live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
    K caller_th')

/-- Unwind-only post-call continuation (`live_place_pts_uninit`) for `ub = some uwBb`. -/
abbrev liveUnwindCallUwCont {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (uwBb : BbName)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (K : Thread (BasicMem T) → IProp GF)
    (callee_ret_ty : Ty) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callers' : SpecList (StackFrame (BasicMem T))) (caller_fr' : StackFrame (BasicMem T))
    (up' : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(∀ p caller_th',
    ⌜Thread.jumpToBlock (M := BasicMem T) { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' ++ [p] } uwBb = .ret caller_th'⌝ -∗
    UwPost (up' ++ [p]) -∗
    LLBC.live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty -∗
    K caller_th')

/-- Normal + unwind two-branch post-call continuation (`live_place_pts`) for `nb` and `uwBb`. -/
abbrev liveUnwindCallBothCont {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (nb uwBb : BbName)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (K : Thread (BasicMem T) → IProp GF)
    (callee_ret_ty : Ty) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callers' : SpecList (StackFrame (BasicMem T))) (caller_fr' : StackFrame (BasicMem T))
    (up' : SpecList (ThinPointer (BasicProvenance Unit))) : IProp GF :=
  iprop(liveUnwindCallRetCont env nb Post K callee_ret_ty caller_ret_ptr callers' caller_fr' up' ∧
    liveUnwindCallUwCont env uwBb UwPost K callee_ret_ty caller_ret_ptr callers' caller_fr' up')

/-- Monotonicity + framing helper for `liveUnwindCallEvalWPCore`. -/
private theorem liveUnwindCallEvalWPCore_wand {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (callee_expr : ValueExpr)
    (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (callee_fn : Function) (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (CalleeSpec K : IProp GF)
    (Cont₁ Cont₂ : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hCont : ∀ crty crp cs cfr up', Cont₁ crty crp cs cfr up' -∗ K -∗ Cont₂ crty crp cs cfr up') :
    liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
      arguments ret_expr callee_fn Pre CalleeSpec Cont₁ -∗ K -∗
      liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
        arguments ret_expr callee_fn Pre CalleeSpec Cont₂ := by
  iintro H1 HK; iapply wpi_wand $$ H1
  iintro %res1 ⟨Huninit, Hwand⟩; rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'; ihave H2 := Hwand $$ Huninit'; iapply wpi_wand $$ H2
  iintro %res2 ⟨%hfn, Hargs⟩; rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  isplitr; · ipureintro; exact hfn
  ihave Hargs' := evalArgsWP_frame_r (threadWP env TermPost) tid env arguments th2 _ K $$ [HK Hargs]
  · isplitl [HK]
    · iexact HK
    · iexact Hargs
  iapply (evalArgsWP_wand (threadWP env TermPost) tid env arguments th2) $$ Hargs'
  iintro %res3 ⟨⟨%crty, %crp, %cs, %cfr, %up', %hp, Hvals, Hspec, Hpre, Hdst, Hcont⟩, HK3⟩
  rcases res3 with ⟨evalArgs, th3⟩; iexists crty, crp, cs, cfr, up'
  isplitr [Hvals Hspec Hpre Hdst Hcont HK3]; { ipureintro; exact hp }
  isplitl [Hvals]; { iexact Hvals }; isplitl [Hspec]; { iexact Hspec }
  isplitl [Hpre]; { iexact Hpre }; isplitl [Hdst]; { iexact Hdst }
  iapply hCont $$ Hcont HK3

private theorem threadWP_call_unwind_live_core {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (next_block ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (CalleeSpec P : IProp GF)
    (hspec : ∀ cs cfr crp up', CalleeSpec ⊢ live_unwind_fn_wp env TermPost callee_fn Pre Post UwPost tid cs cfr next_block ub crp .Enabled up')
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr next_block ub)
    (hstep : P ⊢ liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre CalleeSpec
      (fun callee_ret_ty caller_ret_ptr callers' caller_fr' up' => iprop(
        (∀ ret_val, Post (ret_val, callee_ret_ty) -∗
          ∃ nb caller_th', ⌜next_block = some nb ∧
              ({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ ∗
            (LLBC.live_place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗ threadWP env TermPost tid caller_th')) ∧
        (∀ up_uw, ⌜∃ p, up_uw = up' ++ [p]⌝ -∗ UwPost up_uw -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up_uw } : Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (LLBC.live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty -∗ threadWP env TermPost tid caller_th'))))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP; iapply threadWP_step; inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤) callers caller_fr .Enabled up env blk hbb hlen_stmts)
  rw [hterm]
  iapply (LLBC.iwp_evalTerminator_call_complete_live hwide (threadWP env TermPost) TermPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    env callee_expr caller_conv arguments ret_expr next_block ub _ P ?_) $$ HP
  iintro HP; ihave H1 := hstep $$ HP; iapply wpi_wand $$ H1
  iintro %res1 ⟨Hret_live, Hwand1⟩; rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  isplitl [Hret_live]; · iexact Hret_live
  iintro Hret_live'; ihave H2 := Hwand1 $$ Hret_live'; iapply wpi_wand $$ H2
  iintro %res2 ⟨%hfn, Hargs⟩; rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iexists callee_fn; isplitr; · ipureintro; exact hfn
  iapply (evalArgsWP_wand (threadWP env TermPost) tid env arguments th2) $$ Hargs
  iintro %res3 ⟨%crty, %crp, %cs, %cfr, %up',
      %⟨hwf, hvsz, hconv, hret, hcompat, hlen, hargs_c, hth3, hrp⟩, Hvals, Hspec, Hpre, Hdst, Hcont⟩
  rcases res3 with ⟨evalArgs, th3⟩; iexists crty
  isplitr; · ipureintro; exact ⟨hwf, hvsz, hconv, hret, hcompat, hlen, hargs_c⟩
  isplitl [Hvals]; · iexact Hvals
  iintro %callee_fr %ret_ptr %arg_ptrs %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm, hsorted⟩ Hret_fr Hargs_fr
  subst hth3 hrp; dsimp only; simp only [List.append_assoc, List.cons_append, List.nil_append]
  ihave Hwp := hspec cs cfr crp up' $$ Hspec
  ieval (unfold live_unwind_fn_wp) at Hwp
  iapply Hwp $$ %callee_fr %ret_ptr %arg_ptrs %evalArgs %crty [] Hpre Hret_fr Hargs_fr Hdst
  · ipureintro; exact ⟨rfl, hret, hf, hspa, hnb, hns, hex, hperm, hlen, hlen_ap, hsorted⟩
  · iexact Hcont

/-- General live-place step-and-call rule for `threadWP` on `Terminator.Call ... (some nb) ub`
    with arbitrary `ub : Option BbName`, discharging the callee via `live_unwind_fn_spec`. -/
theorem threadWP_call_unwind_opt_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (fun callee_ret_ty caller_ret_ptr callers' caller_fr' up' => iprop(
        liveUnwindCallRetCont env nb Post (threadWP env TermPost tid) callee_ret_ty caller_ret_ptr callers' caller_fr' up' ∧
        (∀ up_uw, ⌜∃ p, up_uw = up' ++ [p]⌝ -∗ UwPost up_uw -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              Thread.jumpToBlock (M := BasicMem T) { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up_uw } uwBb = .ret caller_th'⌝ ∗
            (LLBC.live_place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty -∗ threadWP env TermPost tid caller_th'))))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_live_core hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr (some nb) ub callee_fn Pre Post UwPost
    (live_unwind_fn_spec env TermPost callee_fn Pre Post UwPost) P
    (by intro cs cfr crp up'; unfold live_unwind_fn_spec; iintro #Hspec; iapply Hspec $$ %tid %cs %cfr %nb %ub %crp %ThreadState.Enabled %up')
    hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (liveUnwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Hcont _
    isplit
    · iintro %ret_val Hpost
      have hjmp := Thread.jumpToBlock_append_singleton cs cfr .Enabled up' nb
      iexists nb, { stack := cs ++ [cfr.jumpToBlock nb], state := .Enabled, unwind_payloads := up' }
      isplitr [Hpost Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hpts; ihave Hret_cont := BI.and_elim_l $$ Hcont
      iapply Hret_cont $$ [] Hpost Hpts; ipureintro; exact hjmp
    · iapply BI.and_elim_r; iexact Hcont
  · itrivial

/-- Live-place step-and-call rule for `threadWP` on `Terminator.Call ... (some nb) (some uwBb)`
    using `live_place_pts_uninit`, `live_place_pts`, and `live_unwind_fn_spec`. -/
theorem threadWP_call_unwind_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (liveUnwindCallBothCont env nb uwBb Post UwPost (threadWP env TermPost tid))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_opt_live hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb (some uwBb) callee_fn Pre Post UwPost P hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (liveUnwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Hcont _
    isplit
    · iapply BI.and_elim_l; iexact Hcont
    · iintro %up_uw %⟨p, hup_uw⟩ Huw; subst hup_uw
      have hjmp := Thread.jumpToBlock_append_singleton cs cfr .Enabled (up' ++ [p]) uwBb
      iexists uwBb, { stack := cs ++ [cfr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up' ++ [p] }
      isplitr [Huw Hcont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hdst'; ihave Huw_cont := BI.and_elim_r $$ Hcont
      iapply Huw_cont $$ %p %_ [] Huw Hdst'; ipureintro; exact hjmp
  · itrivial

/-- Live-place step-and-call rule for `threadWP` on a call with `next_block = some nb` and
    arbitrary `ub` (including `ub = none`) when the callee never unwinds
    (`∀ up', UwPost up' ⊢ False`). -/
theorem threadWP_call_unwind_no_unwind_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up', UwPost up' ⊢ iprop(False)) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (liveUnwindCallRetCont env nb Post (threadWP env TermPost tid))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_opt_live hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post UwPost P hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (liveUnwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Hret_cont _
    isplit; · iexact Hret_cont
    · iintro %up_uw %_ Huw; ihave Hf := hUw up_uw $$ Huw; iexfalso; iexact Hf
  · itrivial

/-- Live-place step-and-call rule for `threadWP` on a diverging unwinding call
    (`Terminator.Call ... none (some uwBb)`), discharging the callee via
    `live_unwind_diverging_fn_spec` and giving the caller the unwind continuation at `uwBb`. -/
theorem threadWP_call_unwind_diverging_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢ liveUnwindDivergingCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre UwPost
      (liveUnwindCallUwCont env uwBb UwPost (threadWP env TermPost tid))) :
    ▷ P ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_unwind_live_core hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr none (some uwBb) callee_fn Pre (fun _ => iprop(False)) UwPost
    (live_unwind_diverging_fn_spec env TermPost callee_fn Pre UwPost) P
    (by intro cs cfr crp up'; unfold live_unwind_diverging_fn_spec live_unwind_diverging_fn_wp; iintro #Hspec
        iapply Hspec $$ %tid %cs %cfr %none %(some uwBb) %crp %ThreadState.Enabled %up')
    hbb hlen_stmts hterm)
  iintro HP; ihave H1 := hstep $$ HP
  iapply (liveUnwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ iprop(emp) _ _ ?_) $$ H1 []
  · iintro %crty %crp %cs %cfr %up' Huw_cont _
    isplit
    · iintro %_ Hfalse; iexfalso; iexact Hfalse
    · iintro %up_uw %⟨p, hup_uw⟩ Huw; subst hup_uw
      have hjmp := Thread.jumpToBlock_append_singleton cs cfr .Enabled (up' ++ [p]) uwBb
      iexists uwBb, { stack := cs ++ [cfr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up' ++ [p] }
      isplitr [Huw Huw_cont]; · ipureintro; exact ⟨rfl, hjmp⟩
      iintro Hdst'; iapply Huw_cont $$ %p %_ [] Huw Hdst'; ipureintro; exact hjmp
  · itrivial

private theorem cfg_region_wp_of_live_unwind_call {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (CalleeSpec P : IProp GF)
    (Cont_reg Cont_th : Ty → ThinPointer (BasicProvenance Unit) → SpecList (StackFrame (BasicMem T)) →
      StackFrame (BasicMem T) → SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hth : ∀ Q, (Q ⊢ liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
        arguments ret_expr callee_fn Pre CalleeSpec Cont_th) →
      ▷ Q ⊢ threadWP env TermPost tid { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up })
    (hstep : P ⊢ liveUnwindCallEvalWPCore env TermPost tid callers caller_fr up callee_expr caller_conv
      arguments ret_expr callee_fn Pre CalleeSpec Cont_reg)
    (hCont : ∀ crty crp cs cfr up',
      Cont_reg crty crp cs cfr up' -∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗ threadWP env TermPost tid th') -∗
      Cont_th crty crp cs cfr up') :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP HK
  iapply (hth iprop(P ∗ (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
      threadWP env TermPost tid th')) ?_)
  · iintro ⟨HP', HK'⟩
    ihave H1 := hstep $$ HP'
    iapply (liveUnwindCallEvalWPCore_wand env TermPost tid callers caller_fr up callee_expr caller_conv
      arguments ret_expr callee_fn Pre CalleeSpec _ _ _ hCont) $$ H1 HK'
  · inext
    isplitl [HP]; · iexact HP
    · iexact HK

/-- Live-place `cfg_region_wp` rule for `Terminator.Call ... (some nb) (some uwBb)` using
    `live_unwind_fn_spec`. -/
theorem cfg_region_wp_call_unwind_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (liveUnwindCallBothCont env nb uwBb Post UwPost (cfg_region_wp env TermPost tid exits))) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_of_live_unwind_call env TermPost tid exits callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ P _ _
    (fun Q hQ => threadWP_call_unwind_live hwide env TermPost tid callers caller_fr up blk
      callee_expr caller_conv arguments ret_expr nb uwBb callee_fn Pre Post UwPost Q hbb hlen_stmts hterm hQ)
    hstep ?_
  iintro %crty %crp %cs %cfr %up' Hcont HK3
  isplit
  · iintro %ret_val %caller_th' %hjmp Hpost Hpts
    ihave Hret_cont := BI.and_elim_l $$ Hcont
    iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
    isplitr [HK3]; · iapply Hret_cont $$ [] Hpost Hpts; ipureintro; exact hjmp
    · iexact HK3
  · iintro %p %caller_th' %hjmp Huw Hdst'
    ihave Huw_cont := BI.and_elim_r $$ Hcont
    iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
    isplitr [HK3]; · iapply Huw_cont $$ [] Huw Hdst'; ipureintro; exact hjmp
    · iexact HK3

/-- Live-place `cfg_region_wp` rule for `Terminator.Call ... (some nb) ub` when the callee never
    unwinds (`∀ up', UwPost up' ⊢ False`). -/
theorem cfg_region_wp_call_unwind_no_unwind_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up', UwPost up' ⊢ iprop(False)) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (liveUnwindCallRetCont env nb Post (cfg_region_wp env TermPost tid exits))) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_of_live_unwind_call env TermPost tid exits callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ P _ _
    (fun Q hQ => threadWP_call_unwind_no_unwind_live hwide env TermPost tid callers caller_fr up blk
      callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post UwPost hUw Q hbb hlen_stmts hterm hQ)
    hstep ?_
  iintro %crty %crp %cs %cfr %up' Hret_cont HK3 %ret_val %caller_th' %hjmp Hpost Hpts
  iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
  isplitr [HK3]; · iapply Hret_cont $$ [] Hpost Hpts; ipureintro; exact hjmp
  · iexact HK3

/-- Live-place `cfg_region_wp` rule for a diverging unwinding call
    (`Terminator.Call ... none (some uwBb)`) with `live_unwind_diverging_fn_spec`. -/
theorem cfg_region_wp_call_unwind_diverging_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢ liveUnwindDivergingCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre UwPost
      (liveUnwindCallUwCont env uwBb UwPost (cfg_region_wp env TermPost tid exits))) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_of_live_unwind_call env TermPost tid exits callers caller_fr up callee_expr caller_conv
    arguments ret_expr callee_fn Pre _ P _ _
    (fun Q hQ => threadWP_call_unwind_diverging_live hwide env TermPost tid callers caller_fr up blk
      callee_expr caller_conv arguments ret_expr uwBb callee_fn Pre UwPost Q hbb hlen_stmts hterm hQ)
    hstep ?_
  iintro %crty %crp %cs %cfr %up' Huw_cont HK3 %p %caller_th' %hjmp Huw Hdst'
  iapply (cfg_region_wp_adequacy env TermPost tid exits caller_th')
  isplitr [HK3]; · iapply Huw_cont $$ [] Huw Hdst'; ipureintro; exact hjmp
  · iexact HK3

/-- Live-place `structured_wp` corollary for `Terminator.Call ... (some nb) (some uwBb)` using
    `live_unwind_fn_spec`. -/
theorem structured_wp_call_unwind_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) (some uwBb))
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (liveUnwindCallBothCont env nb uwBb Post UwPost (structured_wp env TermPost tid exits post))) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_unwind_live hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb uwBb callee_fn Pre Post UwPost P
    hbb hlen_stmts hterm hstep

/-- Live-place `structured_wp` corollary for `Terminator.Call ... (some nb) ub` when
    `UwPost _ ⊢ False`. -/
theorem structured_wp_call_unwind_no_unwind_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hUw : ∀ up', UwPost up' ⊢ iprop(False)) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ liveUnwindCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre Post UwPost
      (liveUnwindCallRetCont env nb Post (structured_wp env TermPost tid exits post))) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_unwind_no_unwind_live hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post UwPost hUw P
    hbb hlen_stmts hterm hstep

/-- Live-place `structured_wp` corollary for a diverging unwinding call
    (`Terminator.Call ... none (some uwBb)`) with `live_unwind_diverging_fn_spec`. -/
theorem structured_wp_call_unwind_diverging_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (uwBb : BbName) (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none (some uwBb))
    (hstep : P ⊢ liveUnwindDivergingCallEvalWP env TermPost tid callers caller_fr up
      callee_expr caller_conv arguments ret_expr callee_fn Pre UwPost
      (liveUnwindCallUwCont env uwBb UwPost (structured_wp env TermPost tid exits post))) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_unwind_diverging_live hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr uwBb callee_fn Pre UwPost P
    hbb hlen_stmts hterm hstep

end UnwindCallRules

/-! ## Section 3: Callee-Side `ResumeUnwind` Bridge & 2-Function Unwind Test -/

section CalleeResumeUnwindBridge

/-- Callee-side bridge discharging `unwind_fn_wp`'s unwind continuation when a callee frame `fr`
    executes `Terminator.ResumeUnwind` with `stack_pop_action = .BackToCaller next_block ub caller_ret_ptr`
    (arbitrary `ub : Option BbName`). Given `up = up_entry ++ [p]`, tears down `fr`'s locals via
    `iwp_stepTermLang_resumeUnwind_goto`, jumps to `uwBb` in `caller_fr`, and applies the unwind
    continuation with `UwPost up` and uninitialized `caller_ret_ptr`. -/
theorem unwind_fn_wp_resumeUnwind {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (local_slot_res T env fr.func) fr.locals.entries ∗ UwPost up ∗
        place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up', ⌜∃ p, up' = up_entry ++ [p]⌝ -∗ UwPost up' -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP env TermPost tid caller_th'))) ⊢
      threadWP env TermPost tid { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre; iapply threadWP_step_enabled; inext
  icases Hpre with ⟨Hlocs, Huw, Hdst, Huw_cont⟩
  ihave ⟨%uwBb, %caller_th', %⟨hub_eq, hjmp⟩, Hk⟩ := Huw_cont $$ %up [] Huw; · ipureintro; exact hup
  subst hub_eq
  have hstack_eq : callers ++ [caller_fr, fr] = (callers ++ [caller_fr]) ++ [fr] := by simp [List.append_assoc]
  rw [hstack_eq]
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    (callers ++ [caller_fr]) fr .Enabled up env blk hblk heq)
  rw [hterm]
  ihave Hres := iwp_stepTermLang_resumeUnwind_goto (threadWP env TermPost) TermPost tid (Ms := ⊤)
    (callers ++ [caller_fr]) fr .Enabled up env next_block uwBb caller_ret_ptr caller_th' hpop hjmp $$ Hlocs
  iapply wpi_wand $$ Hres; iintro %th %hth; subst hth
  isplitr; · ipureintro; exact (Thread.jumpToBlock_state hjmp)
  iapply Hk $$ Hdst

/-- Live-place variant of `unwind_fn_wp_resumeUnwind`: lifts the callee's `ResumeUnwind` step
    from `live_local_slot_res` and `live_place_pts_uninit` to `live_unwind_fn_wp`'s unwind
    continuation. -/
theorem unwind_fn_wp_resumeUnwind_live {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (LLBC.live_local_slot_res T env fr.func) fr.locals.entries ∗ UwPost up ∗
        LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up', ⌜∃ p, up' = up_entry ++ [p]⌝ -∗ UwPost up' -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP env TermPost tid caller_th'))) ⊢
      threadWP env TermPost tid { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre; iapply threadWP_step_enabled; inext
  icases Hpre with ⟨Hlocs, Huw, Hdst, Huw_cont⟩
  ihave ⟨%uwBb, %caller_th', %⟨hub_eq, hjmp⟩, Hk⟩ := Huw_cont $$ %up [] Huw; · ipureintro; exact hup
  subst hub_eq
  have hstack_eq : callers ++ [caller_fr, fr] = (callers ++ [caller_fr]) ++ [fr] := by simp [List.append_assoc]
  rw [hstack_eq]
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    (callers ++ [caller_fr]) fr .Enabled up env blk hblk heq)
  rw [hterm]
  ihave Hres := LLBC.iwp_stepTermLang_resumeUnwind_goto_live (threadWP env TermPost) TermPost tid (Ms := ⊤)
    (callers ++ [caller_fr]) fr .Enabled up env next_block uwBb caller_ret_ptr caller_th' hpop hjmp $$ Hlocs
  iapply wpi_wand $$ Hres; iintro %th %hth; subst hth
  isplitr; · ipureintro; exact (Thread.jumpToBlock_state hjmp)
  iapply Hk $$ Hdst

/-- `cfg_region_wp` wrapper for `unwind_fn_wp_resumeUnwind`, dropping the unreachable CFG exit
    continuation because `Terminator.ResumeUnwind` pops the callee frame and transfers directly to
    the caller's unwind continuation. -/
theorem cfg_region_wp_unwind_fn_resumeUnwind {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (local_slot_res T env fr.func) fr.locals.entries ∗ UwPost up ∗
        place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up', ⌜∃ p, up' = up_entry ++ [p]⌝ -∗ UwPost up' -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP env TermPost tid caller_th'))) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of; iintro Hpre _HK
  iapply (unwind_fn_wp_resumeUnwind env TermPost tid callers caller_fr fr up_entry up blk
    next_block ub caller_ret_ptr callee_ret_ty UwPost hblk heq hterm hpop hup) $$ Hpre

/-- `structured_wp` corollary for `unwind_fn_wp_resumeUnwind`. -/
theorem structured_wp_unwind_fn_resumeUnwind {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (local_slot_res T env fr.func) fr.locals.entries ∗ UwPost up ∗
        place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up', ⌜∃ p, up' = up_entry ++ [p]⌝ -∗ UwPost up' -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP env TermPost tid caller_th'))) ⊢
      structured_wp env TermPost tid exits post { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_unwind_fn_resumeUnwind env TermPost tid (exits.toExits post) callers caller_fr fr
    up_entry up blk next_block ub caller_ret_ptr callee_ret_ty UwPost hblk heq hterm hpop hup

/-- Live-place `cfg_region_wp` wrapper for `unwind_fn_wp_resumeUnwind_live`, dropping the
    unreachable CFG exit continuation. -/
theorem cfg_region_wp_unwind_fn_resumeUnwind_live {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (LLBC.live_local_slot_res T env fr.func) fr.locals.entries ∗ UwPost up ∗
        LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up', ⌜∃ p, up' = up_entry ++ [p]⌝ -∗ UwPost up' -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP env TermPost tid caller_th'))) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of; iintro Hpre _HK
  iapply (unwind_fn_wp_resumeUnwind_live env TermPost tid callers caller_fr fr up_entry up blk
    next_block ub caller_ret_ptr callee_ret_ty UwPost hblk heq hterm hpop hup) $$ Hpre

/-- Live-place `structured_wp` corollary for `unwind_fn_wp_resumeUnwind_live`. -/
theorem structured_wp_unwind_fn_resumeUnwind_live {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up_entry up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ret_ty : Ty) (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr)
    (hup : ∃ p, up = up_entry ++ [p]) :
    ▷ (listSep (LLBC.live_local_slot_res T env fr.func) fr.locals.entries ∗ UwPost up ∗
        LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
        (∀ up', ⌜∃ p, up' = up_entry ++ [p]⌝ -∗ UwPost up' -∗
          ∃ uwBb caller_th', ⌜ub = some uwBb ∧
              ({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } :
                Thread (BasicMem T)).jumpToBlock uwBb = .ret caller_th'⌝ ∗
            (LLBC.live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
              threadWP env TermPost tid caller_th'))) ⊢
      structured_wp env TermPost tid exits post { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_unwind_fn_resumeUnwind_live env TermPost tid (exits.toExits post) callers caller_fr fr
    up_entry up blk next_block ub caller_ret_ptr callee_ret_ty UwPost hblk heq hterm hpop hup

end CalleeResumeUnwindBridge

/-! ## Self-Contained 2-Function End-to-End Unwinding Unit Test -/

section UnwindCallTest

private def uwTestRawPtrTy : Ty := .Ptr (.Raw .None)
private def uwTestLoc0 : LocalName := ⟨⟨0⟩⟩
private def uwTestBb (n : UInt32) : BbName := ⟨⟨n⟩⟩
private def uwTestCalleeName : FnName := ⟨⟨1⟩⟩
private def uwTestCallerName : FnName := ⟨⟨0⟩⟩

private def uwTestPayloadPtr : ThinPointer (BasicProvenance Unit) := { addr := 4096, provenance := none }

/-- Callee function: immediately initiates unwinding (`StartUnwind` with `uwTestPayloadPtr`, then
    `ResumeUnwind`), popping its frame to the caller's `uwBb`. -/
private def uwTestCalleeFn : Function :=
  { locals := ⟨[(uwTestLoc0, uwTestRawPtrTy)]⟩, args := [], ret := uwTestLoc0
    calling_convention := .Rust
    blocks := ⟨[
      (uwTestBb 0, { statements := [], terminator := .StartUnwind (.Constant (.PointerWithoutProvenance 4096) uwTestRawPtrTy) (uwTestBb 1), kind := .Regular }),
      (uwTestBb 1, { statements := [], terminator := .ResumeUnwind, kind := .Cleanup })
    ]⟩
    start := uwTestBb 0, implicit_writes := false }

private def uwTestMainName : FnName := ⟨⟨2⟩⟩

/-- Minimal C entry point so `uwTestProg` satisfies `Program.Wf`. -/
private def uwTestMainFn : Function :=
  { locals := ⟨[(uwTestLoc0, unitTy)]⟩, args := [], ret := uwTestLoc0, calling_convention := .C
    blocks := ⟨[(uwTestBb 0, { statements := [], terminator := .Intrinsic .Exit [] (.Local uwTestLoc0) none, kind := .Regular })]⟩
    start := uwTestBb 0, implicit_writes := false }

/-- Caller function: calls `uwTestCalleeName` with normal target `bb 1` (`Unreachable`) and
    unwind target `bb 2`, catches the payload via `GetUnwindPayload`, clears it with
    `StopUnwind`, and returns the caught pointer normally via `Return`. -/
private def uwTestCallerFn : Function :=
  { locals := ⟨[(uwTestLoc0, uwTestRawPtrTy)]⟩, args := [], ret := uwTestLoc0
    calling_convention := .Rust
    blocks := ⟨[
      (uwTestBb 0, { statements := [], terminator := .Call (.Constant (.FnPointer uwTestCalleeName) (.Ptr .FnPtr)) .Rust [] (.Local uwTestLoc0) (some (uwTestBb 1)) (some (uwTestBb 2)), kind := .Regular }),
      (uwTestBb 1, { statements := [], terminator := .Unreachable, kind := .Regular }),
      (uwTestBb 2, { statements := [], terminator := .Intrinsic .GetUnwindPayload [] (.Local uwTestLoc0) (some (uwTestBb 3)), kind := .Catch }),
      (uwTestBb 3, { statements := [], terminator := .StopUnwind (uwTestBb 4), kind := .Catch }),
      (uwTestBb 4, { statements := [], terminator := .Return, kind := .Regular })
    ]⟩
    start := uwTestBb 0, implicit_writes := false }

/-- Diverging-call caller function: calls `uwTestCalleeName` with `next_block = none` and unwind
    target `bb 1`, catches the payload via `GetUnwindPayload`, clears it with `StopUnwind`, and
    returns the caught pointer normally via `Return`. -/
private def uwTestDivCallerFn : Function :=
  { locals := ⟨[(uwTestLoc0, uwTestRawPtrTy)]⟩, args := [], ret := uwTestLoc0
    calling_convention := .Rust
    blocks := ⟨[
      (uwTestBb 0, { statements := [], terminator := .Call (.Constant (.FnPointer uwTestCalleeName) (.Ptr .FnPtr)) .Rust [] (.Local uwTestLoc0) none (some (uwTestBb 1)), kind := .Regular }),
      (uwTestBb 1, { statements := [], terminator := .Intrinsic .GetUnwindPayload [] (.Local uwTestLoc0) (some (uwTestBb 2)), kind := .Catch }),
      (uwTestBb 2, { statements := [], terminator := .StopUnwind (uwTestBb 3), kind := .Catch }),
      (uwTestBb 3, { statements := [], terminator := .Return, kind := .Regular })
    ]⟩
    start := uwTestBb 0, implicit_writes := false }

private def uwTestProg : Program :=
  { functions := ⟨[(uwTestCallerName, uwTestCallerFn), (uwTestCalleeName, uwTestCalleeFn), (uwTestMainName, uwTestMainFn)]⟩
    start := uwTestMainName, globals := SpecMap.empty, traits := SpecMap.empty, vtables := SpecMap.empty }

private abbrev uwTestCont {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (next_block ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (Post : (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (UwPost : SpecList (ThinPointer (BasicProvenance Unit)) → IProp GF) : IProp GF :=
  iprop((∀ ret_val, Post (ret_val, uwTestRawPtrTy) -∗
      ∃ nb_0 caller_th',
        ⌜next_block = some nb_0 ∧
          Thread.jumpToBlock (M := BasicMem X86_64)
            { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
            nb_0 = .ret caller_th'⌝ ∗
        (place_pts X86_64 env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val uwTestRawPtrTy -∗
          threadWP env TermPost tid caller_th')) ∧
    (∀ up', ⌜∃ p, up' = up ++ [p]⌝ -∗ UwPost up' -∗
      ∃ uwBb caller_th',
        ⌜ub = some uwBb ∧
          Thread.jumpToBlock (M := BasicMem X86_64)
            { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' }
            uwBb = .ret caller_th'⌝ ∗
        (place_pts_uninit X86_64 env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) uwTestRawPtrTy -∗
          threadWP env TermPost tid caller_th')))

private theorem uwTestProg_wf : uwTestProg.Wf X86_64 := by
  unfold Program.Wf; cbv

private theorem uwTest_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem uwTest_rawPtrTy_wf (prog : Program) : uwTestRawPtrTy.Wf X86_64 prog := by
  unfold uwTestRawPtrTy Ty.Wf Ty.checkWf; rfl

private theorem uwTestCalleeFn_wf : uwTestCalleeFn.Wf X86_64 uwTestProg := by
  unfold Function.Wf; cbv
private theorem uwTestCalleeFn_validSize : uwTestCalleeFn.localsValidSize X86_64 = true := by decide

private theorem uwTest_payload_val_valid {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢
      val_valid X86_64 env (.Ptr (uwTestPayloadPtr.widen none)) uwTestRawPtrTy := by
  unfold val_valid ptr_valid
  dsimp only [uwTestRawPtrTy, uwTestPayloadPtr, PtrType.safePointee]
  iintro _
  isplitr; · ipureintro; decide
  isplitr; · ipureintro; trivial
  itrivial

private theorem uwTest_frame_eq_of_perm {fr : StackFrame (BasicMem X86_64)}
    {func : Function}
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    {spa : StackPopAction (BasicProvenance Unit)} {bb : BbName}
    (hf : fr.func = func) (hspa : fr.stack_pop_action = spa)
    (hnb : fr.next_block = bb) (hns : fr.next_stmt = 0) (hex : fr.extra = ())
    (hperm : List.Perm fr.locals.entries [(uwTestLoc0, ret_ptr)]) :
    fr = StackFrame.mk func (SpecMap.mk [(uwTestLoc0, ret_ptr)]) spa bb 0 () := by
  have hent : fr.locals.entries = [(uwTestLoc0, ret_ptr)] := by
    have hlen := List.Perm.length_eq hperm
    cases h : fr.locals.entries with
    | nil => simp [h] at hlen
    | cons x xs =>
      cases xs with
      | nil =>
        rw [h] at hperm
        have hx : x = (uwTestLoc0, ret_ptr) := by simpa using hperm.mem_iff.mp (by simp)
        subst hx; rfl
      | cons _ _ => simp [h] at hlen
  rcases fr with ⟨f, ⟨ents⟩, s, b, ns, ex⟩
  dsimp only at hf hspa hnb hns hex hent
  subst hf hspa hnb hns hex hent
  rfl

/-- Diverging-unwinding callee specification proved via `cfg_region_wp_startUnwind` and
    `cfg_region_wp_unwind_fn_resumeUnwind`: `uwTestCalleeFn` always unwinds (`Post := fun _ => False`),
    pushing `uwTestPayloadPtr` onto `unwind_payloads` for arbitrary `next_block : Option BbName`. -/
theorem uwTestCalleeFn_unwind_diverging_spec
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (TermPost : TerminationInfo → IProp GF) :
    ⊢ unwind_diverging_fn_spec env TermPost uwTestCalleeFn
        (fun args => iprop(⌜args = []⌝))
        (fun up' => iprop(⌜SpecList.last up' = some uwTestPayloadPtr⌝)) := by
  unfold unwind_diverging_fn_spec unwind_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    %⟨hst, hret_ty, hf, hspa, hnb, hns, hex, hperm, hlen_args, hlen_ap⟩
    %hargs Hret Hargs Hdst Hcont
  subst hst
  have hargs_nil : args = [] := hargs
  subst hargs_nil
  have hap_nil : arg_ptrs = [] := List.length_eq_zero_iff.mp hlen_ap
  subst hap_nil
  have hcty : callee_ret_ty = uwTestRawPtrTy := by
    rw [show uwTestCalleeFn.locals.get uwTestCalleeFn.ret = some uwTestRawPtrTy from rfl] at hret_ty
    exact (Option.some.inj hret_ty).symm
  subst hcty
  have hnb0 : callee_fr.next_block = uwTestBb 0 := hnb
  have hperm0 : List.Perm callee_fr.locals.entries [(uwTestLoc0, ret_ptr)] := by
    simpa [uwTestCalleeFn] using hperm
  have hfr_eq := uwTest_frame_eq_of_perm hf hspa hnb0 hns hex hperm0
  subst hfr_eq
  have hlocs : frame_ret_pts X86_64 env
      (StackFrame.mk uwTestCalleeFn ⟨[(uwTestLoc0, ret_ptr)]⟩
        (.BackToCaller next_block ub caller_ret_ptr) (uwTestBb 0) 0 ())
      ret_ptr uwTestRawPtrTy ∗
      frame_args_pts X86_64 env
      (StackFrame.mk uwTestCalleeFn ⟨[(uwTestLoc0, ret_ptr)]⟩
        (.BackToCaller next_block ub caller_ret_ptr) (uwTestBb 0) 0 ())
      uwTestCalleeFn.args [] [] ⊢@{IProp GF}
      listSep (local_slot_res X86_64 env uwTestCalleeFn) [(uwTestLoc0, ret_ptr)] :=
    frame_ret_and_args_to_locals_res env _ ret_ptr uwTestRawPtrTy uwTestCalleeFn.args [] []
      rfl rfl rfl (List.Perm.refl _)
  ihave Hlocs := hlocs $$ [Hret Hargs]
  · isplitl [Hret]; · iexact Hret
    · iexact Hargs
  have hstack_eq : callers ++ [caller_fr, StackFrame.mk uwTestCalleeFn ⟨[(uwTestLoc0, ret_ptr)]⟩
      (.BackToCaller next_block ub caller_ret_ptr) (uwTestBb 0) 0 ()] =
      (callers ++ [caller_fr]) ++ [StackFrame.mk uwTestCalleeFn ⟨[(uwTestLoc0, ret_ptr)]⟩
        (.BackToCaller next_block ub caller_ret_ptr) (uwTestBb 0) 0 ()] := by
    simp [List.append_assoc]
  rw [hstack_eq]
  let P_uw : IProp GF := iprop(
    listSep (local_slot_res X86_64 env uwTestCalleeFn) [(uwTestLoc0, ret_ptr)] ∗
    place_pts_uninit X86_64 env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) uwTestRawPtrTy ∗
    uwTestCont env TermPost tid callers caller_fr next_block ub caller_ret_ptr up
      (fun _ => iprop(False)) (fun up' => iprop(⌜SpecList.last up' = some uwTestPayloadPtr⌝)))
  iapply (cfg_region_wp_adequacy env TermPost tid (fun _ _ => iprop(False)))
  isplitl [Hlocs Hdst Hcont]
  · iapply (cfg_region_wp_startUnwind env TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) _ up _ _ (uwTestBb 1) rfl rfl rfl P_uw)
    · iapply (wpi_apply_frame_emp P_uw
        (iwp_evalValue_constant_ptrWithoutProvenance (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env 4096 uwTestRawPtrTy))
      intro ((val, ty), th1)
      iintro ⟨%hvt, Hlocs, Hdst, Hcont⟩
      rcases Prod.mk.inj hvt with ⟨hpt, rfl⟩
      rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      iexists (ThinPointer.mk 4096 none).widen none,
        { stack := (callers ++ [caller_fr]) ++
            [(StackFrame.mk uwTestCalleeFn ⟨[(uwTestLoc0, ret_ptr)]⟩
              (.BackToCaller next_block ub caller_ret_ptr) (uwTestBb 0) 0 ()).jumpToBlock (uwTestBb 1)],
          state := .Enabled,
          unwind_payloads := SpecList.push up uwTestPayloadPtr }
      isplitr [Hlocs Hdst Hcont]
      · ipureintro
        refine ⟨rfl, rfl, ?_, rfl⟩
        exact Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) _ .Enabled _ (uwTestBb 1)
      · simp only [List.append_assoc, List.cons_append, List.nil_append]
        iapply (cfg_region_wp_unwind_fn_resumeUnwind env TermPost tid (fun _ _ => iprop(False))
          callers caller_fr
          ((StackFrame.mk uwTestCalleeFn ⟨[(uwTestLoc0, ret_ptr)]⟩
            (.BackToCaller next_block ub caller_ret_ptr) (uwTestBb 0) 0 ()).jumpToBlock (uwTestBb 1))
          up (SpecList.push up uwTestPayloadPtr) _ next_block ub caller_ret_ptr uwTestRawPtrTy
          (fun up' => iprop(⌜SpecList.last up' = some uwTestPayloadPtr⌝))
          rfl rfl rfl rfl ⟨uwTestPayloadPtr, rfl⟩)
        inext
        dsimp only [StackFrame.jumpToBlock]
        isplitl [Hlocs]; · iexact Hlocs
        isplitr [Hdst Hcont]
        · ipureintro; simp [SpecList.push, SpecList.last]
        isplitl [Hdst]; · iexact Hdst
        iapply BI.and_elim_r
        iexact Hcont
    · inext
      isplitl [Hlocs]; · iexact Hlocs
      isplitl [Hdst]; · iexact Hdst
      iexact Hcont
  · iintro %_ %_ %_ Hfalse; iexfalso; iexact Hfalse

/-- `unwind_fn_spec` specialization of `uwTestCalleeFn_unwind_diverging_spec`. -/
theorem uwTestCalleeFn_unwind_spec
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (TermPost : TerminationInfo → IProp GF) :
    ⊢ unwind_fn_spec env TermPost uwTestCalleeFn
        (fun args => iprop(⌜args = []⌝))
        (fun _ => iprop(False))
        (fun up' => iprop(⌜SpecList.last up' = some uwTestPayloadPtr⌝)) := by
  iapply (unwind_diverging_fn_spec_to_unwind_fn_spec env TermPost uwTestCalleeFn)
  iapply (uwTestCalleeFn_unwind_diverging_spec env TermPost)

/-- End-to-end 2-function caller specification proved using `cfg_region_wp_call_unwind`,
    `cfg_region_wp_getUnwindPayload`, `cfg_region_wp_stopUnwind`, and `cfg_region_wp_return_backToCaller`:
    `uwTestCallerFn` calls `uwTestCalleeFn`, catches its unwind at `bb 2`, retrieves `uwTestPayloadPtr`,
    clears `unwind_payloads`, and returns `uwTestPayloadPtr` normally without unwinding. -/
theorem uwTestCallerFn_unwind_spec
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (TermPost : TerminationInfo → IProp GF)
    (calleePtr : ThinPointer (BasicProvenance Unit))
    (hprog : env.prog = uwTestProg)
    (hfn_ptr : env.fn_ptrs.get uwTestCalleeName = some calleePtr)
    (hfn_from : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok uwTestCalleeFn)) :
    ⊢ unwind_fn_spec env TermPost uwTestCallerFn
        (fun args => iprop(⌜args = []⌝))
        (fun (rv, ty) => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none) ∧ ty = uwTestRawPtrTy⌝))
        (fun _ => iprop(False)) := by
  unfold unwind_fn_spec unwind_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    %⟨hst, hret_ty, hf, hspa, hnb, hns, hex, hperm, hlen_args, hlen_ap⟩
    %hargs Hret Hargs Hdst Hcont
  subst hst
  have hargs_nil : args = [] := hargs
  subst hargs_nil
  have hap_nil : arg_ptrs = [] := List.length_eq_zero_iff.mp hlen_ap
  subst hap_nil
  have hcty : callee_ret_ty = uwTestRawPtrTy := by
    rw [show uwTestCallerFn.locals.get uwTestCallerFn.ret = some uwTestRawPtrTy from rfl] at hret_ty
    exact (Option.some.inj hret_ty).symm
  subst hcty
  have hnb0 : callee_fr.next_block = uwTestBb 0 := hnb
  have hperm0 : List.Perm callee_fr.locals.entries [(uwTestLoc0, ret_ptr)] := by
    simpa [uwTestCallerFn] using hperm
  have hfr_eq := uwTest_frame_eq_of_perm hf hspa hnb0 hns hex hperm0
  subst hfr_eq
  ieval (unfold frame_ret_pts) at Hret
  icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨hr_get, hr_prov, hr_pos, hr_al, hr_lay, _⟩,
      HretInfo, HretAlive, HretUn⟩
  have hret_get : (StackFrame.mk (M := BasicMem X86_64) uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
      (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()).locals.get uwTestLoc0 =
      some ret_ptr := rfl
  have hcallee_wf : uwTestCalleeFn.Wf X86_64 env.prog := by
    rw [hprog]; exact uwTestCalleeFn_wf
  have hraw_wf : uwTestRawPtrTy.Wf X86_64 env.prog := uwTest_rawPtrTy_wf env.prog
  let P_call : IProp GF := iprop(
    alloc_info (T := X86_64) ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    alloc_alive (T := X86_64) ret_id .Stack ret_sz (.own 1) ∗
    place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) uwTestRawPtrTy ∗
    place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) uwTestRawPtrTy ∗
    uwTestCont env TermPost tid callers caller_fr (some nb) ub caller_ret_ptr up
      (fun (rv, ty) => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none) ∧ ty = uwTestRawPtrTy⌝))
      (fun _ => iprop(False)))
  have hstack_eq : callers ++ [caller_fr, StackFrame.mk uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
      (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()] =
      (callers ++ [caller_fr]) ++ [StackFrame.mk uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
        (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()] := by simp [List.append_assoc]
  rw [hstack_eq]
  iapply (cfg_region_wp_adequacy env TermPost tid (fun _ _ => iprop(False)))
  isplitl [HretInfo HretAlive HretUn Hdst Hcont]
  · iapply (cfg_region_wp_call_unwind uwTest_widePtrWf env TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) _ up _ _ _ _ _ (uwTestBb 1) (uwTestBb 2) uwTestCalleeFn
      (fun args => iprop(⌜args = []⌝)) (fun _ => iprop(False))
      (fun up' => iprop(⌜SpecList.last up' = some uwTestPayloadPtr⌝)) P_call rfl rfl rfl)
    · iapply (wpi_apply_frame_emp P_call
        (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          _ env uwTestLoc0 _ uwTestRawPtrTy ret_ptr
          (Thread.curFrame_append_singleton _ _ _ _) rfl hret_get))
      intro ((rp, rty), th1)
      iintro ⟨%hp1, Hinfo, Halive, HretUn, Hdst, Hcont⟩
      rcases Prod.mk.inj hp1 with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      isplitl [HretUn]; · iexact HretUn
      iintro HretUn
      iapply (wpi_apply_frame_emp P_call
        (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          _ env uwTestCalleeName (.Ptr .FnPtr) calleePtr hfn_ptr))
      · intro ((cval, cty), th2)
        iintro ⟨%hcval, Hinfo, Halive, HretUn, Hdst, Hcont⟩
        rcases Prod.mk.inj hcval with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
        isplitr; · ipureintro; exact hfn_from
        dsimp only [evalArgsWP]
        iexists uwTestRawPtrTy, ret_ptr, (callers ++ [caller_fr]), _, up
        isplitr
        · ipureintro; refine ⟨hcallee_wf, uwTestCalleeFn_validSize, rfl, rfl,
            (by unfold checkAbiCompatibility; rfl), rfl, by simp, rfl, rfl⟩
        isplitr; · dsimp only [listSep]; itrivial
        isplitr; · iapply (uwTestCalleeFn_unwind_spec env TermPost)
        isplitr; · ipureintro; rfl
        isplitl [HretUn]; · iexact HretUn
        isplit
        · iintro %_ %_ %_ Hfalse _; iexfalso; iexact Hfalse
        · iintro %p %caller_th' %hjmp %hlast Hloc_un
          have hp_eq : p = uwTestPayloadPtr := by
            have h1 : SpecList.last (up ++ [p]) = some p := by simp [SpecList.last]
            rw [h1] at hlast; exact Option.some.inj hlast
          subst hp_eq
          have hth' : caller_th' = {
              stack := (callers ++ [caller_fr]) ++
                [(StackFrame.mk uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
                  (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()).jumpToBlock (uwTestBb 2)],
              state := .Enabled, unwind_payloads := up ++ [uwTestPayloadPtr] } := by
            have h1 := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr])
              (StackFrame.mk uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
                (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ())
              .Enabled (up ++ [uwTestPayloadPtr]) (uwTestBb 2)
            exact Specr.ITree.ret.inj (hjmp.symm.trans h1)
          subst hth'; dsimp only [StackFrame.jumpToBlock]
          iapply (cfg_region_wp_getUnwindPayload uwTest_widePtrWf env TermPost tid
            (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ (up ++ [uwTestPayloadPtr])
            _ (.Local uwTestLoc0) (uwTestBb 3) (.Raw .None) hraw_wf rfl rfl rfl rfl P_call)
          · iapply (wpi_apply_frame_emp P_call
              (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
                _ env uwTestLoc0 _ uwTestRawPtrTy ret_ptr
                (Thread.curFrame_append_singleton _ _ _ _) rfl rfl))
            intro ((gp, gty), th_g1)
            iintro ⟨%hgp1, Hinfo, Halive, Hloc_un, Hdst, Hcont⟩
            rcases Prod.mk.inj hgp1 with ⟨hgt, rfl⟩; rcases Prod.mk.inj hgt with ⟨rfl, rfl⟩
            iexists uwTestPayloadPtr,
              { stack := (callers ++ [caller_fr]) ++ [StackFrame.mk uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
                  (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 3) 0 ()],
                state := .Enabled, unwind_payloads := up ++ [uwTestPayloadPtr] }
            isplitr [Hinfo Halive Hloc_un Hdst Hcont]
            · ipureintro; refine ⟨rfl, by simp [SpecList.last], ?_, rfl⟩
              exact Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) _ .Enabled _ (uwTestBb 3)
            isplitr [Hinfo Halive Hloc_un Hdst Hcont]
            · ihave Hv := uwTest_payload_val_valid env $$ []; · itrivial
              ieval (unfold uwTestRawPtrTy) at Hv; iexact Hv
            ieval (unfold uwTestRawPtrTy) at Hloc_un
            isplitl [Hloc_un]; · iexact Hloc_un
            iintro Hloc_pts
            iapply (cfg_region_wp_stopUnwind env TermPost tid (fun _ _ => iprop(False))
              (callers ++ [caller_fr]) _ up uwTestPayloadPtr _ (uwTestBb 4) rfl rfl rfl)
            inext; dsimp only [StackFrame.jumpToBlock]
            ihave Hret_cont := BI.and_elim_l $$ Hcont
            ihave ⟨%nb_0, %caller_th'', %⟨hnb0, hjmp0⟩, Hk⟩ :=
              Hret_cont $$ %(.Ptr (uwTestPayloadPtr.widen none)) []; · ipureintro; exact ⟨rfl, rfl⟩
            have hnb_eq : nb_0 = nb := (Option.some.inj hnb0).symm; subst nb_0
            have hpop_caller : (StackFrame.mk (M := BasicMem X86_64) uwTestCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
                (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 4) 0 ()).stack_pop_action =
                .BackToCaller (some nb) ub caller_ret_ptr := rfl
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            iapply (cfg_region_wp_return_backToCaller uwTest_widePtrWf env TermPost tid
                (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr
                uwTestRawPtrTy (.Ptr (uwTestPayloadPtr.widen none)) [] [] iprop(True)
                rfl rfl rfl hpop_caller rfl rfl rfl hraw_wf
                (by iintro _; unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang uwTestRawPtrTy PtrType.safePointee; dsimp only; rw [embedLangStep_pure]; iapply wpi_pure; itrivial))
            isplitr [Hinfo Halive Hloc_pts Hdst Hk]; · itrivial
            isplitl [Hinfo Halive]; · iexists ret_id, ret_sz, ret_al; isplitr; · ipureintro; exact ⟨hr_prov, hr_lay⟩
                                      iframe Hinfo Halive
            isplitl [Hloc_pts]; · dsimp only [uwTestRawPtrTy]; iexact Hloc_pts
            isplitr [Hdst Hk]; · dsimp only [List.nil_append, listSep]; itrivial
            isplitl [Hdst]; · iexact Hdst
            iintro _ Hdst_pts; unfold cfg_region_wp region_wp_of; iintro _HK2
            have hth_eq : caller_th'' =
                { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up } := by
              have h1 := Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
              exact Specr.ITree.ret.inj (hjmp0.symm.trans h1)
            rw [← hth_eq]; iapply Hk $$ Hdst_pts
          · inext; dsimp only [P_call]; iframe Hinfo Halive Hloc_un Hdst Hcont
      · dsimp only [P_call]; iframe Hinfo Halive HretUn Hdst Hcont
    · inext; dsimp only [P_call]; iframe HretInfo HretAlive HretUn Hdst Hcont
  · iintro %_ %_ %_ Hfalse; iexfalso; iexact Hfalse

/-- Live-place diverging-call (`next_block = none, ub = some uwBb`) end-to-end test exercising
    `cfg_region_wp_call_unwind_diverging_live`, `unwind_diverging_fn_spec_to_live_unwind_diverging_fn_spec`,
    `cfg_region_wp_getUnwindPayload_live`, `cfg_region_wp_stopUnwind_live`, and
    `cfg_region_wp_return_backToCaller_live`. -/
theorem uwTestDivCallerFn_live_unwind_spec
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (calleePtr : ThinPointer (BasicProvenance Unit))
    (hprog : env.prog = uwTestProg) (hfn_ptr : env.fn_ptrs.get uwTestCalleeName = some calleePtr)
    (hfn_from : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok uwTestCalleeFn)) :
    ⊢ live_unwind_fn_spec env TermPost uwTestDivCallerFn
        (fun args => iprop(⌜args = []⌝))
        (fun (rv, ty) => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none) ∧ ty = uwTestRawPtrTy⌝))
        (fun _ => iprop(False)) := by
  unfold live_unwind_fn_spec live_unwind_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    %⟨hst, hret_ty, hf, hspa, hnb, hns, hex, hperm, hlen_args, hlen_ap, _⟩ %hargs Hret Hargs Hdst Hcont
  subst hst
  have hargs_nil : args = [] := hargs; subst hargs_nil
  have hap_nil : arg_ptrs = [] := List.length_eq_zero_iff.mp hlen_ap; subst hap_nil
  have hcty : callee_ret_ty = uwTestRawPtrTy := by
    rw [show uwTestDivCallerFn.locals.get uwTestDivCallerFn.ret = some uwTestRawPtrTy from rfl] at hret_ty
    exact (Option.some.inj hret_ty).symm
  subst hcty
  have hnb0 : callee_fr.next_block = uwTestBb 0 := hnb
  have hperm0 : List.Perm callee_fr.locals.entries [(uwTestLoc0, ret_ptr)] := by simpa [uwTestDivCallerFn] using hperm
  have hfr_eq := uwTest_frame_eq_of_perm hf hspa hnb0 hns hex hperm0; subst hfr_eq
  ieval (unfold LLBC.live_frame_ret_pts) at Hret
  icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨hr_get, hr_prov, hr_pos, hr_al, hr_lay, _⟩, HretTok, HretUn⟩
  have hret_get : (StackFrame.mk (M := BasicMem X86_64) uwTestDivCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
      (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()).locals.get uwTestLoc0 = some ret_ptr := rfl
  have hcallee_wf : uwTestCalleeFn.Wf X86_64 env.prog := by rw [hprog]; exact uwTestCalleeFn_wf
  have hraw_wf : uwTestRawPtrTy.Wf X86_64 env.prog := uwTest_rawPtrTy_wf env.prog
  let K_cont : IProp GF := iprop(
    (∀ ret_val, ⌜ret_val = .Ptr (uwTestPayloadPtr.widen none) ∧ uwTestRawPtrTy = uwTestRawPtrTy⌝ -∗
      ∃ nb_0 caller_th', ⌜some nb = some nb_0 ∧
          Thread.jumpToBlock (M := BasicMem X86_64) { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb_0 = .ret caller_th'⌝ ∗
        (LLBC.live_place_pts X86_64 env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val uwTestRawPtrTy -∗
          threadWP env TermPost tid caller_th')) ∧
    (∀ up', ⌜∃ p, up' = up ++ [p]⌝ -∗ ⌜False⌝ -∗
      ∃ uwBb caller_th', ⌜ub = some uwBb ∧
          Thread.jumpToBlock (M := BasicMem X86_64) { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up' } uwBb = .ret caller_th'⌝ ∗
        (LLBC.live_place_pts_uninit X86_64 env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) uwTestRawPtrTy -∗
          threadWP env TermPost tid caller_th')))
  let P_call : IProp GF := iprop(
    LLBC.stackSlotTok X86_64 ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    LLBC.live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) uwTestRawPtrTy ∗
    LLBC.live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) uwTestRawPtrTy ∗
    K_cont)
  have hstack_eq : callers ++ [caller_fr, StackFrame.mk uwTestDivCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
      (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()] =
      (callers ++ [caller_fr]) ++ [StackFrame.mk uwTestDivCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
        (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()] := by simp [List.append_assoc]
  rw [hstack_eq]
  iapply (cfg_region_wp_adequacy env TermPost tid (fun _ _ => iprop(False)))
  isplitl [HretTok HretUn Hdst Hcont]
  · iapply (cfg_region_wp_call_unwind_diverging_live uwTest_widePtrWf env TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) _ up _ _ _ _ _ (uwTestBb 1) uwTestCalleeFn
      (fun args => iprop(⌜args = []⌝)) (fun up' => iprop(⌜SpecList.last up' = some uwTestPayloadPtr⌝))
      P_call rfl rfl rfl)
    · iapply (wpi_apply_frame_emp P_call
        (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          _ env uwTestLoc0 _ uwTestRawPtrTy ret_ptr
          (Thread.curFrame_append_singleton _ _ _ _) rfl hret_get))
      intro ((rp, rty), th1)
      iintro ⟨%hp1, Htok, HretUn, Hdst, Hcont⟩
      rcases Prod.mk.inj hp1 with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      isplitl [HretUn]; · iexact HretUn
      iintro HretUn
      iapply (wpi_apply_frame_emp P_call
        (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          _ env uwTestCalleeName (.Ptr .FnPtr) calleePtr hfn_ptr))
      · intro ((cval, cty), th2)
        iintro ⟨%hcval, Htok, HretUn, Hdst, Hcont⟩
        rcases Prod.mk.inj hcval with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
        isplitr; · ipureintro; exact hfn_from
        dsimp only [evalArgsWP]
        iexists uwTestRawPtrTy, ret_ptr, (callers ++ [caller_fr]), _, up
        isplitr
        · ipureintro; refine ⟨hcallee_wf, uwTestCalleeFn_validSize, rfl, rfl,
            (by unfold checkAbiCompatibility; rfl), rfl, by simp, rfl, rfl⟩
        isplitr; · dsimp only [listSep]; itrivial
        isplitr
        · iapply (unwind_diverging_fn_spec_to_live_unwind_diverging_fn_spec env TermPost uwTestCalleeFn)
          iapply (uwTestCalleeFn_unwind_diverging_spec env TermPost)
        isplitr; · ipureintro; rfl
        isplitl [HretUn]; · iexact HretUn
        iintro %p %caller_th' %hjmp %hlast Hloc_un
        have hp_eq : p = uwTestPayloadPtr := by
          have h1 : SpecList.last (up ++ [p]) = some p := by simp [SpecList.last]
          rw [h1] at hlast; exact Option.some.inj hlast
        subst hp_eq
        have hth' : caller_th' = {
            stack := (callers ++ [caller_fr]) ++
              [(StackFrame.mk uwTestDivCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
                (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 0) 0 ()).jumpToBlock (uwTestBb 1)],
            state := .Enabled, unwind_payloads := up ++ [uwTestPayloadPtr] } :=
          Specr.ITree.ret.inj (hjmp.symm.trans (Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) _ .Enabled _ (uwTestBb 1)))
        subst hth'; dsimp only [StackFrame.jumpToBlock]
        iapply (LLBC.cfg_region_wp_getUnwindPayload_live uwTest_widePtrWf env TermPost tid
          (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ (up ++ [uwTestPayloadPtr])
          _ (.Local uwTestLoc0) (uwTestBb 2) (.Raw .None) hraw_wf rfl rfl rfl rfl P_call)
        · iapply (wpi_apply_frame_emp P_call
            (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
              _ env uwTestLoc0 _ uwTestRawPtrTy ret_ptr
              (Thread.curFrame_append_singleton _ _ _ _) rfl rfl))
          intro ((gp, gty), th_g1)
          iintro ⟨%hgp1, Htok, Hloc_un, Hdst, Hcont⟩
          rcases Prod.mk.inj hgp1 with ⟨hgt, rfl⟩; rcases Prod.mk.inj hgt with ⟨rfl, rfl⟩
          iexists uwTestPayloadPtr, _
          isplitr [Htok Hloc_un Hdst Hcont]
          · ipureintro; exact ⟨rfl, by simp [SpecList.last], Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) _ .Enabled _ (uwTestBb 2), rfl⟩
          isplitr [Htok Hloc_un Hdst Hcont]
          · ihave Hv := uwTest_payload_val_valid env $$ []; · itrivial
            ieval (unfold uwTestRawPtrTy) at Hv; iexact Hv
          ieval (unfold uwTestRawPtrTy) at Hloc_un
          isplitl [Hloc_un]; · iexact Hloc_un
          iintro Hloc_pts
          iapply (LLBC.cfg_region_wp_stopUnwind_live env TermPost tid (fun _ _ => iprop(False))
            (callers ++ [caller_fr]) _ up uwTestPayloadPtr _ (uwTestBb 3) rfl rfl rfl)
          inext; dsimp only [StackFrame.jumpToBlock]
          ihave Hret_cont := BI.and_elim_l $$ Hcont
          ihave ⟨%nb_0, %caller_th'', %⟨hnb0, hjmp0⟩, Hk⟩ := Hret_cont $$ %(.Ptr (uwTestPayloadPtr.widen none)) []
          · ipureintro; exact ⟨rfl, rfl⟩
          have hnb_eq : nb_0 = nb := (Option.some.inj hnb0).symm; subst nb_0
          have hpop_caller : (StackFrame.mk (M := BasicMem X86_64) uwTestDivCallerFn ⟨[(uwTestLoc0, ret_ptr)]⟩
              (.BackToCaller (some nb) ub caller_ret_ptr) (uwTestBb 3) 0 ()).stack_pop_action =
              .BackToCaller (some nb) ub caller_ret_ptr := rfl
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          iapply (LLBC.cfg_region_wp_return_backToCaller_live uwTest_widePtrWf env TermPost tid
              (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr
              uwTestRawPtrTy (.Ptr (uwTestPayloadPtr.widen none)) [] [] iprop(True)
              rfl rfl rfl hpop_caller rfl rfl rfl hraw_wf
              (by iintro _; unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang uwTestRawPtrTy PtrType.safePointee; dsimp only; rw [embedLangStep_pure]; iapply wpi_pure; itrivial))
          isplitr [Htok Hloc_pts Hdst Hk]; · itrivial
          isplitl [Htok]; { iexists ret_id, ret_sz, ret_al; isplitr; { ipureintro; exact ⟨hr_prov, hr_lay⟩ }; iexact Htok }
          isplitl [Hloc_pts]; · dsimp only [uwTestRawPtrTy]; iexact Hloc_pts
          isplitr [Hdst Hk]; · dsimp only [List.nil_append, listSep]; itrivial
          isplitl [Hdst]; · iexact Hdst
          iintro _ Hdst_pts; unfold cfg_region_wp region_wp_of; iintro _HK2
          have hth_eq : caller_th'' =
              { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up } :=
            Specr.ITree.ret.inj (hjmp0.symm.trans (Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb))
          rw [← hth_eq]; iapply Hk $$ Hdst_pts
        · inext; dsimp only [P_call]; iframe Htok Hloc_un Hdst Hcont
      · dsimp only [P_call]; iframe Htok HretUn Hdst Hcont
    · inext; dsimp only [P_call]; iframe HretTok HretUn Hdst Hcont
  · iintro %_ %_ %_ Hfalse; iexfalso; iexact Hfalse

/-- Corollary lowering `uwTestDivCallerFn_live_unwind_spec` to `LLBC.live_fn_spec` via
    `live_unwind_fn_spec_mono` and `live_unwind_fn_spec_to_live_fn_spec_of_ret`. -/
theorem uwTestDivCallerFn_live_fn_spec
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (calleePtr : ThinPointer (BasicProvenance Unit))
    (hprog : env.prog = uwTestProg) (hfn_ptr : env.fn_ptrs.get uwTestCalleeName = some calleePtr)
    (hfn_from : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok uwTestCalleeFn)) :
    ⊢ LLBC.live_fn_spec env TermPost uwTestDivCallerFn
        (fun args => iprop(⌜args = []⌝))
        (fun rv => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none)⌝)) := by
  iapply (live_unwind_fn_spec_to_live_fn_spec_of_ret env TermPost uwTestDivCallerFn
    uwTestRawPtrTy rfl (fun args => iprop(⌜args = []⌝))
    (fun (rv, _) => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none)⌝))
    (fun _ => iprop(False)) (fun _ => .rfl))
  iapply (live_unwind_fn_spec_mono env TermPost uwTestDivCallerFn
    (fun args => iprop(⌜args = []⌝)) (fun args => iprop(⌜args = []⌝))
    (fun (rv, ty) => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none) ∧ ty = uwTestRawPtrTy⌝))
    (fun (rv, _) => iprop(⌜rv = .Ptr (uwTestPayloadPtr.widen none)⌝))
    (fun _ => iprop(False)) (fun _ => iprop(False))
    (fun _ => .rfl) (by intro ⟨rv, ty⟩; iintro ⟨%hrv, _⟩; ipureintro; exact hrv) (fun _ => .rfl))
  iapply (uwTestDivCallerFn_live_unwind_spec env TermPost calleePtr hprog hfn_ptr hfn_from)

end UnwindCallTest

end LLBC.IrisExt
