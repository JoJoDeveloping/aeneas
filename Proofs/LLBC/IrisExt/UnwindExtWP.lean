import Proofs.MiniRust.Iris.LangWP
import Proofs.MiniRust.Iris.CallWP
import Proofs.MiniRust.Iris.CfgWP

/-!
# Terminator & CFG-Region WP Rules for Unwinding (`LLBC.IrisExt.UnwindExtWP`)

This module provides terminator-level (`iwp_stepTermLang_*`, targeting `Thread.evalTerminatorLang`)
and CFG-region-level (`cfg_region_wp_*`, targeting `cfg_region_wp` via `Thread.stepLang`)
weakest-precondition rules for MiniRust's 3 unwinding terminators (and the companion
`IntrinsicOp.GetUnwindPayload`):

1. **`Terminator.StartUnwind unwind_payload unwind_block`**:
   - `evalTerminatorLang_startUnwind`
   - `iwp_stepTermLang_startUnwind`
   - `cfg_region_wp_startUnwind`, `cfg_region_wp_startUnwind_wp`
2. **`Terminator.StopUnwind next_block`**:
   - `evalTerminatorLang_stopUnwind`, `evalTerminatorLang_stopUnwind_empty`
   - `iwp_stepTermLang_stopUnwind`, `iwp_stepTermLang_stopUnwind_empty`
   - `cfg_region_wp_stopUnwind`, `cfg_region_wp_stopUnwind_empty`
3. **`Terminator.ResumeUnwind`**:
   - `evalTerminatorLang_resumeUnwind_goto`, `evalTerminatorLang_resumeUnwind_abort`,
     `evalTerminatorLang_resumeUnwind_bottom`
   - `iwp_stepTermLang_resumeUnwind_goto`, `cfg_region_wp_resumeUnwind_goto`
     (when `stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr`)
   - `iwp_stepTermLang_resumeUnwind_abort`, `cfg_region_wp_resumeUnwind_abort`
     (when `stack_pop_action = .BackToCaller nb none caller_ret_ptr`, emitting
     `TerminationInfo.Ub` via `TermPost`, matching `LangStep.lean`)
   - `iwp_stepTermLang_resumeUnwind_bottom`, `cfg_region_wp_resumeUnwind_bottom`
     (when `stack_pop_action = .BottomOfStack`, emitting `TerminationInfo.Ub` via `TermPost`)
4. **`IntrinsicOp.GetUnwindPayload`**:
   - `evalIntrinsicLang_getUnwindPayload`
   - `iwp_evalIntrinsic_getUnwindPayload`
   - `iwp_stepTermLang_getUnwindPayload`, `cfg_region_wp_getUnwindPayload`
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

/-! ## Section 0: Pure Reduction & Validity Helpers -/

section Helpers

private theorem liftM_jumpToBlock_ret {M : Type} [Memory M]
    (th th' : Thread M) (block : BbName) (hjmp : th.jumpToBlock block = .ret th') :
    (liftM (th.jumpToBlock block) : LangStepM M (Thread M)) = pure th' := by
  change Specr.ITree.liftPanic (Functor.map Except.ok (th.jumpToBlock block)) = _
  rw [hjmp]
  rfl

private theorem mutateCurStack_pop_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M))) :
    (Thread.mk (callers ++ [fr]) st up).mutateCurStack (m := LangStepM M) (fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr' ← liftM (popped.unwrapM "evalTerminator ResumeUnwind: empty stack")
      pure (fr', rest)) = pure (fr, Thread.mk callers st up) := by
  unfold Thread.mutateCurStack
  simp only [SpecList.pop, List.getLast?_concat, List.dropLast_concat, Option.unwrapM]
  rfl

private theorem throwUb_run_lang {M : Type} [Memory M] {α : Type} (msg : String) :
    (MiniRust.throwUb msg : LangStepM M α).run = .ret (.error (.Ub msg)) := rfl

end Helpers

/-! ## Section 1: `Terminator.StartUnwind` -/

section StartUnwindWP

theorem evalTerminatorLang_startUnwind {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (unwind_payload : ValueExpr) (unwind_block : BbName) :
    self.evalTerminatorLang env (.StartUnwind unwind_payload unwind_block) = (do
      let ((payloadVal, payloadTy), self1) ← self.evalValueLang env unwind_payload
      let (.Ptr payloadPtr, .Ptr (.Raw .None)) := (payloadVal, payloadTy)
        | liftM (specPanic "StartUnwind: the unwind payload is not a raw pointer")
      let self2 : Thread M := {
        self1 with unwind_payloads := SpecList.push self1.unwind_payloads payloadPtr.thin_pointer
      }
      liftM (self2.jumpToBlock unwind_block)) := rfl

/-- Terminator-level WP rule for `Terminator.StartUnwind unwind_payload unwind_block`.
Evaluates `unwind_payload` to a thin raw pointer, pushes it onto `unwind_payloads`,
and jumps to `unwind_block`. -/
theorem iwp_stepTermLang_startUnwind {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (unwind_payload : ValueExpr) (unwind_block : BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid (self.evalValueLang env unwind_payload).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((val, ty), th1) => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
        ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
          ({ th1 with unwind_payloads := SpecList.push th1.unwind_payloads payloadPtr.thin_pointer } :
            Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2⌝ ∗
        Φ th2) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.StartUnwind unwind_payload unwind_block)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  rw [evalTerminatorLang_startUnwind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hval $$ HP
  iapply wpi_wand $$ H1
  iintro %res ⟨%payloadPtr, %th2, ⟨%hval_eq, %hty_eq, %hjmp⟩, HΦ⟩
  rcases res with ⟨⟨val, ty⟩, th1⟩
  subst hval_eq hty_eq
  dsimp only
  rw [liftM_jumpToBlock_ret _ th2 unwind_block hjmp, embedLangStep_pure]
  iapply wpi_pure
  iexact HΦ

/-- CFG-region WP rule for `Terminator.StartUnwind unwind_payload unwind_block`. -/
theorem cfg_region_wp_startUnwind {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (unwind_payload : ValueExpr) (unwind_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StartUnwind unwind_payload unwind_block)
    (P : IProp GF)
    (hval : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env unwind_payload).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((val, ty), th1) => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
        ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
          ({ th1 with unwind_payloads := SpecList.push th1.unwind_payloads payloadPtr.thin_pointer } :
            Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        cfg_region_wp env TermPost tid exits th2) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_stepTermLang_startUnwind (threadWP env TermPost) TermPost tid (Ms := ⊤)
    _ env unwind_payload unwind_block _ P) $$ HP
  iintro HP'
  ihave H1 := hval $$ HP'
  iapply wpi_wand $$ H1
  iintro %res ⟨%payloadPtr, %th2, ⟨%hv, %ht, %hj, %hst⟩, Hreg⟩
  rcases res with ⟨⟨val, ty⟩, th1⟩
  iexists payloadPtr, th2
  isplitr [Hreg]; · ipureintro; exact ⟨hv, ht, hj⟩
  isplitr; · ipureintro; exact hst
  iexact Hreg

/-- Direct `WPi`-premise variant of `cfg_region_wp_startUnwind`. -/
theorem cfg_region_wp_startUnwind_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (unwind_payload : ValueExpr) (unwind_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StartUnwind unwind_payload unwind_block) :
    ▷ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env unwind_payload).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((val, ty), th1) => iprop(∃ (payloadPtr : Pointer (BasicProvenance Unit)), ∃ th2,
        ⌜val = .Ptr payloadPtr ∧ ty = .Ptr (.Raw .None) ∧
          ({ th1 with unwind_payloads := SpecList.push th1.unwind_payloads payloadPtr.thin_pointer } :
            Thread (BasicMem T)).jumpToBlock unwind_block = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        cfg_region_wp env TermPost tid exits th2) }} ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_startUnwind env TermPost tid exits callers fr up blk unwind_payload unwind_block
    hblk heq hterm _ .rfl

end StartUnwindWP

/-! ## Section 2: `Terminator.StopUnwind` -/

section StopUnwindWP

theorem evalTerminatorLang_stopUnwind {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (next_block : BbName)
    (payloadPtr : ThinPointer (Memory.Provenance M))
    (up : SpecList (ThinPointer (Memory.Provenance M)))
    (hpop : SpecList.pop self.unwind_payloads = (some payloadPtr, up)) :
    self.evalTerminatorLang env (.StopUnwind next_block) =
      liftM (({ self with unwind_payloads := up } : Thread M).jumpToBlock next_block) := by
  unfold Thread.evalTerminatorLang
  dsimp only
  rw [hpop]

theorem evalTerminatorLang_stopUnwind_empty {M : Type} [Memory M]
    (self : Thread M) (env : GlobalEnv M) (next_block : BbName)
    (hempty : (SpecList.pop self.unwind_payloads).1 = none) :
    self.evalTerminatorLang env (.StopUnwind next_block) =
      throwUb "StopUnwind: the payload stack is empty" := by
  unfold Thread.evalTerminatorLang
  dsimp only
  cases h : SpecList.pop self.unwind_payloads with
  | mk popped rest =>
    rw [h] at hempty
    dsimp only at hempty
    subst hempty
    rfl

/-- Terminator-level WP rule for `Terminator.StopUnwind next_block` when the top payload
is popped from `self.unwind_payloads`. -/
theorem iwp_stepTermLang_stopUnwind {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self th' : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (next_block : BbName)
    (payloadPtr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (hpop : SpecList.pop self.unwind_payloads = (some payloadPtr, up))
    (hjmp : ({ self with unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock next_block = .ret th') :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env (.StopUnwind next_block)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = th'⌝ }} := by
  rw [evalTerminatorLang_stopUnwind self env next_block payloadPtr up hpop]
  exact wpi_lang_liftPanic SpawnOblig TermPost tid Ms _ hjmp

/-- Terminator-level WP rule for `Terminator.StopUnwind next_block` when `unwind_payloads`
is empty (`TerminationInfo.Ub` via `TermPost`). -/
theorem iwp_stepTermLang_stopUnwind_empty {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (next_block : BbName)
    (hempty : (SpecList.pop self.unwind_payloads).1 = none)
    (Φ : Thread (BasicMem T) → IProp GF) :
    TermPost (.Ub "StopUnwind: the payload stack is empty") ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env (.StopUnwind next_block)).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  rw [evalTerminatorLang_stopUnwind_empty self env next_block hempty, throwUb_run_lang,
    embedLangStep_ret_error]
  iintro Hterm
  iapply (wpi_term (H := langH T SpawnOblig TermPost) (TermPost := TermPost) ⊤ _ Φ) $$ Hterm

/-- CFG-region WP rule for `Terminator.StopUnwind next_block`, popping the top payload from
`unwind_payloads` (`up ++ [payloadPtr]` -> `up`) and jumping to `next_block`. -/
theorem cfg_region_wp_stopUnwind {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (payloadPtr : ThinPointer (BasicProvenance Unit))
    (blk : BasicBlock) (next_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StopUnwind next_block) :
    ▷ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr.jumpToBlock next_block], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up ++ [payloadPtr] } := by
  iintro Hnext
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled (up ++ [payloadPtr]) env blk hblk heq)
  rw [hterm]
  have hpop : SpecList.pop (up ++ [payloadPtr]) = (some payloadPtr, up) := by
    simp [SpecList.pop]
  have hjmp := Thread.jumpToBlock_append_singleton callers fr .Enabled up next_block
  ihave Hstop := iwp_stepTermLang_stopUnwind (threadWP env TermPost) TermPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up ++ [payloadPtr] }
    { stack := callers ++ [fr.jumpToBlock next_block], state := .Enabled, unwind_payloads := up }
    env next_block payloadPtr up hpop hjmp $$ []
  · itrivial
  iapply wpi_wand $$ Hstop
  iintro %th' %hth'
  subst hth'
  isplitr; · ipureintro; rfl
  iexact Hnext

/-- CFG-region WP rule for `Terminator.StopUnwind next_block` when `unwind_payloads` is empty. -/
theorem cfg_region_wp_stopUnwind_empty {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (blk : BasicBlock) (next_block : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .StopUnwind next_block) :
    ▷ TermPost (.Ub "StopUnwind: the payload stack is empty") ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := [] } := by
  iintro Hterm
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled [] env blk hblk heq)
  rw [hterm]
  exact iwp_stepTermLang_stopUnwind_empty (threadWP env TermPost) TermPost tid _ env next_block rfl _

end StopUnwindWP

/-! ## Section 3: `Terminator.ResumeUnwind` -/

section ResumeUnwindWP

theorem evalTerminatorLang_resumeUnwind_goto {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (Memory.Provenance M))
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr) :
    (Thread.mk (callers ++ [fr]) st up).evalTerminatorLang env .ResumeUnwind = (do
      fr.teardownLocalsLang
      liftM ((Thread.mk callers st up).jumpToBlock uwBb)) := by
  unfold Thread.evalTerminatorLang
  dsimp only
  rw [mutateCurStack_pop_append_singleton, pure_bind]
  dsimp only
  rw [hpop]

theorem evalTerminatorLang_resumeUnwind_abort {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M) (nb : Option BbName)
    (caller_ret_ptr : ThinPointer (Memory.Provenance M))
    (hpop : fr.stack_pop_action = .BackToCaller nb none caller_ret_ptr) :
    (Thread.mk (callers ++ [fr]) st up).evalTerminatorLang env .ResumeUnwind = (do
      fr.teardownLocalsLang
      throwUb "unwinding from a function where the caller did not specify an unwind_block") := by
  unfold Thread.evalTerminatorLang
  dsimp only
  rw [mutateCurStack_pop_append_singleton, pure_bind]
  dsimp only
  rw [hpop]

theorem evalTerminatorLang_resumeUnwind_bottom {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (env : GlobalEnv M)
    (hpop : fr.stack_pop_action = .BottomOfStack) :
    (Thread.mk (callers ++ [fr]) st up).evalTerminatorLang env .ResumeUnwind = (do
      fr.teardownLocalsLang
      throwUb "the function at the bottom of the stack must not unwind") := by
  unfold Thread.evalTerminatorLang
  dsimp only
  rw [mutateCurStack_pop_append_singleton, pure_bind]
  dsimp only
  rw [hpop]

/-- Terminator-level WP rule for `Terminator.ResumeUnwind` when the frame's
`stack_pop_action` specifies an unwind block `some uwBb`: pops `fr`, deallocates all
stack locals of `fr` via `iwp_teardownLocalsLang`, and jumps to `uwBb` in the caller. -/
theorem iwp_stepTermLang_resumeUnwind_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T))
    (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (th' : Thread (BasicMem T))
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr)
    (hjmp : ({ stack := callers, state := st, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock uwBb = .ret th') :
    listSep (local_slot_res T env fr.func) fr.locals.entries ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .ResumeUnwind).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = th'⌝ }} := by
  iintro Hlocs
  rw [evalTerminatorLang_resumeUnwind_goto callers fr st up env nb uwBb caller_ret_ptr hpop]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave Htd := iwp_teardownLocalsLang SpawnOblig NoErrPost tid (Ms := Ms) env fr $$ Hlocs
  iapply wpi_wand $$ Htd
  iintro %u _; cases u
  exact wpi_lang_liftPanic SpawnOblig TermPost tid Ms _ hjmp

/-- CFG-region WP rule for `Terminator.ResumeUnwind` when the frame's `stack_pop_action`
specifies `on_unwind = some uwBb`. -/
theorem cfg_region_wp_resumeUnwind_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : Option BbName) (uwBb : BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller nb (some uwBb) caller_ret_ptr) :
    ▷ (listSep (local_slot_res T env fr.func) fr.locals.entries ∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [caller_fr.jumpToBlock uwBb], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  icases Hpre with ⟨Hlocs, Hcont⟩
  have hstack_eq : callers ++ [caller_fr, fr] = (callers ++ [caller_fr]) ++ [fr] := by
    simp [List.append_assoc]
  rw [hstack_eq]
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    (callers ++ [caller_fr]) fr .Enabled up env blk hblk heq)
  rw [hterm]
  have hjmp := Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up uwBb
  ihave Hres := iwp_stepTermLang_resumeUnwind_goto (threadWP env TermPost) TermPost tid (Ms := ⊤)
    (callers ++ [caller_fr]) fr .Enabled up env nb uwBb caller_ret_ptr _ hpop hjmp $$ Hlocs
  iapply wpi_wand $$ Hres
  iintro %th %hth
  subst hth
  isplitr; · ipureintro; rfl
  iexact Hcont

/-- Terminator-level WP rule for `Terminator.ResumeUnwind` when `stack_pop_action` has
`on_unwind = none`: pops `fr`, tears down its locals, and terminates via
`throwUb "unwinding from a function where the caller did not specify an unwind_block"`,
discharged by `TermPost` (matching `LangStep.lean`). -/
theorem iwp_stepTermLang_resumeUnwind_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T))
    (nb : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (Φ : Thread (BasicMem T) → IProp GF)
    (hpop : fr.stack_pop_action = .BackToCaller nb none caller_ret_ptr) :
    listSep (local_slot_res T env fr.func) fr.locals.entries ∗
      TermPost (.Ub "unwinding from a function where the caller did not specify an unwind_block") ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .ResumeUnwind).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hlocs, Hterm⟩
  rw [evalTerminatorLang_resumeUnwind_abort callers fr st up env nb caller_ret_ptr hpop]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Htd := iwp_teardownLocalsLang SpawnOblig NoErrPost tid (Ms := ⊤) env fr $$ Hlocs
  iapply wpi_wand $$ Htd
  iintro %u _; cases u
  rw [throwUb_run_lang, embedLangStep_ret_error]
  iapply (wpi_term (H := langH T SpawnOblig TermPost) (TermPost := TermPost) ⊤ _ Φ) $$ Hterm

/-- CFG-region WP rule for `Terminator.ResumeUnwind` when `stack_pop_action` has
`on_unwind = none` (discharged via `TermPost (.Ub ...)`). -/
theorem cfg_region_wp_resumeUnwind_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BackToCaller nb none caller_ret_ptr) :
    ▷ (listSep (local_slot_res T env fr.func) fr.locals.entries ∗
        TermPost (.Ub "unwinding from a function where the caller did not specify an unwind_block")) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  exact iwp_stepTermLang_resumeUnwind_abort (threadWP env TermPost) TermPost tid
    callers fr .Enabled up env nb caller_ret_ptr _ hpop

/-- Terminator-level WP rule for `Terminator.ResumeUnwind` when `stack_pop_action = .BottomOfStack`:
pops `fr`, tears down its locals, and terminates via
`throwUb "the function at the bottom of the stack must not unwind"`, discharged by `TermPost`. -/
theorem iwp_stepTermLang_resumeUnwind_bottom {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T))
    (Φ : Thread (BasicMem T) → IProp GF)
    (hpop : fr.stack_pop_action = .BottomOfStack) :
    listSep (local_slot_res T env fr.func) fr.locals.entries ∗
      TermPost (.Ub "the function at the bottom of the stack must not unwind") ⊢
      WPi (embedLangStep tid
        (({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).evalTerminatorLang env .ResumeUnwind).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro ⟨Hlocs, Hterm⟩
  rw [evalTerminatorLang_resumeUnwind_bottom callers fr st up env hpop]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Htd := iwp_teardownLocalsLang SpawnOblig NoErrPost tid (Ms := ⊤) env fr $$ Hlocs
  iapply wpi_wand $$ Htd
  iintro %u _; cases u
  rw [throwUb_run_lang, embedLangStep_ret_error]
  iapply (wpi_term (H := langH T SpawnOblig TermPost) (TermPost := TermPost) ⊤ _ Φ) $$ Hterm

/-- CFG-region WP rule for `Terminator.ResumeUnwind` when `stack_pop_action = .BottomOfStack`. -/
theorem cfg_region_wp_resumeUnwind_bottom {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .ResumeUnwind)
    (hpop : fr.stack_pop_action = .BottomOfStack) :
    ▷ (listSep (local_slot_res T env fr.func) fr.locals.entries ∗
        TermPost (.Ub "the function at the bottom of the stack must not unwind")) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  exact iwp_stepTermLang_resumeUnwind_bottom (threadWP env TermPost) TermPost tid
    callers fr .Enabled up env _ hpop

end ResumeUnwindWP

/-! ## Section 4: `IntrinsicOp.GetUnwindPayload` -/

section GetUnwindPayloadWP

theorem evalIntrinsicLang_getUnwindPayload {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (ptr_ty : PtrType) (payloadPtr : ThinPointer inst.Provenance)
    (hmeta : ptr_ty.metaKind = .None)
    (hlast : SpecList.last self.unwind_payloads = some payloadPtr) :
    self.evalIntrinsicLang env .GetUnwindPayload [] (.Ptr ptr_ty) =
      pure (.Ptr (payloadPtr.widen none), self) := by
  unfold Thread.evalIntrinsicLang
  simp only [List.isEmpty, hmeta, hlast]
  rfl

/-- Intrinsic-level WP rule for `IntrinsicOp.GetUnwindPayload`. -/
theorem iwp_evalIntrinsic_getUnwindPayload {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (payloadPtr : ThinPointer (BasicProvenance Unit))
    (hmeta : ptr_ty.metaKind = .None)
    (hlast : SpecList.last self.unwind_payloads = some payloadPtr) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .GetUnwindPayload [] (.Ptr ptr_ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (.Ptr (payloadPtr.widen none), self)⌝ }} := by
  rw [evalIntrinsicLang_getUnwindPayload self env ptr_ty payloadPtr hmeta hlast, embedLangStep_pure]
  iintro _
  iapply wpi_pure
  ipureintro
  rfl

/-- Terminator-level WP rule for `.Intrinsic .GetUnwindPayload [] ret_expr (some nb)`. -/
theorem iwp_stepTermLang_getUnwindPayload {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ret_expr : PlaceExpr) (nb : BbName)
    (ptr_ty : PtrType) (hwf_ptr : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmeta : ptr_ty.metaKind = .None)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        iprop(∃ (payloadPtr : ThinPointer (BasicProvenance Unit)), ∃ th4,
          ⌜ret_ty = .Ptr ptr_ty ∧
            SpecList.last th1.unwind_payloads = some payloadPtr ∧
            th1.jumpToBlock nb = .ret th4⌝ ∗
          val_valid T env (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) ∗
          place_pts_uninit T env ret_place (.own 1) (.Ptr ptr_ty) ∗
          (place_pts T env ret_place (.own 1) (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) -∗
            Φ th4)) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .GetUnwindPayload [] ret_expr (some nb))).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  refine iwp_evalTerminator_intrinsic hwide SpawnOblig TermPost tid self env
    .GetUnwindPayload [] ret_expr nb Φ P ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%payloadPtr, %th4, ⟨%hret, %hlast, %hjmp⟩, Hval, Huninit, Hcont⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  subst hret
  dsimp only [SpecList.mapStateM]
  rw [embedLangStep_pure]
  iapply wpi_pure
  ihave Hget := iwp_evalIntrinsic_getUnwindPayload SpawnOblig NoErrPost tid (Ms := ⊤)
    th1 env ptr_ty payloadPtr hmeta hlast $$ []
  · itrivial
  iapply wpi_wand $$ Hget
  iintro %res3 %hres
  rcases res3 with ⟨value, th3⟩
  injection hres with hval hth3
  subst hval hth3
  iexists th4
  isplitr; · ipureintro; exact ⟨hwf_ptr, hjmp⟩
  isplitl [Hval]; · iexact Hval
  isplitl [Huninit]; · iexact Huninit
  iexact Hcont

/-- CFG-region WP rule for `.Intrinsic .GetUnwindPayload [] ret_expr (some nb)`. -/
theorem cfg_region_wp_getUnwindPayload {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr_ty : PtrType) (hwf_ptr : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmeta : ptr_ty.metaKind = .None)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .GetUnwindPayload [] ret_expr (some nb))
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) =>
        iprop(∃ (payloadPtr : ThinPointer (BasicProvenance Unit)), ∃ th4,
          ⌜ret_ty = .Ptr ptr_ty ∧
            SpecList.last th1.unwind_payloads = some payloadPtr ∧
            th1.jumpToBlock nb = .ret th4 ∧
            th4.state = .Enabled⌝ ∗
          val_valid T env (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) ∗
          place_pts_uninit T env ret_place (.own 1) (.Ptr ptr_ty) ∗
          (place_pts T env ret_place (.own 1) (.Ptr (payloadPtr.widen none)) (.Ptr ptr_ty) -∗
            cfg_region_wp env TermPost tid exits th4)) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_stepTermLang_getUnwindPayload hwide (threadWP env TermPost) TermPost tid _ env
    ret_expr nb ptr_ty hwf_ptr hmeta _ P) $$ HP
  iintro HP'
  ihave H1 := hstep $$ HP'
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%payloadPtr, %th4, ⟨%hret, %hlast, %hjmp, %hst⟩, Hval, Huninit, Hcont⟩
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iexists payloadPtr, th4
  isplitr [Hval Huninit Hcont]; · ipureintro; exact ⟨hret, hlast, hjmp⟩
  isplitl [Hval]; · iexact Hval
  isplitl [Huninit]; · iexact Huninit
  iintro Hpts
  isplitr; · ipureintro; exact hst
  iapply Hcont $$ Hpts

end GetUnwindPayloadWP

end LLBC.IrisExt
