import Proofs.MiniRust.Iris.CallWP
import Proofs.MiniRust.Iris.CfgWP

/-! # Weakest-Precondition Rules for Diverging Calls and Intrinsics (`LLBC.IrisExt.DivergingCallWP`)

Extends `MiniRust.Iris.CallWP` and `MiniRust.Iris.CfgWP` with WP rules for diverging function
calls (`Terminator.Call ... next_block = none`, as used for Rust `!`-returning functions, panic
handlers, and `core::intrinsics::abort`), calls to `fn_spec` functions whose `Post` entails
`False`, and diverging intrinsic terminators (`Terminator.Intrinsic ...` including `.Exit` and
`.Abort` with arbitrary `next_block : Option BbName`).

1. `diverging_fn_wp` / `diverging_fn_spec`: stack- and thread-polymorphic specification for a
   function that never returns to its caller (quantified over arbitrary `next_block : Option BbName`,
   covering both `next_block = none` and `next_block = some nb`), with Löb recursion
   (`diverging_fn_spec_loeb`, `diverging_prog_fn_specs_sound`) and weakening to `fn_spec`
   (`diverging_fn_spec_to_fn_spec`).
2. `iwp_evalTerminator_call_diverging` and `threadWP_call_diverging` (plus `threadWP_call_false_post`
   for `fn_spec` callees with `Post _ ⊢ False`).
3. `cfg_region_wp_call_diverging` and `structured_wp_call_diverging` (plus `cfg_region_wp_call_false_post`
   and `structured_wp_call_false_post`).
4. `iwp_evalTerminator_intrinsic_diverging`, `iwp_evalTerminator_intrinsic_exit`,
   `cfg_region_wp_intrinsic_diverging`, `cfg_region_wp_intrinsic_exit`, and their `structured_wp`
   corollaries.
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

section DivergingFnSpecs

/-- Entry bundling a diverging MiniRust `Function` with its Iris precondition. -/
structure DivergingFnSpecEntry (GF : BundledGFunctors) where
  func : Function
  Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF

/-- Stack- and thread-polymorphic weakest precondition for a diverging MiniRust function frame
    pushed onto an arbitrary caller frame `caller_fr` and call stack `callers` on thread `tid`.
    Unlike `fn_wp`, `next_block : Option BbName` may be `none` (or `some nb`), and no return
    continuation or initialized caller return place is required because control never returns. -/
def diverging_fn_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState)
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
    threadWP env TermPost tid
      { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up })

/-- Persistent, stack- and thread-polymorphic specification for a diverging MiniRust function
    over `threadWP`. Calling `func` under `Pre` never returns to the caller (it either loops
    forever, exits cleanly via `TermPost`, or aborts). -/
def diverging_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) : IProp GF :=
  iprop(□ ∀ tid callers caller_fr next_block ub caller_ret_ptr st up,
    diverging_fn_wp env TermPost func Pre
      tid callers caller_fr next_block ub caller_ret_ptr st up)

instance diverging_fn_spec_persistent {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) :
    Persistent (diverging_fn_spec env TermPost func Pre) := by
  unfold diverging_fn_spec; infer_instance

/-- Löb induction principle for a single (possibly recursive) diverging function. -/
theorem diverging_fn_spec_loeb {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) :
    □ (▷ diverging_fn_spec env TermPost func Pre -∗
      ∀ tid callers caller_fr next_block ub caller_ret_ptr st up,
        diverging_fn_wp env TermPost func Pre
          tid callers caller_fr next_block ub caller_ret_ptr st up) ⊢
      diverging_fn_spec env TermPost func Pre := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := diverging_fn_spec env TermPost func Pre))
  imodintro
  iintro #Hlater
  unfold diverging_fn_spec
  imodintro
  iapply Hbody $$ Hlater

/-- Mutual Löb induction for a family of mutually recursive diverging functions. -/
theorem diverging_prog_fn_specs_sound {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {ι : Type} (specs : ι → DivergingFnSpecEntry GF) :
    □ (▷ (∀ i, diverging_fn_spec env TermPost (specs i).func (specs i).Pre) -∗
      ∀ i tid callers caller_fr next_block ub caller_ret_ptr st up,
        diverging_fn_wp env TermPost (specs i).func (specs i).Pre
          tid callers caller_fr next_block ub caller_ret_ptr st up) ⊢
      ∀ i, diverging_fn_spec env TermPost (specs i).func (specs i).Pre := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := iprop(∀ i, diverging_fn_spec env TermPost (specs i).func (specs i).Pre)))
  imodintro
  iintro #Hlater %i
  unfold diverging_fn_spec
  imodintro
  ihave Hall := Hbody $$ Hlater
  iapply (Iris.BI.forall_elim (PROP := IProp GF) i) $$ Hall

/-- Any `diverging_fn_spec` satisfies `fn_spec` for an arbitrary `Post` (including `fun _ => False`). -/
theorem diverging_fn_spec_to_fn_spec {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF := fun _ => iprop(False)) :
    diverging_fn_spec env TermPost func Pre ⊢
      fn_spec env TermPost func Pre Post := by
  iintro #Hdiv
  unfold fn_spec fn_wp
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure Hpre Hret Hargs _Hdst _Hcont
  ieval (unfold diverging_fn_spec diverging_fn_wp) at Hdiv
  iapply Hdiv $$ %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs
  ipureintro; exact hpure

/-- Weakening of `diverging_fn_spec` in its precondition `Pre`. -/
theorem diverging_fn_spec_mono_pre {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Pre₁ Pre₂ : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (hPre : ∀ args, Pre₂ args ⊢ Pre₁ args) :
    diverging_fn_spec env TermPost func Pre₁ ⊢
      diverging_fn_spec env TermPost func Pre₂ := by
  iintro #Hdiv
  unfold diverging_fn_spec diverging_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure Hpre2 Hret Hargs
  ihave Hpre1 := hPre args $$ Hpre2
  iapply Hdiv $$ %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre1 Hret Hargs
  ipureintro; exact hpure

/-- Monotonicity of `diverging_fn_spec` in `TermPost`. -/
theorem diverging_fn_spec_mono_term {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost₁ TermPost₂ : TerminationInfo → IProp GF)
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info)
    (func : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) :
    diverging_fn_spec env TermPost₁ func Pre ⊢
      diverging_fn_spec env TermPost₂ func Pre := by
  iintro #Hdiv
  unfold diverging_fn_spec diverging_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hpure Hpre Hret Hargs
  iapply (threadWP_mono_term env TermPost₁ TermPost₂ hTerm)
  iapply Hdiv $$ %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs
  ipureintro; exact hpure

/-- A diverging `cfg_region_wp` with `False` exits entails `threadWP`. -/
theorem cfg_region_wp_diverging_adequacy {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) th ⊢
      threadWP env TermPost tid th := by
  iintro Hreg
  iapply (cfg_region_wp_adequacy env TermPost tid (fun _ _ => iprop(False)) th)
  isplitl [Hreg]; · iexact Hreg
  iintro %bb %th' %_ Hfalse
  iexfalso; iexact Hfalse

/-- A `structured_wp` whose exit postconditions all entail `False` (or with `normal := none`, etc.)
    entails `threadWP` whenever `exits.toExits post` entails `False`. -/
theorem structured_wp_diverging_adequacy {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (th : Thread (BasicMem T))
    (hnone : ∀ bb th', exits.toExits post bb th' ⊢ iprop(False)) :
    structured_wp env TermPost tid exits post th ⊢
      threadWP env TermPost tid th := by
  iintro Hswp
  iapply (structured_wp_adequacy env TermPost tid exits post th)
  isplitl [Hswp]; · iexact Hswp
  iintro %bb %th' %_ Hex
  ihave Hf := hnone bb th' $$ Hex
  iexfalso; iexact Hf

end DivergingFnSpecs

section DivergingCallTerminatorWP

/-- Complete `Terminator.Call` WP rule for diverging calls (`next_block = none`),
    evaluates `ret_expr` (preparing `ret_place` for in-place passing), evaluates `callee_expr`
    to `callee_fn`, evaluates `arguments`, allocates the callee frame with `next_block := none`,
    and discharges `threadWP` of the resulting thread via `diverging_fn_spec`. -/
theorem iwp_evalTerminator_call_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T))
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (unwind_block : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                diverging_fn_spec env TermPost callee_fn Pre ∗
                Pre evalArgs))) }})) }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Call callee_expr caller_conv arguments ret_expr none unwind_block)).run) @>
      langH T (threadWP env TermPost) TermPost; ⊤
      {{ fun th' => iprop(⌜th'.state = .Enabled⌝ ∗ threadWP env TermPost tid th') }} := by
  iintro HP
  iapply (iwp_evalTerminator_call_complete hwide (threadWP env TermPost) TermPost tid
    self env callee_expr caller_conv arguments ret_expr none unwind_block _ P ?_) $$ HP
  iintro HP'
  ihave H1 := hstep $$ HP'
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iintro ⟨Huninit, Hwand⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'
  ihave H2 := Hwand $$ Huninit'
  iapply wpi_wand $$ H2
  iintro %res2
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iintro ⟨%hfn, Hargs⟩
  iexists callee_fn
  isplitr; · ipureintro; exact hfn
  iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments th2
    (fun (evalArgs, th3) =>
      iprop(∃ callee_ret_ty callers' caller_fr' up',
        ⌜Function.Wf T callee_fn env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          caller_conv = callee_fn.calling_convention ∧
          callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
          checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
          callee_fn.args.length = evalArgs.length ∧
          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T env.prog) ∧
          th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
        listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
        diverging_fn_spec env TermPost callee_fn Pre ∗
        Pre evalArgs)) _)
  isplitr [Hargs]
  · iintro %res; rcases res with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %callers', %caller_fr', %up',
      %⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat, hth3⟩,
      Hvals, #Hspec, Hpre⟩
    iexists callee_ret_ty
    isplitr [Hvals Hpre]
    · ipureintro; exact ⟨hwf_fn, hvsz, hconv, hret_ty, hret_compat, hlen, hargs_compat⟩
    isplitl [Hvals]; · iexact Hvals
    iintro %callee_fr %ret_ptr %arg_ptrs %⟨hlen_ap, hf, hspa, hnb, hns, hex, hperm⟩ Hret Hargs
    subst hth3
    dsimp only
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    isplitr; · itrivial
    ieval (unfold diverging_fn_spec diverging_fn_wp) at Hspec
    iapply Hspec $$ %tid %callers' %caller_fr' %none %unwind_block %ret_place.ptr.thin_pointer
      %ThreadState.Enabled %up' %callee_fr %ret_ptr %arg_ptrs %evalArgs %callee_ret_ty
      [] Hpre Hret Hargs
    ipureintro
    exact ⟨rfl, hret_ty, hf, hspa, hnb, hns, hex, hperm, hlen, hlen_ap⟩
  · iexact Hargs

/-- Step-and-call rule for `threadWP` on a diverging call (`next_block = none`).
    Consumes one `▷` via `threadWP_step_enabled`, steps through `Terminator.Call ... none ub`,
    and discharges the resulting callee execution using `diverging_fn_spec`. -/
theorem threadWP_call_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                diverging_fn_spec env TermPost callee_fn Pre ∗
                Pre evalArgs))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply threadWP_step_enabled
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers caller_fr .Enabled up env blk hbb hlen_stmts)
  rw [hterm]
  iapply (iwp_evalTerminator_call_diverging hwide env TermPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    callee_expr caller_conv arguments ret_expr ub callee_fn Pre P hstep) $$ HP

/-- Step-and-call rule for `threadWP` on a call with `next_block = some nb` where the callee
    satisfies a `fn_spec` whose return postcondition `Post` entails `False`. The caller's
    return continuation is discharged vacuously. -/
theorem threadWP_call_false_post {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (hfalse : ∀ v, Post v ⊢ iprop(False))
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty))) }})) }}) :
    ▷ P ⊢ threadWP env TermPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iapply (threadWP_call_spec hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post P hbb hlen_stmts hterm)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
  iintro ⟨Huninit, Hwand⟩
  isplitl [Huninit]; · iexact Huninit
  iintro Huninit'
  ihave H2 := Hwand $$ Huninit'
  iapply wpi_wand $$ H2
  iintro %res2
  rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
  iintro ⟨%hfn, Hargs⟩
  isplitr; · ipureintro; exact hfn
  iapply (evalArgsWP_mono (threadWP env TermPost) tid env arguments th2
    (fun (evalArgs, th3) =>
      iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
        ⌜Function.Wf T callee_fn env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          caller_conv = callee_fn.calling_convention ∧
          callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
          checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
          callee_fn.args.length = evalArgs.length ∧
          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T env.prog) ∧
          th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
          ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
        listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
        fn_spec env TermPost callee_fn Pre Post ∗
        Pre evalArgs ∗
        place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty)) _)
  isplitr [Hargs]
  · iintro %res
    rcases res with ⟨evalArgs, th3⟩
    iintro ⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
      %hpure, Hvals, #Hspec, Hpre, Hdst⟩
    iexists callee_ret_ty, caller_ret_ptr, callers', caller_fr', up'
    isplitr [Hvals Hpre Hdst]; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitr [Hpre Hdst]; · iexact Hspec
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hdst]; · iexact Hdst
    iintro %ret_val %caller_th' %_ Hpost _
    ihave Hf := hfalse ret_val $$ Hpost
    iexfalso; iexact Hf
  · iexact Hargs

end DivergingCallTerminatorWP

section DivergingCfgAndStructuredWP

/-- `cfg_region_wp` rule for a basic block ending in a diverging call (`next_block = none`).
    Because the call never returns, this holds for an arbitrary exit predicate `exits` with no
    exit continuation obligation. -/
theorem cfg_region_wp_call_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                diverging_fn_spec env TermPost callee_fn Pre ∗
                Pre evalArgs))) }})) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP _HK
  iapply (threadWP_call_diverging hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr ub callee_fn Pre P hbb hlen_stmts hterm hstep) $$ HP

/-- `cfg_region_wp` rule for a call with `next_block = some nb` where the callee satisfies
    `fn_spec` with a postcondition `Post` entailing `False`. -/
theorem cfg_region_wp_call_false_post {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (hfalse : ∀ v, Post v ⊢ iprop(False))
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty))) }})) }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP _HK
  iapply (threadWP_call_false_post hwide env TermPost tid callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post hfalse P
    hbb hlen_stmts hterm hstep) $$ HP

/-- `structured_wp` corollary for a diverging call (`next_block = none`) inside structured
    control flow. Discharges all structured exit obligations (`normal`, `ret`, `abort`, `brk`, `cont`)
    because the call never returns. -/
theorem structured_wp_call_diverging {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                diverging_fn_spec env TermPost callee_fn Pre ∗
                Pre evalArgs))) }})) }}) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_diverging hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr ub callee_fn Pre P hbb hlen_stmts hterm hstep

/-- `structured_wp` corollary for a call with `next_block = some nb` where the callee's `fn_spec`
    postcondition entails `False`. -/
theorem structured_wp_call_false_post {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName)
    (callee_fn : Function)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Post : Value (BasicProvenance Unit) → IProp GF)
    (hfalse : ∀ v, Post v ⊢ iprop(False))
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          WPi (embedLangStep tid (th1.evalValueLang env callee_expr).run) @>
            langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (threadWP env TermPost) tid env arguments th2 (fun (evalArgs, th3) =>
              iprop(∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
                ⌜Function.Wf T callee_fn env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  caller_conv = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T env.prog) ∧
                  th3 = { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } ∧
                  ret_place = { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true }⌝ ∗
                listSep (fun (v, ty) => val_valid T env v ty) evalArgs ∗
                fn_spec env TermPost callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty))) }})) }}) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_call_false_post hwide env TermPost tid (exits.toExits post) callers caller_fr up blk
    callee_expr caller_conv arguments ret_expr nb ub callee_fn Pre Post hfalse P
    hbb hlen_stmts hterm hstep

end DivergingCfgAndStructuredWP

section DivergingIntrinsicTerminatorWP

/-- General `evalTerminatorLang` WP rule for a diverging `.Intrinsic` terminator
    (`.Intrinsic intrinsic arguments ret_expr next_block` for any `next_block : Option BbName`,
    including `none`), where `evalIntrinsicLang` discharges postcondition `False` (e.g. `.Abort`
    or `.Exit`). Because the intrinsic never returns normally, `placeStoreLang` and `next_block`
    are unreachable and `Φ` is arbitrary. -/
theorem iwp_evalTerminator_intrinsic_diverging {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((_, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep tid
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run) @>
              langH T SpawnOblig TermPost; ⊤
              {{ fun (_, _) => iprop(False) }} }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic intrinsic arguments ret_expr next_block)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalTerminatorLang
  dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨_, ret_ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ Hargs
  iintro %res2 Hintr
  rcases res2 with ⟨evalArgs, th2⟩
  rw [embedLangStep_bind]
  iapply (wpi_bind (A := Value (BasicProvenance Unit) × Thread (BasicMem T)))
  iapply wpi_wand $$ Hintr
  iintro %_ Hfalse
  iexfalso; iexact Hfalse

/-- Terminator-level WP rule for `.Intrinsic .Exit arguments ret_expr next_block`
    (for arbitrary `next_block : Option BbName`, including `none`). -/
theorem iwp_evalTerminator_intrinsic_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((_, _ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (_, _) => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak) }} }}) :
    P ⊢ WPi (embedLangStep tid
      (self.evalTerminatorLang env (.Intrinsic .Exit arguments ret_expr next_block)).run) @>
      langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iapply (iwp_evalTerminator_intrinsic_diverging SpawnOblig TermPost tid self env
    .Exit arguments ret_expr next_block Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨_, ret_ty⟩, th1⟩
  iapply wpi_wand $$ Hargs
  iintro %res2 Hexit
  rcases res2 with ⟨evalArgs, th2⟩
  iapply (iwp_evalIntrinsic_exit SpawnOblig TermPost tid th2 env evalArgs ret_ty)
  iexact Hexit

/-- `cfg_region_wp` rule for a basic block ending in a diverging `.Intrinsic` terminator
    (including `next_block = none`). -/
theorem cfg_region_wp_intrinsic_diverging {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((_, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep tid
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run) @>
              langH T (threadWP env TermPost) TermPost; ⊤
              {{ fun (_, _) => iprop(False) }} }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic_diverging (threadWP env TermPost) TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env intrinsic arguments ret_expr next_block _ P hstep) $$ HP

/-- `cfg_region_wp` rule for a basic block ending in `.Intrinsic .Exit` (any `next_block`,
    including `none`). -/
theorem cfg_region_wp_intrinsic_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Exit arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((_, _ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (_, _) => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak) }} }}) :
    ▷ P ⊢ cfg_region_wp env TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (cfg_region_wp_step env TermPost tid exits)
  inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid (Ms := ⊤)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic_exit (threadWP env TermPost) TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env arguments ret_expr next_block _ P hstep) $$ HP

/-- `structured_wp` corollary for a basic block ending in a diverging `.Intrinsic` terminator. -/
theorem structured_wp_intrinsic_diverging {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((_, ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep tid
              (th2.evalIntrinsicLang env intrinsic evalArgs ret_ty).run) @>
              langH T (threadWP env TermPost) TermPost; ⊤
              {{ fun (_, _) => iprop(False) }} }} }}) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_intrinsic_diverging env TermPost tid (exits.toExits post) callers fr up blk
    intrinsic arguments ret_expr next_block hblk heq hterm P hstep

/-- `structured_wp` corollary for a basic block ending in `.Intrinsic .Exit`. -/
theorem structured_wp_intrinsic_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Exit arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((_, _ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (_, _) => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak) }} }}) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_intrinsic_exit env TermPost tid (exits.toExits post) callers fr up blk
    arguments ret_expr next_block hblk heq hterm P hstep

/-- `structured_wp` corollary for a basic block ending in `.Intrinsic .Abort`. -/
theorem structured_wp_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun ((_, _ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (_, _) => TermPost .Abort }} }}) :
    ▷ P ⊢ structured_wp env TermPost tid exits post
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_abort env TermPost tid (exits.toExits post) callers fr up blk
    arguments ret_expr next_block hblk heq hterm P hstep

end DivergingIntrinsicTerminatorWP

end LLBC.IrisExt
