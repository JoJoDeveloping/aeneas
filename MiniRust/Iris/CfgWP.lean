import MiniRust.Iris.CallWP
import MiniRust.Iris.IntrinsicWP

/-! # Compositional CFG-Region & Structured-over-CFG WP Layer (`CfgWP`)

Milestone 7A of the MiniRust Iris program logic:
1. Generic continuation-passing CFG-region weakest precondition (`region_wp_of`, specialized to
   `cfg_region_wp` over `iwp_thread_steps` and `par_cfg_region_wp` over `par_thread_steps`) with
   adequacy, exit discharge, monotonicity/wand/framing/fupd, sequential composition (`cfg_region_wp_seq`),
   single-step, statement, `Goto`, `Switch`, `Call` (`fn_spec` / `par_fn_spec`), `Abort`, `Return`,
   and Löb-inductive loop (`cfg_region_wp_loop`, `cfg_region_wp_loop_step`) rules.
2. Structured-over-CFG specialization (`StructuredExits`, `StructuredPost`, `structured_wp`) with
   compositional rules for `seq`, `ite`, `loop` (`brk := normal :: brk`, `cont := header :: cont`),
   `brk`, `cont`, `stmt`, `goto`, `switch`, `call`, and `abort`.
3. Thin multi-threaded `par_*` specializations (`par_cfg_region_wp`, `par_structured_wp`)
   parameterized by `tid : ThreadId`.
4. Lightweight stepping macros (`mr_frame_iwp`, `mr_step_stmt`, `mr_step_goto`, `mr_step_switch`,
   `mr_step_return`) and a self-contained 2-block loop demo.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.OFE _root_.Iris.Std Specr MiniRust

section ThreadAndITreeHelpers

/-- Current basic block of the top stack frame of `th`, if the call stack is non-empty. -/
def _root_.MiniRust.Thread.curBlock? {M : Type} [Memory M] (th : Thread M) : Option BbName :=
  (SpecList.last th.stack).map (·.next_block)

theorem Thread.curBlock?_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M))) :
    (Thread.mk (callers ++ [fr]) st up).curBlock? = some fr.next_block := by
  unfold Thread.curBlock? SpecList.last
  simp

theorem Thread.curBlock?_jumpToBlock_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (target : BbName) :
    (Thread.mk (callers ++ [fr.jumpToBlock target]) st up).curBlock? = some target := by
  rw [Thread.curBlock?_append_singleton]
  rfl

private theorem Thread.jumpToBlock_some_inv {M : Type} [Memory M]
    {th th' : Thread M} {target : BbName}
    (hjmp : th.jumpToBlock target = .ret th') :
    ∃ fr, th.stack ≠ [] ∧ th.stack[th.stack.length - 1]? = some fr ∧
      th' = { th with stack := th.stack.set (th.stack.length - 1) (fr.jumpToBlock target) } := by
  unfold Thread.jumpToBlock Thread.mutateCurFrame at hjmp
  cases hstack : th.stack with
  | nil =>
    simp [hstack, List.isEmpty, specPanic, Functor.map] at hjmp
    cases hjmp
  | cons hd tl =>
    have hne : th.stack ≠ [] := by simp [hstack]
    have hempty : th.stack.isEmpty = false := by simp [hstack, List.isEmpty]
    have hlen : th.stack.len = ↑(tl.length + 1) := by
      change (th.stack.length : Int) = _
      simp [hstack]
    have hge : decide (th.stack.len - 1 ≥ 0) = true := by
      rw [hlen]; apply decide_eq_true; omega
    have htoNat : (th.stack.len - 1).toNat = th.stack.length - 1 := by
      rw [hlen, hstack]
      change (↑(tl.length + 1) - 1 : Int).toNat = (hd :: tl).length - 1
      simp
    simp only [hempty, Bool.false_eq_true, ↓reduceIte, SpecList.mutateAtM, SpecList.indexAtM,
      assertM, hge, htoNat] at hjmp
    cases hget : th.stack[th.stack.length - 1]? with
    | none =>
      simp [hget, Option.unwrapM, specPanic, Bind.bind, Pure.pure,
        liftM, MonadLiftT.monadLift, ITree.bind, ITree.pure] at hjmp
    | some fr =>
      simp only [hget, Option.unwrapM, Bind.bind, Pure.pure,
        liftM, MonadLiftT.monadLift, ITree.bind, ITree.pure] at hjmp
      have hth' : Thread.mk (th.stack.set (th.stack.length - 1) (fr.jumpToBlock target))
          th.state th.unwind_payloads = th' :=
        ITree.ret.inj hjmp
      rw [← hstack]
      exact ⟨fr, hne, hget, hth'.symm⟩

theorem Thread.jumpToBlock_curBlock? {M : Type} [Memory M]
    {th th' : Thread M} {target : BbName}
    (hjmp : th.jumpToBlock target = .ret th') :
    th'.curBlock? = some target := by
  rcases Thread.jumpToBlock_some_inv hjmp with ⟨fr, hne, _, rfl⟩
  unfold Thread.curBlock? SpecList.last
  have hpos : 0 < th.stack.length := by cases h : th.stack <;> simp_all
  have hlt : th.stack.length - 1 < th.stack.length := Nat.sub_lt hpos (by omega)
  rw [List.getLast?_eq_getElem?, List.length_set, List.getElem?_set]
  simp [hlt, StackFrame.jumpToBlock]

theorem Thread.jumpToBlock_state {M : Type} [Memory M]
    {th th' : Thread M} {target : BbName}
    (hjmp : th.jumpToBlock target = .ret th') :
    th'.state = th.state := by
  rcases Thread.jumpToBlock_some_inv hjmp with ⟨_, _, _, rfl⟩
  rfl

private theorem cfg_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP
  iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

theorem iwp_thread_steps_fupd {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig M) GF)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (env : GlobalEnv M) (t : Thread M) :
    (|={⊤}=> iwp_thread_steps H_conc H_mem TermPost env t) ⊢
      iwp_thread_steps H_conc H_mem TermPost env t := by
  iintro H
  iapply (iwp_thread_steps_fold H_conc H_mem TermPost env t)
  iapply (fupd_iwp_itree (((base_iHandler inst.Provenance).sum H_conc).sum H_mem) TermPost
    (t.stepLang env).run)
  imod H
  iapply (iwp_thread_steps_unfold H_conc H_mem TermPost env t) $$ H

theorem par_thread_steps_fupd {M : Type} [inst : Memory M]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv M)
    (H_mem : iHandler (MemCastSig M) GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread M) :
    (|={⊤}=> par_thread_steps env H_mem TermPost tid t) ⊢
      par_thread_steps env H_mem TermPost tid t := by
  iintro H
  iapply (par_thread_steps_fold env H_mem TermPost tid t)
  iapply (fupd_iwp_itree
    (((base_iHandler inst.Provenance).sum
      (parConc_iHandler M (par_thread_steps env H_mem TermPost) tid)).sum H_mem)
    TermPost (t.stepLang env).run)
  imod H
  iapply (par_thread_steps_unfold env H_mem TermPost tid t) $$ H

theorem par_thread_steps_fold_enabled {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (tid : ThreadId) (t : Thread (BasicMem T)) :
    iwp_itree
      (lang_iHandler T
        (parConc_iHandler (BasicMem T)
          (par_thread_steps env (basicMem_iHandler T LeakPost) TermPost) tid)
        LeakPost)
      TermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        (⌜t'.state = .Enabled⌝ ∗
          par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid t'))) ⊢
      par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid t := by
  iintro H
  iapply (par_thread_steps_fold env (basicMem_iHandler T LeakPost) TermPost tid t)
  conv =>
    arg 2
    change iwp_itree
      (lang_iHandler T
        (parConc_iHandler (BasicMem T)
          (par_thread_steps env (basicMem_iHandler T LeakPost) TermPost) tid)
        LeakPost)
      TermPost (t.stepLang env).run _
  iapply iwp_itree_mono $$ H
  intro t'
  iintro Hstep
  imod Hstep
  imodintro
  imodintro
  imod Hstep
  icases Hstep with ⟨%hst, Ht'⟩
  imodintro
  rw [hst]
  iexact Ht'

/-- Frame-preserving `iwp_itree` bind combinator for `ExceptT TerminationInfo (ITree E)`. -/
theorem iwp_itree_bind_frame {E : EffectSig} {α β : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ExceptT TerminationInfo (ITree E) α)
    (f : α → ExceptT TerminationInfo (ITree E) β)
    (R : IProp GF) (Φ : α → IProp GF) (Ψ : β → IProp GF) :
    iwp_itree H TermPost t.run Φ -∗ R -∗
      (∀ a, Φ a -∗ R -∗ iwp_itree H TermPost (f a).run Ψ) -∗
      iwp_itree H TermPost (t >>= f).run Ψ := by
  iintro Ht HR Hcont
  iapply (iwp_itree_bind H TermPost t f Ψ)
  ihave Hw := iwp_itree_frame_r H TermPost t.run Φ iprop(R ∗ (∀ a, Φ a -∗ R -∗ iwp_itree H TermPost (f a).run Ψ)) $$
    [HR Hcont] Ht
  · isplitl [HR]; · iexact HR
    · iexact Hcont
  iapply iwp_itree_mono $$ Hw
  intro a
  iintro ⟨Ha, HR', Hcont'⟩
  iapply Hcont' $$ Ha HR'

/-- Frame-preserving `iwp_itree` no-error bind combinator. -/
theorem iwp_itree_noErr_bind_frame {E : EffectSig} {α β : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF)
    (t : ExceptT TerminationInfo (ITree E) α)
    (f : α → ExceptT TerminationInfo (ITree E) β)
    (R : IProp GF) (Φ : α → IProp GF) (Ψ : β → IProp GF) :
    iwp_itree H NoErrPost t.run Φ -∗ R -∗
      (∀ a, Φ a -∗ R -∗ iwp_itree H TermPost (f a).run Ψ) -∗
      iwp_itree H TermPost (t >>= f).run Ψ := by
  iintro Ht HR Hcont
  iapply (iwp_itree_bind_frame H TermPost t f R Φ Ψ) $$ [Ht] HR Hcont
  iapply (iwp_itree_noErr_weaken H TermPost t.run Φ) $$ Ht

/-- Frame-preserving `evalArgsWP` rule. -/
theorem evalArgsWP_frame_r {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (env : GlobalEnv (BasicMem T))
    (args : SpecList ArgumentExpr) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (R : IProp GF) :
    R ∗ evalArgsWP H_conc LeakPost env args th Φ ⊢
      evalArgsWP H_conc LeakPost env args th (fun res => iprop(Φ res ∗ R)) := by
  iintro ⟨HR, Hargs⟩
  iapply (evalArgsWP_mono H_conc LeakPost env args th Φ (fun res => iprop(Φ res ∗ R)))
  isplitl [HR]
  · iintro %res Hφ
    isplitl [Hφ]; · iexact Hφ
    · iexact HR
  · iexact Hargs

end ThreadAndITreeHelpers

section GenericRegionWP

/-- Continuation-passing CFG-region weakest precondition parameterized over a thread-execution
    predicate `WP_thread : Thread (BasicMem T) → IProp GF`. -/
def region_wp_of {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  iprop((∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗ WP_thread th') -∗ WP_thread th)

theorem region_wp_of_adequacy {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    region_wp_of WP_thread exits th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗ WP_thread th') ⊢
      WP_thread th := by
  unfold region_wp_of
  iintro ⟨Hwp, HK⟩
  iapply Hwp $$ HK

theorem region_wp_of_exit {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (bb : BbName) (th : Thread (BasicMem T)) :
    ⌜th.curBlock? = some bb⌝ ∗ exits bb th ⊢
      region_wp_of WP_thread exits th := by
  unfold region_wp_of
  iintro ⟨%hcur, Hex⟩ HK
  iapply HK $$ [] Hex
  ipureintro; exact hcur

theorem region_wp_of_wand {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    region_wp_of WP_thread exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗ exits2 bb th') ⊢
      region_wp_of WP_thread exits2 th := by
  unfold region_wp_of
  iintro ⟨Hwp, Hw⟩ HK
  iapply Hwp
  iintro %bb %th' %hcur Hex1
  iapply HK $$ []
  · ipureintro; exact hcur
  · iapply Hw $$ [] Hex1
    ipureintro; exact hcur

theorem region_wp_of_mono {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T))
    (hmono : ∀ bb th', th'.curBlock? = some bb → (exits1 bb th' ⊢ exits2 bb th')) :
    region_wp_of WP_thread exits1 th ⊢ region_wp_of WP_thread exits2 th := by
  unfold region_wp_of
  iintro Hwp HK
  iapply Hwp
  iintro %bb %th' %hcur Hex1
  iapply HK $$ []
  · ipureintro; exact hcur
  · iapply (hmono bb th' hcur) $$ Hex1

theorem region_wp_of_frame_r {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    region_wp_of WP_thread exits th ∗ R ⊢
      region_wp_of WP_thread (fun bb th' => iprop(exits bb th' ∗ R)) th := by
  unfold region_wp_of
  iintro ⟨Hwp, HR⟩ HK
  iapply Hwp
  iintro %bb %th' %hcur Hex
  iapply HK $$ [] [Hex HR]
  · ipureintro; exact hcur
  · isplitl [Hex]; · iexact Hex
    · iexact HR

theorem region_wp_of_frame_l {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    R ∗ region_wp_of WP_thread exits th ⊢
      region_wp_of WP_thread (fun bb th' => iprop(R ∗ exits bb th')) th := by
  unfold region_wp_of
  iintro ⟨HR, Hwp⟩ HK
  iapply Hwp
  iintro %bb %th' %hcur Hex
  iapply HK $$ [] [HR Hex]
  · ipureintro; exact hcur
  · isplitl [HR]; · iexact HR
    · iexact Hex

theorem region_wp_of_fupd {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfupd : ∀ th, (|={⊤}=> WP_thread th) ⊢ WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    (|={⊤}=> region_wp_of WP_thread exits th) ⊢ region_wp_of WP_thread exits th := by
  unfold region_wp_of
  iintro Hwp HK
  iapply (hfupd th)
  imod Hwp
  imodintro
  iapply Hwp $$ HK

theorem region_wp_of_fupd_exits {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfupd : ∀ th, (|={⊤}=> WP_thread th) ⊢ WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    region_wp_of WP_thread (fun bb th' => iprop(|={⊤}=> exits bb th')) th ⊢
      region_wp_of WP_thread exits th := by
  unfold region_wp_of
  iintro Hwp HK
  iapply Hwp
  iintro %bb %th' %hcur Hex
  iapply (hfupd th')
  imod Hex
  imodintro
  iapply HK $$ [] Hex
  ipureintro; exact hcur

theorem region_wp_of_seq {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    region_wp_of WP_thread exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗ region_wp_of WP_thread exits2 th') ⊢
      region_wp_of WP_thread exits2 th := by
  unfold region_wp_of
  iintro ⟨H1, H2⟩ HK
  iapply H1
  iintro %bb %th' %hcur Hex1
  iapply H2 $$ [] Hex1 HK
  ipureintro; exact hcur

theorem region_wp_of_step_fupd {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
      (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        (⌜th'.state = .Enabled⌝ ∗ region_wp_of WP_thread exits th'))) ⊢
      region_wp_of WP_thread exits th := by
  unfold region_wp_of
  iintro Hstep HK
  iapply (hfold th)
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run _
    (iprop(∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗ WP_thread th')) $$ HK Hstep
  iapply iwp_itree_mono $$ Hw
  intro th'
  iintro ⟨Hinner, HK⟩
  imod Hinner
  imodintro
  imodintro
  imod Hinner
  icases Hinner with ⟨%hst, Hreg⟩
  imodintro
  isplitr; · ipureintro; exact hst
  iapply Hreg $$ HK

theorem region_wp_of_step {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
      (fun th' => iprop(⌜th'.state = .Enabled⌝ ∗ ▷ region_wp_of WP_thread exits th')) ⊢
      region_wp_of WP_thread exits th := by
  iintro Hstep
  iapply (region_wp_of_step_fupd env H_conc LeakPost TermPost WP_thread hfold exits th)
  iapply iwp_itree_mono $$ Hstep
  intro th'
  iintro ⟨%hst, Hreg⟩
  iapply fupd_mask_intro; · simp
  iintro Hclose
  imodintro
  imod Hclose
  imodintro
  isplitr; · ipureintro; exact hst
  iexact Hreg

theorem region_wp_of_stmt {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt)
    (P : IProp GF)
    (heval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalStatementLang env stmt).run
      (fun th1 => iprop(∃ init1 fr1,
        ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
        ▷ region_wp_of WP_thread exits
          { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }))) :
    P ⊢ region_wp_of WP_thread exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (region_wp_of_step env H_conc LeakPost TermPost WP_thread hfold exits)
  iapply (iwp_stepLang_stmt H_conc TermPost (LeakPost := LeakPost)
    callers fr .Enabled up env blk stmt hblk hne hstmt _ P)
  · iintro HP'
    ihave H1 := heval $$ HP'
    iapply iwp_itree_mono $$ H1
    intro th1
    iintro ⟨%init1, %fr1, %⟨hstack, hst⟩, Hreg⟩
    iexists init1, fr1
    isplitr [Hreg]; · ipureintro; exact hstack
    isplitr; · ipureintro; exact hst
    iexact Hreg
  · iexact HP

theorem region_wp_of_goto {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ region_wp_of WP_thread exits
      { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢
      region_wp_of WP_thread exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hnext
  iapply (region_wp_of_step env H_conc LeakPost TermPost WP_thread hfold exits)
  iapply (iwp_stepLang_terminator H_conc TermPost (LeakPost := LeakPost)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  have hjmp := Thread.jumpToBlock_append_singleton callers fr .Enabled up target
  ihave Hgoto := iwp_evalTerminator_goto H_conc TermPost (LeakPost := LeakPost)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up }
    env target hjmp
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) TermPost _ _ _ $$ Hnext (Hgoto $$ [])
  · ipureintro; trivial
  iapply iwp_itree_mono $$ Hw
  intro th'
  iintro ⟨%hth', Hreg⟩
  subst hth'
  isplitr; · ipureintro; rfl
  iexact Hreg

theorem region_wp_of_switch {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        ▷ region_wp_of WP_thread exits th2))) :
    P ⊢ region_wp_of WP_thread exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (region_wp_of_step env H_conc LeakPost TermPost WP_thread hfold exits)
  iapply (iwp_stepLang_terminator H_conc TermPost (LeakPost := LeakPost)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_switch H_conc TermPost (LeakPost := LeakPost)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env value cases fallback _ P)
  · iintro HP'
    ihave H1 := hval $$ HP'
    iapply iwp_itree_mono $$ H1
    intro ((val, _), th1)
    iintro ⟨%v, %th2, %⟨hval_eq, hjmp, hst⟩, Hreg⟩
    iexists v, th2
    isplitr [Hreg]; · ipureintro; exact ⟨hval_eq, hjmp⟩
    isplitr; · ipureintro; exact hst
    iexact Hreg
  · iexact HP

theorem region_wp_of_abort {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run
      (fun ((_, _ret_ty), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run
          (fun (_, _) => TermPost .Abort))) :
    P ⊢ region_wp_of WP_thread exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (region_wp_of_step env H_conc LeakPost TermPost WP_thread hfold exits)
  iapply (iwp_stepLang_terminator H_conc TermPost (LeakPost := LeakPost)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic_abort H_conc TermPost (LeakPost := LeakPost)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env arguments ret_expr next_block _ P hstep) $$ HP

theorem region_wp_of_unreachable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Unreachable) :
    iprop(False) ⊢ region_wp_of WP_thread exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hfalse
  iapply (region_wp_of_step env H_conc LeakPost TermPost WP_thread hfold exits)
  iapply (iwp_stepLang_terminator H_conc TermPost (LeakPost := LeakPost)
    callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_unreachable H_conc TermPost _ env _)
  iexact Hfalse

theorem region_wp_of_return_backToCaller {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : Value (BasicProvenance Unit))
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : callee_ty.Wf T env.prog)
    (hDeref : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (env.checkValueDerefLang ret_val callee_ty).run (fun () => D)) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
      place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (local_slot_res T env fr.func) (pref ++ suff) ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗
        place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        ▷ region_wp_of WP_thread exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      region_wp_of WP_thread exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨HD, Hret_alloc, Hret_pts, Hother, Hdst, Hcont⟩
  iapply (region_wp_of_step env H_conc LeakPost TermPost WP_thread hfold exits)
  have hstack_eq : callers ++ [caller_fr, fr] = (callers ++ [caller_fr]) ++ [fr] := by
    simp [List.append_assoc]
  rw [hstack_eq]
  iapply (iwp_stepLang_terminator H_conc TermPost (LeakPost := LeakPost)
    (callers ++ [caller_fr]) fr .Enabled up env blk hblk heq)
  rw [hterm, ← hstack_eq]
  ihave Hret_wp := iwp_evalTerminator_return_complete hwide H_conc TermPost (LeakPost := LeakPost)
    caller_fr fr callers .Enabled up env nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hpop hret hloc hentries hwf hDeref $$ [HD Hret_alloc Hret_pts Hother Hdst]
  · isplitl [HD]; · iexact HD
    isplitl [Hret_alloc]; · iexact Hret_alloc
    isplitl [Hret_pts]; · iexact Hret_pts
    isplitl [Hother]; · iexact Hother
    · iexact Hdst
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) TermPost _ _ _ $$ Hcont Hret_wp
  iapply iwp_itree_mono $$ Hw
  intro th'
  iintro ⟨⟨%hth', HD', Hdst'⟩, Hcont'⟩
  subst hth'
  isplitr; · ipureintro; rfl
  iapply Hcont' $$ HD' Hdst'

theorem region_wp_of_loop {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗
          region_wp_of WP_thread exits th') -∗
        region_wp_of WP_thread exits th) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        region_wp_of WP_thread exits th := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically
    (P := iprop(∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
      region_wp_of WP_thread exits th)))
  imodintro
  iintro #Hlater %th %hcur Hinv
  iapply Hbody $$ [] Hinv Hlater
  ipureintro; exact hcur

theorem region_wp_of_loop_step {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
          (fun th1 => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            (⌜th1.state = .Enabled⌝ ∗
              region_wp_of WP_thread
                (fun bb th2 => iprop((⌜bb = header⌝ ∗ Inv th2) ∨ exits bb th2)) th1)))) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        region_wp_of WP_thread exits th := by
  iintro #Hstep_body
  iapply (region_wp_of_loop WP_thread header Inv exits)
  imodintro
  iintro %th %hcur Hinv Hih
  iapply (region_wp_of_step_fupd env H_conc LeakPost TermPost WP_thread hfold exits th)
  ihave H1 := Hstep_body $$ [] Hinv
  · ipureintro; exact hcur
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run _
    (iprop(▷ ∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗ region_wp_of WP_thread exits th')) $$
    Hih H1
  iapply iwp_itree_mono $$ Hw
  intro th1
  iintro ⟨Hmid, Hih⟩
  imod Hmid
  imodintro
  imodintro
  imod Hmid
  icases Hmid with ⟨%hst, Hreg1⟩
  imodintro
  isplitr; · ipureintro; exact hst
  iapply (region_wp_of_seq WP_thread
    (fun bb th2 => iprop((⌜bb = header⌝ ∗ Inv th2) ∨ exits bb th2)) exits th1)
  isplitl [Hreg1]; · iexact Hreg1
  iintro %bb %th2 %hcur2 Hbranch
  icases Hbranch with (⟨%heq, Hinv2⟩ | Hex2)
  · subst heq
    iapply Hih $$ [] Hinv2
    ipureintro; exact hcur2
  · iapply (region_wp_of_exit WP_thread exits bb th2)
    isplitr [Hex2]; · ipureintro; exact hcur2
    iexact Hex2

end GenericRegionWP

section CfgRegionWP

/-- Compositional continuation-passing CFG-region weakest precondition over `iwp_thread_steps`,
    generic over concurrency handler `H_conc`. -/
def cfg_region_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  region_wp_of (iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env) exits th

private theorem cfg_step_fold {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
      (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        (⌜th'.state = .Enabled⌝ ∗
          iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th'))) ⊢
      iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th :=
  iwp_thread_steps_fold H_conc (basicMem_iHandler T LeakPost) TermPost env th

theorem cfg_region_wp_adequacy {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env H_conc LeakPost TermPost exits th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
        iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th') ⊢
      iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th :=
  region_wp_of_adequacy _ exits th

theorem cfg_region_wp_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (bb : BbName) (th : Thread (BasicMem T)) :
    ⌜th.curBlock? = some bb⌝ ∗ exits bb th ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_exit _ exits bb th

theorem cfg_region_wp_wand {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env H_conc LeakPost TermPost exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗ exits2 bb th') ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits2 th :=
  region_wp_of_wand _ exits1 exits2 th

theorem cfg_region_wp_mono {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T))
    (hmono : ∀ bb th', th'.curBlock? = some bb → (exits1 bb th' ⊢ exits2 bb th')) :
    cfg_region_wp env H_conc LeakPost TermPost exits1 th ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits2 th :=
  region_wp_of_mono _ exits1 exits2 th hmono

theorem cfg_region_wp_frame_r {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    cfg_region_wp env H_conc LeakPost TermPost exits th ∗ R ⊢
      cfg_region_wp env H_conc LeakPost TermPost (fun bb th' => iprop(exits bb th' ∗ R)) th :=
  region_wp_of_frame_r _ exits R th

theorem cfg_region_wp_frame_l {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    R ∗ cfg_region_wp env H_conc LeakPost TermPost exits th ⊢
      cfg_region_wp env H_conc LeakPost TermPost (fun bb th' => iprop(R ∗ exits bb th')) th :=
  region_wp_of_frame_l _ exits R th

theorem cfg_region_wp_fupd {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    (|={⊤}=> cfg_region_wp env H_conc LeakPost TermPost exits th) ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_fupd _ (iwp_thread_steps_fupd H_conc (basicMem_iHandler T LeakPost) TermPost env) exits th

theorem cfg_region_wp_fupd_exits {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env H_conc LeakPost TermPost (fun bb th' => iprop(|={⊤}=> exits bb th')) th ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_fupd_exits _ (iwp_thread_steps_fupd H_conc (basicMem_iHandler T LeakPost) TermPost env) exits th

theorem cfg_region_wp_seq {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env H_conc LeakPost TermPost exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗
        cfg_region_wp env H_conc LeakPost TermPost exits2 th') ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits2 th :=
  region_wp_of_seq _ exits1 exits2 th

theorem cfg_region_wp_step_fupd {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
      (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        (⌜th'.state = .Enabled⌝ ∗ cfg_region_wp env H_conc LeakPost TermPost exits th'))) ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_step_fupd env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost) exits th

theorem cfg_region_wp_step {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
      (fun th' => iprop(⌜th'.state = .Enabled⌝ ∗ ▷ cfg_region_wp env H_conc LeakPost TermPost exits th')) ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_step env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost) exits th

theorem cfg_region_wp_stmt {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt)
    (P : IProp GF)
    (heval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalStatementLang env stmt).run
      (fun th1 => iprop(∃ init1 fr1,
        ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
        ▷ cfg_region_wp env H_conc LeakPost TermPost exits
          { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }))) :
    P ⊢ cfg_region_wp env H_conc LeakPost TermPost exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_stmt env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits callers fr up blk stmt hblk hne hstmt P heval

theorem cfg_region_wp_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ cfg_region_wp env H_conc LeakPost TermPost exits
      { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_goto env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits callers fr up blk target hblk heq hterm

theorem cfg_region_wp_switch {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        ▷ cfg_region_wp env H_conc LeakPost TermPost exits th2))) :
    P ⊢ cfg_region_wp env H_conc LeakPost TermPost exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_switch env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits callers fr up blk value cases fallback hblk heq hterm P hval

theorem cfg_region_wp_call {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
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
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run
      (fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th1.evalValueLang env callee_expr).run
          (fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP H_conc LeakPost env arguments th2 (fun (evalArgs, th3) =>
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
                ▷ fn_spec H_conc TermPost (LeakPost := LeakPost) env callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  cfg_region_wp env H_conc LeakPost TermPost exits caller_th'))))))))) :
    P ⊢ cfg_region_wp env H_conc LeakPost TermPost exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold cfg_region_wp region_wp_of
  iintro HP HK
  iapply (iwp_thread_steps_call_spec hwide H_conc TermPost (LeakPost := LeakPost)
    env callers caller_fr up blk callee_expr caller_conv arguments ret_expr nb ub
    callee_fn Pre Post iprop(P ∗ (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
      iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th'))
    hbb hlen_stmts hterm)
  · iintro ⟨HP', HK'⟩
    ihave H1 := hstep $$ HP'
    ihave Hw1 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ HK' H1
    iapply iwp_itree_mono $$ Hw1
    intro ((ret_place, ret_ty), th1)
    iintro ⟨⟨Huninit, Hwand⟩, HK1⟩
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave H2 := Hwand $$ Huninit'
    ihave Hw2 := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ HK1 H2
    iapply iwp_itree_mono $$ Hw2
    intro ((callee_val, _), th2)
    iintro ⟨⟨%hfn, Hargs⟩, HK2⟩
    isplitr; · ipureintro; exact hfn
    ihave Hargs' := evalArgsWP_frame_r H_conc LeakPost env arguments th2 _ _ $$ [HK2 Hargs]
    · isplitl [HK2]; · iexact HK2
      · iexact Hargs
    iapply (evalArgsWP_mono H_conc LeakPost env arguments th2
      (fun (evalArgs, th3) =>
        iprop((∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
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
          ▷ fn_spec H_conc TermPost (LeakPost := LeakPost) env callee_fn Pre Post ∗
          Pre evalArgs ∗
          place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
          (∀ ret_val caller_th',
            ⌜Thread.jumpToBlock (M := BasicMem T)
              { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
              nb = .ret caller_th'⌝ -∗
            Post ret_val -∗
            place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
            cfg_region_wp env H_conc LeakPost TermPost exits caller_th')) ∗
          (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
            iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th'))) _)
    isplitr [Hargs']
    · iintro %res
      rcases res with ⟨evalArgs, th3⟩
      iintro ⟨⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
        %hpure, Hvals, #Hspec, Hpre, Hdst, Hret_cont⟩, HK3⟩
      iexists callee_ret_ty, caller_ret_ptr, callers', caller_fr', up'
      isplitr [Hvals Hpre Hdst Hret_cont HK3]; · ipureintro; exact hpure
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Hdst Hret_cont HK3]; · iexact Hspec
      isplitl [Hpre]; · iexact Hpre
      isplitl [Hdst]; · iexact Hdst
      iintro %ret_val %caller_th' %hjmp Hpost Hpts
      iapply (cfg_region_wp_adequacy env H_conc LeakPost TermPost exits caller_th')
      isplitr [HK3]
      · iapply Hret_cont $$ [] Hpost Hpts
        ipureintro; exact hjmp
      · iexact HK3
    · iexact Hargs'
  · isplitl [HP]; · iexact HP
    · iexact HK

theorem cfg_region_wp_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr)
    (next_block : Option BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run
      (fun ((_, _ret_ty), th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run
          (fun (_, _) => TermPost .Abort))) :
    P ⊢ cfg_region_wp env H_conc LeakPost TermPost exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_abort env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits callers fr up blk arguments ret_expr next_block hblk heq hterm P hstep

theorem cfg_region_wp_unreachable {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Unreachable) :
    iprop(False) ⊢ cfg_region_wp env H_conc LeakPost TermPost exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_unreachable env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits callers fr up blk hblk heq hterm

theorem cfg_region_wp_return_backToCaller {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : Value (BasicProvenance Unit))
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : callee_ty.Wf T env.prog)
    (hDeref : D ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (env.checkValueDerefLang ret_val callee_ty).run (fun () => D)) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
      place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (local_slot_res T env fr.func) (pref ++ suff) ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗
        place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        ▷ cfg_region_wp env H_conc LeakPost TermPost exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_return_backToCaller hwide env H_conc LeakPost TermPost _
    (cfg_step_fold env H_conc LeakPost TermPost)
    exits caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref

theorem cfg_region_wp_loop {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗
          cfg_region_wp env H_conc LeakPost TermPost exits th') -∗
        cfg_region_wp env H_conc LeakPost TermPost exits th) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_loop _ header Inv exits

theorem cfg_region_wp_loop_step {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
          (fun th1 => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            (⌜th1.state = .Enabled⌝ ∗
              cfg_region_wp env H_conc LeakPost TermPost
                (fun bb th2 => iprop((⌜bb = header⌝ ∗ Inv th2) ∨ exits bb th2)) th1)))) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        cfg_region_wp env H_conc LeakPost TermPost exits th :=
  region_wp_of_loop_step env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    header Inv exits

end CfgRegionWP

section StructuredCfgWP

/-- Structured exit basic-block targets for verifying structured control-flow regions
    over a MiniRust CFG. -/
structure StructuredExits where
  normal : Option BbName
  ret : Option BbName
  abort : Option BbName
  brk : List BbName
  cont : List BbName
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Postcondition bundle matching `StructuredExits`. -/
structure StructuredPost (T : Type) [Target T] (GF : BundledGFunctors) where
  normal : Thread (BasicMem T) → IProp GF
  ret : Thread (BasicMem T) → IProp GF
  abort : Thread (BasicMem T) → IProp GF
  brk : Nat → Thread (BasicMem T) → IProp GF
  cont : Nat → Thread (BasicMem T) → IProp GF

/-- Lower `(StructuredExits, StructuredPost)` to a CFG exit predicate `BbName → Thread → IProp GF`. -/
@[reducible] def StructuredExits.toExits {T : Type} [Target T] {GF : BundledGFunctors}
    (exits : StructuredExits) (post : StructuredPost T GF)
    (bb : BbName) (th : Thread (BasicMem T)) : IProp GF :=
  iprop(
    (⌜exits.normal = some bb⌝ ∗ post.normal th) ∨
    (⌜exits.ret = some bb⌝ ∗ post.ret th) ∨
    (⌜exits.abort = some bb⌝ ∗ post.abort th) ∨
    (∃ i, ⌜exits.brk[i]? = some bb⌝ ∗ post.brk i th) ∨
    (∃ i, ⌜exits.cont[i]? = some bb⌝ ∗ post.cont i th))

/-- Generic structured-over-CFG WP parameterized over `WP_thread`. -/
@[reducible] def structured_wp_of {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  region_wp_of WP_thread (exits.toExits post) th

/-- Structured-over-CFG WP over `iwp_thread_steps`, generic over `H_conc`. -/
@[reducible] def structured_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  cfg_region_wp env H_conc LeakPost TermPost (exits.toExits post) th

theorem structured_wp_of_normal {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (bb : BbName) (th : Thread (BasicMem T))
    (hnorm : exits.normal = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.normal th ⊢
      structured_wp_of WP_thread exits post th := by
  iintro ⟨%hcur, Hp⟩
  iapply (region_wp_of_exit WP_thread (exits.toExits post) bb th)
  isplitr [Hp]; · ipureintro; exact hcur
  unfold StructuredExits.toExits
  ileft; isplitr [Hp]; · ipureintro; exact hnorm
  iexact Hp

theorem structured_wp_of_ret {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (bb : BbName) (th : Thread (BasicMem T))
    (hret : exits.ret = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.ret th ⊢
      structured_wp_of WP_thread exits post th := by
  iintro ⟨%hcur, Hp⟩
  iapply (region_wp_of_exit WP_thread (exits.toExits post) bb th)
  isplitr [Hp]; · ipureintro; exact hcur
  unfold StructuredExits.toExits
  iright; ileft; isplitr [Hp]; · ipureintro; exact hret
  iexact Hp

theorem structured_wp_of_abort_exit {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (bb : BbName) (th : Thread (BasicMem T))
    (habort : exits.abort = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.abort th ⊢
      structured_wp_of WP_thread exits post th := by
  iintro ⟨%hcur, Hp⟩
  iapply (region_wp_of_exit WP_thread (exits.toExits post) bb th)
  isplitr [Hp]; · ipureintro; exact hcur
  unfold StructuredExits.toExits
  iright; iright; ileft; isplitr [Hp]; · ipureintro; exact habort
  iexact Hp

theorem structured_wp_of_brk {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (bb : BbName) (th : Thread (BasicMem T))
    (hbrk : exits.brk[i]? = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.brk i th ⊢
      structured_wp_of WP_thread exits post th := by
  iintro ⟨%hcur, Hp⟩
  iapply (region_wp_of_exit WP_thread (exits.toExits post) bb th)
  isplitr [Hp]; · ipureintro; exact hcur
  unfold StructuredExits.toExits
  iright; iright; iright; ileft; iexists i
  isplitr [Hp]; · ipureintro; exact hbrk
  iexact Hp

theorem structured_wp_of_cont {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (bb : BbName) (th : Thread (BasicMem T))
    (hcont : exits.cont[i]? = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.cont i th ⊢
      structured_wp_of WP_thread exits post th := by
  iintro ⟨%hcur, Hp⟩
  iapply (region_wp_of_exit WP_thread (exits.toExits post) bb th)
  isplitr [Hp]; · ipureintro; exact hcur
  unfold StructuredExits.toExits
  iright; iright; iright; iright; iexists i
  isplitr [Hp]; · ipureintro; exact hcont
  iexact Hp

theorem structured_wp_of_seq {T : Type} [Target T] {GF : BundledGFunctors}
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (mid : BbName) (Mid : Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    structured_wp_of WP_thread { exits with normal := some mid } { post with normal := Mid } th ∗
      (∀ th', ⌜th'.curBlock? = some mid⌝ -∗ Mid th' -∗ structured_wp_of WP_thread exits post th') ⊢
      structured_wp_of WP_thread exits post th := by
  iintro ⟨Hs1, Hs2⟩
  iapply (region_wp_of_seq WP_thread
    ({ exits with normal := some mid }.toExits { post with normal := Mid })
    (exits.toExits post) th)
  isplitl [Hs1]; · iexact Hs1
  iintro %bb %th' %hcur Hex1
  icases Hex1 with (⟨%hnorm, Hmid⟩ | Hex1)
  · have hbb : mid = bb := Option.some.inj hnorm
    subst hbb
    iapply Hs2 $$ [] Hmid
    ipureintro; exact hcur
  icases Hex1 with (⟨%hret, Hret⟩ | Hex1)
  · iapply (structured_wp_of_ret WP_thread exits post bb th' hret)
    isplitr [Hret]; · ipureintro; exact hcur
    iexact Hret
  icases Hex1 with (⟨%hab, Hab⟩ | Hex1)
  · iapply (structured_wp_of_abort_exit WP_thread exits post bb th' hab)
    isplitr [Hab]; · ipureintro; exact hcur
    iexact Hab
  icases Hex1 with (⟨%i, %hbrk, Hbrk⟩ | ⟨%i, %hcont, Hcont⟩)
  · iapply (structured_wp_of_brk WP_thread exits post i bb th' hbrk)
    isplitr [Hbrk]; · ipureintro; exact hcur
    iexact Hbrk
  · iapply (structured_wp_of_cont WP_thread exits post i bb th' hcont)
    isplitr [Hcont]; · ipureintro; exact hcur
    iexact Hcont

theorem structured_wp_of_ite {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (then_bb else_bb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF) (P_then P_else : Thread (BasicMem T) → IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v b th2,
        ⌜val = .Int v ∧ th1.state = .Enabled ∧
          (cases.get v).getD fallback = (if (b : Bool) then then_bb else else_bb) ∧
          th1.jumpToBlock (if b then then_bb else else_bb) = .ret th2⌝ ∗
        (if b then P_then th2 else P_else th2))))
    (hthen : ∀ th, th.curBlock? = some then_bb → th.state = .Enabled →
      (P_then th ⊢ ▷ structured_wp_of WP_thread exits post th))
    (helse : ∀ th, th.curBlock? = some else_bb → th.state = .Enabled →
      (P_else th ⊢ ▷ structured_wp_of WP_thread exits post th)) :
    P ⊢ structured_wp_of WP_thread exits post
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (region_wp_of_switch env H_conc LeakPost TermPost WP_thread hfold (exits.toExits post)
    callers fr up blk value cases fallback hblk heq hterm P)
  · iintro HP'
    ihave H1 := hval $$ HP'
    iapply iwp_itree_mono $$ H1
    intro ((val, _), th1)
    iintro ⟨%v, %b, %th2, %⟨hv, hst1, hcase, hjmp⟩, Hbranch⟩
    have hcur2 : th2.curBlock? = some (if b then then_bb else else_bb) :=
      Thread.jumpToBlock_curBlock? hjmp
    have hst2 : th2.state = .Enabled := (Thread.jumpToBlock_state hjmp).trans hst1
    iexists v, th2
    isplitr [Hbranch]
    · ipureintro; refine ⟨hv, ?_, hst2⟩
      rw [hcase]; exact hjmp
    · cases b
      · ihave Hbr := (show (if (false : Bool) then P_then th2 else P_else th2) ⊢ P_else th2 from by
          simp) $$ Hbranch
        iapply (helse th2 hcur2 hst2); iexact Hbr
      · ihave Hbr := (show (if (true : Bool) then P_then th2 else P_else th2) ⊢ P_then th2 from by
          simp) $$ Hbranch
        iapply (hthen th2 hcur2 hst2); iexact Hbr
  · iexact HP

theorem structured_wp_of_loop {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (WP_thread : Thread (BasicMem T) → IProp GF)
    (hfold : ∀ th,
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
        (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗ WP_thread th'))) ⊢
        WP_thread th)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (header normal_bb : BbName)
    (hnorm : exits.normal = some normal_bb)
    (Inv : Thread (BasicMem T) → IProp GF) :
    let loopExits : StructuredExits :=
      { exits with
        normal := some header
        brk := normal_bb :: exits.brk
        cont := header :: exits.cont }
    let loopPost : StructuredPost T GF :=
      { post with
        normal := Inv
        brk := fun i => match i with | 0 => post.normal | k + 1 => post.brk k
        cont := fun i => match i with | 0 => Inv | k + 1 => post.cont k }
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
          (fun th1 => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            (⌜th1.state = .Enabled⌝ ∗
              structured_wp_of WP_thread loopExits loopPost th1)))) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        structured_wp_of WP_thread exits post th := by
  intro loopExits loopPost
  iintro #Hbody
  iapply (region_wp_of_loop_step env H_conc LeakPost TermPost WP_thread hfold
    header Inv (exits.toExits post))
  imodintro
  iintro %th %hcur Hinv
  ihave H1 := Hbody $$ [] Hinv
  · ipureintro; exact hcur
  iapply iwp_itree_mono $$ H1
  intro th1
  iintro Hmid
  imod Hmid
  imodintro
  imodintro
  imod Hmid
  icases Hmid with ⟨%hst, Hreg1⟩
  imodintro
  isplitr; · ipureintro; exact hst
  iapply (region_wp_of_mono WP_thread (loopExits.toExits loopPost)
    (fun bb th2 => iprop((⌜bb = header⌝ ∗ Inv th2) ∨ exits.toExits post bb th2)) th1)
  · intro bb th2 _hcur2
    iintro Hex
    icases Hex with (⟨%hn, Hinv2⟩ | Hex)
    · have hbb : header = bb := Option.some.inj hn
      subst hbb
      ileft; isplitr [Hinv2]; · ipureintro; rfl
      iexact Hinv2
    icases Hex with (⟨%hr, Hret⟩ | Hex)
    · iright; unfold StructuredExits.toExits
      iright; ileft; isplitr [Hret]; · ipureintro; exact hr
      iexact Hret
    icases Hex with (⟨%ha, Hab⟩ | Hex)
    · iright; unfold StructuredExits.toExits
      iright; iright; ileft; isplitr [Hab]; · ipureintro; exact ha
      iexact Hab
    icases Hex with (⟨%i, %hbrk, Hbrk⟩ | ⟨%i, %hcont, Hcont⟩)
    · cases i with
      | zero =>
        change some normal_bb = some bb at hbrk
        have hbb : normal_bb = bb := Option.some.inj hbrk
        subst hbb
        iright; unfold StructuredExits.toExits
        ileft; isplitr [Hbrk]; · ipureintro; exact hnorm
        iexact Hbrk
      | succ k =>
        change exits.brk[k]? = some bb at hbrk
        iright; unfold StructuredExits.toExits
        iright; iright; iright; ileft; iexists k
        isplitr [Hbrk]; · ipureintro; exact hbrk
        iexact Hbrk
    · cases i with
      | zero =>
        change some header = some bb at hcont
        have hbb : header = bb := Option.some.inj hcont
        subst hbb
        ileft; isplitr [Hcont]; · ipureintro; rfl
        iexact Hcont
      | succ k =>
        change exits.cont[k]? = some bb at hcont
        iright; unfold StructuredExits.toExits
        iright; iright; iright; iright; iexists k
        isplitr [Hcont]; · ipureintro; exact hcont
        iexact Hcont
  · iapply (show structured_wp_of WP_thread loopExits loopPost th1 ⊢
        region_wp_of WP_thread (loopExits.toExits loopPost) th1 from .rfl)
    iexact Hreg1

/-! ### `structured_wp` Specialized Rules -/

theorem structured_wp_adequacy {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (th : Thread (BasicMem T)) :
    structured_wp env H_conc LeakPost TermPost exits post th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits.toExits post bb th' -∗
        iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th') ⊢
      iwp_thread_steps H_conc (basicMem_iHandler T LeakPost) TermPost env th :=
  cfg_region_wp_adequacy env H_conc LeakPost TermPost (exits.toExits post) th

theorem structured_wp_normal {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (bb : BbName) (th : Thread (BasicMem T))
    (hnorm : exits.normal = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.normal th ⊢
      structured_wp env H_conc LeakPost TermPost exits post th :=
  structured_wp_of_normal _ exits post bb th hnorm

theorem structured_wp_ret {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (bb : BbName) (th : Thread (BasicMem T))
    (hret : exits.ret = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.ret th ⊢
      structured_wp env H_conc LeakPost TermPost exits post th :=
  structured_wp_of_ret _ exits post bb th hret

theorem structured_wp_brk {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (bb : BbName) (th : Thread (BasicMem T))
    (hbrk : exits.brk[i]? = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.brk i th ⊢
      structured_wp env H_conc LeakPost TermPost exits post th :=
  structured_wp_of_brk _ exits post i bb th hbrk

theorem structured_wp_cont {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (bb : BbName) (th : Thread (BasicMem T))
    (hcont : exits.cont[i]? = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.cont i th ⊢
      structured_wp env H_conc LeakPost TermPost exits post th :=
  structured_wp_of_cont _ exits post i bb th hcont

theorem structured_wp_brk_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (target : BbName)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target)
    (hbrk : exits.brk[i]? = some target) :
    ▷ post.brk i { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢
      structured_wp env H_conc LeakPost TermPost exits post
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hbrk
  iapply (cfg_region_wp_goto env H_conc LeakPost TermPost (exits.toExits post)
    callers fr up blk target hblk heq hterm)
  imodintro
  iapply (structured_wp_brk env H_conc LeakPost TermPost exits post i target _ hbrk)
  isplitr [Hbrk]
  · ipureintro; exact Thread.curBlock?_jumpToBlock_append_singleton callers fr .Enabled up target
  · iexact Hbrk

theorem structured_wp_cont_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (target : BbName)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target)
    (hcont : exits.cont[i]? = some target) :
    ▷ post.cont i { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢
      structured_wp env H_conc LeakPost TermPost exits post
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hcont
  iapply (cfg_region_wp_goto env H_conc LeakPost TermPost (exits.toExits post)
    callers fr up blk target hblk heq hterm)
  imodintro
  iapply (structured_wp_cont env H_conc LeakPost TermPost exits post i target _ hcont)
  isplitr [Hcont]
  · ipureintro; exact Thread.curBlock?_jumpToBlock_append_singleton callers fr .Enabled up target
  · iexact Hcont

theorem structured_wp_seq {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (mid : BbName) (Mid : Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    structured_wp env H_conc LeakPost TermPost
        { exits with normal := some mid } { post with normal := Mid } th ∗
      (∀ th', ⌜th'.curBlock? = some mid⌝ -∗ Mid th' -∗
        structured_wp env H_conc LeakPost TermPost exits post th') ⊢
      structured_wp env H_conc LeakPost TermPost exits post th :=
  structured_wp_of_seq _ exits post mid Mid th

theorem structured_wp_ite {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (then_bb else_bb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF) (P_then P_else : Thread (BasicMem T) → IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v b th2,
        ⌜val = .Int v ∧ th1.state = .Enabled ∧
          (cases.get v).getD fallback = (if (b : Bool) then then_bb else else_bb) ∧
          th1.jumpToBlock (if b then then_bb else else_bb) = .ret th2⌝ ∗
        (if b then P_then th2 else P_else th2))))
    (hthen : ∀ th, th.curBlock? = some then_bb → th.state = .Enabled →
      (P_then th ⊢ ▷ structured_wp env H_conc LeakPost TermPost exits post th))
    (helse : ∀ th, th.curBlock? = some else_bb → th.state = .Enabled →
      (P_else th ⊢ ▷ structured_wp env H_conc LeakPost TermPost exits post th)) :
    P ⊢ structured_wp env H_conc LeakPost TermPost exits post
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  structured_wp_of_ite env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits post callers fr up blk value cases fallback then_bb else_bb hblk heq hterm
    P P_then P_else hval hthen helse

theorem structured_wp_loop {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (header normal_bb : BbName)
    (hnorm : exits.normal = some normal_bb)
    (Inv : Thread (BasicMem T) → IProp GF) :
    let loopExits : StructuredExits :=
      { exits with
        normal := some header
        brk := normal_bb :: exits.brk
        cont := header :: exits.cont }
    let loopPost : StructuredPost T GF :=
      { post with
        normal := Inv
        brk := fun i => match i with | 0 => post.normal | k + 1 => post.brk k
        cont := fun i => match i with | 0 => Inv | k + 1 => post.cont k }
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost (th.stepLang env).run
          (fun th1 => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            (⌜th1.state = .Enabled⌝ ∗
              structured_wp env H_conc LeakPost TermPost loopExits loopPost th1)))) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        structured_wp env H_conc LeakPost TermPost exits post th :=
  structured_wp_of_loop env H_conc LeakPost TermPost _ (cfg_step_fold env H_conc LeakPost TermPost)
    exits post header normal_bb hnorm Inv

theorem structured_wp_loop_loeb {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗
          structured_wp env H_conc LeakPost TermPost exits post th') -∗
        structured_wp env H_conc LeakPost TermPost exits post th) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        structured_wp env H_conc LeakPost TermPost exits post th :=
  cfg_region_wp_loop env H_conc LeakPost TermPost header Inv (exits.toExits post)

end StructuredCfgWP

section ParCfgRegionWP

/-- Abbreviation for the `parConc_iHandler` concurrency handler of thread `tid`. -/
abbrev parConcHandler (T : Type) [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) : iHandler (ConcSig (BasicMem T)) GF :=
  parConc_iHandler (BasicMem T) (par_thread_steps env (basicMem_iHandler T LeakPost) TermPost) tid

/-- Multi-threaded (`par_thread_steps`) CFG-region weakest precondition, parameterized by `tid`. -/
def par_cfg_region_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  region_wp_of (par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid) exits th

/-- Multi-threaded (`par_thread_steps`) structured-over-CFG WP, parameterized by `tid`. -/
@[reducible] def par_structured_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (th : Thread (BasicMem T)) : IProp GF :=
  par_cfg_region_wp env LeakPost TermPost tid (exits.toExits post) th

theorem par_cfg_region_wp_adequacy {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    par_cfg_region_wp env LeakPost TermPost tid exits th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
        par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid th') ⊢
      par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid th :=
  region_wp_of_adequacy _ exits th

theorem par_cfg_region_wp_exit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (bb : BbName) (th : Thread (BasicMem T)) :
    ⌜th.curBlock? = some bb⌝ ∗ exits bb th ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits th :=
  region_wp_of_exit _ exits bb th

theorem par_cfg_region_wp_wand {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    par_cfg_region_wp env LeakPost TermPost tid exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗ exits2 bb th') ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits2 th :=
  region_wp_of_wand _ exits1 exits2 th

theorem par_cfg_region_wp_mono {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T))
    (hmono : ∀ bb th', th'.curBlock? = some bb → (exits1 bb th' ⊢ exits2 bb th')) :
    par_cfg_region_wp env LeakPost TermPost tid exits1 th ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits2 th :=
  region_wp_of_mono _ exits1 exits2 th hmono

theorem par_cfg_region_wp_frame_r {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    par_cfg_region_wp env LeakPost TermPost tid exits th ∗ R ⊢
      par_cfg_region_wp env LeakPost TermPost tid (fun bb th' => iprop(exits bb th' ∗ R)) th :=
  region_wp_of_frame_r _ exits R th

theorem par_cfg_region_wp_frame_l {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (R : IProp GF) (th : Thread (BasicMem T)) :
    R ∗ par_cfg_region_wp env LeakPost TermPost tid exits th ⊢
      par_cfg_region_wp env LeakPost TermPost tid (fun bb th' => iprop(R ∗ exits bb th')) th :=
  region_wp_of_frame_l _ exits R th

theorem par_cfg_region_wp_fupd {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    (|={⊤}=> par_cfg_region_wp env LeakPost TermPost tid exits th) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits th :=
  region_wp_of_fupd _ (par_thread_steps_fupd env (basicMem_iHandler T LeakPost) TermPost tid) exits th

theorem par_cfg_region_wp_seq {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits1 exits2 : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    par_cfg_region_wp env LeakPost TermPost tid exits1 th ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits1 bb th' -∗
        par_cfg_region_wp env LeakPost TermPost tid exits2 th') ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits2 th :=
  region_wp_of_seq _ exits1 exits2 th

theorem par_cfg_region_wp_step_fupd {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost)
      TermPost (th.stepLang env).run
      (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
        (⌜th'.state = .Enabled⌝ ∗ par_cfg_region_wp env LeakPost TermPost tid exits th'))) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits th :=
  region_wp_of_step_fupd env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid) exits th

theorem par_cfg_region_wp_step {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost)
      TermPost (th.stepLang env).run
      (fun th' => iprop(⌜th'.state = .Enabled⌝ ∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits th')) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits th :=
  region_wp_of_step env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid) exits th

theorem par_cfg_region_wp_stmt {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt)
    (P : IProp GF)
    (heval : P ⊢ iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalStatementLang env stmt).run
      (fun th1 => iprop(∃ init1 fr1,
        ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }))) :
    P ⊢ par_cfg_region_wp env LeakPost TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_stmt env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits callers fr up blk stmt hblk hne hstmt P heval

theorem par_cfg_region_wp_goto {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ par_cfg_region_wp env LeakPost TermPost tid exits
      { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_goto env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits callers fr up blk target hblk heq hterm

theorem par_cfg_region_wp_switch {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits th2))) :
    P ⊢ par_cfg_region_wp env LeakPost TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_switch env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits callers fr up blk value cases fallback hblk heq hterm P hval

theorem par_cfg_region_wp_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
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
    (hterm : blk.terminator = .Intrinsic .Abort arguments ret_expr next_block)
    (P : IProp GF)
    (hstep : P ⊢ iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run
      (fun ((_, _ret_ty), th1) =>
        iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run
          (fun (_, _) => TermPost .Abort))) :
    P ⊢ par_cfg_region_wp env LeakPost TermPost tid exits
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_abort env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits callers fr up blk arguments ret_expr next_block hblk heq hterm P hstep

theorem par_cfg_region_wp_return_backToCaller {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : Value (BasicProvenance Unit))
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff)
    (hwf : callee_ty.Wf T env.prog)
    (hDeref : D ⊢ iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (env.checkValueDerefLang ret_val callee_ty).run (fun () => D)) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
      place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (local_slot_res T env fr.func) (pref ++ suff) ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗
        place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } :=
  region_wp_of_return_backToCaller hwide env (parConcHandler T env LeakPost TermPost tid)
    LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref

theorem par_cfg_region_wp_loop {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        ▷ (∀ th', ⌜th'.curBlock? = some header⌝ -∗ Inv th' -∗
          par_cfg_region_wp env LeakPost TermPost tid exits th') -∗
        par_cfg_region_wp env LeakPost TermPost tid exits th) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        par_cfg_region_wp env LeakPost TermPost tid exits th :=
  region_wp_of_loop _ header Inv exits

theorem par_cfg_region_wp_loop_step {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (header : BbName)
    (Inv : Thread (BasicMem T) → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) :
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost)
          TermPost (th.stepLang env).run
          (fun th1 => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            (⌜th1.state = .Enabled⌝ ∗
              par_cfg_region_wp env LeakPost TermPost tid
                (fun bb th2 => iprop((⌜bb = header⌝ ∗ Inv th2) ∨ exits bb th2)) th1)))) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        par_cfg_region_wp env LeakPost TermPost tid exits th :=
  region_wp_of_loop_step env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    header Inv exits

theorem par_cfg_region_wp_call {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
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
    (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢ iwp_itree
      (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost)
      NoErrPost
      (({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalPlaceLang env ret_expr).run
      (fun ((ret_place, ret_ty), th1) => iprop(
        place_pts_uninit T env ret_place (.own 1) ret_ty ∗
        (place_pts_uninit T env ret_place (.own 1) ret_ty -∗
          iwp_itree
            (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost)
            NoErrPost (th1.evalValueLang env callee_expr).run
          (fun ((callee_val, _), th2) => iprop(
            ⌜(env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
            evalArgsWP (parConcHandler T env LeakPost TermPost tid)
              LeakPost env arguments th2 (fun (evalArgs, th3) =>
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
                ▷ par_fn_spec env TermPost (LeakPost := LeakPost) callee_fn Pre Post ∗
                Pre evalArgs ∗
                place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
                (∀ ret_val caller_th',
                  ⌜Thread.jumpToBlock (M := BasicMem T)
                    { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
                    nb = .ret caller_th'⌝ -∗
                  Post ret_val -∗
                  place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
                  par_cfg_region_wp env LeakPost TermPost tid exits caller_th'))))))))) :
    P ⊢ par_cfg_region_wp env LeakPost TermPost tid exits
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  unfold par_cfg_region_wp region_wp_of
  iintro HP HK
  iapply (par_thread_steps_call_spec hwide env TermPost (LeakPost := LeakPost) tid
    callers caller_fr up blk callee_expr caller_conv arguments ret_expr nb ub
    callee_fn Pre Post
    iprop(P ∗ (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
      par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid th'))
    hbb hlen_stmts hterm)
  · iintro ⟨HP', HK'⟩
    ihave H1 := hstep $$ HP'
    ihave Hw1 := iwp_itree_frame_r
      (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost _ _ _ $$ HK' H1
    iapply iwp_itree_mono $$ Hw1
    intro ((ret_place, ret_ty), th1)
    iintro ⟨⟨Huninit, Hwand⟩, HK1⟩
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave H2 := Hwand $$ Huninit'
    ihave Hw2 := iwp_itree_frame_r
      (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost _ _ _ $$ HK1 H2
    iapply iwp_itree_mono $$ Hw2
    intro ((callee_val, _), th2)
    iintro ⟨⟨%hfn, Hargs⟩, HK2⟩
    isplitr; · ipureintro; exact hfn
    ihave Hargs' := evalArgsWP_frame_r (parConcHandler T env LeakPost TermPost tid)
      LeakPost env arguments th2 _ _ $$ [HK2 Hargs]
    · isplitl [HK2]; · iexact HK2
      · iexact Hargs
    iapply (evalArgsWP_mono (parConcHandler T env LeakPost TermPost tid) LeakPost env arguments th2
      (fun (evalArgs, th3) =>
        iprop((∃ callee_ret_ty caller_ret_ptr callers' caller_fr' up',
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
          ▷ par_fn_spec env TermPost (LeakPost := LeakPost) callee_fn Pre Post ∗
          Pre evalArgs ∗
          place_pts_uninit T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) callee_ret_ty ∗
          (∀ ret_val caller_th',
            ⌜Thread.jumpToBlock (M := BasicMem T)
              { stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' }
              nb = .ret caller_th'⌝ -∗
            Post ret_val -∗
            place_pts T env { ptr := ThinPointer.widen caller_ret_ptr none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
            par_cfg_region_wp env LeakPost TermPost tid exits caller_th')) ∗
          (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗ exits bb th' -∗
            par_thread_steps env (basicMem_iHandler T LeakPost) TermPost tid th'))) _)
    isplitr [Hargs']
    · iintro %res
      rcases res with ⟨evalArgs, th3⟩
      iintro ⟨⟨%callee_ret_ty, %caller_ret_ptr, %callers', %caller_fr', %up',
        %hpure, Hvals, #Hspec, Hpre, Hdst, Hret_cont⟩, HK3⟩
      iexists callee_ret_ty, caller_ret_ptr, callers', caller_fr', up'
      isplitr [Hvals Hpre Hdst Hret_cont HK3]; · ipureintro; exact hpure
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Hdst Hret_cont HK3]; · iexact Hspec
      isplitl [Hpre]; · iexact Hpre
      isplitl [Hdst]; · iexact Hdst
      iintro %ret_val %caller_th' %hjmp Hpost Hpts
      iapply (par_cfg_region_wp_adequacy env LeakPost TermPost tid exits caller_th')
      isplitr [HK3]
      · iapply Hret_cont $$ [] Hpost Hpts
        ipureintro; exact hjmp
      · iexact HK3
    · iexact Hargs'
  · isplitl [HP]; · iexact HP
    · iexact HK

/-! ### `par_structured_wp` Specializations -/

theorem par_structured_wp_seq {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (mid : BbName) (Mid : Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    par_structured_wp env LeakPost TermPost tid
        { exits with normal := some mid } { post with normal := Mid } th ∗
      (∀ th', ⌜th'.curBlock? = some mid⌝ -∗ Mid th' -∗
        par_structured_wp env LeakPost TermPost tid exits post th') ⊢
      par_structured_wp env LeakPost TermPost tid exits post th :=
  structured_wp_of_seq _ exits post mid Mid th

theorem par_structured_wp_ite {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (then_bb else_bb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback)
    (P : IProp GF) (P_then P_else : Thread (BasicMem T) → IProp GF)
    (hval : P ⊢ iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v b th2,
        ⌜val = .Int v ∧ th1.state = .Enabled ∧
          (cases.get v).getD fallback = (if (b : Bool) then then_bb else else_bb) ∧
          th1.jumpToBlock (if b then then_bb else else_bb) = .ret th2⌝ ∗
        (if b then P_then th2 else P_else th2))))
    (hthen : ∀ th, th.curBlock? = some then_bb → th.state = .Enabled →
      (P_then th ⊢ ▷ par_structured_wp env LeakPost TermPost tid exits post th))
    (helse : ∀ th, th.curBlock? = some else_bb → th.state = .Enabled →
      (P_else th ⊢ ▷ par_structured_wp env LeakPost TermPost tid exits post th)) :
    P ⊢ par_structured_wp env LeakPost TermPost tid exits post
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  structured_wp_of_ite env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits post callers fr up blk value cases fallback then_bb else_bb hblk heq hterm
    P P_then P_else hval hthen helse

theorem par_structured_wp_loop {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (header normal_bb : BbName)
    (hnorm : exits.normal = some normal_bb)
    (Inv : Thread (BasicMem T) → IProp GF) :
    let loopExits : StructuredExits :=
      { exits with
        normal := some header
        brk := normal_bb :: exits.brk
        cont := header :: exits.cont }
    let loopPost : StructuredPost T GF :=
      { post with
        normal := Inv
        brk := fun i => match i with | 0 => post.normal | k + 1 => post.brk k
        cont := fun i => match i with | 0 => Inv | k + 1 => post.cont k }
    □ (∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost)
          TermPost (th.stepLang env).run
          (fun th1 => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=>
            (⌜th1.state = .Enabled⌝ ∗
              par_structured_wp env LeakPost TermPost tid loopExits loopPost th1)))) ⊢
      ∀ th, ⌜th.curBlock? = some header⌝ -∗ Inv th -∗
        par_structured_wp env LeakPost TermPost tid exits post th :=
  structured_wp_of_loop env (parConcHandler T env LeakPost TermPost tid) LeakPost TermPost _
    (par_thread_steps_fold_enabled env TermPost (LeakPost := LeakPost) tid)
    exits post header normal_bb hnorm Inv

theorem par_structured_wp_brk {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (bb : BbName) (th : Thread (BasicMem T))
    (hbrk : exits.brk[i]? = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.brk i th ⊢
      par_structured_wp env LeakPost TermPost tid exits post th :=
  structured_wp_of_brk _ exits post i bb th hbrk

theorem par_structured_wp_cont {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : StructuredExits) (post : StructuredPost T GF)
    (i : Nat) (bb : BbName) (th : Thread (BasicMem T))
    (hcont : exits.cont[i]? = some bb) :
    ⌜th.curBlock? = some bb⌝ ∗ post.cont i th ⊢
      par_structured_wp env LeakPost TermPost tid exits post th :=
  structured_wp_of_cont _ exits post i bb th hcont

end ParCfgRegionWP

section SteppingMacros

/-- Direct-WP form of `cfg_region_wp_stmt` (no `P` metavariable), ideal for `mr_step_stmt`. -/
theorem cfg_region_wp_stmt_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt) :
    iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalStatementLang env stmt).run
      (fun th1 => iprop(∃ init1 fr1,
        ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
        ▷ cfg_region_wp env H_conc LeakPost TermPost exits
          { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_stmt env H_conc LeakPost TermPost exits callers fr up blk stmt hblk hne hstmt _ .rfl

/-- Direct-WP form of `cfg_region_wp_switch` (no `P` metavariable), ideal for `mr_step_switch`. -/
theorem cfg_region_wp_switch_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem T))
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback) :
    iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        ▷ cfg_region_wp env H_conc LeakPost TermPost exits th2)) ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  cfg_region_wp_switch env H_conc LeakPost TermPost exits callers fr up blk value cases fallback
    hblk heq hterm _ .rfl

/-- Direct-WP form of `par_cfg_region_wp_stmt` (no `P` metavariable), ideal for `mr_step_stmt`. -/
theorem par_cfg_region_wp_stmt_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmt : Statement)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret stmt) :
    iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalStatementLang env stmt).run
      (fun th1 => iprop(∃ init1 fr1,
        ⌜th1.stack = init1 ++ [fr1] ∧ th1.state = .Enabled⌝ ∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits
          { th1 with stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] })) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  par_cfg_region_wp_stmt env LeakPost TermPost tid exits callers fr up blk stmt hblk hne hstmt _ .rfl

/-- Direct-WP form of `par_cfg_region_wp_switch` (no `P` metavariable), ideal for `mr_step_switch`. -/
theorem par_cfg_region_wp_switch_wp {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T))
    (LeakPost : IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch value cases fallback) :
    iwp_itree (lang_iHandler T (parConcHandler T env LeakPost TermPost tid) LeakPost) NoErrPost
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).evalValueLang env value).run
      (fun ((val, _), th1) => iprop(∃ v th2,
        ⌜val = .Int v ∧ th1.jumpToBlock ((cases.get v).getD fallback) = .ret th2 ∧
          th2.state = .Enabled⌝ ∗
        ▷ par_cfg_region_wp env LeakPost TermPost tid exits th2)) ⊢
      par_cfg_region_wp env LeakPost TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  par_cfg_region_wp_switch env LeakPost TermPost tid exits callers fr up blk value cases fallback
    hblk heq hterm _ .rfl

/-- Apply a WP lemma `ht : P ⊢ iwp_itree H TermPost t Φ` while framing `R` on the right. -/
theorem iwp_itree_apply_frame {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {P : IProp GF} {Φ Ψ : α → IProp GF}
    (R : IProp GF)
    (ht : P ⊢ iwp_itree H TermPost t Φ)
    (hcont : ∀ a, Φ a ∗ R ⊢ Ψ a) :
    iprop(P ∗ R) ⊢ iwp_itree H TermPost t Ψ := by
  iintro ⟨HP, HR⟩
  ihave Ht := ht $$ HP
  ihave Hw := iwp_itree_frame_r H TermPost t Φ R $$ HR Ht
  iapply iwp_itree_mono $$ Hw
  intro a
  exact hcont a

/-- Frame an Iris resource `R` across an `emp`-precondition WP lemma `ht : emp ⊢ iwp_itree H TermPost t Φ`. -/
theorem iwp_itree_apply_frame_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF]
    {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ Ψ : α → IProp GF}
    (R : IProp GF)
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ)
    (hcont : ∀ a, Φ a ∗ R ⊢ Ψ a) :
    R ⊢ iwp_itree H TermPost t Ψ := by
  iintro HR
  iapply (iwp_itree_apply_frame R ht hcont)
  isplitr [HR]; · itrivial
  · iexact HR

/-- Frame an Iris resource `r` across an `iwp_itree` lemma `h : P ⊢ iwp_itree ... Φ`. -/
macro "mr_frame_iwp" r:term "," h:term : tactic =>
  `(tactic| (first
    | iapply (iwp_itree_apply_frame_emp $r $h)
    | iapply (iwp_itree_apply_frame $r $h)))

/-- Bind-and-frame across `iwp_itree_noErr_bind_frame`: runs `t` while framing `r`. -/
macro "mr_bind_frame" r:term : tactic =>
  `(tactic| (iapply (iwp_itree_noErr_bind_frame _ _ _ _ $r)))

/-- Step a single statement in `cfg_region_wp`, `par_cfg_region_wp`, `structured_wp`, or
    `par_structured_wp`, automatically discharging block/statement lookup obligations when
    definitional (`rfl` / `decide`). -/
macro "mr_step_stmt" : tactic =>
  `(tactic| (
    try unfold structured_wp par_structured_wp
    first
      | iapply (cfg_region_wp_stmt_wp _ _ _ _ _ _ _ _ _ _
          (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide))
      | iapply (par_cfg_region_wp_stmt_wp _ _ _ _ _ _ _ _ _ _
          (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide))
      | iapply cfg_region_wp_stmt_wp
      | iapply par_cfg_region_wp_stmt_wp))

/-- Step a `Terminator.Goto` in `cfg_region_wp`, `par_cfg_region_wp`, `structured_wp`, or
    `par_structured_wp`, discharging block/terminator obligations when definitional. -/
macro "mr_step_goto" : tactic =>
  `(tactic| (
    try unfold structured_wp par_structured_wp
    first
      | iapply (cfg_region_wp_goto _ _ _ _ _ _ _ _ _ _
          (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide))
      | iapply (par_cfg_region_wp_goto _ _ _ _ _ _ _ _ _ _
          (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide))
      | iapply cfg_region_wp_goto
      | iapply par_cfg_region_wp_goto))

/-- Step a `Terminator.Switch` in `cfg_region_wp`, `par_cfg_region_wp`, `structured_wp`, or
    `par_structured_wp`, discharging block/terminator obligations when definitional. -/
macro "mr_step_switch" : tactic =>
  `(tactic| (
    try unfold structured_wp par_structured_wp
    first
      | iapply (cfg_region_wp_switch_wp _ _ _ _ _ _ _ _ _ _ _ _
          (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide))
      | iapply (par_cfg_region_wp_switch_wp _ _ _ _ _ _ _ _ _ _ _ _
          (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide))
      | iapply cfg_region_wp_switch_wp
      | iapply par_cfg_region_wp_switch_wp))

/-- Step a `Terminator.Return` (`.BackToCaller`) in `cfg_region_wp` or `par_cfg_region_wp`. -/
macro "mr_step_return" : tactic =>
  `(tactic| (
    try unfold structured_wp par_structured_wp
    first
      | iapply cfg_region_wp_return_backToCaller
      | iapply par_cfg_region_wp_return_backToCaller))

/-- Step an `.Intrinsic .Abort` terminator in `cfg_region_wp` or `par_cfg_region_wp`. -/
macro "mr_step_abort" : tactic =>
  `(tactic| (
    try unfold structured_wp par_structured_wp
    first
      | iapply cfg_region_wp_abort
      | iapply par_cfg_region_wp_abort))

end SteppingMacros

section TwoBlockLoopDemo

private abbrev demoI32Ty : Ty := .Int { signed := .Signed, size := Size.fromBytesConst 4 }
private abbrev demoLocI : LocalName := ⟨⟨0⟩⟩
private abbrev demoBb0 : BbName := ⟨⟨0⟩⟩
private abbrev demoBb1 : BbName := ⟨⟨1⟩⟩
private abbrev demoBbExit : BbName := ⟨⟨2⟩⟩

private def demoLoopFn : Function :=
  { locals := ⟨[(demoLocI, demoI32Ty)]⟩
    args := []
    ret := demoLocI
    calling_convention := .Rust
    blocks := ⟨[
      (demoBb0, {
        statements := []
        terminator := .Switch (.Load (.Local demoLocI)) ⟨[(0, demoBbExit)]⟩ demoBb1
        kind := .Regular
      }),
      (demoBb1, {
        statements := [.Assign (.Local demoLocI) (.Constant (.Int 0) demoI32Ty)]
        terminator := .Goto demoBb0
        kind := .Regular
      })
    ]⟩
    start := demoBb0
    implicit_writes := false }

private theorem demo_place_pts_to_uninit {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, %_, Hraw, _⟩
  iexists bs; iexact Hraw

private theorem demo_two_block_loop_spec
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (env : GlobalEnv (BasicMem X86_64))
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (LeakPost : IProp GF) (TermPost : TerminationInfo → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (ptr : ThinPointer (BasicProvenance Unit))
    (spa : StackPopAction (BasicProvenance Unit)) (extra : Unit)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (hwf : demoI32Ty.Wf X86_64 env.prog)
    (hwide : Target.WidePtrWf X86_64) :
    let p : Place (BasicProvenance Unit) := { ptr := ptr.widen none, aligned := true }
    let mkTh (bb : BbName) : Thread (BasicMem X86_64) :=
      Thread.mk (callers ++ [StackFrame.mk demoLoopFn (SpecMap.mk [(demoLocI, ptr)]) spa bb 0 extra])
        .Enabled up
    let exits (bb : BbName) (th : Thread (BasicMem X86_64)) : IProp GF :=
      iprop(⌜bb = demoBbExit ∧ th = mkTh demoBbExit⌝ ∗
        place_pts X86_64 env p (.own 1) (.Int 0) demoI32Ty)
    place_pts X86_64 env p (.own 1) (.Int 1) demoI32Ty ⊢
      cfg_region_wp env H_conc LeakPost TermPost exits (mkTh demoBb0) := by
  intro p mkTh exits
  let Inv (th : Thread (BasicMem X86_64)) : IProp GF :=
    iprop(∃ (n : Int) (bb : BbName), ⌜th = mkTh bb ∧ (n = 0 ∨ n = 1)⌝ ∗
      place_pts X86_64 env p (.own 1) (.Int n) demoI32Ty)
  iintro Hpts
  iapply (cfg_region_wp_loop env H_conc LeakPost TermPost demoBb0 Inv exits)
  · imodintro
    iintro %th %hcur ⟨%n, %bb, %⟨hth, hn⟩, Hpts⟩ Hih
    subst hth
    have hbb : bb = demoBb0 := Option.some.inj ((Thread.curBlock?_append_singleton _ _ _ _).symm.trans hcur)
    subst hbb
    dsimp only [mkTh]
    mr_step_switch
    ihave Hld := iwp_evalValue_load_local_noSafePtrs H_conc NoErrPost (mkTh demoBb0) env
      (StackFrame.mk demoLoopFn (SpecMap.mk [(demoLocI, ptr)]) spa demoBb0 0 extra)
      demoLocI demoI32Ty ptr (.own 1) (.Int n)
      (Thread.curFrame_append_singleton _ _ _ _) rfl rfl hwf (by unfold Ty.hasNoSafePtrs; rfl) $$ Hpts
    ihave Hw := iwp_itree_frame_r (lang_iHandler X86_64 H_conc LeakPost) NoErrPost _ _ _ $$ Hih Hld
    iapply iwp_itree_mono $$ Hw
    intro ((val, _), th1)
    iintro ⟨⟨%hres, Hpts'⟩, Hih⟩
    rcases Prod.mk.inj hres with ⟨hval, rfl⟩
    rcases Prod.mk.inj hval with ⟨rfl, _⟩
    rcases hn with rfl | rfl
    · iexists 0, (mkTh demoBbExit)
      isplitr [Hpts']; · ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton _ _ _ _ _, rfl⟩
      imodintro
      iapply (cfg_region_wp_exit env H_conc LeakPost TermPost exits demoBbExit (mkTh demoBbExit))
      isplitr [Hpts']; · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
      isplitr [Hpts']; · ipureintro; exact ⟨rfl, rfl⟩
      iexact Hpts'
    · iexists 1, (mkTh demoBb1)
      isplitr [Hpts' Hih]; · ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton _ _ _ _ _, rfl⟩
      imodintro
      dsimp only [mkTh]
      mr_step_stmt
      iapply (iwp_evalStatement_assign H_conc NoErrPost (mkTh demoBb1) env _ _ _ _ .rfl)
      mr_frame_iwp iprop(place_pts X86_64 env p (.own 1) (.Int 1) demoI32Ty ∗
          (∀ th', ⌜th'.curBlock? = some demoBb0⌝ -∗ Inv th' -∗
            cfg_region_wp env H_conc LeakPost TermPost exits th')),
        (iwp_evalPlace_local H_conc NoErrPost (mkTh demoBb1) env demoLocI
          (StackFrame.mk demoLoopFn (SpecMap.mk [(demoLocI, ptr)]) spa demoBb1 0 extra)
          demoI32Ty ptr (Thread.curFrame_append_singleton _ _ _ _) rfl rfl)
      · intro ((p', ty'), th2)
        iintro ⟨%hp', Hpts'', Hih⟩
        rcases Prod.mk.inj hp' with ⟨hpt, rfl⟩
        rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
        mr_frame_iwp iprop(place_pts X86_64 env p (.own 1) (.Int 1) demoI32Ty ∗
            (∀ th', ⌜th'.curBlock? = some demoBb0⌝ -∗ Inv th' -∗
              cfg_region_wp env H_conc LeakPost TermPost exits th')),
          (iwp_evalValue_constant_int H_conc NoErrPost (mkTh demoBb1) env 0 demoI32Ty)
        · intro ((v', ty''), th3)
          iintro ⟨%hv', Hpts'', Hih⟩
          rcases Prod.mk.inj hv' with ⟨hvt, rfl⟩
          rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
          isplitr [Hpts'' Hih]; · ipureintro; exact ⟨rfl, hwide, hwf⟩
          ihave Hun := demo_place_pts_to_uninit env p (.own 1) (.Int 1) demoI32Ty $$ Hpts''
          isplitl [Hun]; · iexact Hun
          isplitr [Hih]
          · unfold val_valid; ipureintro; decide
          · iintro Hpts0
            iexists callers, StackFrame.mk demoLoopFn (SpecMap.mk [(demoLocI, ptr)]) spa demoBb1 0 extra
            isplitr [Hpts0 Hih]; · ipureintro; exact ⟨rfl, rfl⟩
            imodintro
            mr_step_goto
            imodintro
            iapply Hih $$ [] [Hpts0]
            · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
            · iexists 0, demoBb0
              isplitr [Hpts0]; · ipureintro; exact ⟨rfl, Or.inl rfl⟩
              iexact Hpts0
        · isplitl [Hpts'']; · iexact Hpts''
          · iexact Hih
      · isplitl [Hpts']; · iexact Hpts'
        · iexact Hih
  · ipureintro; exact Thread.curBlock?_append_singleton _ _ _ _
  · iexists 1, demoBb0
    isplitr [Hpts]; · ipureintro; exact ⟨rfl, Or.inr rfl⟩
    iexact Hpts

end TwoBlockLoopDemo

end MiniRust.Iris

