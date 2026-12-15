/-
  Wave-3C `M60` Companion: Control-Flow Interfaces, `LAstWPHdr` Loop Rules, & `wpWith` Helpers
  (`Proofs.Aeneas.IrisWP.StmtSoundControlCore`).

  Provides:
  1. `CharonSimInvCtrl` (bundling strict No-UB `⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝`,
     `CharonStateInterp`, and `NaPool ci.γt (↑unsyncN)`), 4-conjunct bridge, `charonCtrlAstPost`,
     `CharonRetHandler`, `CharonStmtsExits`, `CharonStmtExits`, and `ControlLeafHyps`.
  2. `charonCtrlAstPost_weaken`, `charonStmtsExits_weaken`, and `charonStmtExits_weaken`.
  3. `LAstWPHdr` and structured loop/assert/panic/break/continue `▷ LUpd1` WP rules
     (`last_loop_loeb_hdr`, `last_loop_div_loeb_hdr`, `last_loop_once_lupd`,
     `last_assert_may_abort_lupd`, `last_panic_lupd`, `last_unwind*_lupd`,
     `last_break_later_lupd`, `last_continue_later_lupd`).
  4. `wpWith` sequencing, `.tau`-loop unfolding, switch join, and loop-body exit combinators.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.LLBC.AstWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `charonCtrlAstPost`, `CharonSimInvCtrl`, 4-Conjunct Bridge, & Leaf Contracts -/

section ControlInterfaces

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Combined Wave-3B/3C simulation invariant bundling strict No-UB
    (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝`), `CharonStateInterp`, and `NaPool ci.γt (↑unsyncN)`. -/
noncomputable def CharonSimInvCtrl
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : IProp GF :=
  iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
    NaPool ci.γt (↑unsyncN))

/-- Extract the pure strict-No-UB obligation from `CharonSimInvCtrl` while retaining it. -/
theorem charonSimInvCtrl_noUb
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec := by
  unfold CharonSimInvCtrl
  iintro ⟨%hNoUb, Hcsi, Hpool⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hNoUb
  iframe Hcsi Hpool

/-- Direct 4-conjunct bridge connecting `StmtSoundBasic.CharonSimInv`
    (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝ ∗ CharonStateInterp ∗ NaPool ∗ pinInv`)
    1-to-1 with `CharonSimInvCtrl` + framed `pinInv`. -/
theorem charonSimInvCtrl_bridge_4conj
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
      NaPool ci.γt (↑unsyncN) ∗
      pinInv) ⊣⊢@{IProp GF}
    iprop(CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
      pinInv) := by
  unfold CharonSimInvCtrl
  isplit
  · iintro ⟨%hNoUb, Hcsi, Hpool, Hpin⟩
    isplitl [Hcsi Hpool]
    · isplitr; · ipureintro; exact hNoUb
      iframe Hcsi Hpool
    · iexact Hpin
  · iintro ⟨⟨%hNoUb, Hcsi, Hpool⟩, Hpin⟩
    isplitr; · ipureintro; exact hNoUb
    iframe Hcsi Hpool Hpin

/-- Transport `CharonSimInvCtrl` across `Thread.SameRuntime` (which preserves `fr.locals`). -/
theorem charonSimInvCtrl_sameRuntime
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {fr : StackFrame (BasicMem T)} {th' : Thread (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      th') :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec ⊢@{IProp GF}
      ∃ fr' : StackFrame (BasicMem T),
        ⌜th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                 state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInvCtrl sc ci TermPost fr' Ω env_exec := by
  rcases hsame with ⟨callers', fr₁, fr', up', h1, h2, hfunc, hloc, _, _⟩
  injection h1 with hstk1 _ hu1
  have happ : callers' = ci.callers ++ [ci.caller_fr] ∧ [fr₁] = [fr] :=
    List.append_inj' hstk1.symm rfl
  rcases happ with ⟨hcall_eq, hfr⟩
  subst hcall_eq
  injection hfr with hfr_eq
  cases hfr_eq
  subst hu1
  unfold CharonSimInvCtrl
  iintro ⟨%hNoUb, Hcsi, Hpool⟩
  iexists fr'
  isplitr; · ipureintro; exact h2
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hcsi]
  · iapply (CharonStateInterp_frame sc ci.γt ci.γf (fr := fr) (fr' := fr') Ω env_exec
      (fun _ => by unfold FramePreservesLocal; rw [hfunc, hloc]; exact ⟨rfl, rfl⟩))
    iexact Hcsi
  · iexact Hpool

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ctrl_wpWith_pure_fupd
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {R : Type} (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (pure r) Φ ⊢@{IProp GF} |={⊤}=> Φ r := by
  rw [wpWith_pure]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ctrl_wpWith_panic_fupd
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {R : Type} (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost Aeneas.ITree.panic Φ ⊢@{IProp GF} |={⊤}=> TermPost .Abort := by
  rw [wpWith_panic]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Strict-UB elimination under `hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝`. -/
theorem wpWith_ub_exfalso_ctrl
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Φ ⊢@{IProp GF} |={⊤}=> ⌜False⌝ := by
  rw [wpWith_ub]
  iintro >Hub
  ihave %hf := hNoUb msg $$ Hub
  exact False.elim hf

/-- Canonical `LAstPost T GF` routing `SymPost` outcomes (`cont_normal`, `brk d`, `cont_loop d`,
    `ret`) into `CharonSimInvCtrl` + `Φ_ex` (`AstThreadAtEntry` for loops/jumps, `specMapSorted`
    at `ret`). -/
@[reducible] noncomputable def charonCtrlAstPost
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (post : SymPost) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) : LAstPost T GF where
  normal th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get .cont_normal = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' ∗
      Φ_ex (.normal env'))
  ret th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get .ret = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' ∗
      Φ_ex (.ret env'))
  abort _ := TermPost .Abort
  brk d th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get (.brk d) = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        AstThreadAtEntry ctx ci th' ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' ∗
      Φ_ex (.brk d env'))
  cont d th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get (.cont_loop d) = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        AstThreadAtEntry ctx ci th' ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' ∗
      Φ_ex (.contLoop d env'))

/-- Predicate classifying stepping basic statements delegated to `M59` (`StmtSoundBasic`).
    Zero-step parameter/return storage skips (`loc ≤ argCount`) are handled directly in `M60`. -/
def isBasicCharonStmt (argCount : Nat) : MiniRust.LLBC.Statement → Prop
  | .Assign .. | .SetDiscriminant .. | .PlaceMention .. => True
  | .StorageLive loc | .StorageDead loc => loc > argCount
  | _ => False

/-- Computable classifier for 0-step structured LLBC statements (`Nop` and preallocated
    parameter/return `StorageLive`/`StorageDead` skips). -/
def isZeroStepStmt (argCount : Nat) : MiniRust.LLBC.Statement → Bool
  | .Nop => true
  | .StorageLive loc | .StorageDead loc => Bool.or (loc == 0) (decide (loc ≤ argCount))
  | _ => false

/-- Computable classifier for `.Return`. -/
def isReturnCharonStmt : MiniRust.LLBC.Statement → Bool
  | .Return => true
  | _ => false

/-- Computable check recognizing statement lists whose head executes 0 CFG steps before `.Return`. -/
def stmtsNoStepReturn (argCount : Nat) : List MiniRust.LLBC.Statement → Bool
  | [] => false
  | s :: ss =>
    isReturnCharonStmt s || (isZeroStepStmt argCount s && stmtsNoStepReturn argCount ss)

/-- CPS return continuation consumed directly by `SymEval.return` (`last_return_general` /
    `stmtSound_return`), universally quantified over `laPost_r` so early `return`s inside
    switches and loops (`LAstPost.switchBranch`, `astLoopPost`, `LAstPost.empty`) compose
    without requiring `AstExitsMatch.ret`. -/
@[reducible] noncomputable def CharonRetHandler
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (post : SymPost) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) : IProp GF :=
  iprop(∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
      (st_ret : AstState T ctx ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
      (Ω_end : SymState) (laPost_r : LAstPost T GF),
    ⌜post.get .ret = some Ω_end ∧
      st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
      fr_end.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
    CharonSimInvCtrl sc ci TermPost fr_end Ω_end env_end -∗
    Φ_ex (.ret env_end) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret)

/-- 4-way additive (`∧`) exit handler bundle for a statement list (`normal`, `ret`, `brk`, `cont`):
    at runtime at most one exit is taken, allowing a single spatial exit resource (such as
    `caller_ret_ptr ↦ _` and `pinInv`, or a loop back-edge `Hback`) to be shared additively across
    all four exit arms and threaded spatially through `InvLoop`. -/
@[reducible] noncomputable def CharonStmtsExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (post : SymPost) (laPost : LAstPost T GF)
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) : IProp GF :=
  iprop((∀ th', (charonCtrlAstPost sc ctx ci TermPost post Φ_ex).normal th' -∗ laPost.normal th') ∧
    CharonRetHandler sc ctx ci TermPost post Φ_ex ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_ex).brk d th' -∗ laPost.brk d th') ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_ex).cont d th' -∗ laPost.cont d th'))

/-- 4-way additive (`∧`) exit handler bundle for a single statement (`Hk` normal continuation into
    `rest`, plus `ret`, `brk`, `cont`). -/
@[reducible] noncomputable def CharonStmtExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (rest : List MiniRust.LLBC.Statement)
    (post : SymPost) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF) : IProp GF :=
  iprop((∀ th' (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
      (charonCtrlAstPost sc ctx ci TermPost post Φ_s).normal th' -∗
      LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest) ∧
    CharonRetHandler sc ctx ci TermPost post Φ_s ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_s).brk d th' -∗ laPost.brk d th') ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_s).cont d th' -∗ laPost.cont d th'))

/-- `SymEval` inductive hypothesis bundle covering `ReorgWithEnv`, `StateRelWithEnv`, stepping
    basic statements (`M59`), drop statements & 2-statement `shallowBoxDrop` (`M61`), calls (`M62`/`M63`),
    and `ExpandSymEnum` (`M56`) + switch scrutinee evaluation (`M57`).
    Each stepping statement leaf consumes one `▷ LUpd1` across MiniRust's first CFG step. -/
structure ControlLeafHyps
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx) : Type 2 where
  reorg_sound :
    ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Φ : SymExecEnv sc.ctx → IProp GF),
      ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env')

  stateRel_sound :
    ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Φ : SymExecEnv sc.ctx → IProp GF),
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env')

  basic_stmt_sound :
    ∀ {Ω : SymState} {s : MiniRust.LLBC.Statement} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (s :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      isBasicCharonStmt ctx.sb.argCount s →
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω (.stmt s) post it_s →
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (s :: rest) laPost st

  drop_stmt_sound :
    ∀ {Ω : SymState} {pl : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
      {kind : DropKind} {uw : MiniRust.LLBC.Block} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (.Drop pl fnPtr kind uw :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s →
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (.Drop pl fnPtr kind uw :: rest) laPost st

  /-- 2-statement shallow `Box::drop` prefix contract matching `StmtSoundDropHyp.shallowBoxDrop_sound`. -/
  shallowBoxDrop_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Place} {c : MiniRust.LLBC.Call} {uw : MiniRust.LLBC.Block}
      {rest : List MiniRust.LLBC.Statement} {laPost : LAstPost T GF}
      (st : AstState T ctx ci (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest))
      {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
      {it_b it_tmp it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal},
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      isShallowBoxDropCall krate c.func = true →
      c.args = [.Move tmpPl] →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω bPl sp_b Ω_b it_b →
      PlaceBoundsOk Ω_b sp_b → ResolvePlace Ω_b sp_b h_b →
      noAliasedBoxDerefPtr Ω_b sp_b = true → h_b.insideLoanShr = false →
      placeSymTy? krate sc.ctx.aliasFuel bPl = some (.box innerTy) →
      h_b.read? Ω_b = some (.box (.bot innerTy)) →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp →
      PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc) → ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp →
      noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true → h_tmp.insideLoanShr = false →
      (∃ ρ, placeSymTy? krate sc.ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut)) →
      h_tmp.read? Ω_tmp = some v_tmp_old → v_tmp_old.hasNoLoansOrBorrows = true →
      h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁ →
      h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂ →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ destPl sp_dest Ω_destPre it_dest →
      PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest h_dest →
      noAliasedBoxDerefPtr Ω_destPre sp_dest = true → h_dest.insideLoanShr = false →
      placeSymTy? krate sc.ctx.aliasFuel destPl = some .unit →
      h_dest.read? Ω_destPre = some v_dest_old → v_dest_old.hasNoLoansOrBorrows = true →
      h_dest.write? Ω_destPre (.tuple []) = some Ω₃ →
      ∀ (Φ : SymExecEnv sc.ctx → IProp GF),
        ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
            (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Φ env₃ -∗
              CharonSimInvCtrl sc ci TermPost fr' Ω₃ env₃ -∗
              LAstWP ctx ci TermPost ci.entryMask rest laPost st')) -∗
        LAstWP ctx ci TermPost ci.entryMask
          (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest) laPost st

  call_stmt_sound :
    ∀ {Ω : SymState} {c : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place}
      {uw : MiniRust.LLBC.Block} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (.Call c dest uw :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω (.stmt (.Call c dest uw)) post it_s →
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (.Call c dest uw :: rest) laPost st

  evalBool_scrut_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (op : MiniRust.LLBC.Operand) (v_s : SymVal)
        (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)))
        (mOp : PolyValueExpr) (mmOp : ValueExpr),
        EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar .Bool) Ω₁ it_s →
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op mOp →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
          (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
          (∀ env₁ a_b,
            ⌜v_s = .bool (cast sc.ctx.carrier_bool a_b) ∨ (∃ σ, v_s = .sym σ (.scalar .Bool))⌝ -∗
            Ψ (env₁, a_b) -∗
            CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ -∗
            Φ (.Bool (cast sc.ctx.carrier_bool a_b)) .Bool) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmOp Φ

  evalIntOrChar_scrut_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (op : MiniRust.LLBC.Operand) (v_s : SymVal) (ity : IntegerTy)
        (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))))
        (mScrut : PolyValueExpr) (mmScrut : ValueExpr),
        EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar (.Integer ity)) Ω₁ it_s →
        SwitchScrutLowers ctx.krate ctx.ptrSize pc.bundle op mScrut →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mScrut mmScrut →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
          (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))) → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
          (∀ env₁ a_i sv n,
            ⌜carrierToScalarVal? sc.ctx (.Integer ity) a_i = some sv ∧
              sv.intVal? = some n⌝ -∗
            Ψ (env₁, a_i) -∗
            CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ -∗
            ∀ ty_m, Φ (.Int n) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmScrut Φ

  evalEnumDiscr_concrete_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Place) (sp : SymPlace) (t : SymReadTarget)
        (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) (adtTy : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp →
        ResolvePlaceRead Ω₁ sp t →
        ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ -∗ ∀ ty_m, Φ (.Int disc) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ

  expandSymEnum_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Place) (sp : SymPlace) (h_scrut : SymHole)
        (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy)
        (cs : List Int) (trs : List SymTraitRef)
        (enumBranches : List ExpandEnumBranch)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_scrut →
        (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
          h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) →
        ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁ a_enum vid d p_ft
             (br : ExpandEnumBranch) (Γ_br : SymValEnv sc.ctx),
            ⌜env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
              sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, p_ft) ∧
              enumBranches.find? (fun b => b.disc == d) = some br ∧
              br ∈ enumBranches ∧ br.disc = d ∧
              (∀ br' ∈ enumBranches, br'.disc = d → br' = br) ∧
              bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx p_ft.1 p_ft.2)
                (match h_scrut.read? Ω₁ with
                 | some (.symB _ _) =>
                   prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) p_ft.1 p_ft.2 br.fields env₁
                 | _ => env₁).vals = some Γ_br⌝ -∗
            Ψ env₁ -∗
            CharonSimInvCtrl sc ci TermPost fr br.state
              ((match h_scrut.read? Ω₁ with
                | some (.symB _ _) =>
                  prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) p_ft.1 p_ft.2 br.fields env₁
                | _ => env₁).withVals (fun _ => Γ_br)) -∗
            ∀ ty_m, Φ (.Int d) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ

  symState_fr_ret0 :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx),
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec ⊢@{IProp GF}
        ∃ ret_ptr : ThinPointer (BasicProvenance Unit),
          ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr ∧
            fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ ∗
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec

end ControlInterfaces

/-! ## Section 2: `charonCtrlAstPost` Weakening & `LAstWPHdr` Structured Loop/Control Rules -/

section ControlCoreHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Weakening `charonCtrlAstPost` along `SymPostRefines` + `stateRel_sound` (`SymEval.postWeaken`). -/
theorem charonCtrlAstPost_weaken
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (relSound : ∀ {Ω Ω' : SymState}
        {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env'))
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hweak : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    let Φ_inner : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun ex =>
      match ex with
      | .normal env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .cont_normal env'; pure (.normal e'')) Φ_ex
      | .brk d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.brk d) env'; pure (.brk d e'')) Φ_ex
      | .contLoop d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.cont_loop d) env'; pure (.contLoop d e'')) Φ_ex
      | .ret env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .ret env'; pure (.ret e'')) Φ_ex
    (∀ th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner).normal th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex).normal th')) ∧
    (∀ th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner).ret th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex).ret th')) ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner).brk d th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex).brk d th')) ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner).cont d th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex).cont d th')) := by
  intro Φ_inner
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro th'
    unfold LUpd1 LUpd
    iintro ⟨%Ω₁, %fr', %env', %⟨hp1, hth', hfn', hsort'⟩, Hsim1, Hwp1⟩ Hframe Hpool
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak .cont_normal Ω₁ hp1
    ihave Hwp_b := wpWith_bind_inv (xf .cont_normal env') (fun e'' => pure (.normal e'')) Φ_ex $$ Hwp1
    ihave Hupd0 := relSound fr' env' _ hrel $$ Hsim1 Hwp_b
    irevert Hupd0; unfold LUpd1 LUpd; iintro Hupd0
    ihave Hupd := Hupd0 $$ Hframe Hpool
    imod Hupd with ⟨Hframe', Hpool', %env'', Hpure, Hsim2⟩
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env'') Φ_ex $$ Hpure
    imod Hpure'
    imodintro
    iframe Hframe' Hpool'
    iexists Ω₂, fr', env''
    isplitr; · ipureintro; exact ⟨hp2, hth', hfn', hsort'⟩
    iframe Hsim2 Hpure'
  · intro th'
    unfold LUpd1 LUpd
    iintro ⟨%Ω₁, %fr', %env', %⟨hp1, hth', hfn', hsort'⟩, Hsim1, Hwp1⟩ Hframe Hpool
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak .ret Ω₁ hp1
    ihave Hwp_b := wpWith_bind_inv (xf .ret env') (fun e'' => pure (.ret e'')) Φ_ex $$ Hwp1
    ihave Hupd0 := relSound fr' env' _ hrel $$ Hsim1 Hwp_b
    irevert Hupd0; unfold LUpd1 LUpd; iintro Hupd0
    ihave Hupd := Hupd0 $$ Hframe Hpool
    imod Hupd with ⟨Hframe', Hpool', %env'', Hpure, Hsim2⟩
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.ret env'') Φ_ex $$ Hpure
    imod Hpure'
    imodintro
    iframe Hframe' Hpool'
    iexists Ω₂, fr', env''
    isplitr; · ipureintro; exact ⟨hp2, hth', hfn', hsort'⟩
    iframe Hsim2 Hpure'
  · intro d th'
    unfold LUpd1 LUpd
    iintro ⟨%Ω₁, %fr', %env', %⟨hp1, hth', hat', hfn', hsort'⟩, Hsim1, Hwp1⟩ Hframe Hpool
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak (.brk d) Ω₁ hp1
    ihave Hwp_b := wpWith_bind_inv (xf (.brk d) env') (fun e'' => pure (.brk d e'')) Φ_ex $$ Hwp1
    ihave Hupd0 := relSound fr' env' _ hrel $$ Hsim1 Hwp_b
    irevert Hupd0; unfold LUpd1 LUpd; iintro Hupd0
    ihave Hupd := Hupd0 $$ Hframe Hpool
    imod Hupd with ⟨Hframe', Hpool', %env'', Hpure, Hsim2⟩
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.brk d env'') Φ_ex $$ Hpure
    imod Hpure'
    imodintro
    iframe Hframe' Hpool'
    iexists Ω₂, fr', env''
    isplitr; · ipureintro; exact ⟨hp2, hth', hat', hfn', hsort'⟩
    iframe Hsim2 Hpure'
  · intro d th'
    unfold LUpd1 LUpd
    iintro ⟨%Ω₁, %fr', %env', %⟨hp1, hth', hat', hfn', hsort'⟩, Hsim1, Hwp1⟩ Hframe Hpool
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak (.cont_loop d) Ω₁ hp1
    ihave Hwp_b := wpWith_bind_inv (xf (.cont_loop d) env') (fun e'' => pure (.contLoop d e'')) Φ_ex $$ Hwp1
    ihave Hupd0 := relSound fr' env' _ hrel $$ Hsim1 Hwp_b
    irevert Hupd0; unfold LUpd1 LUpd; iintro Hupd0
    ihave Hupd := Hupd0 $$ Hframe Hpool
    imod Hupd with ⟨Hframe', Hpool', %env'', Hpure, Hsim2⟩
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.contLoop d env'') Φ_ex $$ Hpure
    imod Hpure'
    imodintro
    iframe Hframe' Hpool'
    iexists Ω₂, fr', env''
    isplitr; · ipureintro; exact ⟨hp2, hth', hat', hfn', hsort'⟩
    iframe Hsim2 Hpure'

/-- Loop-header `LAstWP` specialization (`tail = []`, `pos.allowEmpty = false`), allowing a
    0-step body (`[]` or 0-step skips) to discharge `▷ LUpd1` across `nilGoto headerBb` while
    any ≥1-step body strips `▷ LUpd1` on its first CFG step (`LAstWP_to_LAstWPHdr`). -/
noncomputable def LAstWPHdr {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (F : CoPset)
    (stmts : List MiniRust.LLBC.Statement) (post : LAstPost T GF)
    (st : AstState T ctx ci stmts) : IProp GF :=
  iprop(∀ (Rf : IProp GF)
    (pos : AstPos T ctx ci st.th (stmts ++ []))
    (outerExits : BbName → Thread (BasicMem T) → IProp GF),
    ⌜pos.allowEmpty = false⌝ -∗
    Rf -∗
    □ AstExitsMatch pos.exits (post.frameL Rf) outerExits -∗
    (∀ th' (pos' : AstPos T ctx ci th' []),
      ⌜pos'.exits = pos.exits ∧
        pos'.inCleanup = pos.inCleanup ∧
        pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧
        pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗
      ((⌜pos'.allowEmpty = false⌝ ∗ ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F (post.normal th')) ∨
        post.normal th') -∗
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits st.th)

theorem LAstWP_to_LAstWPHdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LAstWP ctx ci TermPost F stmts post st ⊢@{IProp GF}
      LAstWPHdr ctx ci TermPost F stmts post st := by
  unfold LAstWPHdr LAstWP
  iintro Hwp %Rf %pos %outerExits _ HRf #Hexits Htail
  let emptyTail : List MiniRust.LLBC.Statement := []
  iapply Hwp $$ %Rf %emptyTail %pos %outerExits HRf Hexits
  iintro %th' %pos' %hp HRf' Hn
  iapply Htail $$ %th' %pos' %hp HRf'
  iright; iexact Hn

theorem last_nil_hdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {post : LAstPost T GF} {st : AstState T ctx ci []} :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F (post.normal st.th) ⊢@{IProp GF}
      LAstWPHdr ctx ci TermPost F [] post st := by
  unfold LAstWPHdr
  iintro Hupd %Rf %pos %outerExits %hallow HRf _ Htail
  iapply Htail $$ %st.th %pos [] HRf
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · ileft
    isplitr; · ipureintro; exact hallow
    iexact Hupd

theorem last_lupd_post_hdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    LAstWPHdr ctx ci TermPost F stmts (post.lupd ctx ci F) st ⊢@{IProp GF}
      LAstWPHdr ctx ci TermPost F stmts post st := by
  unfold LAstWPHdr
  iintro Hwp %Rf %pos %outerExits %hallow HRf #Hexits Htail
  iapply (LCfgWP_lupd_exits ctx.κ ci.γt ci.γf TermPost ci.tid)
  iapply Hwp $$ %Rf %pos %(fun bb th => LUpd1 ctx.κ ci.γt ci.γf ⊤ F (outerExits bb th))
    %hallow HRf [] [Htail]
  · imodintro
    unfold AstExitsMatch
    dsimp only [LAstPost.frameL, LAstPost.lupd, LAstPost.map]
    icases Hexits with ⟨Hr, Ha, Hb, Hc⟩
    isplitl []
    · iintro %rb %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'; iapply Hr $$ [] [HR H1']; · ipureintro; exact hp
      iframe HR H1'
    isplitl []
    · iintro %ab %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'; iapply Ha $$ [] [HR H1']; · ipureintro; exact hp
      iframe HR H1'
    isplitl []
    · iintro %d %bb %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'; iapply Hb $$ [] [HR H1']; · ipureintro; exact hp
      iframe HR H1'
    · iintro %d %cb %th' %hp ⟨HR, H1⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [HR] H1
      iintro H1'; iapply Hc $$ [] [HR H1']; · ipureintro; exact hp
      iframe HR H1'
  · dsimp only [LAstPost.lupd, LAstPost.map]
    iintro %th' %pos' %hp HRf' Hdisj
    icases Hdisj with (⟨%ha', Hlu⟩ | Hn)
    · iapply (LCfgWP_wand ctx.κ ci.γt ci.γf TermPost ci.tid) $$ [] [Htail HRf' Hlu]
      · iintro %bb %th'' _ H; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ F); iexact H
      · iapply Htail $$ %th' %pos' %hp HRf'
        ileft
        isplitr; · ipureintro; exact ha'
        inext
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
        iintro Hn'; iexact Hn'
    · iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hn
      iintro Hn'
      iapply (LCfgWP_wand ctx.κ ci.γt ci.γf TermPost ci.tid) $$ [] [Htail HRf' Hn']
      · iintro %bb %th'' _ H; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ F); iexact H
      · iapply Htail $$ %th' %pos' %hp HRf'
        iright; iexact Hn'

private theorem ctrl_nop_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {rest : List MiniRust.LLBC.Statement}
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
      expectedKind disabledBrks curBb stmtIdx exits (.Nop :: rest)) :
    AstStmtsLower krate ptrSize bundle pf argCount userLocals allowEmpty inCleanup canReturn
      expectedKind disabledBrks curBb stmtIdx exits rest := by
  cases h with
  | nop _ _ _ _ _ _ _ _ _ hr => exact hr

theorem last_zeroStep_skip_hdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s : MiniRust.LLBC.Statement} {rest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci (s :: rest)}
    (hzero : isZeroStepStmt ctx.sb.argCount s = true) :
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      LAstWPHdr ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWPHdr ctx ci TermPost F (s :: rest) post st := by
  unfold LAstWPHdr
  iintro Hrest %Rf %pos %outerExits %hallow HRf #Hexits Htail
  have hlower_rest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) pos.allowEmpty pos.inCleanup pos.canReturn
      pos.expectedKind pos.disabledBrks pos.curBb pos.stmtIdx pos.exits (rest ++ []) := by
    cases s with
    | Nop => exact ctrl_nop_inv pos.hlower
    | StorageLive loc =>
      simp only [isZeroStepStmt] at hzero
      rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨_, hr⟩ | ⟨hns, _⟩
      · simpa using hr
      · rw [hzero] at hns; cases hns
    | StorageDead loc =>
      simp only [isZeroStepStmt] at hzero
      rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨_, hr⟩ | ⟨hns, _⟩
      · simpa using hr
      · rw [hzero] at hns; cases hns
    | _ => simp [isZeroStepStmt] at hzero
  let pos' : AstPos T ctx ci st.th (rest ++ []) := { pos with hlower := hlower_rest }
  let st' : AstState T ctx ci rest := ⟨st.th, ⟨[], ⟨pos'⟩⟩⟩
  ihave Hrest' := Hrest $$ %st' %rfl
  iapply Hrest' $$ %Rf %pos' %outerExits %hallow HRf Hexits Htail

theorem last_later_lupd_false {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci stmts} :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F iprop(⌜False⌝) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F stmts post st := by
  unfold LAstWP LUpd1 LUpd
  iintro Hupd %Rf %tail %pos %outerExits _ #_ _
  iapply (LCfgWP_step ctx.κ ci.γt ci.γf TermPost ci.tid outerExits st.th)
  iintro Hframe Hpool
  inext
  iapply fupd_wpi
  imod Hupd $$ Hframe Hpool with ⟨_, _, %hf⟩
  exact False.elim hf

private theorem ctrl_termInst_goto_eq {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {target : Nat} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env (.Goto target) mt) :
    mt = .Goto { raw := mkName target } := by
  cases ht; rfl

private theorem ctrl_termInst_abort0_eq {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) mt) :
    mt = Terminator.Intrinsic IntrinsicOp.Abort [] (.Local { raw := mkName 0 }) none := by
  cases ht with
  | intrinsic _ _ _ _ _ _ ha hr => cases ha; cases hr; rfl

private theorem ctrl_lplace_localName {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : _root_.MiniRust.Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr) :
    Φ { ptr := ptr.widen none, aligned := true } ty ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig TermPost tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        (.Local loc) Φ := by
  unfold LPlaceWP
  iintro HΦ Hframe Hpool
  have hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr := by
    simp [Thread.curFrame, SpecList.last, Option.unwrapM]; rfl
  ihave Hwp := iwp_evalPlace_local SpawnOblig TermPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env loc fr ty ptr hcur hfty hget
  ihave Hwp' := Hwp $$ []
  · itrivial
  iapply wpi_wand $$ Hwp'
  iintro %res %hres
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool HΦ

private theorem ctrl_lcfg_abort_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts) {fullSs : List PolyStatement}
    (hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind)
    (hdrop : List.drop pos.stmtIdx fullSs = []) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜pos.fr.locals.get { raw := mkName 0 } = some ret_ptr⌝ ∗ TermPost .Abort) ⊢@{IProp GF}
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th := by
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hblk_term : pos.mbb.terminator =
      Terminator.Intrinsic IntrinsicOp.Abort [] (.Local { raw := mkName 0 }) none :=
    ctrl_termInst_abort0_eq hti
  obtain ⟨_, _, _, hret, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
  have hret_zero : ctx.mfn.ret = { raw := mkName 0 } := by rw [ctx.hinst.ret_eq, hret]
  have hfty0 : pos.fr.func.locals.get { raw := mkName 0 } = some ci.callee_ret_ty := by
    rw [pos.hfr_func, ← hret_zero]; exact ci.hret_ty
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iintro Hupd
  iapply (lcfg_abort ctx.κ ci.γt ci.γf TermPost ci.tid (F₁ := F) (F₂ := F) (F₃ := F)
    outerExits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb [] (.Local { raw := mkName 0 }) none
    hblk hlen hblk_term)
  inext
  iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
  iintro ⟨%ret_ptr, %hget0, Hpost⟩
  iapply (ctrl_lplace_localName ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up { raw := mkName 0 } ci.callee_ret_ty ret_ptr _ hfty0 hget0)
  ihave Hnil := LValTypedListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := F)
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up }
    $$ []
  · itrivial
  iapply (LValTypedListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hpost] Hnil
  iintro %_ %_; iexact Hpost

theorem last_panic_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {onUnwind : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Panic call onUnwind :: deadRest)}
    {fr : StackFrame (BasicMem T)} (hfr : st.th.stack.getLast? = some fr) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝ ∗ TermPost .Abort) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Panic call onUnwind :: deadRest) post st := by
  iintro Hupd; unfold LAstWP; iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by have hstk := hfr; rw [pos.hth_eq] at hstk; simp at hstk; exact hstk
  rcases astStmtsLower_panic_inv pos.hlower with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  iapply (ctrl_lcfg_abort_lupd pos hpbb_eq hdrop)
  rw [hfr_eq]; iexact Hupd

theorem last_unwindResume_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.UnwindResume :: deadRest)}
    {fr : StackFrame (BasicMem T)} (hfr : st.th.stack.getLast? = some fr) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝ ∗ TermPost .Abort) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.UnwindResume :: deadRest) post st := by
  iintro Hupd; unfold LAstWP; iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by have hstk := hfr; rw [pos.hth_eq] at hstk; simp at hstk; exact hstk
  rcases astStmtsLower_unwindResume_inv pos.hreg pos.hlower with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  iapply (ctrl_lcfg_abort_lupd pos hpbb_eq hdrop)
  rw [hfr_eq]; iexact Hupd

theorem last_unwindTerminate_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {funId : MiniRust.LLBC.FunDeclId}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.UnwindTerminate funId :: deadRest)}
    {fr : StackFrame (BasicMem T)} (hfr : st.th.stack.getLast? = some fr) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝ ∗ TermPost .Abort) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.UnwindTerminate funId :: deadRest) post st := by
  iintro Hupd; unfold LAstWP; iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by have hstk := hfr; rw [pos.hth_eq] at hstk; simp at hstk; exact hstk
  rcases astStmtsLower_unwindTerminate_inv pos.hlower with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  iapply (ctrl_lcfg_abort_lupd pos hpbb_eq hdrop)
  rw [hfr_eq]; iexact Hupd

theorem last_break_later_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {d : Nat} {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Break d :: deadRest)} :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∀ th', ⌜Thread.SameRuntime st.th th' ∧ AstThreadAtEntry ctx ci th'⌝ -∗ post.brk d th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Break d :: deadRest) post st := by
  iintro Hupd; unfold LAstWP; iintro %Rf %tail %pos %outerExits HRf #HExits _
  rcases astStmtsLower_break_inv pos.hlower with ⟨target, fullSs, _, hbrk_get, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Goto target, kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm : pos.mbb.terminator = .Goto ⟨mkName target⟩ := ctrl_termInst_goto_eq hti
  let th' : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName target⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmp : st.th.jumpToBlock ⟨mkName target⟩ = .ret th' := by
    rw [pos.hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName target⟩
  have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName target⟩ hjmp
  have hat : AstThreadAtEntry ctx ci th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName target⟩ hjmp
  have hcur' : th'.curBlock? = some ⟨mkName target⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName target⟩)
      .Enabled ci.up
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
    pos.mbb ⟨mkName target⟩ hblk hlen hmterm)
  inext
  iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hupd
  iintro Hk
  iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits ⟨mkName target⟩ th')
  isplitr; · ipureintro; exact hcur'
  iunfold AstExitsMatch at HExits
  icases HExits with ⟨_, _, HbrkExits, _⟩
  iapply HbrkExits $$ [] [HRf Hk]
  · ipureintro; exact ⟨hbrk_get, hcur'⟩
  · isplitl [HRf]; · iexact HRf
    iapply Hk; ipureintro; exact ⟨hsame, hat⟩

theorem last_continue_later_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {d : Nat} {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Continue d :: deadRest)} :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∀ th', ⌜Thread.SameRuntime st.th th' ∧ AstThreadAtEntry ctx ci th'⌝ -∗ post.cont d th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Continue d :: deadRest) post st := by
  iintro Hupd
  iapply last_lupd_post
  iapply (last_continue_later (d := d) (post := post.lupd ctx ci F)
    iprop(▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F
      iprop(∀ th', ⌜Thread.SameRuntime st.th th' ∧ AstThreadAtEntry ctx ci th'⌝ -∗ post.cont d th')))
    $$ [Hupd]
  · iintro HP; inext; iintro %th' %hp
    dsimp only [LAstPost.lupd, LAstPost.map, LUpd1]
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] HP
    iintro Hk; iapply Hk $$ %th' %hp
  · iexact Hupd

private theorem ctrl_astExitsMatch_or_right {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (F : CoPset)
    {exits : PolyStructuredExits} {post : LAstPost T GF}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF} :
    AstExitsMatch exits post outerExits ⊢@{IProp GF}
      AstExitsMatch exits post
        (fun bb th' => iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')) := by
  dsimp only [AstExitsMatch]
  iintro ⟨Hret, Habort, Hbrk, Hcont⟩
  isplitl [Hret]
  · iintro %rb %th' %hc Hp; iright; iapply Hret $$ [] Hp; ipureintro; exact hc
  isplitl [Habort]
  · iintro %ab %th' %hc Hp; iright; iapply Habort $$ [] Hp; ipureintro; exact hc
  isplitl [Hbrk]
  · iintro %d %bb %th' %hc Hp; iright; iapply Hbrk $$ [] Hp; ipureintro; exact hc
  · iintro %d %cb %th' %hc Hp; iright; iapply Hcont $$ [] Hp; ipureintro; exact hc

private theorem ctrl_nil_not_allowEmpty_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx nextBb : Nat} {exits : PolyStructuredExits}
    (hnorm : exits.normal = some nextBb)
    (h : AstStmtsLower krate ptrSize bundle pf argCount userLocals false inCleanup canReturn
      expectedKind disabledBrks curBb stmtIdx exits []) :
    ∃ fullSs,
      lookupBlock? pf.blocks curBb =
        some { statements := fullSs, terminator := .Goto nextBb, kind := expectedKind } ∧
      List.drop stmtIdx fullSs = [] := by
  cases h with
  | nilGoto _ _ _ _ _ _ _ _ fullSs _ hpbb2 _ hdrop hn =>
    rw [hnorm] at hn
    cases hn
    exact ⟨fullSs, hpbb2, hdrop⟩
  | nilReturn _ _ _ _ _ _ hn | nilRetGoto _ _ _ _ _ _ _ hn
  | nilResumeUnwind _ _ _ _ _ _ hn | nilAbort _ _ _ _ _ _ _ hn =>
    rw [hnorm] at hn; cases hn

private theorem ctrl_step_normal_exit_hdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {exits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} (pos : AstPos T ctx ci th [])
    {nextBb : Nat} (hnorm : pos.exits.normal = some nextBb)
    {allowEmpty' canReturn' : Bool} {disabledBrks' : List Nat}
    {exits' : PolyStructuredExits} {stmts' : List MiniRust.LLBC.Statement}
    {pbb' : PolyBasicBlock}
    (hpbb' : lookupBlock? ctx.pf.blocks nextBb = some pbb')
    (hret' : exits'.ret = none)
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (fun l => l.index)) allowEmpty' pos.inCleanup canReturn' .Regular
      disabledBrks' nextBb 0 exits' stmts')
    (R Q : IProp GF)
    (hcont : ∀ (th' : Thread (BasicMem T)),
      Thread.SameRuntime th th' →
      AstThreadAtEntry ctx ci th' →
      th'.curBlock? = some ⟨mkName nextBb⟩ →
      R ∗ Q ⊢@{IProp GF} LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F exits th') :
    R ∗ ((⌜pos.allowEmpty = false⌝ ∗ ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F Q) ∨ Q) ⊢@{IProp GF}
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F exits th := by
  iintro ⟨HR, Hdisj⟩
  icases Hdisj with (⟨%hallow_f, Hlu⟩ | HQ)
  · obtain ⟨fullSs, hpbb2, hdrop⟩ :=
      ctrl_nil_not_allowEmpty_inv hnorm (hallow_f ▸ pos.hlower)
    have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Goto nextBb, kind := pos.expectedKind } := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk_get, hstmt_end, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName nextBb⟩ := ctrl_termInst_goto_eq hti
    have hth_eq := pos.hth_eq
    let th' : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp : th.jumpToBlock ⟨mkName nextBb⟩ = .ret th' := by
      conv => lhs; rw [hth_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextBb⟩
    have hsame : Thread.SameRuntime th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName nextBb⟩ hjmp
    have hat' : AstThreadAtEntry ctx ci th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName nextBb⟩ hjmp
    have hcur' : th'.curBlock? = some ⟨mkName nextBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName nextBb⟩)
        .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid exits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
      pos.mbb ⟨mkName nextBb⟩ hblk_get hstmt_end hmterm)
    inext
    iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hlu
    iintro HQ
    iapply (hcont th' hsame hat' hcur')
    iframe HR HQ
  · iapply (astPos_step_normal_exit pos hnorm hpbb' hret' hnorm' hlower' iprop(R ∗ Q))
    · intro th' _ hsame' hat' hcur' _
      exact hcont th' hsame' hat' hcur'
    · iframe HR HQ

private theorem ctrl_lookupBlock?_of_polyBlockStmtAtKind? {pf : PolyFunction} {curBb stmtIdx : Nat}
    {expectedKind : BbKind} {ps : PolyStatement}
    (h : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some ps) :
    ∃ pbb, lookupBlock? pf.blocks curBb = some pbb := by
  unfold polyBlockStmtAtKind? at h
  cases hblk : lookupBlock? pf.blocks curBb with
  | none => simp [hblk] at h
  | some blk => exact ⟨blk, rfl⟩

private theorem ctrl_lookupBlock?_of_not_allowEmpty {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {ss : List MiniRust.LLBC.Statement}
    (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      false inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits ss) :
    ∃ pbb, lookupBlock? pf.blocks curBb = some pbb := by
  induction ss generalizing inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits with
  | nil =>
    cases hlower with
    | _ => exact ⟨_, by assumption⟩
  | cons _ _ ih =>
    cases hlower with
    | nop _ _ _ _ _ _ _ _ _ hr => exact ih hr
    | storageLiveSkip _ _ _ _ _ _ _ _ _ _ _ hr => exact ih hr
    | storageDeadSkip _ _ _ _ _ _ _ _ _ _ _ hr => exact ih hr
    | _ =>
      first
      | exact ⟨_, by assumption⟩
      | exact ctrl_lookupBlock?_of_polyBlockStmtAtKind? (by assumption)

private theorem ctrl_except_bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ctrl_scalarResolved_bind_ty_eq (T' : Type) [Target T'] (ty : _root_.MiniRust.Ty)
    (inh : Bool := true) {f : ResolvedTy → ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T' | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      Pure.pure (f r) : Except String ResolvedTy) = .ok rty)
    (hf : ∀ r, (f r).ty = r.ty := by intro _; rfl) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := ctrl_except_bind_ok hr
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst hret; rw [hf]
  cases hlay : ty.layout? T' with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr0
  | some _ =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0; rfl

private theorem ctrl_valueInst_transmute_int_inv (T' : Type) [Target T'] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (id : PolyTyId) (it : IntType)
    (pOp : PolyValueExpr) (mRes : ValueExpr)
    (hget : bundle.polyTypes[id]? = some (.Int it))
    (hv : ValueInst T' bundle prog tbl env (.UnOp (.Cast (.Transmute id)) pOp) mRes) :
    ∃ mOp, ValueInst T' bundle prog tbl env pOp mOp ∧
      mRes = .UnOp (.Cast (.Transmute (.Int it))) mOp := by
  cases hv with
  | unOp _ _ mOp _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow
    cases hres : resolvePolyTy? T' bundle env id with
    | error _ => simp [hres, Bind.bind, Except.bind] at hlow
    | ok targetTy =>
      rw [hres] at hlow
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
      have hty_eq : targetTy = .Int it := by
        unfold resolvePolyTy? at hres
        cases hrp : MiniRust.Poly.resolvePoly? T' bundle env id with
        | error _ => simp [hrp, Functor.map, Except.map] at hres
        | ok rf =>
          simp only [hrp, Functor.map, Except.map, Except.ok.injEq] at hres
          subst hres
          obtain ⟨hlt, helem⟩ := Array.getElem?_eq_some_iff.mp hget
          have hgp : getPolyTy? bundle id = .ok (.Int it) := by
            simp only [getPolyTy?, hlt, ↓reduceDIte, helem]; rfl
          unfold MiniRust.Poly.resolvePoly? at hrp
          rw [hgp] at hrp; dsimp only [Bind.bind, Except.bind] at hrp
          exact ctrl_scalarResolved_bind_ty_eq T' (.Int it) true hrp
      subst hty_eq
      exact ⟨mOp, hvi, hlow.symm⟩

private theorem ctrl_termInst_switch_inv {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pVal : PolyValueExpr} {pCases : List (Int × Nat)}
    {pFb : Nat} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env (.Switch pVal pCases pFb) mt) :
    ∃ mVal,
      ValueInst T' bundle prog tbl env pVal mVal ∧
      mt = .Switch mVal
        (pCases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
          SpecMap.empty)
        ⟨mkName pFb⟩ := by
  cases ht with
  | switch _ _ _ mVal _ hvi hm => refine ⟨mVal, hvi, ?_⟩; rw [hm]

private theorem ctrl_lval_bool_to_u8 {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (e : ValueExpr) (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    LValWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid E F₁ F₂ self e
      (fun v ty => iprop(∃ b : Bool, ⌜v = .Bool b ∧ ty = .Bool⌝ ∗ Φ (.Int (if b then 1 else 0)) (.Int astU8IntTy))) ⊢@{IProp GF}
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.Cast (.Transmute (.Int astU8IntTy))) e) Φ := by
  have hu8 : (astU8IntTy : IntType) = { signed := .Unsigned, size := Size.fromBytesConst 1 } := rfl
  rw [hu8]
  exact lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig TermPost tid self e Φ _ BI.entails_refl

/-- `Assert` rule accepting `ret_ptr` inside the failure branch (after `▷` and `LValWP_lupd_l`). -/
theorem last_assert_may_abort_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assert data onUnwind :: rest)}
    {fr : StackFrame (BasicMem T)} (hfr : st.th.stack.getLast? = some fr)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mCond : PolyValueExpr) (mmCond : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.cond mCond ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F st.th mmCond
          (fun v ty => iprop(∃ b : Bool,
            ⌜v = .Bool b ∧ ty = .Bool⌝ ∗
            if b = data.expected then
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st'
            else
              if data.onFailureIsUb then iprop(False)
              else ∃ ret_ptr : ThinPointer (BasicProvenance Unit),
                ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝ ∗ ▷ TermPost .Abort))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assert data onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  have hfr_eq : pos.fr = fr := by
    have hstk := hfr; rw [pos.hth_eq] at hstk; simp at hstk; exact hstk
  rcases astStmtsLower_assert_inv pos.hlower with
    ⟨abortBb, nextOut, fullSs, u8Id, mCond, hpbb2, _, hdrop, _, hCondLow, hu8, habort, hrest⟩
  have hpbb_eq : pos.pbb = {
      statements := fullSs,
      terminator := .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond)
        [(if data.expected then 1 else 0, nextOut)] abortBb,
      kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨mVal, hmVal_inst, hmterm⟩ := ctrl_termInst_switch_inv hti
  obtain ⟨mmCond, hmmCond_inst, hmVal_eq⟩ :=
    ctrl_valueInst_transmute_int_inv T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv u8Id astU8IntTy
      mCond mVal hu8 hmVal_inst
  rw [hmVal_eq] at hmterm
  obtain ⟨pbb_next, hpbb_next⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  obtain ⟨mbb_abort, hmbb_abort, hbi_abort⟩ := astFunInst_lookupBlock? ctx.hinst habort
  have hth_eq := pos.hth_eq
  let TailCont : IProp GF := iprop(
    ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
  conv => rhs; rw [hth_eq]
  iapply (lcfg_switch_val ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb
    (.UnOp (.Cast (.Transmute (.Int astU8IntTy))) mmCond)
    (List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
      SpecMap.empty [(if data.expected then 1 else 0, nextOut)])
    ⟨mkName abortBb⟩ hblk hlen hmterm
    iprop(P ∗ Rf ∗ TailCont ∗ □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits))
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    iapply (ctrl_lval_bool_to_u8 ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up }
      mmCond)
    ihave Hval := hstep $$ HP' %mCond %mmCond %⟨hCondLow, hmmCond_inst⟩
    rw [← hth_eq]
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [HRf' Hcont'] Hval
    iintro %v %ty ⟨%b, %⟨hv_eq, hty_eq⟩, Hbranch⟩
    iexists b
    isplitr; · ipureintro; exact ⟨hv_eq, hty_eq⟩
    by_cases hbeq : b = data.expected
    · simp only [hbeq, ↓reduceIte]
      let th' : Thread (BasicMem T) :=
        { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextOut⟩],
          state := .Enabled, unwind_payloads := ci.up }
      have hjmp_st : st.th.jumpToBlock ⟨mkName nextOut⟩ = .ret th' := by
        conv => lhs; rw [hth_eq]
        exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextOut⟩
      have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName nextOut⟩ hjmp_st
      have hcmap : ((List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
          SpecMap.empty [(if data.expected then 1 else 0, nextOut)]).get (if data.expected then 1 else 0)).getD ⟨mkName abortBb⟩ =
          ⟨mkName nextOut⟩ := by
        simp only [List.foldl_cons, List.foldl_nil, LLBC.Poly.specMap_get_insert_self]; rfl
      iexists (if data.expected then 1 else 0), th'
      isplitr
      · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [hcmap]; exact hjmp_st
      · let pos' := astPos_jump_block pos hjmp_st hpbb_next pos.hreg pos.hret_none pos.hnormal_blk hrest
        let st' : AstState T ctx ci rest := ⟨th', ⟨tail, ⟨pos'⟩⟩⟩
        ihave Hwp_rest := Hbranch $$ %st' %hsame
        iapply (last_wp_elim (st := st') (exits0 := pos.exits) (inCleanup0 := pos.inCleanup)
          (canReturn0 := pos.canReturn) (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
          Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf'
        · imodintro; iexact HExits'
        · iexact Hcont'
    · simp only [hbeq, ↓reduceIte]
      by_cases hub : data.onFailureIsUb = true
      · simp only [hub, ↓reduceIte]; iexfalso; iexact Hbranch
      · simp only [hub, Bool.false_eq_true, ↓reduceIte]
        icases Hbranch with ⟨%ret_ptr, %hget0, Hterm_ab⟩
        have hget0' : pos.fr.locals.get { raw := mkName 0 } = some ret_ptr := by rw [hfr_eq]; exact hget0
        have hub_f : data.onFailureIsUb = false := Bool.eq_false_iff.mpr hub
        let th_ab : Thread (BasicMem T) :=
          { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName abortBb⟩],
            state := .Enabled, unwind_payloads := ci.up }
        have hjmp_ab : st.th.jumpToBlock ⟨mkName abortBb⟩ = .ret th_ab := by
          conv => lhs; rw [hth_eq]
          exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName abortBb⟩
        have hne_int : (if data.expected then (1 : Int) else 0) ≠ (if b then 1 else 0) := by
          cases b <;> cases hde : data.expected <;> simp_all
        have hcmap : ((List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
            SpecMap.empty [(if data.expected then 1 else 0, nextOut)]).get (if b then 1 else 0)).getD ⟨mkName abortBb⟩ =
            ⟨mkName abortBb⟩ := by
          simp only [List.foldl_cons, List.foldl_nil]
          rw [LLBC.Poly.specMap_get_insert_ne _ hne_int, LLBC.Poly.specMap_get_empty]; rfl
        iexists (if b then 1 else 0), th_ab
        isplitr
        · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [hcmap]; exact hjmp_ab
        · rw [hub_f] at hbi_abort
          have hstd_ab : BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
              { statements := [],
                terminator := PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none,
                kind := pos.expectedKind } mbb_abort := by
            cases hbi_abort with
            | standard _ hstd => exact hstd
            | dropNoop _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
            | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
          have hmbb_stmts : mbb_abort.statements = [] := stmtListInst_elim_nil rfl hstd_ab.stmts_ok
          have hblk_ab : (pos.fr.jumpToBlock ⟨mkName abortBb⟩).func.blocks.get
              (pos.fr.jumpToBlock ⟨mkName abortBb⟩).next_block = some mbb_abort := by
            simp only [StackFrame.jumpToBlock, pos.hfr_func]; exact hmbb_abort
          have hlen_ab : ((pos.fr.jumpToBlock ⟨mkName abortBb⟩).next_stmt == mbb_abort.statements.len) = true := by
            simp [StackFrame.jumpToBlock, hmbb_stmts, SpecList.len]
          have hblk_term_ab : mbb_abort.terminator =
              Terminator.Intrinsic IntrinsicOp.Abort [] (.Local { raw := mkName 0 }) none :=
            ctrl_termInst_abort0_eq hstd_ab.term_ok
          obtain ⟨_, _, _, hret, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
          have hret_zero : ctx.mfn.ret = { raw := mkName 0 } := by rw [ctx.hinst.ret_eq, hret]
          have hfty0 : (pos.fr.jumpToBlock ⟨mkName abortBb⟩).func.locals.get { raw := mkName 0 } =
              some ci.callee_ret_ty := by
            simp only [StackFrame.jumpToBlock, pos.hfr_func, ← hret_zero]; exact ci.hret_ty
          iapply (lcfg_abort ctx.κ ci.γt ci.γf TermPost ci.tid (F₁ := F) (F₂ := F) (F₃ := F)
            outerExits (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName abortBb⟩) ci.up
            mbb_abort [] (.Local { raw := mkName 0 }) none hblk_ab hlen_ab hblk_term_ab)
          inext
          iapply (ctrl_lplace_localName ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid
            (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName abortBb⟩) ci.up
            { raw := mkName 0 } ci.callee_ret_ty ret_ptr _ hfty0 hget0')
          ihave Hnil := LValTypedListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := F)
            { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName abortBb⟩],
              state := .Enabled, unwind_payloads := ci.up } $$ []
          · itrivial
          iapply (LValTypedListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hterm_ab] Hnil
          iintro %_ %_; iexact Hterm_ab
  · inext
    isplitl [HP]; · iexact HP
    isplitl [HRf]; · iexact HRf
    isplitl [Hcont]; · iexact Hcont
    imodintro; iexact HExits

/-- Shared CFG-loop core for `last_loop_div_loeb_hdr` across `loopStmtCont` and `loopStmtDiv`. -/
private theorem ctrl_loop_div_branch {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block} {stmts0 : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {th0 : Thread (BasicMem T)}
    (pos : AstPos T ctx ci th0 stmts0)
    {Rf : IProp GF} {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    {headerBb afterBb : Nat} {fullSs : List PolyStatement}
    {baseExits : PolyStructuredExits} {disBrks : List Nat}
    (hpbb2 : lookupBlock? ctx.pf.blocks pos.curBb =
      some (PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind))
    (hdrop : List.drop pos.stmtIdx fullSs = [])
    (hret_base : baseExits.ret = none)
    (hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
      disBrks headerBb 0 (baseExits.enterLoop afterBb headerBb) body.statements)
    (hexits_base : AstExitsMatch pos.exits (post.frameL Rf) outerExits ⊢@{IProp GF}
      AstExitsMatch baseExits (post.frameL Rf) outerExits)
    (Inv : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      (∀ th_init, ⌜Thread.SameRuntime th0 th_init ∧ AstThreadAtEntry ctx ci th_init⌝ -∗ Inv th_init) ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗
        Inv st_body.th -∗
        (▷ ∀ th_end,
          (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
            Inv th_next) -∗
          cont th_end) -∗
        LAstWPHdr ctx ci TermPost F body.statements
          (astLoopPost ci post cont (fun _ => iprop(False))) st_body)) :
    Rf ∗ □ AstExitsMatch pos.exits (post.frameL Rf) outerExits ∗
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F P ⊢@{IProp GF}
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th0 := by
  iintro ⟨HRf, #HExits, Hupd⟩
  have hth_eq := pos.hth_eq
  let outerExits_loop : BbName → Thread (BasicMem T) → IProp GF :=
    fun bb th' =>
      iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := ctrl_termInst_goto_eq hti
  obtain ⟨pbb_h, hpbb_h⟩ := ctrl_lookupBlock?_of_not_allowEmpty hbody_reg
  have hret_body : (baseExits.enterLoop afterBb headerBb).ret = none := hret_base
  have hnorm_body : ∀ nb, (baseExits.enterLoop afterBb headerBb).normal = some nb →
      ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
    intro nb hnb; simp only [Option.some.injEq] at hnb; subst hnb; exact ⟨pbb_h, hpbb_h⟩
  let th_h0 : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmp_st : th0.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
    conv => lhs; rw [hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
  have hsame_h0 : Thread.SameRuntime th0 th_h0 := AstThreadAtEntry.toSameRuntime pos ⟨mkName headerBb⟩ hjmp_st
  have hat_h0 : AstThreadAtEntry ctx ci th_h0 := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
  have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
      (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
  inext
  iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hupd
  iintro HP
  ihave ⟨Hinv0_fn, #Hbody⟩ := hstep $$ HP
  ihave Hinv0 := Hinv0_fn $$ %th_h0 %⟨hsame_h0, hat_h0⟩
  let InvCfg (th_h : Thread (BasicMem T)) : IProp GF :=
    iprop(⌜AstThreadAtEntry ctx ci th_h⌝ ∗ Inv th_h ∗ Rf)
  iapply (LCfgWP_loop ctx.κ ci.γt ci.γf TermPost ci.tid F ⟨mkName headerBb⟩ InvCfg outerExits)
  · imodintro
    iintro %th_h %hcur_h ⟨%hat_h, Hinv_h, HRf_h⟩ Hih
    let pos_h : AstPos T ctx ci th_h (body.statements ++ []) :=
      astPos_of_entry (exits' := baseExits.enterLoop afterBb headerBb)
        hat_h hcur_h hpbb_h rfl hret_body hnorm_body
        (List.append_nil body.statements ▸ hbody_reg)
    have hpos_h_ex : pos_h.exits = baseExits.enterLoop afterBb headerBb := rfl
    have hpos_h_in : pos_h.inCleanup = pos.inCleanup := rfl
    let st_body : AstState T ctx ci body.statements := ⟨th_h, ⟨[], ⟨pos_h⟩⟩⟩
    let InvUpd (th_end : Thread (BasicMem T)) : IProp GF :=
      iprop(∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
        Inv th_next)
    let contLoop (th_end : Thread (BasicMem T)) : IProp GF :=
      iprop(∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩ ∧ AstThreadAtEntry ctx ci th'⌝ -∗
        Inv th' -∗ Rf -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    let contWrap (th_end : Thread (BasicMem T)) : IProp GF := iprop(InvUpd th_end ∗ contLoop th_end)
    have hback_step :
        (▷ ∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩⌝ -∗ InvCfg th' -∗
          LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ⊢@{IProp GF}
        ▷ ∀ th_end, InvUpd th_end -∗ contWrap th_end := by
      iintro Hih'; inext; iintro %th_end Hinv_upd
      isplitl [Hinv_upd]; · iexact Hinv_upd
      iintro %th' %⟨hcur', hat'⟩ Hinv_t HRf_n
      iapply Hih' $$ %th' %hcur' [Hinv_t HRf_n]
      isplitr; · ipureintro; exact hat'
      iframe Hinv_t HRf_n
    ihave Hback := hback_step $$ Hih
    ihave Hwp_body := Hbody $$ %st_body %contWrap %hat_h Hinv_h Hback
    iunfold LAstWPHdr at Hwp_body
    iapply (LCfgWP_seq ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop outerExits th_h)
    isplitl [Hwp_body HRf_h]
    · iapply Hwp_body $$ %iprop(Rf ∗ emp) %pos_h %outerExits_loop %rfl [HRf_h]
      · isplitl [HRf_h]; · iexact HRf_h
        ipureintro; trivial
      · imodintro
        have hax := astExitsMatch_enterLoop (exits := baseExits) (post := post)
          (outerExits := outerExits_loop) Rf iprop(emp : IProp GF) afterBb headerBb
          contWrap
          (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ contWrap th))
          (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ iprop(False)))
        dsimp only [astLoopPost] at hax ⊢
        rw [hpos_h_ex]
        iapply hax
        isplitl []
        · iapply (ctrl_astExitsMatch_or_right ctx ci TermPost F)
          iapply hexits_base; iexact HExits
        isplitl []
        · iintro !> %_ %_ _ _ ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
        · iintro !> %th' %hcur' HRf_c _ ⟨%hat', Hinv_upd, HcontLoop⟩
          ileft
          ihave Hinv_t := Hinv_upd $$ %th' %⟨hat'.sameRuntime_refl, hat'⟩
          iapply HcontLoop $$ %th' %⟨hcur', hat'⟩ Hinv_t HRf_c
      · iintro %th_end %pos_end %⟨hpe_ex, hpe_in, _, _, _⟩ HRf_e Hdisj_end
        have hnorm_end : pos_end.exits.normal = some headerBb := by
          rw [hpe_ex, hpos_h_ex]
        have hbody_in : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
            (ctx.sb.locals.map (fun l => l.index)) false pos_end.inCleanup false .Regular
            disBrks headerBb 0 (baseExits.enterLoop afterBb headerBb) body.statements := by
          rw [hpe_in, hpos_h_in]; exact hbody_reg
        iapply (ctrl_step_normal_exit_hdr pos_end hnorm_end hpbb_h hret_body hnorm_body
          (List.append_nil body.statements ▸ hbody_in)
          iprop(Rf ∗ emp) (contWrap th_end))
        · intro th' hsame' hat' hcur'
          iintro ⟨⟨HRf', _⟩, ⟨Hinv_upd', Hcl⟩⟩
          iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop ⟨mkName headerBb⟩ th')
          isplitr; · ipureintro; exact hcur'
          ileft
          ihave Hinv' := Hinv_upd' $$ %th' %⟨hsame', hat'⟩
          iapply Hcl $$ %th' %⟨hcur', hat'⟩ Hinv' HRf'
        · iframe HRf_e Hdisj_end
    · iintro %bb %th' %hcur' (Hcfg | Hex)
      · iexact Hcfg
      · iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits bb th')
        isplitr [Hex]; · ipureintro; exact hcur'
        iexact Hex
  · ipureintro; exact hcur_h0
  · isplitr; · ipureintro; exact hat_h0
    iframe Hinv0 HRf

/-- `LAstWPHdr`-based Löb loop rule for non-breaking / diverging loops (`brk 0 = False`). -/
theorem last_loop_div_loeb_hdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: deadRest)}
    (Inv : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      (∀ th0, ⌜Thread.SameRuntime st.th th0 ∧ AstThreadAtEntry ctx ci th0⌝ -∗ Inv th0) ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗
        Inv st_body.th -∗
        (▷ ∀ th_end,
          (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
            Inv th_next) -∗
          cont th_end) -∗
        LAstWPHdr ctx ci TermPost F body.statements
          (astLoopPost ci post cont (fun _ => iprop(False))) st_body)) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: deadRest) post st := by
  iintro Hupd
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits _
  rcases astStmtsLower_loop_inv pos.hlower with
    ⟨headerBb, afterBb, fullSs, hpbb2, _, hdrop, hbody, _⟩ |
    ⟨headerBb, fullSs, hpbb2, _, hdrop, hbody⟩
  · iapply (ctrl_loop_div_branch pos hpbb2 hdrop pos.hret_none (pos.hreg ▸ hbody) .rfl Inv P hstep)
    iframe HRf Hupd; imodintro; iexact HExits
  · iapply (ctrl_loop_div_branch pos hpbb2 hdrop pos.hret_none (pos.hreg ▸ hbody)
      (by dsimp only [AstExitsMatch]; exact .rfl) Inv P hstep)
    iframe HRf Hupd; imodintro; iexact HExits

/-- Shared branch helper for `last_loop_once_lupd` (`stmtsNoStepReturn = true`). -/
private theorem ctrl_loop_once_branch {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block} {stmts0 : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {th0 : Thread (BasicMem T)}
    (pos : AstPos T ctx ci th0 stmts0)
    {Rf : IProp GF} {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    {headerBb afterBb : Nat} {fullSs : List PolyStatement}
    {baseExits : PolyStructuredExits} {disBrks : List Nat}
    (hpbb2 : lookupBlock? ctx.pf.blocks pos.curBb =
      some (PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind))
    (hdrop : List.drop pos.stmtIdx fullSs = [])
    (hret_base : baseExits.ret = none)
    (hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
      disBrks headerBb 0 (baseExits.enterLoop afterBb headerBb) body.statements)
    (hexits_base : AstExitsMatch pos.exits (post.frameL Rf) outerExits ⊢@{IProp GF}
      AstExitsMatch baseExits (post.frameL Rf) outerExits)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (st_body : AstState T ctx ci body.statements),
        ⌜Thread.SameRuntime th0 st_body.th ∧ AstThreadAtEntry ctx ci st_body.th⌝ -∗
        LAstWP ctx ci TermPost F body.statements
          (astLoopPost ci post (fun _ => iprop(False)) (fun _ => iprop(False))) st_body) :
    Rf ∗ □ AstExitsMatch pos.exits (post.frameL Rf) outerExits ∗
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F P ⊢@{IProp GF}
      LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th0 := by
  iintro ⟨HRf, #HExits, Hupd⟩
  have hth_eq := pos.hth_eq
  let outerExits_loop : BbName → Thread (BasicMem T) → IProp GF :=
    fun bb th' =>
      iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := ctrl_termInst_goto_eq hti
  obtain ⟨pbb_h, hpbb_h⟩ := ctrl_lookupBlock?_of_not_allowEmpty hbody_reg
  have hnorm_body : ∀ nb, (baseExits.enterLoop afterBb headerBb).normal = some nb →
      ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
    intro nb hnb; simp only [Option.some.injEq] at hnb; subst hnb; exact ⟨pbb_h, hpbb_h⟩
  let th_h0 : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmp_st : th0.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
    conv => lhs; rw [hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
  have hsame_h0 : Thread.SameRuntime th0 th_h0 := AstThreadAtEntry.toSameRuntime pos ⟨mkName headerBb⟩ hjmp_st
  have hat_h0 : AstThreadAtEntry ctx ci th_h0 := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
  have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
      (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
  let pos_h : AstPos T ctx ci th_h0 (body.statements ++ []) :=
    astPos_of_entry (exits' := baseExits.enterLoop afterBb headerBb)
      hat_h0 hcur_h0 hpbb_h rfl hret_base hnorm_body
      (List.append_nil body.statements ▸ hbody_reg)
  let st_body : AstState T ctx ci body.statements := ⟨th_h0, ⟨[], ⟨pos_h⟩⟩⟩
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
  inext
  iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hupd
  iintro HP
  ihave Hwp_body := hstep $$ HP %st_body %⟨hsame_h0, hat_h0⟩
  iapply (LCfgWP_seq ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop outerExits th_h0)
  isplitl [Hwp_body HRf]
  · iapply (last_wp_elim (st := st_body)
      (exits0 := baseExits.enterLoop afterBb headerBb)
      (inCleanup0 := pos.inCleanup) (canReturn0 := false)
      (expectedKind0 := BbKind.Regular) (disabledBrks0 := disBrks)
      iprop(Rf ∗ emp) [] pos_h outerExits_loop rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_body [HRf]
    · isplitl [HRf]; · iexact HRf
      ipureintro; trivial
    · imodintro
      have hax := astExitsMatch_enterLoop (exits := baseExits) (post := post)
        (outerExits := outerExits_loop) Rf iprop(emp : IProp GF) afterBb headerBb
        (fun _ => iprop(False))
        (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ iprop(False)))
        (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ iprop(False)))
      dsimp only [astLoopPost] at hax ⊢
      iapply hax
      isplitl []
      · iapply (ctrl_astExitsMatch_or_right ctx ci TermPost F)
        iapply hexits_base; iexact HExits
      isplitl []
      · iintro !> %_ %_ _ _ ⟨_, Hf⟩; iexfalso; iexact Hf
      · iintro !> %_ %_ _ _ ⟨_, Hf⟩; iexfalso; iexact Hf
    · iintro %_ %_ _ _ Hf; iexfalso; iexact Hf
  · iintro %bb %th' %hcur' (Hcfg | Hex)
    · iexact Hcfg
    · iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits bb th')
      isplitr [Hex]; · ipureintro; exact hcur'
      iexact Hex

/-- Single-entry `.Loop body` rule (`stmtsNoStepReturn = true`): steps `.Goto headerBb` once
    (consuming `▷ LUpd1`) and executes `body.statements` once where `.normal`, `.brk 0`, and
    `.cont 0` are unreachable (`False`). -/
theorem last_loop_once_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: rest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (st_body : AstState T ctx ci body.statements),
        ⌜Thread.SameRuntime st.th st_body.th ∧ AstThreadAtEntry ctx ci st_body.th⌝ -∗
        LAstWP ctx ci TermPost F body.statements
          (astLoopPost ci post (fun _ => iprop(False)) (fun _ => iprop(False))) st_body) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: rest) post st := by
  iintro Hupd
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits _
  rcases astStmtsLower_loop_inv pos.hlower with
    ⟨headerBb, afterBb, fullSs, hpbb2, _, hdrop, hbody, _⟩ |
    ⟨headerBb, fullSs, hpbb2, _, hdrop, hbody⟩
  · iapply (ctrl_loop_once_branch pos hpbb2 hdrop pos.hret_none (pos.hreg ▸ hbody) .rfl P hstep)
    iframe HRf Hupd; imodintro; iexact HExits
  · iapply (ctrl_loop_once_branch pos hpbb2 hdrop pos.hret_none (pos.hreg ▸ hbody)
      (by dsimp only [AstExitsMatch]; exact .rfl) P hstep)
    iframe HRf Hupd; imodintro; iexact HExits

/-- `LAstWPHdr`-based Löb loop rule for loops with a reachable `Break 0`, handling both empty/0-step
    loop bodies (`nilGoto headerBb`) and ≥1-step loop bodies without requiring `▷` on `astLoopPost`. -/
theorem last_loop_loeb_hdr {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: rest)}
    (hbrk : stmtsReachableBreakDepth 0 body.statements = true)
    (Inv : Thread (BasicMem T) → IProp GF) (Q_after : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      (∀ th0, ⌜Thread.SameRuntime st.th th0 ∧ AstThreadAtEntry ctx ci th0⌝ -∗ Inv th0) ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗
        Inv st_body.th -∗
        (▷ ∀ th_end,
          (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
            Inv th_next) -∗
          cont th_end) -∗
        LAstWPHdr ctx ci TermPost F body.statements
          (astLoopPost ci post cont Q_after) st_body) ∗
      (∀ th_brk (st_rest : AstState T ctx ci rest),
        ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗
        Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest)) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ F P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: rest) post st := by
  iintro Hupd
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  have hth_eq := pos.hth_eq
  let TailCont : IProp GF := iprop(
    ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
  let AfterCont : IProp GF := iprop(
    ∀ th_brk (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗
      Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest)
  rcases astStmtsLower_loop_inv pos.hlower with
    ⟨headerBb, afterBb, fullSs, hpbb2, _, hdrop, hbody, hrest⟩ |
    ⟨_, _, _, _, _, hbody⟩
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := ctrl_termInst_goto_eq hti
    have hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
        (pos.disabledBrks.map (· + 1)) headerBb 0
        (pos.exits.enterLoop afterBb headerBb) body.statements := by
      rw [← pos.hreg]; exact hbody
    have hrest_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) true pos.inCleanup pos.canReturn .Regular
        pos.disabledBrks afterBb 0 pos.exits (rest ++ tail) := by
      rw [← pos.hreg]; exact hrest
    obtain ⟨pbb_h, hpbb_h⟩ := ctrl_lookupBlock?_of_not_allowEmpty hbody_reg
    obtain ⟨pbb_a, hpbb_a⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest_reg
    have hret_body : (pos.exits.enterLoop afterBb headerBb).ret = none := pos.hret_none
    have hnorm_body : ∀ nb, (pos.exits.enterLoop afterBb headerBb).normal = some nb →
        ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      intro nb hnb; simp only [Option.some.injEq] at hnb; subst hnb; exact ⟨pbb_h, hpbb_h⟩
    let th_h0 : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp_st : st.th.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
      conv => lhs; rw [hth_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
    have hsame_h0 : Thread.SameRuntime st.th th_h0 := AstThreadAtEntry.toSameRuntime pos ⟨mkName headerBb⟩ hjmp_st
    have hat_h0 : AstThreadAtEntry ctx ci th_h0 := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
    have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
    inext
    iapply (LCfgWP_lupd ctx.κ ci.γt ci.γf TermPost ci.tid) $$ Hupd
    iintro HP
    ihave ⟨Hinv0_fn, #Hbody, Hafter⟩ := hstep $$ HP
    ihave Hinv0 := Hinv0_fn $$ %th_h0 %⟨hsame_h0, hat_h0⟩
    let InvCfg (th_h : Thread (BasicMem T)) : IProp GF :=
      iprop(⌜AstThreadAtEntry ctx ci th_h⌝ ∗ Inv th_h ∗ Rf ∗ TailCont ∗ AfterCont)
    let outerExits_loop : BbName → Thread (BasicMem T) → IProp GF :=
      fun bb th' =>
        iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')
    iapply (LCfgWP_loop ctx.κ ci.γt ci.γf TermPost ci.tid F ⟨mkName headerBb⟩ InvCfg outerExits)
    · imodintro
      iintro %th_h %hcur_h ⟨%hat_h, Hinv_h, HRf_h, Htail_h, Hafter_h⟩ Hih
      let pos_h : AstPos T ctx ci th_h (body.statements ++ []) :=
        astPos_of_entry hat_h hcur_h hpbb_h rfl hret_body hnorm_body
          (List.append_nil body.statements ▸ hbody_reg)
      have hpos_h_ex : pos_h.exits = pos.exits.enterLoop afterBb headerBb := rfl
      have hpos_h_in : pos_h.inCleanup = pos.inCleanup := rfl
      let st_body : AstState T ctx ci body.statements := ⟨th_h, ⟨[], ⟨pos_h⟩⟩⟩
      let InvUpd (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
          Inv th_next)
      let contLoop (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩ ∧ AstThreadAtEntry ctx ci th'⌝ -∗
          Inv th' -∗ Rf -∗ TailCont -∗ AfterCont -∗
          LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
      let contWrap (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(InvUpd th_end ∗ contLoop th_end)
      have hback_step :
          (▷ ∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩⌝ -∗ InvCfg th' -∗
            LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ⊢@{IProp GF}
          ▷ ∀ th_end, InvUpd th_end -∗ contWrap th_end := by
        iintro Hih'; inext; iintro %th_end Hinv_upd
        isplitl [Hinv_upd]; · iexact Hinv_upd
        iintro %th' %⟨hcur', hat'⟩ Hinv_t HRf_n Htail_n Hafter_n
        iapply Hih' $$ %th' %hcur' [Hinv_t HRf_n Htail_n Hafter_n]
        isplitr; · ipureintro; exact hat'
        iframe Hinv_t HRf_n Htail_n Hafter_n
      ihave Hback := hback_step $$ Hih
      ihave Hwp_body := Hbody $$ %st_body %contWrap %hat_h Hinv_h Hback
      iunfold LAstWPHdr at Hwp_body
      iapply (LCfgWP_seq ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop outerExits th_h)
      isplitl [Hwp_body HRf_h Htail_h Hafter_h]
      · iapply Hwp_body $$ %iprop(Rf ∗ TailCont ∗ AfterCont) %pos_h %outerExits_loop %rfl
          [HRf_h Htail_h Hafter_h]
        · iframe HRf_h Htail_h Hafter_h
        · imodintro
          have hax := astExitsMatch_enterLoop (exits := pos.exits) (post := post)
            (outerExits := outerExits_loop) Rf iprop(TailCont ∗ AfterCont) afterBb headerBb
            contWrap
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ contWrap th))
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ Q_after th))
          dsimp only [astLoopPost] at hax ⊢
          rw [hpos_h_ex]
          iapply hax
          isplitl []
          · iapply (ctrl_astExitsMatch_or_right ctx ci TermPost F); iexact HExits
          isplitl []
          · iintro !> %th_brk %hcur_brk HRf_b ⟨Htail_b, Hafter_b⟩ ⟨%hat_brk, HQ_after⟩
            ileft
            let pos_brk : AstPos T ctx ci th_brk (rest ++ tail) :=
              astPos_of_entry hat_brk hcur_brk hpbb_a rfl pos.hret_none pos.hnormal_blk hrest_reg
            let st_rest : AstState T ctx ci rest := ⟨th_brk, ⟨tail, ⟨pos_brk⟩⟩⟩
            ihave Hwp_rest := Hafter_b $$ %th_brk %st_rest %hat_brk.sameRuntime_refl HQ_after
            iapply (last_wp_elim (st := st_rest)
              (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
              (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
              Rf tail pos_brk outerExits rfl ⟨rfl, rfl, rfl, pos.hreg.symm, rfl⟩) $$ Hwp_rest HRf_b
            · imodintro; iexact HExits
            · iexact Htail_b
          · iintro !> %th' %hcur' HRf_c ⟨Htail_c, Hafter_c⟩ ⟨%hat', Hinv_upd, HcontLoop⟩
            ileft
            ihave Hinv_t := Hinv_upd $$ %th' %⟨hat'.sameRuntime_refl, hat'⟩
            iapply HcontLoop $$ %th' %⟨hcur', hat'⟩ Hinv_t HRf_c Htail_c Hafter_c
        · iintro %th_end %pos_end %⟨hpe_ex, hpe_in, _, _, _⟩ HRf_all Hdisj_end
          have hnorm_end : pos_end.exits.normal = some headerBb := by
            rw [hpe_ex, hpos_h_ex]
          have hbody_in : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
              (ctx.sb.locals.map (fun l => l.index)) false pos_end.inCleanup false .Regular
              (pos.disabledBrks.map (· + 1)) headerBb 0
              (pos.exits.enterLoop afterBb headerBb) body.statements := by
            rw [hpe_in, hpos_h_in]; exact hbody_reg
          iapply (ctrl_step_normal_exit_hdr pos_end hnorm_end hpbb_h hret_body hnorm_body
            (List.append_nil body.statements ▸ hbody_in)
            iprop(Rf ∗ TailCont ∗ AfterCont) (contWrap th_end))
          · intro th' hsame' hat' hcur'
            iintro ⟨⟨HRf', Htail', Hafter'⟩, ⟨Hinv_upd', Hcl⟩⟩
            iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop ⟨mkName headerBb⟩ th')
            isplitr; · ipureintro; exact hcur'
            ileft
            ihave Hinv' := Hinv_upd' $$ %th' %⟨hsame', hat'⟩
            iapply Hcl $$ %th' %⟨hcur', hat'⟩ Hinv' HRf' Htail' Hafter'
          · iframe HRf_all Hdisj_end
      · iintro %bb %th' %hcur' (Hcfg | Hex)
        · iexact Hcfg
        · iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits bb th')
          isplitr [Hex]; · ipureintro; exact hcur'
          iexact Hex
    · ipureintro; exact hcur_h0
    · isplitr; · ipureintro; exact hat_h0
      iframe Hinv0 HRf Hcont Hafter
  · exact absurd (stmtsReachableBreakDepth_not_disabled hbrk hbody) (by simp)

/-! ## Section 3: `wpWith`, Switch-Join, Weakening, & Loop-Exit Combinators -/

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_mono_pm {A : Type}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A)
    (Φ Ψ : A → IProp GF) (h : ∀ a, Φ a ⊢@{IProp GF} Ψ a) :
    wpWith MSpecs ⊤ TermPost t Φ ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost t Ψ :=
  wpWith_mono h

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_bind_inv_pm {A B : Type}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {t_full : _root_.ITree.ITree (termE ⊕ₑ Eff) B}
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A)
    (k : A → _root_.ITree.ITree (termE ⊕ₑ Eff) B)
    (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost t_full Φ -∗
      ⌜t_full = (t >>= k)⌝ -∗
      wpWith MSpecs ⊤ TermPost t (fun a => wpWith MSpecs ⊤ TermPost (k a) Φ) := by
  iintro Hwp %ht; subst ht; rw [wpWith_bind_eq]; iexact Hwp

@[reducible] def symConsCont {A : Type}
    (it_ss : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A)) :
    SymExitVal A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A)
  | .normal env' => it_ss env'
  | .brk d env' => pure (.brk d env')
  | .contLoop d env' => pure (.contLoop d env')
  | .ret env' => pure (.ret env')

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem wpWith_cons_split_core {A : Type}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (t_s : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (it_ss : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (Φ_ex : SymExitVal A → IProp GF) :
    wpWith MSpecs ⊤ TermPost (t_s >>= symConsCont it_ss) Φ_ex ⊢@{IProp GF}
    wpWith MSpecs ⊤ TermPost t_s (fun
      | .normal env' => wpWith MSpecs ⊤ TermPost (it_ss env') Φ_ex
      | .brk d env' => Φ_ex (.brk d env')
      | .contLoop d env' => Φ_ex (.contLoop d env')
      | .ret env' => Φ_ex (.ret env')) := by
  let Φ_s : SymExitVal A → IProp GF := fun
    | .normal env' => wpWith MSpecs ⊤ TermPost (it_ss env') Φ_ex
    | .brk d env' => Φ_ex (.brk d env')
    | .contLoop d env' => Φ_ex (.contLoop d env')
    | .ret env' => Φ_ex (.ret env')
  rw [wpWith_bind_eq, ← wpWith_fupd t_s Φ_s]
  refine wpWith_mono fun ex => ?_
  cases ex with
  | normal env' => exact fupd_intro
  | brk d env' => dsimp only [symConsCont]; rw [wpWith_pure]
  | contLoop d env' => dsimp only [symConsCont]; rw [wpWith_pure]
  | ret env' => dsimp only [symConsCont]; rw [wpWith_pure]

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_cons_split {A : Type}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {t_full : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A)}
    (t_s : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (it_ss : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (Φ_ex : SymExitVal A → IProp GF) :
    ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost t_full Φ_ex -∗
      ⌜t_full = (t_s >>= symConsCont it_ss)⌝ -∗
      wpWith MSpecs ⊤ TermPost t_s (fun
        | .normal env' => wpWith MSpecs ⊤ TermPost (it_ss env') Φ_ex
        | .brk d env' => Φ_ex (.brk d env')
        | .contLoop d env' => Φ_ex (.contLoop d env')
        | .ret env' => Φ_ex (.ret env')) := by
  iintro Hwp %ht; subst ht
  ihave Hwp' := wpWith_cons_split_core MSpecs TermPost t_s it_ss Φ_ex $$ Hwp
  iexact Hwp'

@[reducible] def symLoopStep {A : Type}
    (it_body : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A)) :
    A → _root_.ITree.ITree (termE ⊕ₑ Eff) (A ⊕ SymExitVal A) := fun env_cur => do
  match ← it_body env_cur with
  | .normal env' => pure (.inl env')
  | .contLoop 0 env' => pure (.inl env')
  | .brk 0 env' => pure (.inr (.normal env'))
  | .brk (d + 1) env' => pure (.inr (.brk d env'))
  | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
  | .ret env' => pure (.inr (.ret env'))

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem wpWith_loopTree_unfold_core {A : Type}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (it_body : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (env_b : A) (Φ_s : SymExitVal A → IProp GF) :
    wpWith MSpecs ⊤ TermPost (_root_.Aeneas.ITree.loop (symLoopStep it_body) env_b) Φ_s ⊢@{IProp GF}
    wpWith MSpecs ⊤ TermPost (it_body env_b) (fun
      | .normal env' => iprop(▷ wpWith MSpecs ⊤ TermPost (_root_.Aeneas.ITree.loop (symLoopStep it_body) env') Φ_s)
      | .contLoop 0 env' => iprop(▷ wpWith MSpecs ⊤ TermPost (_root_.Aeneas.ITree.loop (symLoopStep it_body) env') Φ_s)
      | .brk 0 env' => Φ_s (.normal env')
      | .brk (d + 1) env' => Φ_s (.brk d env')
      | .contLoop (d + 1) env' => Φ_s (.contLoop d env')
      | .ret env' => Φ_s (.ret env')) := by
  let Φ_body : SymExitVal A → IProp GF := fun
    | .normal env' => iprop(▷ wpWith MSpecs ⊤ TermPost (_root_.Aeneas.ITree.loop (symLoopStep it_body) env') Φ_s)
    | .contLoop 0 env' => iprop(▷ wpWith MSpecs ⊤ TermPost (_root_.Aeneas.ITree.loop (symLoopStep it_body) env') Φ_s)
    | .brk 0 env' => Φ_s (.normal env')
    | .brk (d + 1) env' => Φ_s (.brk d env')
    | .contLoop (d + 1) env' => Φ_s (.contLoop d env')
    | .ret env' => Φ_s (.ret env')
  rw [wpWith_loop_unfold]
  dsimp only [symLoopStep]
  rw [wpWith_bind_eq, ← wpWith_fupd (it_body env_b) Φ_body]
  refine wpWith_mono fun ex => ?_
  cases ex with
  | normal env' => rw [wpWith_pure]
  | brk d env' => cases d <;> rw [wpWith_pure]
  | contLoop d env' => cases d <;> rw [wpWith_pure]
  | ret env' => rw [wpWith_pure]

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_loopTree_unfold {A : Type}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {t_full : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A)}
    (it_body : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (loopTree : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A))
    (env_b : A) (Φ_s : SymExitVal A → IProp GF) :
    ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost t_full Φ_s -∗
      ⌜loopTree = _root_.Aeneas.ITree.loop (symLoopStep it_body)⌝ -∗
      ⌜t_full = loopTree env_b⌝ -∗
      wpWith MSpecs ⊤ TermPost (it_body env_b) (fun
        | .normal env' => iprop(▷ wpWith MSpecs ⊤ TermPost (loopTree env') Φ_s)
        | .contLoop 0 env' => iprop(▷ wpWith MSpecs ⊤ TermPost (loopTree env') Φ_s)
        | .brk 0 env' => Φ_s (.normal env')
        | .brk (d + 1) env' => Φ_s (.brk d env')
        | .contLoop (d + 1) env' => Φ_s (.contLoop d env')
        | .ret env' => Φ_s (.ret env')) := by
  iintro Hwp %hloop %ht; subst ht; subst hloop
  ihave Hwp' := wpWith_loopTree_unfold_core MSpecs TermPost it_body env_b Φ_s $$ Hwp
  iexact Hwp'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ctrl_and4_1 {P₁ P₂ P₃ P₄ : IProp GF} : iprop(P₁ ∧ P₂ ∧ P₃ ∧ P₄) ⊢@{IProp GF} P₁ :=
  Iris.BI.and_elim_l

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ctrl_and4_2 {P₁ P₂ P₃ P₄ : IProp GF} : iprop(P₁ ∧ P₂ ∧ P₃ ∧ P₄) ⊢@{IProp GF} P₂ :=
  Iris.BI.and_elim_r.trans Iris.BI.and_elim_l

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ctrl_and4_3 {P₁ P₂ P₃ P₄ : IProp GF} : iprop(P₁ ∧ P₂ ∧ P₃ ∧ P₄) ⊢@{IProp GF} P₃ :=
  Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ctrl_and4_4 {P₁ P₂ P₃ P₄ : IProp GF} : iprop(P₁ ∧ P₂ ∧ P₃ ∧ P₄) ⊢@{IProp GF} P₄ :=
  Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)

theorem ctrl_intro_later_lupd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx} {P : IProp GF} :
    P ⊢@{IProp GF} ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask P := by
  iintro HP; inext; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask); iexact HP

@[reducible] noncomputable def charonSwitchJoin
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (rest : List MiniRust.LLBC.Statement)
    (post_sw : SymPost) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    Thread (BasicMem T) → IProp GF := fun th' =>
  iprop((charonCtrlAstPost sc ctx ci TermPost post_sw Φ_s).normal th' ∗
    (∀ th_b (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th_b st_rest.th⌝ -∗
      (charonCtrlAstPost sc ctx ci TermPost post_sw Φ_s).normal th_b -∗
      LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest))

theorem stmtExits_to_switchBranch
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (rest : List MiniRust.LLBC.Statement)
    (post_sw : SymPost) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s ⊢@{IProp GF}
    CharonStmtsExits sc ctx ci TermPost post_sw
      (LAstPost.switchBranch (charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s) laPost) Φ_s := by
  iintro Hex
  isplit
  · ihave Hk := ctrl_and4_1 $$ Hex
    dsimp only [LAstPost.switchBranch, charonSwitchJoin]
    iintro %th' HQ; iframe HQ Hk
  isplit
  · ihave Hr := ctrl_and4_2 $$ Hex; iexact Hr
  isplit
  · ihave Hb := ctrl_and4_3 $$ Hex
    dsimp only [LAstPost.switchBranch]; iexact Hb
  · ihave Hc := ctrl_and4_4 $$ Hex
    dsimp only [LAstPost.switchBranch]; iexact Hc

@[reducible] def symWeakenCont {A : Type}
    (xf : SymOutcome → A → _root_.ITree.ITree (termE ⊕ₑ Eff) A) :
    SymExitVal A → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal A)
  | .normal env' => do let e'' ← xf .cont_normal env'; pure (.normal e'')
  | .brk d env' => do let e'' ← xf (.brk d) env'; pure (.brk d e'')
  | .contLoop d env' => do let e'' ← xf (.cont_loop d) env'; pure (.contLoop d e'')
  | .ret env' => do let e'' ← xf .ret env'; pure (.ret e'')

/-- Weaken `CharonStmtsExits` across `SymPostRefines` (`postWeaken` on `.stmts`). -/
theorem charonStmtsExits_weaken
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (relSound : ∀ {Ω Ω' : SymState}
        {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env'))
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hweak : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (laPost : LAstPost T GF) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtsExits sc ctx ci TermPost post₂ laPost Φ_ex ⊢@{IProp GF}
    CharonStmtsExits sc ctx ci TermPost post₁ (laPost.lupd ctx ci ci.entryMask)
      (fun ex => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (symWeakenCont xf ex) Φ_ex) := by
  have ⟨hnw, _, hbw, hcw⟩ := charonCtrlAstPost_weaken sc ctx ci TermPost relSound hweak Φ_ex
  iintro Hex
  isplit
  · ihave Hn := ctrl_and4_1 $$ Hex
    iintro %th' Hx
    ihave Hupd_n := hnw th' $$ Hx
    dsimp only [LAstPost.lupd, LUpd1]
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hn] Hupd_n
    iintro Hx'; iapply Hn $$ %th' Hx'
  isplit
  · ihave Hr := ctrl_and4_2 $$ Hex
    iintro %fr_r %deadRest %st_ret %env_r %Ω₁ %laPost_r %⟨hp1, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak .ret Ω₁ hp1
    ihave Hwp_ret := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf .ret env_r)
      (fun e'' => pure (.ret e'')) Φ_ex $$ Hwp_r %rfl
    ihave Hupd_ret := relSound fr_r env_r _ hrel $$ Hsim_r Hwp_ret
    iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_ret
    iintro ⟨%env₂, Hpure, Hsim2⟩
    iapply last_fupd
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.ret env₂) Φ_ex $$ Hpure
    imod Hpure'
    imodintro
    iapply Hr $$ %fr_r %deadRest %st_ret %env₂ %Ω₂ %laPost_r %⟨hp2, hth_r, hfn_r, hsort_r⟩ Hsim2 Hpure'
  isplit
  · ihave Hb := ctrl_and4_3 $$ Hex
    iintro %d %th' Hx
    ihave Hupd_b := hbw d th' $$ Hx
    dsimp only [LAstPost.lupd, LUpd1]
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hb] Hupd_b
    iintro Hx'; iapply Hb $$ %d %th' Hx'
  · ihave Hc := ctrl_and4_4 $$ Hex
    iintro %d %th' Hx
    ihave Hupd_c := hcw d th' $$ Hx
    dsimp only [LAstPost.lupd, LUpd1]
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hc] Hupd_c
    iintro Hx'; iapply Hc $$ %d %th' Hx'

/-- Weaken `CharonStmtExits` across `SymPostRefines` (`postWeaken` on `.stmt`). -/
theorem charonStmtExits_weaken
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (relSound : ∀ {Ω Ω' : SymState}
        {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env'))
    (rest : List MiniRust.LLBC.Statement)
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hweak : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (laPost : LAstPost T GF) (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtExits sc ctx ci TermPost rest post₂ laPost Φ_s ⊢@{IProp GF}
    CharonStmtExits sc ctx ci TermPost rest post₁ (laPost.lupd ctx ci ci.entryMask)
      (fun ex => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (symWeakenCont xf ex) Φ_s) := by
  have ⟨hnw, _, hbw, hcw⟩ := charonCtrlAstPost_weaken sc ctx ci TermPost relSound hweak Φ_s
  iintro Hex
  isplit
  · ihave Hk := ctrl_and4_1 $$ Hex
    iintro %th' %st_rest %hsame Hx
    ihave Hupd_n := hnw th' $$ Hx
    iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_n
    iintro Hx'
    iapply (last_mono
      (fun _ => LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask _)
      (fun _ => LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask _)
      (fun _ => LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask _)
      (fun _ _ => LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask _)
      (fun _ _ => LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask _))
    iapply Hk $$ %th' %st_rest %hsame Hx'
  isplit
  · ihave Hr := ctrl_and4_2 $$ Hex
    iintro %fr_r %deadRest %st_ret %env_r %Ω₁ %laPost_r %⟨hp1, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak .ret Ω₁ hp1
    ihave Hwp_ret := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf .ret env_r)
      (fun e'' => pure (.ret e'')) Φ_s $$ Hwp_r %rfl
    ihave Hupd_ret := relSound fr_r env_r _ hrel $$ Hsim_r Hwp_ret
    iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_ret
    iintro ⟨%env₂, Hpure, Hsim2⟩
    iapply last_fupd
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.ret env₂) Φ_s $$ Hpure
    imod Hpure'
    imodintro
    iapply Hr $$ %fr_r %deadRest %st_ret %env₂ %Ω₂ %laPost_r %⟨hp2, hth_r, hfn_r, hsort_r⟩ Hsim2 Hpure'
  isplit
  · ihave Hb := ctrl_and4_3 $$ Hex
    iintro %d %th' Hx
    ihave Hupd_b := hbw d th' $$ Hx
    dsimp only [LAstPost.lupd, LUpd1]
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hb] Hupd_b
    iintro Hx'; iapply Hb $$ %d %th' Hx'
  · ihave Hc := ctrl_and4_4 $$ Hex
    iintro %d %th' Hx
    ihave Hupd_c := hcw d th' $$ Hx
    dsimp only [LAstPost.lupd, LUpd1]
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hc] Hupd_c
    iintro Hx'; iapply Hc $$ %d %th' Hx'

end ControlCoreHelpers

end Aeneas.IrisWP
