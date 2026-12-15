/-
  Wave-3C `M60` Companion (Phase-2 Pre-Staged): Control-Flow Interfaces, `LAstWPHdr` Loop Rules,
  & `wpWith` Helpers (`Proofs.Aeneas.IrisWP.StmtSoundControlCore`).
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
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy
  IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp
  DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.MiniRust.LLBC.Reg

@[simp] theorem reg_eraseStatementList_eq_map :
    ∀ (ss : List MiniRust.LLBC.Reg.Statement), eraseStatementList ss = ss.map Statement.erase
  | [] => rfl
  | s :: ss => congrArg (Statement.erase s :: ·) (reg_eraseStatementList_eq_map ss)

@[simp] theorem reg_eraseBlockList_eq_map :
    ∀ (bs : List MiniRust.LLBC.Reg.Block), eraseBlockList bs = bs.map Block.erase
  | [] => rfl
  | b :: bs => congrArg (Block.erase b :: ·) (reg_eraseBlockList_eq_map bs)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonLocalDomInv`, `CharonSimInvCtrl`, `charonCtrlAstPost`, & Leaf Contracts -/

section ControlInterfaces

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure local-index & stack-frame domain invariant threaded from function entry through control
    flow to `.Return` (`FnSoundDropGlue.SymEvalStmtsSoundHyp`), including allocation of return slot
    `0` (`[P1-3]`). -/
def CharonLocalDomInv (Ω : SymState) (fr : StackFrame (BasicMem T)) : Prop :=
  (∀ x s, Ω.getLocal? x = some s → x < UInt32.size) ∧
  (∀ l ptr, fr.locals.get l = some ptr → ∃ x s, Ω.getLocal? x = some s ∧ l = ⟨mkName x⟩) ∧
  (∃ ret_ptr, fr.locals.get { raw := mkName 0 } = some ret_ptr)

theorem CharonLocalDomInv.of_sameKeys {Ω Ω' : SymState} {fr : StackFrame (BasicMem T)}
    (hdom : CharonLocalDomInv Ω fr)
    (hkeys : ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome) :
    CharonLocalDomInv Ω' fr := by
  refine ⟨fun x s hx => ?_, fun l ptr hget => ?_, hdom.2.2⟩
  · have his : (Ω.getLocal? x).isSome = true := by rw [← hkeys x, hx]; rfl
    obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp his
    exact hdom.1 x s₀ hs₀
  · obtain ⟨x, s₀, hs₀, rfl⟩ := hdom.2.1 l ptr hget
    have his' : (Ω'.getLocal? x).isSome = true := by rw [hkeys x, hs₀]; rfl
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp his'
    exact ⟨x, s', hs', rfl⟩

/-- Combined Phase-2 Wave-3C control-flow simulation invariant bundling strict No-UB
    (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝`), `⌜CharonLocalDomInv Ω fr⌝`,
    `CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin`, and `NaPool ci.γt (↑unsyncN)`. -/
noncomputable def CharonSimInvCtrl
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    ⌜CharonLocalDomInv Ω fr⌝ ∗
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin ∗
    NaPool ci.γt (↑unsyncN))

/-- Extract the pure strict-No-UB obligation from `CharonSimInvCtrl` while retaining it. -/
theorem charonSimInvCtrl_noUb {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {env_exec : SymExecEnv sc.ctx} {extPin : CharonExtPinHook T GF sc} :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗ CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin := by
  unfold CharonSimInvCtrl; iintro ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hdom
  iframe Hcsi Hpool

/-- Extract `CharonLocalDomInv Ω fr` from `CharonSimInvCtrl` while retaining it. -/
theorem charonSimInvCtrl_localDom {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {env_exec : SymExecEnv sc.ctx} {extPin : CharonExtPinHook T GF sc} :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ⊢@{IProp GF}
      ⌜CharonLocalDomInv Ω fr⌝ ∗ CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin := by
  unfold CharonSimInvCtrl; iintro ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
  isplitr; · ipureintro; exact hdom
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hdom
  iframe Hcsi Hpool

/-- Direct bridge connecting `StmtSoundBasic.CharonSimInv` + `⌜CharonLocalDomInv Ω fr⌝`
    1-to-1 with `CharonSimInvCtrl ... extPin` + framed `pinInv`. -/
theorem charonSimInvCtrl_bridge_4conj {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗ ⌜CharonLocalDomInv Ω fr⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin ∗ NaPool ci.γt (↑unsyncN) ∗ pinInv) ⊣⊢@{IProp GF}
    iprop(CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗ pinInv) := by
  unfold CharonSimInvCtrl; isplit
  · iintro ⟨%hNoUb, %hdom, Hcsi, Hpool, Hpin⟩
    isplitl [Hcsi Hpool]
    · isplitr; · ipureintro; exact hNoUb
      isplitr; · ipureintro; exact hdom
      iframe Hcsi Hpool
    · iexact Hpin
  · iintro ⟨⟨%hNoUb, %hdom, Hcsi, Hpool⟩, Hpin⟩
    isplitr; · ipureintro; exact hNoUb
    isplitr; · ipureintro; exact hdom
    iframe Hcsi Hpool Hpin

/-- Transport `CharonSimInvCtrl` across `Thread.SameRuntime` (which preserves `fr.locals` & `extPin`). -/
theorem charonSimInvCtrl_sameRuntime {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {fr : StackFrame (BasicMem T)} {th' : Thread (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {extPin : CharonExtPinHook T GF sc}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } th') :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ fr' : StackFrame (BasicMem T),
        ⌜th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInvCtrl sc ci TermPost fr' Ω env_exec extPin := by
  rcases hsame with ⟨callers', fr₁, fr', up', h1, h2, hfunc, hloc, _, _⟩
  injection h1 with hstk1 _ hu1
  rcases List.append_inj' hstk1.symm rfl with ⟨hcall_eq, hfr⟩
  subst hcall_eq; injection hfr with hfr_eq; cases hfr_eq; subst hu1
  unfold CharonSimInvCtrl; iintro ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
  iexists fr'; isplitr; · ipureintro; exact h2
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact ⟨hdom.1, fun l ptr hg => hdom.2.1 l ptr (hloc ▸ hg), hloc ▸ hdom.2.2⟩
  isplitl [Hcsi]
  · iapply (CharonStateInterp_frame sc ci.γt ci.γf (fr := fr) (fr' := fr') Ω env_exec
      (fun _ => by unfold FramePreservesLocal; rw [hfunc, hloc]; exact ⟨rfl, rfl⟩) extPin)
    iexact Hcsi
  · iexact Hpool

/-- Extract `(ret_ptr, hget0, fr.func = ctx.mfn, specMapSorted fr.locals)` from `AstState` + `CharonSimInvCtrl`. -/
theorem charonSimInvCtrl_fr_ret0 {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {ss : List MiniRust.LLBC.Statement} (st : AstState T ctx ci ss)
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {extPin : CharonExtPinHook T GF sc}
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr ∧
          fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ ∗
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin := by
  obtain ⟨fr_s, hst_s, hfn_s, _, _, hsort_s, _⟩ := st.exists_frame
  have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hst_s)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
  rcases h1 with ⟨rfl, _⟩; unfold CharonSimInvCtrl; iintro ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
  obtain ⟨ret_ptr, hret0⟩ := hdom.2.2; iexists ret_ptr
  isplitr; · ipureintro; exact ⟨hret0, hfn_s, hsort_s⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hdom
  iframe Hcsi Hpool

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
    `ret`) into `CharonSimInvCtrl ... extPin` + `Φ_ex`. -/
@[reducible] noncomputable def charonCtrlAstPost
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (post : SymPost) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : LAstPost T GF where
  normal th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get .cont_normal = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' extPin ∗
      Φ_ex (.normal env'))
  ret th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get .ret = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' extPin ∗
      Φ_ex (.ret env'))
  abort _ := TermPost .Abort
  brk d th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get (.brk d) = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        AstThreadAtEntry ctx ci th' ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' extPin ∗
      Φ_ex (.brk d env'))
  cont d th' :=
    iprop(∃ (Ω' : SymState) (fr' : StackFrame (BasicMem T)) (env' : SymExecEnv sc.ctx),
      ⌜post.get (.cont_loop d) = some Ω' ∧
        th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                state := .Enabled, unwind_payloads := ci.up } ∧
        AstThreadAtEntry ctx ci th' ∧
        fr'.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr'.locals⌝ ∗
      CharonSimInvCtrl sc ci TermPost fr' Ω' env' extPin ∗
      Φ_ex (.contLoop d env'))

/-- Predicate classifying stepping basic statements delegated to `M59` (`StmtSoundBasic`).
    Zero-step parameter/return storage skips (`loc ≤ argCount`) are handled directly in `M60`. -/
def isBasicCharonStmt (argCount : Nat) : MiniRust.LLBC.Reg.Statement → Prop
  | .Assign .. | .SetDiscriminant .. | .PlaceMention .. => True
  | .StorageLive loc | .StorageDead loc => loc > argCount
  | _ => False

/-- Computable classifier for 0-step structured LLBC statements (`Nop` and preallocated
    parameter/return `StorageLive`/`StorageDead` skips). -/
def isZeroStepStmt (argCount : Nat) : MiniRust.LLBC.Reg.Statement → Bool
  | .Nop => true
  | .StorageLive loc | .StorageDead loc => Bool.or (loc == 0) (decide (loc ≤ argCount))
  | _ => false

/-- Computable classifier for `.Return`. -/
def isReturnCharonStmt : MiniRust.LLBC.Reg.Statement → Bool
  | .Return => true
  | _ => false

/-- Computable check recognizing statement lists whose head executes 0 CFG steps before `.Return`. -/
def stmtsNoStepReturn (argCount : Nat) : List MiniRust.LLBC.Reg.Statement → Bool
  | [] => false
  | s :: ss =>
    isReturnCharonStmt s || (isZeroStepStmt argCount s && stmtsNoStepReturn argCount ss)

/-- CPS return continuation consumed directly by `SymEval.return` (`last_return_general` /
    `stmtSound_return`), universally quantified over `laPost_r` so early `return`s inside
    switches and loops compose without requiring `AstExitsMatch.ret`. -/
@[reducible] noncomputable def CharonRetHandler
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (post : SymPost) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
      (st_ret : AstState T ctx ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
      (Ω_end : SymState) (laPost_r : LAstPost T GF),
    ⌜post.get .ret = some Ω_end ∧
      st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
      fr_end.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
    CharonSimInvCtrl sc ci TermPost fr_end Ω_end env_end extPin -∗
    Φ_ex (.ret env_end) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret)

/-- 4-way additive (`∧`) exit handler bundle for a statement list (`normal`, `ret`, `brk`, `cont`). -/
@[reducible] noncomputable def CharonStmtsExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (post : SymPost) (laPost : LAstPost T GF)
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop((∀ th', (charonCtrlAstPost sc ctx ci TermPost post Φ_ex extPin).normal th' -∗ laPost.normal th') ∧
    CharonRetHandler sc ctx ci TermPost post Φ_ex extPin ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_ex extPin).brk d th' -∗ laPost.brk d th') ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_ex extPin).cont d th' -∗ laPost.cont d th'))

/-- 4-way additive (`∧`) exit handler bundle for a single statement (`Hk` normal continuation into
    `rest`, plus `ret`, `brk`, `cont`). -/
@[reducible] noncomputable def CharonStmtExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (rest : List MiniRust.LLBC.Statement)
    (post : SymPost) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop((∀ th' (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
      (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
      LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest) ∧
    CharonRetHandler sc ctx ci TermPost post Φ_s extPin ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).brk d th' -∗ laPost.brk d th') ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).cont d th' -∗ laPost.cont d th'))

/-- Sub-statement closure property for static statement-tree well-formedness predicates
    threaded through `.Loop` and `.Switch` in `SymEval` induction. -/
def StmtPredClosed (P : MiniRust.LLBC.Reg.Statement → Prop) : Prop :=
  (∀ b, P (.Loop b) → ∀ s ∈ b.statements, P s) ∧
  (∀ d brs, P (.Switch d brs) → ∀ b ∈ brs, ∀ s ∈ b.statements, P s)

theorem stmtPredClosed_true : StmtPredClosed (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- `SymEval` inductive hypothesis bundle covering `ReorgWithEnv`, `StateRelWithEnv`, stepping
    basic statements (`M59`), drop statements & 2-statement `shallowBoxDrop` (`M61`), calls (`M63`),
    and `ExpandSymEnum` (`M56`) + switch scrutinee evaluation (`M57`), threading `extPin` and
    optional static statement-tree well-formedness `stmtWf`. -/
structure ControlLeafHyps
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (P_ctx : IProp GF := iprop(emp))
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Type 2 where
  reorg_sound :
    ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Φ : SymExecEnv sc.ctx → IProp GF),
      ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin)

  stateRel_sound :
    ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Φ : SymExecEnv sc.ctx → IProp GF),
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin)

  basic_stmt_sound :
    ∀ {Ω : SymState} {s : MiniRust.LLBC.Reg.Statement} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (s.erase :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      isBasicCharonStmt ctx.sb.argCount s →
      stmtWf s →
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω (.stmt s) post it_s →
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (s.erase :: rest) laPost st

  drop_stmt_sound :
    ∀ {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
      {kind : DropKind} {uw : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase kind uw.erase :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      stmtWf (.Drop pl fnPtr kind uw) →
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s →
      □ P_ctx -∗
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase kind uw.erase :: rest) laPost st

  shallowBoxDrop_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
      {rest : List MiniRust.LLBC.Statement} {laPost : LAstPost T GF}
      (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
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
        □ P_ctx -∗
        ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
            (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Φ env₃ -∗
              CharonSimInvCtrl sc ci TermPost fr' Ω₃ env₃ extPin -∗
              LAstWP ctx ci TermPost ci.entryMask rest laPost st')) -∗
        LAstWP ctx ci TermPost ci.entryMask
          (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) laPost st

  call_stmt_sound :
    ∀ {Ω : SymState} {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place}
      {uw : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      stmtWf (.Call c dest uw) →
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω (.stmt (.Call c dest uw)) post it_s →
      □ P_ctx -∗
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) laPost st

  evalBool_scrut_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (op : MiniRust.LLBC.Reg.Operand) (v_s : SymVal)
        (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)))
        (mOp : PolyValueExpr) (mmOp : ValueExpr),
        EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar .Bool) Ω₁ it_s →
        ((∃ d brs, stmtWf (.Switch d brs) ∧ op = d.scrutinee) ∨
          (∃ a uw, stmtWf (.Assert a uw) ∧ op = a.cond)) →
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
          (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
          (∀ env₁ a_b,
            ⌜v_s = .bool (cast sc.ctx.carrier_bool a_b) ∨ (∃ σ, v_s = .sym σ (.scalar .Bool))⌝ -∗
            Ψ (env₁, a_b) -∗
            CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extPin -∗
            Φ (.Bool (cast sc.ctx.carrier_bool a_b)) .Bool) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmOp Φ

  evalIntOrChar_scrut_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (op : MiniRust.LLBC.Reg.Operand) (v_s : SymVal) (ity : IntegerTy)
        (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))))
        (mScrut : PolyValueExpr) (mmScrut : ValueExpr),
        EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar (.Integer ity)) Ω₁ it_s →
        (∃ d brs, stmtWf (.Switch d brs) ∧ op = d.scrutinee) →
        SwitchScrutLowers ctx.krate ctx.ptrSize pc.bundle op.erase mScrut →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mScrut mmScrut →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
          (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))) → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
          (∀ env₁ a_i sv n,
            ⌜carrierToScalarVal? sc.ctx (.Integer ity) a_i = some sv ∧
              sv.intVal? = some n⌝ -∗
            Ψ (env₁, a_i) -∗
            CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extPin -∗
            ∀ ty_m, Φ (.Int n) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmScrut Φ

  evalEnumDiscr_concrete_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (t : SymReadTarget)
        (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) (adtTy : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
        ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
        (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
        isEnumPlaceTy ctx.krate pl.ty.erase = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extPin -∗ ∀ ty_m, Φ (.Int disc) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ

  expandSymEnum_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_scrut : SymHole)
        (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy)
        (cs : List Int) (trs : List SymTraitRef) (enumBranches : List ExpandEnumBranch)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_scrut →
        (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
          h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) →
        ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
        (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
        isEnumPlaceTy ctx.krate pl.ty.erase = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          (∀ env₁,
            (env₁.vals σ (.adt tyId rs ts cs trs) = none ∨
              (∃ a_enum, env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
                sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = none) ∨
              (∃ a_enum vid d p_ft,
                env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
                sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, p_ft) ∧
                enumBranches.find? (fun b => b.disc == d) = none)) →
            Ψ env₁ ⊢@{IProp GF} |={⊤}=> ⌜False⌝) →
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁ a_enum vid d p_ft (br : ExpandEnumBranch) (Γ_br : SymValEnv sc.ctx),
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
                | _ => env₁).withVals (fun _ => Γ_br)) extPin -∗
            ∀ ty_m, Φ (.Int d) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ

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
    {extPin : CharonExtPinHook T GF sc}
    (relSound : ∀ {Ω Ω' : SymState}
        {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin))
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
    (∀ th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner extPin).normal th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex extPin).normal th')) ∧
    (∀ th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner extPin).ret th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex extPin).ret th')) ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner extPin).brk d th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex extPin).brk d th')) ∧
    (∀ d th', (charonCtrlAstPost sc ctx ci TermPost post₁ Φ_inner extPin).cont d th' ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        ((charonCtrlAstPost sc ctx ci TermPost post₂ Φ_ex extPin).cont d th')) := by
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
    {s : MiniRust.LLBC.Reg.Statement} {rest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci (s.erase :: rest)}
    (hzero : isZeroStepStmt ctx.sb.argCount s = true) :
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      LAstWPHdr ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWPHdr ctx ci TermPost F (s.erase :: rest) post st := by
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
    {tbl : MiniRust.Poly.MonoTables} {env : MonoEnv} {target : Nat} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env (.Goto target) mt) :
    mt = .Goto { raw := mkName target } := by
  cases ht; rfl

private theorem ctrl_termInst_abort0_eq {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MiniRust.Poly.MonoTables} {env : MonoEnv} {mt : Terminator}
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
    simp [Thread.curFrame, SpecList.last, _root_.Option.unwrapM]; rfl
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
    (tbl : MiniRust.Poly.MonoTables) (env : MonoEnv) (id : PolyTyId) (it : IntType) {isPtr : Bool}
    (pOp : PolyValueExpr) (mRes : ValueExpr)
    (hget : bundle.polyTypes[id]? = some (.Int it isPtr))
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
          have hgp : getPolyTy? bundle id = .ok (.Int it isPtr) := by
            simp only [getPolyTy?, hlt, ↓reduceDIte, helem]; rfl
          unfold MiniRust.Poly.resolvePoly? at hrp
          rw [hgp] at hrp; dsimp only [Bind.bind, Except.bind] at hrp
          exact ctrl_scalarResolved_bind_ty_eq T' (.Int it) true hrp
      subst hty_eq
      exact ⟨mOp, hvi, hlow.symm⟩

private theorem ctrl_termInst_switch_inv {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MiniRust.Poly.MonoTables} {env : MonoEnv} {pVal : PolyValueExpr} {pCases : List (Int × Nat)}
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
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    Thread (BasicMem T) → IProp GF := fun th' =>
  iprop((charonCtrlAstPost sc ctx ci TermPost post_sw Φ_s extPin).normal th' ∗
    (∀ th_b (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th_b st_rest.th⌝ -∗
      (charonCtrlAstPost sc ctx ci TermPost post_sw Φ_s extPin).normal th_b -∗
      LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest))

theorem stmtExits_to_switchBranch
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (rest : List MiniRust.LLBC.Statement)
    (post_sw : SymPost) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s extPin ⊢@{IProp GF}
    CharonStmtsExits sc ctx ci TermPost post_sw
      (LAstPost.switchBranch (charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s extPin) laPost)
      Φ_s extPin := by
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
    {extPin : CharonExtPinHook T GF sc}
    (relSound : ∀ {Ω Ω' : SymState}
        {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin))
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hweak : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (laPost : LAstPost T GF) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtsExits sc ctx ci TermPost post₂ laPost Φ_ex extPin ⊢@{IProp GF}
    CharonStmtsExits sc ctx ci TermPost post₁ (laPost.lupd ctx ci ci.entryMask)
      (fun ex => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (symWeakenCont xf ex) Φ_ex) extPin := by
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
    {extPin : CharonExtPinHook T GF sc}
    (relSound : ∀ {Ω Ω' : SymState}
        {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin))
    (rest : List MiniRust.LLBC.Statement)
    {post₁ post₂ : SymPost}
    {xf : SymOutcome → SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hweak : SymPostRefines krate sc.opaqueAdts sc.ctx sc.sglobSig post₁ post₂ xf)
    (laPost : LAstPost T GF) (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtExits sc ctx ci TermPost rest post₂ laPost Φ_s extPin ⊢@{IProp GF}
    CharonStmtExits sc ctx ci TermPost rest post₁ (laPost.lupd ctx ci ci.entryMask)
      (fun ex => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (symWeakenCont xf ex) Φ_s) extPin := by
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

/-! ## Section 4: `SymEvalCanonical`, `Switch` Guard Predicates, & Pure AST Helpers -/

section ControlSwitchAndCanonical

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Guarded bool-switch scrutinee type obligation (`Nonempty (AstState ...)`). -/
@[reducible] def CharonSwitchBoolTyHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx) : Prop :=
  ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Reg.Block)
      (rest : List MiniRust.LLBC.Statement),
    Nonempty (AstState T ctx ci ((Statement.Switch data branches).erase :: rest)) →
    (∃ Ω Ω₁ it_s v_s,
      EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s) →
    operandTy data.scrutinee.erase = .Scalar .Bool

/-- Guarded bool-switch target-block alignment obligation (`Nonempty (AstState ...)` +
    `operandTy data.scrutinee.erase = .Scalar .Bool`). -/
@[reducible] def CharonSwitchBoolTgtHyp
    {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (krate : Crate) : Prop :=
  ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Reg.Block)
      (rest : List MiniRust.LLBC.Statement) (b : Bool) (blk : MiniRust.LLBC.Reg.Block),
    Nonempty (AstState T ctx ci ((Statement.Switch data branches).erase :: rest)) →
    operandTy data.scrutinee.erase = .Scalar .Bool →
    branches[switchTargetIdx data.branches data.fallback (fun c =>
      match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false)]? = some blk →
    (eraseBlockList branches)[astSwitchTarget ctx.krate data.erase (if b then 1 else 0)]? = some blk.erase

/-- Guarded int/enum-switch target-block alignment obligation (`Nonempty (AstState ...)`). -/
@[reducible] def CharonSwitchIntTgtHyp
    {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (krate : Crate) : Prop :=
  ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Reg.Block)
      (rest : List MiniRust.LLBC.Statement) (iv : Int) (blk : MiniRust.LLBC.Reg.Block),
    Nonempty (AstState T ctx ci ((Statement.Switch data branches).erase :: rest)) →
    branches[switchTargetIdx data.branches data.fallback (fun c =>
      match constExprMatchInt? krate c with | some n => n == iv | none => false)]? = some blk →
    (eraseBlockList branches)[astSwitchTarget ctx.krate data.erase iv]? = some blk.erase

/-- `CharonSimInvCtrl`-guarded enum-switch place type obligation (`[P1-SSC-VAC-1]`), tying
    the concrete/symbolic `.adt`/`.variant` witness `Ω₀` to `CharonSimInvCtrl` so a synthetic
    unbacked `Ω₀` cannot spoof an enum scrutinee on a bool/int switch. -/
@[reducible] def CharonSwitchEnumTyHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Reg.Block)
      (rest : List MiniRust.LLBC.Statement) (pl : MiniRust.LLBC.Reg.Place),
    Nonempty (AstState T ctx ci ((Statement.Switch data branches).erase :: rest)) →
    stmtWf (.Switch data branches) →
    data.scrutinee = .Copy pl →
    ∀ (fr : StackFrame (BasicMem T)) (Ω₀ : SymState) (env_exec : SymExecEnv sc.ctx),
      ((∃ Ω₁ sp t tyId vid disc fs adtTy it_pl,
          EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ pl sp Ω₁ it_pl ∧
          PlaceBoundsOk Ω₁ sp ∧ ResolvePlaceRead Ω₁ sp t ∧
          ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy) ∨
       (∃ Ω₁ sp h_scrut tyId σ rs ts cs trs enumBranches it_pl,
          EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ pl sp Ω₁ it_pl ∧
          PlaceBoundsOk Ω₁ sp ∧ ResolvePlace Ω₁ sp h_scrut ∧
          (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
           h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) ∧
          ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)) →
      CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec extPin ⊢@{IProp GF}
        ⌜isEnumPlaceTy ctx.krate pl.ty.erase = true⌝

/-- Guarded monomorphized enum lowering obligation (`Nonempty (AstState ...)` +
    `stmtWf (.Switch data branches)` + `isEnumPlaceTy ctx.krate p.ty.erase = true`). -/
@[reducible] def CharonSwitchEnumMHyp {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Reg.Block)
      (rest : List MiniRust.LLBC.Statement) (p : MiniRust.LLBC.Reg.Place) ptId mPt,
    Nonempty (AstState T ctx ci ((Statement.Switch data branches).erase :: rest)) →
    stmtWf (.Switch data branches) →
    data.scrutinee = .Copy p →
    isEnumPlaceTy ctx.krate p.ty.erase = true →
    TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty.erase ptId →
    MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
    ∃ variants dt d sz al, mPt = .Enum variants dt d sz al

/-- Target discriminator ensuring `reorgPre`, `stateRelPre`, and `postWeaken` only wrap `.stmt` or `.stmts`
    (never discarding `xf` on ignored `.intArms`/`.enumArms` list builders). -/
def isStmtOrStmtsTarget {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} : SymEvalTarget ctx → Bool
  | .stmt _ | .stmts _ => true
  | .intArms .. | .enumArms .. => false

/-- Canonical `SymEval` derivation in which `.intArms` and `.enumArms` are constructed purely from
    `intArmsNil`/`intArmsCons` and `enumArmsNil`/`enumArmsCons` while `reorgPre`, `stateRelPre`,
    and `postWeaken` wrap `.stmt` or `.stmts` (`htgt : isStmtOrStmtsTarget tgt = true`). -/
inductive SymEvalCanonical (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (argCount : Nat) :
    SymState → SymEvalTarget ctx → SymPost →
    (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) → Prop where
  | basicLeaf {Ω : SymState} {s : MiniRust.LLBC.Reg.Statement} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hbasic : isBasicCharonStmt argCount s)
      (hsym : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) post it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) post it_s
  | storageLiveParam {Ω : SymState} {loc : LocalId} {v : SymVal} {post : SymPost}
      (hle : loc ≤ argCount)
      (hlive : Ω.getLocal? loc = some (.live v))
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageLive loc)) post (fun env => pure (.normal env))
  | storageDeadParam {Ω : SymState} {loc : LocalId} {post : SymPost}
      (hle : loc ≤ argCount)
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageDead loc)) post (fun env => pure (.normal env))
  | dropLeaf {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
      {kind : DropKind} {uw : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hsym : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s
  | callLeaf {Ω : SymState} {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place}
      {uw : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hsym : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Call c dest uw)) post it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Call c dest uw)) post it_s
  | «assert» {Ω Ω₁ : SymState} {data : AssertData} {uw : MiniRust.LLBC.Reg.Block}
      {v_c : SymVal} {it_c : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {post : SymPost}
      (hcond : EvalOperand krate opaqueAdts ctx sglob Ω data.cond v_c (.scalar .Bool) Ω₁ it_c)
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Assert data uw)) post
        (fun env => do
          let (env₁, a_b) ← it_c env
          let b : Bool := cast ctx.carrier_bool a_b
          if b == data.expected then pure (.normal env₁)
          else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
          else Aeneas.ITree.panic)
  | panicStmt {Ω : SymState} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Panic c uw)) post (fun _ => Aeneas.ITree.panic)
  | switchConcreteBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
      {v_s : SymVal} {b : Bool} {blk : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_br : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s)
      (hbool : v_s = .bool b)
      (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false)]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω₁ (.stmts blk.statements) post it_br) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do let (env₁, _) ← it_s env; it_br env₁)
  | switchSymBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
      {σ : SymId} {blkT blkF : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_T it_F : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee (.sym σ (.scalar .Bool)) (.scalar .Bool) Ω₁ it_s)
      (hgetT : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == 1 | none => false)]? = some blkT)
      (hgetF : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == 0 | none => false)]? = some blkF)
      (hbrT : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkT.statements) post it_T)
      (hbrF : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkF.statements) post it_F) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let (env₁, a_b) ← it_s env
          let b : Bool := cast ctx.carrier_bool a_b
          if b then it_T env₁ else it_F env₁)
  | intArmsNil {Ω₁ : SymState} {allBranches : List MiniRust.LLBC.Reg.Block} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms [] allBranches []) post (fun env => pure (.normal env))
  | intArmsCons {Ω₁ : SymState} {c : ConstExpr} {brIdx : Nat} {rest : List (ConstExpr × Nat)}
      {allBranches : List MiniRust.LLBC.Reg.Block} {k : Int} {blk : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_k it_rest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hk : constExprMatchInt? krate c = some k)
      (hblk : allBranches[brIdx]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_k)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms rest allBranches restArms) post it_rest) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms ((c, brIdx) :: rest) allBranches ((k, it_k) :: restArms)) post (fun env => pure (.normal env))
  | switchInt {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
      {v_s : SymVal} {ity : IntegerTy} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_arms : List (Int × (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign it_def : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {blk_d : MiniRust.LLBC.Reg.Block}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar (.Integer ity)) Ω₁ it_s)
      (harms : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms data.branches branches it_arms) post it_arms_ign)
      (hget_d : branches[data.fallback]? = some blk_d)
      (hdef : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk_d.statements) post it_def) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let (env₁, a_i) ← it_s env
          match carrierToScalarVal? ctx (.Integer ity) a_i with
          | some sv =>
            match sv.intVal? with
            | some n =>
              match it_arms.find? (fun p => p.1 == n) with
              | some (_, it_k) => it_k env₁
              | none => it_def env₁
            | none => Aeneas.ITree.ub "non-integer scalar in switchInt"
          | none => Aeneas.ITree.ub "invalid scalar carrier in switchInt")
  | switchEnumConcrete {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
      {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal}
      {adtTy : SymTy} {blk : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_br : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hcopy : data.scrutinee = .Copy pl)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy)
      (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == disc | none => false)]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do let env₁ ← it_pl env; it_br env₁)
  | enumArmsNil {Ω : SymState} (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List MiniRust.LLBC.Reg.Block) {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms [] dataBranches fallback allBranches []) post (fun env => pure (.normal env))
  | enumArmsCons {Ω : SymState} {br : ExpandEnumBranch} {rest : List ExpandEnumBranch}
      {dataBranches : List (ConstExpr × Nat)} {fallback : Nat} {allBranches : List MiniRust.LLBC.Reg.Block}
      {blk : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {it_br it_rest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hblk : allBranches[switchTargetIdx dataBranches fallback (fun c =>
        match constExprMatchInt? krate c with | some n => n == br.disc | none => false)]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        br.state (.stmts blk.statements) post it_br)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms rest dataBranches fallback allBranches restArms) post it_rest) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms (br :: rest) dataBranches fallback allBranches
          ((br.disc, fun fieldVals env =>
            match bindSymPairsTyped? ctx br.fields fieldVals env.vals with
            | some Γ_br => it_br (env.withVals (fun _ => Γ_br))
            | none => Aeneas.ITree.ub "enum field mismatch") :: restArms)) post
        (fun env => pure (.normal env))
  | switchEnumSym {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
      {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_scrut : SymHole} {tyId : TypeDeclId}
      {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {enumBranches : List ExpandEnumBranch}
      {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {post : SymPost}
      (hcopy : data.scrutinee = .Copy pl)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_scrut)
      (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
        h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
      (hexp : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
      (harms : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.enumArms enumBranches data.branches data.fallback branches it_arms) post it_arms_ign) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let env₁ ← it_pl env
          match env₁.vals σ (.adt tyId rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing sym enum"
          | some a_enum =>
            match ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
            | none => Aeneas.ITree.ub "invalid enum variant"
            | some (_vid, d, ⟨fieldTys, tup⟩) =>
              let env₁' := match h_scrut.read? Ω₁ with
                | some (.symB _ _) =>
                  match enumBranches.find? (fun br => br.disc == d) with
                  | some br =>
                    prePackAdtBacks ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
                  | none => env₁
                | _ => env₁
              match it_arms.find? (fun p => p.1 == d) with
              | some (_, it_br_fn) => it_br_fn (unpackRightProd ctx fieldTys tup) env₁'
              | none => Aeneas.ITree.ub "missing sym enum arm")
  | loop {Ω Ω_inv : SymState} {body : MiniRust.LLBC.Reg.Block} {post : SymPost}
      {xf_init : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it_body : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hinit : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω_inv xf_init)
      (hbody : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Loop body)) post
        (fun env => do
          let env_inv ← xf_init env
          Aeneas.ITree.loop (fun env_cur => do
            match ← it_body env_cur with
            | .normal env' => pure (.inl env')
            | .contLoop 0 env' => pure (.inl env')
            | .brk 0 env' => pure (.inr (.normal env'))
            | .brk (d + 1) env' => pure (.inr (.brk d env'))
            | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
            | .ret env' => pure (.inr (.ret env'))) env_inv)
  | «break» {Ω : SymState} (d : Nat) {post : SymPost}
      (hpost : post.get (.brk d) = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Break d)) post (fun env => pure (.brk d env))
  | «continue» {Ω : SymState} (d : Nat) {post : SymPost}
      (hpost : post.get (.cont_loop d) = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Continue d)) post (fun env => pure (.contLoop d env))
  | «return» {Ω : SymState} {v_ret : SymVal} {post : SymPost}
      (hlive : Ω.getLocal? 0 = some (.live v_ret))
      (howned : v_ret.isOwnedReturned = true)
      (hpost : post.get .ret = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .Return) post (fun env => pure (.ret env))
  | unwindTerminate {Ω : SymState} (fid : FunDeclId) {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.UnwindTerminate fid)) post (fun _ => Aeneas.ITree.panic)
  | unwindResume {Ω : SymState} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .UnwindResume) post (fun _ => Aeneas.ITree.panic)
  | undefinedBehavior {Ω : SymState} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .UndefinedBehavior) post (fun _ => Aeneas.ITree.ub "LLBC UndefinedBehavior")
  | nop {Ω : SymState} {post : SymPost}
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .Nop) post (fun env => pure (.normal env))
  | unsupported {Ω : SymState} (tag : String) {post : SymPost}
      (hpost : post.normal? = none) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Unsupported tag)) post (fun _ => Aeneas.ITree.ub ("LLBC Unsupported: " ++ tag))
  | nil {Ω : SymState} {post : SymPost}
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts []) post (fun env => pure (.normal env))
  | cons {Ω Ω_mid : SymState} {s : MiniRust.LLBC.Reg.Statement} {ss : List MiniRust.LLBC.Reg.Statement}
      {post : SymPost}
      {it_s it_ss : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hs : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt s) (post.withNormal Ω_mid) it_s)
      (hss : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω_mid (.stmts ss) post it_ss) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (s :: ss)) post
        (fun env => do
          match ← it_s env with
          | .normal env' => it_ss env'
          | .brk d env' => pure (.brk d env')
          | .contLoop d env' => pure (.contLoop d env')
          | .ret env' => pure (.ret env'))
  | consDiverge {Ω : SymState} {s : MiniRust.LLBC.Reg.Statement} {ss : List MiniRust.LLBC.Reg.Statement}
      {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hs : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt s) { post with normal? := none } it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (s :: ss)) post it_s
  | shallowBoxDrop {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
      {rest : List MiniRust.LLBC.Reg.Statement} {post : SymPost}
      {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
      {it_b it_tmp it_dest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
      {it_rest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hdropCall : isShallowBoxDropCall krate c.func = true)
      (hargs : c.args = [.Move tmpPl])
      (hb_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω bPl sp_b Ω_b it_b)
      (hb_bounds : PlaceBoundsOk Ω_b sp_b) (hb_res : ResolvePlace Ω_b sp_b h_b)
      (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true) (hb_notInShr : h_b.insideLoanShr = false)
      (hb_ty : placeSymTy? krate ctx.aliasFuel bPl = some (.box innerTy))
      (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
      (htmp_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
      (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc))
      (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
      (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true) (htmp_notInShr : h_tmp.insideLoanShr = false)
      (htmp_ty : ∃ ρ, placeSymTy? krate ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
      (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
      (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
      (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
      (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
      (hdest_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest)
      (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest)
      (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest)
      (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true) (hdest_notInShr : h_dest.insideLoanShr = false)
      (hdest_ty : placeSymTy? krate ctx.aliasFuel destPl = some .unit)
      (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
      (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
      (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω₃ (.stmts rest) post it_rest) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest)) post
        (fun env => do
          let env₁ ← it_b env
          let env₂ ← it_tmp env₁
          let env₃ ← it_dest env₂
          it_rest env₃)
  | reorgPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (htgt : isStmtOrStmtsTarget tgt = true)
      (hreorg : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω' tgt post it) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post (fun env => xf env >>= it)
  | stateRelPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (htgt : isStmtOrStmtsTarget tgt = true)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω' tgt post it) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post (fun env => xf env >>= it)
  | postWeaken {Ω : SymState} {tgt : SymEvalTarget ctx} {post₁ post₂ : SymPost}
      {xf : SymOutcome → SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (htgt : isStmtOrStmtsTarget tgt = true)
      (hbody : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post₁ it)
      (hweak : SymPostRefines krate opaqueAdts ctx sglob post₁ post₂ xf) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post₂
        (fun env => do
          match ← it env with
          | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
          | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
          | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
          | .ret env' => do let env'' ← xf .ret env'; pure (.ret env''))

/-- Every `SymEvalCanonical` derivation projects directly to `Aeneas.Sym.SymEval`. -/
theorem SymEvalCanonical.toSymEval {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (h : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it) :
    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it := by
  have htgtRev : ∀ {t : SymEvalTarget ctx}, isStmtOrStmtsTarget t = true → t.isStmtOrStmts = true :=
    fun {t} ht => by cases t <;> exact ht
  induction h with
  | basicLeaf _ hsym => exact hsym
  | storageLiveParam hle hlive hpost => exact .storageLiveParam hle hlive hpost
  | storageDeadParam hle hpost => exact .storageDeadParam hle hpost
  | dropLeaf hsym => exact hsym
  | callLeaf hsym => exact hsym
  | «assert» hcond hpost => exact .assert hcond hpost
  | panicStmt => exact .panicStmt
  | switchConcreteBool hscrut hbool hget _ ih => exact .switchConcreteBool hscrut hbool hget ih
  | switchSymBool hscrut hgetT hgetF _hbrT _hbrF ihT ihF => exact .switchSymBool hscrut hgetT hgetF ihT ihF
  | intArmsNil => exact .intArmsNil
  | intArmsCons hk hblk _ _ ih_br ih_rest => exact .intArmsCons hk hblk ih_br ih_rest
  | switchInt hscrut _ hget_d _ ih_arms ih_def => exact .switchInt hscrut ih_arms hget_d ih_def
  | switchEnumConcrete hcopy hexpr hbounds hres hread hget _ ih =>
    exact .switchEnumConcrete hcopy hexpr hbounds hres hread hget ih
  | enumArmsNil dB fb aB => exact .enumArmsNil dB fb aB
  | enumArmsCons hblk _ _ ih_br ih_rest => exact .enumArmsCons hblk ih_br ih_rest
  | switchEnumSym hcopy hexpr hbounds hres hread hexp _harms ih_arms =>
    exact .switchEnumSym hcopy hexpr hbounds hres hread hexp ih_arms
  | loop hinit _ ih_body => exact .loop hinit ih_body
  | «break» d hpost => exact .break d hpost
  | «continue» d hpost => exact .continue d hpost
  | «return» hlive howned hpost => exact .return hlive howned hpost
  | unwindTerminate fid => exact .unwindTerminate fid
  | unwindResume => exact .unwindResume
  | undefinedBehavior => exact .undefinedBehavior
  | nop hpost => exact .nop hpost
  | unsupported tag hpost => exact .unsupported tag hpost
  | nil hpost => exact .nil hpost
  | cons _ _ ih_s ih_ss => exact .cons ih_s ih_ss
  | consDiverge _ ih_s => exact .consDiverge ih_s
  | shallowBoxDrop a b c d e f g h0 i j k l m n o p q r s t u v w x y z aa ab _hrest ih_rest =>
    exact .shallowBoxDrop a b c d e f g h0 i j k l m n o p q r s t u v w x y z aa ab ih_rest
  | reorgPre htgt hreorg _ ih => exact .reorgPre hreorg ih (htgtRev htgt)
  | stateRelPre htgt hrel _ ih => exact .stateRelPre hrel ih (htgtRev htgt)
  | postWeaken htgt _ hweak ih => exact .postWeaken ih hweak (htgtRev htgt)

/-- Every `Aeneas.Sym.SymEval` derivation converts directly to `SymEvalCanonical`
    (since `SemanticsITreeStmts.SymEval` enforces `tgt.isStmtOrStmts = true` on `reorgPre`,
    `stateRelPre`, and `postWeaken`). -/
theorem SymEval.toCanonical {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (h : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it) :
    SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it := by
  have htgtConv : ∀ {t : SymEvalTarget ctx}, t.isStmtOrStmts = true → isStmtOrStmtsTarget t = true :=
    fun {t} ht => by cases t <;> exact ht
  induction h with
  | assign hs₀ hrv hexpr hb hr hbx hns hrd hnl hty heq hw hp hrel =>
    exact .basicLeaf trivial (.assign hs₀ hrv hexpr hb hr hbx hns hrd hnl hty heq hw hp hrel)
  | setDiscriminant hexpr hb hr hbx hns hrd hnl hdt hno htd hen hvd hfl hw hp hrel =>
    exact .basicLeaf trivial (.setDiscriminant hexpr hb hr hbx hns hrd hnl hdt hno htd hen hvd hfl hw hp hrel)
  | storageLiveExtra hgt hdead hpost hrel =>
    exact .basicLeaf hgt (.storageLiveExtra hgt hdead hpost hrel)
  | storageLiveParam hle hlive hpost =>
    exact .storageLiveParam hle hlive hpost
  | storageDead hgt hbox hty hdead hpost hrel =>
    exact .basicLeaf hgt (.storageDead hgt hbox hty hdead hpost hrel)
  | storageDeadParam hle hpost =>
    exact .storageDeadParam hle hpost
  | placeMention hexpr hbounds hpost =>
    exact .basicLeaf trivial (.placeMention hexpr hbounds hpost)
  | dropConditionalBot hexpr hb hr hbx hbot hp =>
    exact .dropLeaf (.dropConditionalBot hexpr hb hr hbx hbot hp)
  | dropActive valOf hexpr hb hr hbx hns hrd hnl hnb hty hnn hw hp hrel hval =>
    exact .dropLeaf (.dropActive valOf hexpr hb hr hbx hns hrd hnl hnb hty hnn hw hp hrel hval)
  | «assert» hcond hpost => exact .assert hcond hpost
  | call hspec hexpr hb hrP hbx hnsP hrd hnl hty hd hargs hrPo hnsPo heq hw hp hrel =>
    exact .callLeaf (.call hspec hexpr hb hrP hbx hnsP hrd hnl hty hd hargs hrPo hnsPo heq hw hp hrel)
  | panicStmt => exact .panicStmt
  | switchConcreteBool hscrut hbool hget _ ih => exact .switchConcreteBool hscrut hbool hget ih
  | switchSymBool hscrut hgetT hgetF _ _ ihT ihF => exact .switchSymBool hscrut hgetT hgetF ihT ihF
  | intArmsNil => exact .intArmsNil
  | intArmsCons hk hblk _ _ ih_br ih_rest => exact .intArmsCons hk hblk ih_br ih_rest
  | switchInt hscrut _ hget_d _ ih_arms ih_def => exact .switchInt hscrut ih_arms hget_d ih_def
  | switchEnumConcrete hcopy hexpr hbounds hres hread hget _ ih =>
    exact .switchEnumConcrete hcopy hexpr hbounds hres hread hget ih
  | enumArmsNil dB fb aB => exact .enumArmsNil dB fb aB
  | enumArmsCons hblk _ _ ih_br ih_rest => exact .enumArmsCons hblk ih_br ih_rest
  | switchEnumSym hcopy hexpr hbounds hres hread hexp _ ih_arms =>
    exact .switchEnumSym hcopy hexpr hbounds hres hread hexp ih_arms
  | loop hinit _ ih_body => exact .loop hinit ih_body
  | «break» d hpost => exact .break d hpost
  | «continue» d hpost => exact .continue d hpost
  | «return» hlive howned hpost => exact .return hlive howned hpost
  | unwindTerminate fid => exact .unwindTerminate fid
  | unwindResume => exact .unwindResume
  | undefinedBehavior => exact .undefinedBehavior
  | nop hpost => exact .nop hpost
  | unsupported tag hpost => exact .unsupported tag hpost
  | nil hpost => exact .nil hpost
  | cons _ _ ih_s ih_ss => exact .cons ih_s ih_ss
  | consDiverge _ ih_s => exact .consDiverge ih_s
  | shallowBoxDrop a b c d e f g h0 i j k l m n o p q r s t u v w x y z aa ab _ ih_rest =>
    exact .shallowBoxDrop a b c d e f g h0 i j k l m n o p q r s t u v w x y z aa ab ih_rest
  | reorgPre hreorg _ htgt ih => exact .reorgPre (htgtConv htgt) hreorg ih
  | stateRelPre hrel _ htgt ih => exact .stateRelPre (htgtConv htgt) hrel ih
  | postWeaken _ hweak htgt ih => exact .postWeaken (htgtConv htgt) ih hweak

theorem basicStmt_not_zeroOrRet {argCount : Nat} {s : MiniRust.LLBC.Reg.Statement}
    (h : isBasicCharonStmt argCount s) :
    (isZeroStepStmt argCount s || isReturnCharonStmt s) = false := by
  cases s <;>
    simp only [isBasicCharonStmt, isZeroStepStmt, isReturnCharonStmt, Bool.or_false,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h ⊢
  all_goals first
    | rfl
    | exact False.elim h
    | exact ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h), Nat.not_le_of_gt h⟩

@[reducible] def basicOrDropOrCallMatch (s : MiniRust.LLBC.Reg.Statement) : Prop :=
  match s with
  | .Assign _ _ | .SetDiscriminant _ _ | .PlaceMention _
  | .StorageLive _ | .StorageDead _ | .Drop _ _ _ _ | .Call _ _ _ => True
  | _ => False

theorem basicCharonStmt_isMatch {argCount : Nat} {s : MiniRust.LLBC.Reg.Statement}
    (h : isBasicCharonStmt argCount s) : basicOrDropOrCallMatch s := by
  cases s <;> simp only [isBasicCharonStmt, basicOrDropOrCallMatch] at h ⊢ <;> first | trivial | cases h

theorem basicCharonStmt_canFallthrough {argCount : Nat} {s : MiniRust.LLBC.Reg.Statement}
    (h : isBasicCharonStmt argCount s) :
    stmtsCanFallthrough [s.erase] = true := by
  cases s <;> simp [isBasicCharonStmt, Statement.erase, eraseStatement, stmtsCanFallthrough] at h ⊢

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_bind_pure_normal {A : Type}
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A) (f : A → SymExitVal (SymExecEnv ctx))
    {Φ Ψ : SymExitVal (SymExecEnv ctx) → IProp GF}
    (h : ∀ a, Φ (f a) ⊢@{IProp GF} Ψ (f a)) :
    wpWith MSpecs ⊤ TermPost (t >>= fun a => pure (f a)) Φ ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost (t >>= fun a => pure (f a)) Ψ := by
  rw [wpWith_bind_eq, wpWith_bind_eq]; refine wpWith_mono fun a => ?_
  rw [wpWith_pure, wpWith_pure]; iintro >H; imodintro; iapply (h a) $$ H

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_bind_bind_pure {A B : Type}
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A)
    (k : A → _root_.ITree.ITree (termE ⊕ₑ Eff) B)
    (f : B → SymExitVal (SymExecEnv ctx))
    {Φ Ψ : SymExitVal (SymExecEnv ctx) → IProp GF}
    (h : ∀ b, Φ (f b) ⊢@{IProp GF} Ψ (f b)) :
    wpWith MSpecs ⊤ TermPost (do let a ← t; let b ← k a; pure (f b)) Φ ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost (do let a ← t; let b ← k a; pure (f b)) Ψ := by
  rw [wpWith_bind_eq, wpWith_bind_eq]
  exact wpWith_mono fun a => wpWith_bind_pure_normal MSpecs TermPost (k a) f h

theorem symEval_basicOrDropOrCall_normal_ne_none
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hd : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it_s) :
    ∀ {s : MiniRust.LLBC.Reg.Statement},
      tgt = .stmt s → basicOrDropOrCallMatch s → post.normal? = none → False := by
  induction hd with
  | assign _ _ _ _ _ _ _ _ _ _ _ _ hpost _ | setDiscriminant _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpost _
  | storageLiveExtra _ _ hpost _ | storageLiveParam _ _ hpost | storageDead _ _ _ _ hpost _
  | storageDeadParam _ hpost | placeMention _ _ hpost | dropConditionalBot _ _ _ _ _ hpost
  | dropActive _ _ _ _ _ _ _ _ _ _ _ _ hpost _ _ | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpost _ =>
    intro _ _ _ hn; simp [SymPost.get, hn] at hpost
  | reorgPre _ _ _ ih | stateRelPre _ _ _ ih =>
    intro _ hteq hs hn; exact ih hteq hs hn
  | @postWeaken _ _ post₁ _ _ _ _ hweak _ ih =>
    intro _ hteq hs hn; refine ih hteq hs ?_
    cases hp1 : post₁.normal? with
    | none => rfl
    | some Ω₁ => obtain ⟨Ω₂, hp2, _⟩ := hweak .cont_normal Ω₁ (by simpa [SymPost.get] using hp1); simp [SymPost.get, hn] at hp2
  | _ => intro _ hteq hs _; cases hteq <;> simp [basicOrDropOrCallMatch] at hs

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_symEval_only_normal
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hd : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it_s) :
    ∀ {s : MiniRust.LLBC.Reg.Statement} (env : SymExecEnv ctx)
      (Φ Ψ : SymExitVal (SymExecEnv ctx) → IProp GF),
      tgt = .stmt s → basicOrDropOrCallMatch s →
      (∀ e, Φ (.normal e) ⊢@{IProp GF} Ψ (.normal e)) →
      wpWith MSpecs ⊤ TermPost (it_s env) Φ ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (it_s env) Ψ := by
  induction hd with
  | assign _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ env Φ Ψ _ _ h; rw [wpWith_bind_eq, wpWith_bind_eq]; exact wpWith_mono fun _ => wpWith_bind_bind_pure MSpecs TermPost _ _ .normal h
  | setDiscriminant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ env Φ Ψ _ _ h; exact wpWith_bind_bind_pure MSpecs TermPost _ _ .normal h
  | storageLiveExtra _ _ _ _ | storageDead _ _ _ _ _ _ | placeMention _ _ _ | dropConditionalBot _ _ _ _ _ _ =>
    intro _ env Φ Ψ _ _ h; exact wpWith_bind_pure_normal MSpecs TermPost _ .normal h
  | storageLiveParam _ _ _ | storageDeadParam _ _ =>
    intro _ env Φ Ψ _ _ h; rw [wpWith_pure, wpWith_pure]; iintro >H; imodintro; iapply h $$ H
  | dropActive valOf _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ env Φ Ψ _ _ h; rw [wpWith_bind_eq, wpWith_bind_eq]; refine wpWith_mono fun env₁ => ?_
    split
    · exact wpWith_bind_pure_normal MSpecs TermPost _ .normal h
    · cases valOf env₁ with
      | none => rw [wpWith_ub, wpWith_ub]
      | some _ => exact wpWith_bind_bind_pure MSpecs TermPost _ _ .normal h
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ env Φ Ψ _ _ h
    rw [wpWith_bind_eq, wpWith_bind_eq]; refine wpWith_mono fun _ => ?_
    rw [wpWith_bind_eq, wpWith_bind_eq]; refine wpWith_mono fun _ => ?_
    rw [wpWith_bind_eq, wpWith_bind_eq]; refine wpWith_mono fun _ => ?_
    exact wpWith_bind_pure_normal MSpecs TermPost _ .normal h
  | reorgPre _ _ _ ih | stateRelPre _ _ _ ih =>
    intro _ env Φ Ψ hteq hs h; rw [wpWith_bind_eq, wpWith_bind_eq]; exact wpWith_mono fun env' => ih env' Φ Ψ hteq hs h
  | @postWeaken _ _ _ _ _ it_w _ _ _ ih =>
    intro _ env Φ Ψ hteq hs h
    dsimp only; rw [wpWith_bind_eq, wpWith_bind_eq]
    refine ih env _ _ hteq hs fun _ => ?_
    dsimp only; rw [wpWith_bind_eq, wpWith_bind_eq]; refine wpWith_mono fun _ => ?_
    rw [wpWith_pure, wpWith_pure]; iintro >H; imodintro; iapply h $$ H
  | _ => intro _ _ _ _ hteq hs _; cases hteq <;> simp [basicOrDropOrCallMatch] at hs

theorem stmtsCanFallthrough_cons_eq (s : MiniRust.LLBC.Statement) (ss : List MiniRust.LLBC.Statement) :
    stmtsCanFallthrough (s :: ss) = (stmtsCanFallthrough [s] && stmtsCanFallthrough ss) := by
  cases s with
  | Loop body => rcases body with ⟨_⟩; simp [stmtsCanFallthrough]
  | Switch _ _ => simp [stmtsCanFallthrough]
  | _ => simp [stmtsCanFallthrough]

theorem stmtsReachableBreakDepth_cons_eq (d : Nat) (s : MiniRust.LLBC.Statement) (ss : List MiniRust.LLBC.Statement) :
    stmtsReachableBreakDepth d (s :: ss) =
      (stmtsReachableBreakDepth d [s] || (stmtsCanFallthrough [s] && stmtsReachableBreakDepth d ss)) := by
  cases s with
  | Loop body => rcases body with ⟨_⟩; simp [stmtsReachableBreakDepth, stmtsCanFallthrough]
  | _ => simp [stmtsReachableBreakDepth, stmtsCanFallthrough]

theorem switchReach_of_fallback_false {d : Nat} {data : SwitchData}
    {branches : List MiniRust.LLBC.Reg.Block} {rest : List MiniRust.LLBC.Statement}
    (h : stmtsReachableBreakDepth d ((Statement.Switch data branches).erase :: rest) = false)
    {blk : MiniRust.LLBC.Reg.Block} (hget : branches[data.fallback]? = some blk) :
    stmtsReachableBreakDepth d (eraseStatementList blk.statements) = false := by
  simp only [Statement.erase, eraseStatement, SwitchData.erase, reg_eraseBlockList_eq_map,
    stmtsReachableBreakDepth, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  simpa [List.getElem?_map, hget, Block.erase, eraseBlock] using h.1.1

theorem switchReach_of_branch_false {d : Nat} {data : SwitchData}
    {branches : List MiniRust.LLBC.Reg.Block} {rest : List MiniRust.LLBC.Statement}
    (h : stmtsReachableBreakDepth d ((Statement.Switch data branches).erase :: rest) = false)
    {c : ConstExpr} {brIdx : Nat} (hmem : (c, brIdx) ∈ data.branches)
    {blk : MiniRust.LLBC.Reg.Block} (hget : branches[brIdx]? = some blk) :
    stmtsReachableBreakDepth d (eraseStatementList blk.statements) = false := by
  simp only [Statement.erase, eraseStatement, SwitchData.erase, reg_eraseBlockList_eq_map,
    stmtsReachableBreakDepth, Bool.or_eq_false_iff, Bool.and_eq_false_iff, List.any_eq_false] at h
  have hf := h.1.2 (c.erase, brIdx) (List.mem_map_of_mem (f := fun (c, bid) => (c.erase, bid)) hmem)
  simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some, Option.pmap_some,
    Option.getD_some, Block.erase, eraseBlock] at hf
  exact Bool.eq_false_iff.mpr hf

theorem switchReach_of_targetIdx_false {d : Nat} {data : SwitchData}
    {branches : List MiniRust.LLBC.Reg.Block} {rest : List MiniRust.LLBC.Statement}
    (h : stmtsReachableBreakDepth d ((Statement.Switch data branches).erase :: rest) = false)
    {pred : ConstExpr → Bool} {blk : MiniRust.LLBC.Reg.Block}
    (hget : branches[switchTargetIdx data.branches data.fallback pred]? = some blk) :
    stmtsReachableBreakDepth d (eraseStatementList blk.statements) = false := by
  unfold switchTargetIdx at hget
  cases hf : data.branches.find? (fun (c, _) => pred c) with
  | none => rw [hf] at hget; exact switchReach_of_fallback_false h hget
  | some p => rw [hf] at hget; exact switchReach_of_branch_false h (List.mem_of_find?_eq_some hf) hget

theorem switchFall_of_fallback_false {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
    (h : stmtsCanFallthrough [(Statement.Switch data branches).erase] = false)
    {blk : MiniRust.LLBC.Reg.Block} (hget : branches[data.fallback]? = some blk) :
    stmtsCanFallthrough (eraseStatementList blk.statements) = false := by
  simp only [Statement.erase, eraseStatement, SwitchData.erase, reg_eraseBlockList_eq_map,
    stmtsCanFallthrough, Bool.and_true, Bool.or_eq_false_iff] at h
  simpa [List.getElem?_map, hget, Block.erase, eraseBlock] using h.1

theorem switchFall_of_branch_false {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
    (h : stmtsCanFallthrough [(Statement.Switch data branches).erase] = false)
    {c : ConstExpr} {brIdx : Nat} (hmem : (c, brIdx) ∈ data.branches)
    {blk : MiniRust.LLBC.Reg.Block} (hget : branches[brIdx]? = some blk) :
    stmtsCanFallthrough (eraseStatementList blk.statements) = false := by
  simp only [Statement.erase, eraseStatement, SwitchData.erase, reg_eraseBlockList_eq_map,
    stmtsCanFallthrough, Bool.and_true, Bool.or_eq_false_iff, List.any_eq_false] at h
  have hbr := h.2 (c.erase, brIdx) (List.mem_map_of_mem (f := fun (c, bid) => (c.erase, bid)) hmem)
  simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some, Option.pmap_some,
    Option.getD_some, Block.erase, eraseBlock] at hbr
  exact Bool.eq_false_iff.mpr hbr

theorem switchFall_of_targetIdx_false {data : SwitchData} {branches : List MiniRust.LLBC.Reg.Block}
    (h : stmtsCanFallthrough [(Statement.Switch data branches).erase] = false)
    {pred : ConstExpr → Bool} {blk : MiniRust.LLBC.Reg.Block}
    (hget : branches[switchTargetIdx data.branches data.fallback pred]? = some blk) :
    stmtsCanFallthrough (eraseStatementList blk.statements) = false := by
  unfold switchTargetIdx at hget
  cases hfind : data.branches.find? (fun (c, _) => pred c) with
  | none => rw [hfind] at hget; exact switchFall_of_fallback_false h hget
  | some p => rw [hfind] at hget; exact switchFall_of_branch_false h (List.mem_of_find?_eq_some hfind) hget

private theorem getTypeDecl?_erase_eq (krate : Crate) (id : TypeDeclId) :
    _root_.LLBC.getTypeDecl? krate.erase id = ((krate.typeDecls[id]?).join).map TypeDecl.erase := by
  simp only [_root_.LLBC.getTypeDecl?, Crate.erase, Array.getElem?_toList, List.getElem?_map]
  cases krate.typeDecls[id]? <;> simp

theorem constExprMatchInt?_eq_constSwitchInt? (krate : Crate) (c : ConstExpr) :
    constExprMatchInt? krate c = constSwitchInt? krate.erase c.erase := by
  rcases c with ⟨k, _⟩
  cases k with
  | Discriminant tref vid =>
    rcases tref with ⟨id, g, b⟩
    simp only [ConstExpr.erase, ConstExprKind.erase, TypeDeclRef.erase, constExprMatchInt?,
      constSwitchInt?, getTypeDecl?_erase_eq]
    cases (krate.typeDecls[id]?).join with
    | none => rfl
    | some td =>
      cases td.kind with
      | Enum vs =>
        simp only [Option.map_some, TypeDecl.erase, TypeDeclKind.erase, List.getElem?_map, Option.map_map]; rfl
      | _ => simp [TypeDecl.erase, TypeDeclKind.erase]
  | _ => rfl

theorem switchTargetIdx_eq_astSwitchTarget (krate : Crate) (data : SwitchData) (iv : Int) :
    switchTargetIdx data.branches data.fallback
      (fun c => match constExprMatchInt? krate c with | some n => n == iv | none => false) =
    astSwitchTarget krate.erase data.erase iv := by
  unfold switchTargetIdx astSwitchTarget
  dsimp only [SwitchData.erase]
  rw [List.find?_map]
  have hpred :
      (fun (p : ConstExpr × Nat) =>
        match constExprMatchInt? krate p.1 with | some n => n == iv | none => false) =
      ((fun (c, _) => constSwitchInt? krate.erase c == some iv) ∘ fun (c, bid) => (c.erase, bid)) := by
    funext ⟨c, _⟩
    dsimp only [Function.comp]
    rw [constExprMatchInt?_eq_constSwitchInt? krate c]
    cases constSwitchInt? krate.erase c.erase <;> rfl
  rw [hpred]
  cases data.branches.find? _ <;> rfl

/-- `[P1-SSC-1]` Unconditional proof of `CharonSwitchIntTgtHyp` whenever `ctx.krate = krate.erase`. -/
theorem charonSwitchIntTgtHyp_of_krate_eq
    {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    {krate : Crate} (hkrate : ctx.krate = krate.erase) :
    CharonSwitchIntTgtHyp ctx ci krate := by
  intro data branches _ iv blk _ hget
  rw [hkrate, ← switchTargetIdx_eq_astSwitchTarget krate data iv, reg_eraseBlockList_eq_map,
    List.getElem?_map, hget]; rfl

/-- `[P1-SSC-1]` Unconditional proof of `CharonSwitchBoolTgtHyp` whenever `ctx.krate = krate.erase`. -/
theorem charonSwitchBoolTgtHyp_of_krate_eq
    {sem : SemCtx T GF pc}
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    {krate : Crate} (hkrate : ctx.krate = krate.erase) :
    CharonSwitchBoolTgtHyp ctx ci krate := by
  intro data branches _ b blk _ _ hget
  rw [hkrate, ← switchTargetIdx_eq_astSwitchTarget krate data (if b then 1 else 0),
    reg_eraseBlockList_eq_map, List.getElem?_map, hget]; rfl

private theorem evalOperandWithRange_bool_inv
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {evalPl : SymId → SymId → SymState → MiniRust.LLBC.Reg.Place → SymPlace → SymState →
      (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v_s : SymVal} {τ : SymTy}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (h : EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω op v_s τ Ω₁ it_s)
    (hτ : τ = .scalar .Bool) :
    (∃ b, op = .Const ⟨.Bool b, .Scalar .Bool⟩) ∨
    ∃ pl ty_pl, (op = .Copy pl ∨ op = .Move pl) ∧
      placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧
      (SymTy.scalar .Bool).eqUpToRegions ty_pl = true := by
  cases h with
  | copy _ _ _ _ _ htyPl =>
    rcases htyPl with ⟨ty_pl, hpl, heq⟩; subst hτ; exact .inr ⟨_, ty_pl, .inl rfl, hpl, heq⟩
  | copyStatic _ _ _ _ _ htyPl =>
    rcases htyPl with ⟨ty_pl, hpl, heq⟩; rw [hτ] at heq; exact .inr ⟨_, ty_pl, .inl rfl, hpl, heq⟩
  | copyDynStatic _ _ _ _ _ htyPl =>
    rcases htyPl with ⟨ty_pl, hpl, heq⟩; subst hτ; exact .inr ⟨_, ty_pl, .inl rfl, hpl, heq⟩
  | move _ _ _ _ _ _ _ _ _ _ _ hty =>
    subst hτ; exact .inr ⟨_, .scalar .Bool, .inr rfl, hty, by rw [SymTy.eqUpToRegions.eq_def]; rfl⟩
  | constBool _ b _ hty =>
    subst hty; exact .inl ⟨b, rfl⟩
  | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
    cases hτ

private theorem eqUpToRegions_bool_subst_inv {τ₁ : SymTy} {f : RegionVar → RegionVar}
    (heq : (SymTy.scalar .Bool).eqUpToRegions (τ₁.substRegion f) = true) :
    τ₁ = .scalar .Bool := by
  cases τ₁ with
  | scalar s =>
    rw [SymTy.substRegion, SymTy.eqUpToRegions.eq_def] at heq
    cases s <;> first | rfl | cases heq
  | _ =>
    rw [SymTy.substRegion, SymTy.eqUpToRegions.eq_def] at heq
    cases heq

private theorem placeSymTy_bool_not_nonBool
    {krate : Crate} {aliasFuel : Nat} {pl : MiniRust.LLBC.Reg.Place} {ty_pl : SymTy}
    (hpl : placeSymTy? krate aliasFuel pl = some ty_pl)
    (heq : (SymTy.scalar .Bool).eqUpToRegions ty_pl = true) :
    pl.ty ≠ .Scalar .Char ∧
    (∀ base pat, pl.ty ≠ .Pattern base pat) ∧
    (∀ it, pl.ty ≠ .Scalar (.Integer it)) ∧
    (∀ ref td vs, pl.ty = .Adt ref → (krate.typeDecls[ref.id]?).join = some td → td.kind ≠ .Enum vs) := by
  unfold placeSymTy? at hpl
  rcases Option.map_eq_some_iff.mp hpl with ⟨τ₁, hpl₁, rfl⟩
  have hτ₁ := eqUpToRegions_bool_subst_inv heq
  subst hτ₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc; rw [hc, SymTy.ofLLBCTy?.eq_def] at hpl₁; cases hpl₁
  · intro base pat hp; rw [hp, SymTy.ofLLBCTy?.eq_def] at hpl₁
    rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, h⟩; cases h
  · intro it hi; rw [hi, SymTy.ofLLBCTy?.eq_def] at hpl₁; cases hpl₁
  · intro ⟨id, ⟨ts, cs, trs, rs⟩, b⟩ td vs hadt htd hkind
    rw [hadt, SymTy.ofLLBCTy?.eq_def] at hpl₁
    have htd' : (krate.typeDecls[id]?).join = some td := htd
    cases b with
    | some bt =>
      cases bt with
      | Tuple =>
        dsimp only at hpl₁
        rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, h⟩; cases h
      | Str =>
        dsimp only at hpl₁; cases hpl₁
      | Box =>
        dsimp only at hpl₁; simp only [Bool.false_eq_true, ↓reduceIte] at hpl₁
        cases ts with
        | nil => cases hpl₁
        | cons pt _ => rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, h⟩; cases h
      | Other s =>
        have hs : (some (BuiltinTy.Other s) == some BuiltinTy.Str) = false := rfl
        have hb : (some (BuiltinTy.Other s) == some BuiltinTy.Box) = false := rfl
        dsimp only at hpl₁
        simp only [hs, hb, htd', hkind, Option.map_some, Option.getD_some,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpl₁
        by_cases hown : (td.itemMeta.langItem == some "OwnedBox") = true
        · simp only [hown, ↓reduceIte] at hpl₁
          cases ts with
          | nil => cases hpl₁
          | cons pt _ => rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, h⟩; cases h
        · simp only [hown, Bool.false_eq_true, ↓reduceIte, bind, Pure.pure,
            Option.bind_eq_some_iff, Option.some.injEq] at hpl₁
          rcases hpl₁ with ⟨_, _, _, _, _, _, h⟩; cases h
    | none =>
      have hs : ((none : Option BuiltinTy) == some BuiltinTy.Str) = false := rfl
      have hb : ((none : Option BuiltinTy) == some BuiltinTy.Box) = false := rfl
      dsimp only at hpl₁
      simp only [hs, hb, htd', hkind, Option.map_some, Option.getD_some,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpl₁
      by_cases hown : (td.itemMeta.langItem == some "OwnedBox") = true
      · simp only [hown, ↓reduceIte] at hpl₁
        cases ts with
        | nil => cases hpl₁
        | cons pt _ => rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, h⟩; cases h
      · simp only [hown, Bool.false_eq_true, ↓reduceIte, bind, Pure.pure,
          Option.bind_eq_some_iff, Option.some.injEq] at hpl₁
        rcases hpl₁ with ⟨_, _, _, _, _, _, h⟩; cases h

private theorem switchScrutLowers_bool_of_placeSymTy
    {krate : Crate} {ptrSize aliasFuel : Nat} {bundle : PolyBundle}
    {op : MiniRust.LLBC.Reg.Operand} {mScrut : PolyValueExpr}
    {pl : MiniRust.LLBC.Reg.Place} {ty_pl : SymTy}
    (hlow : SwitchScrutLowers krate.erase ptrSize bundle op.erase mScrut)
    (hop : op = .Copy pl ∨ op = .Move pl)
    (hpl : placeSymTy? krate aliasFuel pl = some ty_pl)
    (heq : (SymTy.scalar .Bool).eqUpToRegions ty_pl = true) :
    operandTy op.erase = .Scalar .Bool := by
  have ⟨hnoChar, hnoPat, hnoInt, hnoEnum⟩ := placeSymTy_bool_not_nonBool hpl heq
  have hopTy : operandTy op.erase = pl.ty.erase := by rcases hop with rfl | rfl <;> rfl
  cases hlow with
  | boolTransmute _ _ _ hty _ _ => exact hty
  | charTransmute _ _ _ hty _ _ =>
    rw [hopTy] at hty
    cases hpty : pl.ty <;> simp [hpty, Ty.erase, eraseTy] at hty
    subst hty; exact absurd hpty hnoChar
  | direct _ _ hex _ =>
    rcases hex with ⟨it, hint⟩
    rw [hopTy] at hint
    cases hpty : pl.ty with
    | Pattern base pat => exact absurd hpty (hnoPat base pat)
    | Scalar s =>
      rw [hpty] at hint
      simp only [Ty.erase, eraseTy, unwrapPatternTy, MiniRust.LLBC.Ty.Scalar.injEq] at hint
      subst hint; exact absurd hpty (hnoInt it)
    | _ => rw [hpty] at hint; simp [Ty.erase, eraseTy, unwrapPatternTy] at hint
  | enumDiscriminant p' isMove _ _ henum _ _ =>
    have hp'_ty : p'.ty = pl.ty.erase := by rw [← hopTy]; cases isMove <;> rfl
    rw [hp'_ty] at henum
    unfold isEnumPlaceTy at henum
    cases hpty : pl.ty with
    | Adt ref =>
      rcases ref with ⟨id, g, b⟩
      rw [hpty] at henum
      simp only [Ty.erase, eraseTy, TypeDeclRef.erase, getTypeDecl?_erase_eq] at henum
      cases htd : (krate.typeDecls[id]?).join with
      | none => simp [htd] at henum
      | some td =>
        simp only [htd, Option.map_some, TypeDecl.erase] at henum
        cases hkind : td.kind with
        | Enum vs => exact absurd hkind (hnoEnum ⟨id, g, b⟩ td vs hpty htd)
        | _ => simp [hkind, TypeDeclKind.erase] at henum
    | _ => rw [hpty] at henum; simp [Ty.erase, eraseTy] at henum

/-- `[P1-SSC-2]` Unconditional proof of `CharonSwitchBoolTyHyp` whenever `ctx.krate = krate.erase`. -/
theorem charonSwitchBoolTyHyp_of_krate_eq
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (hkrate : ctx.krate = krate.erase) :
    CharonSwitchBoolTyHyp sc ctx ci := by
  intro data branches rest ⟨st⟩ ⟨Ω, Ω₁, it_s, v_s, s₀, s₁, _, n, hAt⟩
  rcases evalOperandWithRange_bool_inv hAt rfl with ⟨_, hconst⟩ | ⟨pl, ty_pl, hop, hpl, heq⟩
  · rw [hconst]; rfl
  · rcases st.pos with ⟨_, ⟨pos⟩⟩
    have hScrutLow : ∃ mScrut, SwitchScrutLowers krate.erase ctx.ptrSize pc.bundle data.scrutinee.erase mScrut := by
      rcases astStmtsLower_switch_inv pos.hlower with
        ⟨_, _, mScrut, _, _, _, _, _, hlow, _⟩ |
        ⟨_, mScrut, _, _, _, _, _, hlow, _⟩
      · exact ⟨mScrut, hkrate ▸ hlow⟩
      · exact ⟨mScrut, hkrate ▸ hlow⟩
    rcases hScrutLow with ⟨mScrut, hlow⟩
    exact switchScrutLowers_bool_of_placeSymTy hlow hop hpl heq

theorem isEnumPlaceTy_false_of_scalar_or_pat {krate : MiniRust.LLBC.Crate} {p : MiniRust.LLBC.Place} :
    (p.ty = .Scalar .Bool ∨ p.ty = .Scalar .Char ∨
      ∃ it, unwrapPatternTy p.ty = .Scalar (.Integer it)) →
    isEnumPlaceTy krate p.ty = false := by
  intro h
  rcases h with h | h | ⟨it, h⟩
  · simp [isEnumPlaceTy, h]
  · simp [isEnumPlaceTy, h]
  · cases hp : p.ty with
    | Adt _ => rw [hp] at h; unfold unwrapPatternTy at h; cases h
    | _ => simp [isEnumPlaceTy]

theorem switchSymBool_pred_true {krate : Crate} :
    (fun c => match constExprMatchInt? krate c with | some n => n == (if true then 1 else 0) | none => false) =
    (fun c => match constExprMatchInt? krate c with | some n => n == 1 | none => false) :=
  rfl

theorem switchSymBool_pred_false {krate : Crate} :
    (fun c => match constExprMatchInt? krate c with | some n => n == (if false then 1 else 0) | none => false) =
    (fun c => match constExprMatchInt? krate c with | some n => n == 0 | none => false) :=
  rfl

end ControlSwitchAndCanonical

end Aeneas.IrisWP
