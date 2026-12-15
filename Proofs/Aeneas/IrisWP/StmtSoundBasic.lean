/-
  Wave-3C Statement Soundness — Basic, Storage, Assignments, Terminators, & Reorg/Rel Glue
  (`Aeneas.IrisWP.StmtSoundBasic`, Milestone `M59`).

  Key Architectural Invariants:
  1. **Zero edits to `Proofs/LLBC/**` or `OwnStateSpecs.lean`**.
  2. **`NaPool` Mask Separation**: `LAstWP` threads `F := ci.entryMask` cleanly to `AstRetToken` /
     `last_return_general` (`CoPset.subseteq_refl`), while `CharonSimInv` explicitly carries
     `NaPool ci.γt (↑unsyncN)` for Hi-level `hi_share`/`hi_unshare` and `aeneasSigFnSpec`.
  3. **Strict No-UB Alignment**: `CharonSimInv` carries `⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝`
     (`wpWith_ub` → `_root_.MiniRust.Iris.NoErrPost` / `iprop(False)`), leaving `TermPost .Abort` unconstrained.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.Sym.SemanticsITreeStmts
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

/-! ## Section 1: `CharonExtPinInv`, `CharonSimInv`, & `wpWith` Helpers -/

section SimInvAndHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Optional parametric external-pin invariant hook (`M64`: caller/drop-glue external pins or
    persistent obligations threaded untouched across body execution). -/
structure CharonExtPinInv (GF : BundledGFunctors) : Type _ where
  pinInv : IProp GF := iprop(emp)

def CharonExtPinInv.empty {GF : BundledGFunctors} : CharonExtPinInv GF := {}

/-- Canonical Wave-3B/3C simulation invariant bundling:
    - `hNoUb`: strict UB prohibition (`∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝`),
    - sealed `CharonStateInterp sc ci.γt ci.γf fr Ω env_exec`,
    - `NaPool ci.γt (↑unsyncN)` (kept strictly outside `LAstWP`'s `ci.entryMask`), and
    - optional `extPin.pinInv` hook (`M64`). -/
noncomputable def CharonSimInv
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : IProp GF :=
  iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
    NaPool ci.γt (↑unsyncN) ∗
    extPin.pinInv)

theorem CharonSimInv_intro
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    CharonStateInterp sc ci.γt ci.γf fr Ω env_exec -∗
      NaPool ci.γt (↑unsyncN) -∗
      extPin.pinInv -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec := by
  iintro Hstate Hpool Hext
  unfold CharonSimInv
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate Hpool Hext

theorem CharonSimInv_elim
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
      NaPool ci.γt (↑unsyncN) ∗
      extPin.pinInv := by
  unfold CharonSimInv; exact .rfl

theorem CharonSimInv_extract_noUb
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hrest⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hNoUb
  iexact Hrest

theorem CharonSimInv_frame
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (hp : ∀ x, FramePreservesLocal fr fr' x) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr' Ω env_exec := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hstate]
  · iapply (CharonStateInterp_frame sc ci.γt ci.γf Ω env_exec hp); iexact Hstate
  · iframe Hpool Hext

theorem CharonSimInv_stateWF
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hstate, Hpool, Hext⟩
  icases CharonStateInterp_stateWF sc ci.γt ci.γf fr Ω env_exec $$ Hstate with ⟨%hwf, Hstate'⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hNoUb
  iframe Hstate' Hpool Hext

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Eliminate `wpWith ... (Aeneas.ITree.ub msg) Ψ` into `|={⊤}=> False` under `hNoUb`. -/
theorem wpWith_ub_elim_of_noUb
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Φ ⊢@{IProp GF} |={⊤}=> ⌜False⌝ := by
  rw [wpWith_ub]
  iintro >Hub
  ihave %hf := hNoUb msg $$ Hub
  exact False.elim hf

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Variant of `wpWith_bind_inv` exposing pair components `(env₁, a)` for `EvalRval`/`EvalOperand`. -/
theorem wpWith_bind_prod_inv
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    {A B C : Type} (t : _root_.ITree.ITree (termE ⊕ₑ Eff) (A × B))
    (k : A → B → _root_.ITree.ITree (termE ⊕ₑ Eff) C) (Φ : C → IProp GF) :
    wpWith MSpecs M TermPost (do let p ← t; k p.1 p.2) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost t (fun p => wpWith MSpecs M TermPost (k p.1 p.2) Φ) :=
  wpWith_bind_inv t (fun p => k p.1 p.2) Φ

theorem FramePreservesLocal_of_sameRuntime
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {fr fr' : StackFrame (BasicMem T)}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }) :
    ∀ x, FramePreservesLocal fr fr' x := by
  rcases hsame with ⟨callers', fr1, fr2, up', h1, h2, hfn, hloc, _, _⟩
  have hfr1 : fr = fr1 := by
    have := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h1
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  have hfr2 : fr' = fr2 := by
    have := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h2
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  subst hfr1 hfr2
  intro x
  exact ⟨by rw [hfn], by rw [hloc]⟩

theorem CharonSimInv_frame_sameRuntime
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr fr' : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr' Ω env_exec :=
  CharonSimInv_frame (FramePreservesLocal_of_sameRuntime hsame)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Frame-extract `LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask` out of `|={⊤}=>`. -/
theorem LUpd1_of_fupd {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {F : CoPset} {P : IProp GF} :
    (|={⊤}=> P) ⊢@{IProp GF} LUpd1 κ γt γf ⊤ F P := by
  iintro Hupd
  iapply (LUpd_fupd κ γt γf ⊤ ⊤ F)
  imod Hupd; imodintro; iexact Hupd

/-- Canonical exit postcondition adapter lifting `SymExitVal` continuation `Ψ` to `LAstPost T GF`. -/
noncomputable def charonAstPost
    (sc : CharonStateCtx T GF Eff pc krate fd) {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) : LAstPost T GF where
  normal th := iprop(∃ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env : SymExecEnv sc.ctx),
    ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }⌝ ∗
    CharonSimInv sc ci TermPost extPin fr Ω env ∗
    Ψ (.normal env))
  ret _ := iprop(⌜False⌝)
  abort _ := TermPost .Abort
  brk d th := iprop(∃ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env : SymExecEnv sc.ctx),
    ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
      AstThreadAtEntry ctx ci th⌝ ∗
    CharonSimInv sc ci TermPost extPin fr Ω env ∗
    Ψ (.brk d env))
  cont d th := iprop(∃ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env : SymExecEnv sc.ctx),
    ⌜th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
      AstThreadAtEntry ctx ci th⌝ ∗
    CharonSimInv sc ci TermPost extPin fr Ω env ∗
    Ψ (.contLoop d env))

end SimInvAndHelpers

/-! ## Section 2: Parametric Wave-3B & State-Ops Interfaces (`Reorg`, `StateRel`, `Place/Op`, `Rval`, `SlotOps`) -/

section ParametricHypotheses

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Soundness contract for `ReorgWithEnv` (`SymEval.reorgPre`): executes symbolic borrow
    reorganization inside `LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask` while preserving `CharonSimInv`. -/
structure ReorgWithEnvSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) : Type 2 where
  reorg_sound :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (_hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env', Ψ env' ∗ CharonSimInv sc ci TermPost extPin fr Ω' env'))

/-- Soundness contract for `StateRelWithEnv` (`SymEval.stateRelPre` and post-statement
    coarsenings): executes symbolic state coarsening inside `LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask`. -/
structure StateRelWithEnvSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) : Type 2 where
  stateRel_sound :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (_hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env', Ψ env' ∗ CharonSimInv sc ci TermPost extPin fr Ω' env'))

set_option linter.unusedVariables false in
/-- Soundness contract for `M57` (`EvalPlaceExpr` & `EvalOperand`), plus pre-Rvalue destination
    address resolution (`evalDestPre_sound` + `evalPlaceITree_bind`) aligning `AstWPBasic`
    (`LPlaceWP` then `LValWP`) with `SymEval.assign` (`EvalRval` then `EvalPlaceExpr`). -/
structure EvalPlaceAndOpSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) : Type 2 where
  DestPre : StackFrame (BasicMem T) → SymState → MiniRust.LLBC.Place → MrPlace → MiniRust.Ty → IProp GF
  evalPlace_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr) (isAddrOf : Bool)
      (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (hbnd : PlaceBoundsOk Ω₁ sp)
      (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace)
      (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace)
      (Φ : MrPlace → MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ p_mr ty_mr,
        Ψ env₁ -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mmPlace (fun p' ty' => iprop(⌜p' = p_mr ∧ ty' = ty_mr⌝)) -∗
        Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  evalPlace_mention_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
      (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
      (hbnd : PlaceBoundsOk Ω₁ sp)
      (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace)
      (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
      (Φ : MrPlace → MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ -∗ ∀ p ty, Φ p ty) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ
  evalDestPre_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (dest : MiniRust.LLBC.Place) (rv : MiniRust.LLBC.Rvalue)
      (v_new : SymVal) (τ_new : SymTy) (sp : SymPlace) (h_dest : SymHole)
      (it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new))
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
      (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (hbnd : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₂ sp = true)
      (mDest : PolyPlaceExpr) (mmDest : PlaceExpr)
      (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest)
      (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
      (Φ : MrPlace → MiniRust.Ty → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      (∀ p ty,
        DestPre fr Ω dest p ty -∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
        Φ p ty) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmDest Φ
  evalPlaceITree_bind :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ : SymState) (env₁ : SymExecEnv sc.ctx)
      (dest : MiniRust.LLBC.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (hbnd : PlaceBoundsOk Ω₂ sp)
      (p : MrPlace) (tyd : MiniRust.Ty) (Φ_pl : SymExecEnv sc.ctx → IProp GF),
      DestPre fr Ω dest p tyd -∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Φ_pl -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(DestPre fr Ω dest p tyd ∗ ∃ env₂, Φ_pl env₂ ∗ CharonSimInv sc ci TermPost extPin fr Ω₂ env₂))
  evalOperand_bool_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (op : MiniRust.LLBC.Operand) (v_c : SymVal)
      (it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)))
      (mOp : PolyValueExpr) (mmOp : ValueExpr)
      (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_c (.scalar .Bool) Ω₁ it_c)
      (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op mOp)
      (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
      (Φ : MrValue → MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec) Ψ -∗
      (∀ env₁ a_b (b : Bool),
        ⌜b = cast sc.ctx.carrier_bool a_b⌝ -∗
        Ψ (env₁, a_b) -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ -∗
        Φ (.Bool b) .Bool) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ

set_option linter.unusedVariables false in
/-- Soundness contract for `M58` (`EvalRval`) paired with `EvalPlaceAndOpSoundHyp.DestPre`. -/
structure EvalRvalSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (hypPlOp : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin) : Type 2 where
  ValWit : SymVal → SymTy → MrValue → MiniRust.Ty → IProp GF
  evalRval_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (rv : MiniRust.LLBC.Rvalue) (destTy : MiniRust.LLBC.Ty)
      (v_new : SymVal) (τ_new : SymTy)
      (it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new))
      (mRval : PolyValueExpr) (mmRval : ValueExpr)
      (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
      (hmrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv destTy mRval)
      (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
      (Φ : MrValue → MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_new) → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) Ψ -∗
      (∀ env₁ a_new mv ty_src,
        Ψ (env₁, a_new) -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ -∗
        ValWit v_new τ_new mv ty_src -∗
        val_valid T pc.env mv ty_src -∗
        Φ mv ty_src) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ

set_option linter.unusedVariables false in
/-- Sealed `CharonStateInterp` storage, hole, special-assignment, and return-slot operations
    (`CharonStateOps.lean`), isolating all `CharonStateWit` updates from `M59..M61`. -/
structure CharonStateOpsHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (hypPlOp : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin hypPlOp) : Type 2 where
  hargCount : sc.argCount = ctx.sb.argCount
  /-- Local `_0` always has a `ThinPointer` entry in `fr.locals` (needed by `last_panic`/`last_unwind*`/`last_assert_may_abort`). -/
  ret_slot_ptr :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
        (∃ ret_ptr : ThinPointer (BasicProvenance Unit),
          ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr⌝) ∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec
  /-- Local type + `ResolvedTy` witness for `StorageLive` / `StorageDead`. -/
  local_info_ok :
    ∀ (loc : LocalId) (τ : SymTy) (Ω : SymState),
      Ω.getLocal? loc = some (.dead τ) ∨ (∃ v, Ω.getLocal? loc = some (.live v)) →
      ∃ pty rty sz al,
        (loc, pty) ∈ ctx.pf.locals ∧
        ctx.κ.resolvePoly? pty false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al) ∧
        rty.ty.Wf T pc.env.prog ∧
        ctx.mfn.locals.get ⟨mkName loc⟩ = some rty.ty
  /-- `StorageLive loc` (`loc > argCount`) case split into fresh (`none`) vs reuse (`some old_ptr`). -/
  storageLive_extra_acc :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      {loc : LocalId} {τ_d : SymTy} {pty : PolyTyId} {rty : ResolvedTy} {sz : Size} {al : Align}
      (hgt : loc > ctx.sb.argCount)
      (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
      (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
      (hlay : rty.ty.layout? T = some (.Sized sz al)),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
        ((⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
            (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T)),
            ⌜0 < ba ∧ al.isAligned ba = true ∧
              SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
            localPlace T fr' loc id ba rty.ty sz al -∗
            locOwn (GF := GF) ci.γf (.alloc id) pty .bot -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec))) ∨
         (∃ (old_id : AllocId) (old_ba : Address),
            localPlace T fr loc old_id old_ba rty.ty sz al ∗
            locOwn (GF := GF) ci.γf (.alloc old_id) pty .bot ∗
            (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
               (fr' : StackFrame (BasicMem T)),
              ⌜new_ptr.provenance = some (new_id, ()) ∧
                0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
                SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
                fr'.func = ctx.mfn ∧
                fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
                (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
              localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
              locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec))))
  /-- `StorageDead loc` (`loc ≤ argCount` preallocated skip). -/
  storageDead_param_ok :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      {loc : LocalId} (hle : loc ≤ ctx.sb.argCount),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
        CharonSimInv sc ci TermPost extPin fr Ω env_exec
  /-- `StorageDead loc` (`loc > argCount`) case split into deinit (`some ptr`) vs already-dead (`none`). -/
  storageDead_extra_acc :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      {loc : LocalId} {τ : SymTy} {pty : PolyTyId} {rty : ResolvedTy} {sz : Size} {al : Align}
      (hgt : loc > ctx.sb.argCount)
      (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
      (hty : Ω.localSymTy? loc = some τ)
      (hdead : Ω.storageDead loc τ = some Ω₁)
      (hres : ctx.κ.resolvePoly? pty false 64 = .ok rty)
      (hlay : rty.ty.layout? T = some (.Sized sz al)),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec ⊢@{IProp GF}
        ((⌜fr.locals.get ⟨mkName loc⟩ = none⌝ ∗
          CharonSimInv sc ci TermPost extPin fr Ω₁ env_exec) ∨
         (∃ (id : AllocId) (ba : Address) (v : LLBCVal),
            localPlace T fr loc id ba rty.ty sz al ∗
            locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
            (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
              live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty) ∗
            (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
               (fr' : StackFrame (BasicMem T)),
              ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
                locals'.get ⟨mkName loc⟩ = none ∧
                (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
                fr'.func = ctx.mfn ∧ fr'.locals = locals'⌝ -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (CharonSimInv sc ci TermPost extPin fr' Ω₁ env_exec))))
  /-- `SetDiscriminant dest vid` accessor: checks out `live_place_pts ... data var.ty` and
      `live_place_inbounds`, and restores `CharonSimInv` at `Ω₂` after store of `.Variant disc data`. -/
  setDiscriminant_acc :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ : SymState) (env₁ : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Place} {vid : VariantId} {sp : SymPlace} {h_dest : SymHole}
      {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl} {v_old : SymVal}
      {ref : MiniRust.LLBC.TypeDeclRef} {disc : Int} {p : MrPlace} {ty : MiniRust.Ty}
      (hres : ResolvePlace Ω₁ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₁ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (hdestTy : placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs))
      (htd : (krate.typeDecls[tid]?).join = some td) (henum : td.kind = .Enum variants)
      (hvd : variants[vid]? = some vd) (hfieldless : vd.fields = [])
      (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
      (hdisc : dest.ty = .Adt ref) (hvdisc : variantDiscriminant? pc.bundle ref.id vid = .ok disc),
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ mrVariants discr_ty disc0 size align var data,
          ⌜ty = .Enum mrVariants discr_ty disc0 size align ∧
            ty.Wf T pc.env.prog ∧
            mrVariants.get disc = some var ∧
            align.isAligned p.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_pts T pc.env p (.own 1) data var.ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω₂ env₁))))
  /-- General `Assign` destination hole checkout/check-in (`live_place_pts_uninit` uniformly via
      `live_place_pts_to_uninit`, supporting `withRetag` deref witness `D` and `thV` validation!). -/
  assign_simple_uninit_acc :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ Ω₃ : SymState) (env₂ : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Place} {rv : MiniRust.LLBC.Rvalue}
      {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
      {mDest : PolyPlaceExpr} (p : MrPlace) (mv : MrValue) (tyd tys : MiniRust.Ty)
      (hres : ResolvePlace Ω₂ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
      (htyEq : τ_new.eqUpToRegions τ_dest = true)
      (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest),
      hypPlOp.DestPre fr Ω dest p tyd -∗
      hypRval.ValWit v_new τ_new mv tys -∗
      val_valid T pc.env mv tys -∗
      CharonSimInv sc ci TermPost extPin fr Ω₂ env₂ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(⌜tyd = tys ∧ Target.WidePtrWf T ∧ tyd.Wf T pc.env.prog⌝ ∗
          live_place_pts_uninit T pc.env p (.own 1) tyd ∗
          val_valid T pc.env mv tyd ∗
          (if Bool.and (rvalueNeedsRetag rv) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
            iprop(∃ D : IProp GF,
              ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv tyd).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
              D ∗
              (live_place_pts T pc.env p (.own 1) mv tyd -∗ D -∗
                ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                    ⌜Thread.SameRuntime th thV ∧
                      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                      ⊤ ci.entryMask ci.entryMask thV mmDestV
                      (fun p' ty' => iprop(⌜p' = p ∧ ty' = tyd⌝ ∗
                        live_place_pts T pc.env p' (.own 1) mv ty' ∗ D ∗
                        (live_place_pts T pc.env p' (.own 1) mv ty' -∗ D -∗
                          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                            (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂))))) ∧
                  (∀ lid lty,
                    ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                      (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂)))))
           else
            (live_place_pts T pc.env p (.own 1) mv tyd -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (CharonSimInv sc ci TermPost extPin fr Ω₃ env₂)))))
  /-- Statement-level `Assign` for `"BoxDerefTransmute"` (`last_assign_boxDerefTransmute`). -/
  assign_boxDerefTransmute_stmt :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω Ω₁ Ω₂ Ω₃ : SymState) (env_exec : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Place} {op : MiniRust.LLBC.Operand}
      {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {srcPlace boxPlace : MiniRust.LLBC.Place} {elem : MiniRust.LLBC.ProjectionElem}
      {mDest : PolyPlaceExpr} {tgt : PolyTyId} {innerVal : PolyValueExpr}
      {mmDest : PlaceExpr} {mmRval : ValueExpr}
      (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
        (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv)
      (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (hbnd : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
      (htyEq : τ_new.eqUpToRegions τ_dest = true)
      (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (hop : op = .Copy srcPlace ∨ op = .Move srcPlace)
      (hsrc : srcPlace.kind = .Projection boxPlace elem)
      (hinner : (∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty = true ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op innerVal)
      (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest)
      (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty tgt)
      (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
      (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
        (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Ψ) -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th (.Assign mmDest mmRval)
        (fun th1 => iprop(⌜th1 = th⌝ ∗ ∃ env₂, Ψ env₂ ∗ CharonSimInv sc ci TermPost extPin fr Ω₃ env₂))
  /-- `Box` ADT aggregate slice step (`AstStmtsLower.assignBoxAdt`). -/
  assign_boxAdt_slice_stmt :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ Ω₃ : SymState) (env_exec : SymExecEnv sc.ctx)
      {dest : MiniRust.LLBC.Place} {ref : MiniRust.LLBC.TypeDeclRef}
      {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
      {rest : List MiniRust.LLBC.Statement}
      {st : AstState T ctx ci (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest)}
      (hst_fr : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {ptrTmp : Nat} {extraTmps : List Nat} {mDest : PolyPlaceExpr} {destTyId : PolyTyId}
      {withRetag : Bool} {initStmts boxSlice : List PolyStatement} {mRestBox : List _root_.MiniRust.Statement}
      (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
        (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
      (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
      (hbnd : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
      (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
      (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
      (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
      (htyEq : τ_new.eqUpToRegions τ_dest = true)
      (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
      (hboxTy : isLoweredBoxTy ctx.krate dest.ty = true)
      (hwt : withRetag = (!tyDefinitelyNoRetag ctx.krate dest.ty))
      (hnodup : (ptrTmp :: extraTmps).Nodup)
      (hops : AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
        (ctx.sb.locals.map (·.index)) (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts)
      (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest)
      (hty : TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty destTyId)
      (hslice : boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
        ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++ (if withRetag then [.Validate mDest false] else []))
      (hinst : StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
        boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox))
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      (Φ_end : StackFrame (BasicMem T) → AstState T ctx ci rest → SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Ψ) -∗
      (∀ fr_end (st' : AstState T ctx ci rest) env₂,
        ⌜Thread.SameRuntime st.th st'.th ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        Ψ env₂ -∗
        CharonSimInv sc ci TermPost extPin fr_end Ω₃ env₂ -∗
        Φ_end fr_end st' env₂) -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask st.th (.StorageLive ⟨mkName ptrTmp⟩)
        (fun th1 => iprop(∃ callers1 fr1 callers0 fr0,
          ⌜st.th.stack = callers0 ++ [fr0] ∧ th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
            fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
          MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask
            { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
            mRestBox (fun th_end => iprop(∃ (fr_end : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th th_end ∧
                th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                           state := .Enabled, unwind_payloads := ci.up } ∧
                st'.th = th_end ∧ fr_end.func = ctx.mfn ∧
                fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                fr_end.extra = () ∧ LLBC.IrisExt.specMapSorted fr_end.locals ∧
                (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
              (∃ env₂, Φ_end fr_end st' env₂)))))
  /-- `Return` extraction consuming `CharonSimInv` and producing `last_return_general` ingredients,
      routing `NaPool ci.γt (↑unsyncN)` cleanly through `D` into `Post ret_val` (`M62` bridge). -/
  extract_return_slots :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      {v_ret : SymVal} (hlive : Ω.getLocal? 0 = some (.live v_ret))
      (howned : v_ret.isOwnedReturned = true)
      (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) (Post : MrValue → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      Ψ (.ret env_exec) -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
            (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
            (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF),
          ⌜List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots) ∧
            ret_local_ptr.provenance = some (ret_id, ()) ∧
            ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
            ci.callee_ret_ty.Wf T pc.env.prog ∧
            (D ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          D ∗
          stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
            ret_val ci.callee_ret_ty ∗
          listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots ∗
          (D -∗ Post ret_val)))
  /-- Low-level MiniRust `.Deinit` statement transition (`Deinit mmPlace` via `lstmt_deinit_loc_hole`). -/
  deinit_loc_stmt :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Place) (mmPlace : PlaceExpr)
      {h_pl : SymHole} {τ_pl : SymTy} {Ω' : SymState}
      (hread : ∃ v_old, h_pl.read? Ω = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
      (hwrite : h_pl.write? Ω (.bot τ_pl) = some Ω'),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
        (fun th1 => iprop(⌜th1 = th⌝ ∗ CharonSimInv sc ci TermPost extPin fr Ω' env_exec))

end ParametricHypotheses

/-! ## Section 3: Reorg, StateRel, `Nop`, Sequence, & `StorageLive` / `StorageDead` / `Deinit` -/

section BasicAndStorageStmts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}
  {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
  {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
  {extPin : CharonExtPinInv GF}
  {hypPlOp : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin}
  {hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin hypPlOp}

/-- Soundness for `SymEval.reorgPre`: absorbs `ReorgWithEnv` into `LAstWP` via `last_lupd`. -/
theorem stmtSound_reorgPre
    (hypReorg : ReorgWithEnvSoundHyp sc ctx ci TermPost extPin)
    {Ω Ω' : SymState} {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci stmts)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec >>= it) Ψ -∗
    (∀ env',
      CharonSimInv sc ci TermPost extPin fr Ω' env' -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env') Ψ -∗
      LAstWP ctx ci TermPost ci.entryMask stmts post st) -∗
    LAstWP ctx ci TermPost ci.entryMask stmts post st := by
  iintro Hsim Hwp Hcont
  ihave Hwp1 := wpWith_bind_inv (xf env_exec) it Ψ $$ Hwp
  iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
    $$ [Hsim Hwp1]
  · iapply (hypReorg.reorg_sound fr Ω Ω' env_exec xf hreorg _) $$ Hsim Hwp1
  · iintro ⟨%env', Hψ', Hsim'⟩
    iapply Hcont $$ Hsim' Hψ'

/-- Soundness for `SymEval.stateRelPre`: absorbs `StateRelWithEnv` into `LAstWP` via `last_lupd`. -/
theorem stmtSound_stateRelPre
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    {Ω Ω' : SymState} {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci stmts)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec >>= it) Ψ -∗
    (∀ env',
      CharonSimInv sc ci TermPost extPin fr Ω' env' -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env') Ψ -∗
      LAstWP ctx ci TermPost ci.entryMask stmts post st) -∗
    LAstWP ctx ci TermPost ci.entryMask stmts post st := by
  iintro Hsim Hwp Hcont
  ihave Hwp1 := wpWith_bind_inv (xf env_exec) it Ψ $$ Hwp
  iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
    $$ [Hsim Hwp1]
  · iapply (hypRel.stateRel_sound fr Ω Ω' env_exec xf hrel _) $$ Hsim Hwp1
  · iintro ⟨%env', Hψ', Hsim'⟩
    iapply Hcont $$ Hsim' Hψ'

/-- Soundness for `SymEval.nop`. -/
theorem stmtSound_nop
    (fr : StackFrame (BasicMem T)) {rest : List MiniRust.LLBC.Statement}
    (st : AstState T ctx ci (.Nop :: rest))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      Ψ (.normal env_exec) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Nop :: rest) post st := by
  iintro Hsim Hwp Hcont
  rw [wpWith_pure]
  iapply last_fupd
  imod Hwp with Hψ
  imodintro
  iapply (last_nop (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  iintro %st' %hst'
  iapply Hcont $$ [] Hsim Hψ
  ipureintro; exact hst'

/-- Soundness for `SymEval.nil`. -/
theorem stmtSound_nil
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci [])
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask [] (charonAstPost sc ci TermPost extPin Ψ) st := by
  iintro Hsim Hwp
  rw [wpWith_pure]
  iapply last_fupd
  imod Hwp with Hψ
  imodintro
  iapply (last_nil (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  dsimp only [charonAstPost]
  iexists fr, Ω, env_exec
  isplitr; · ipureintro; exact hth
  iframe Hsim Hψ

/-- Soundness for `SymEval.cons` (`SymEvalStmtsCharon` sequencing). -/
theorem stmtSound_cons
    {stmt : MiniRust.LLBC.Statement} {rest : List MiniRust.LLBC.Statement}
    {it_s it_ss : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (st : AstState T ctx ci (stmt :: rest))
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (Hhead : ∀ (st₁ : AstState T ctx ci [stmt]), ⌜st₁.th = st.th⌝ -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec)
        (fun ex => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (match ex with
           | .normal env' => it_ss env'
           | .brk d env' => pure (.brk d env')
           | .contLoop d env' => pure (.contLoop d env')
           | .ret env' => pure (.ret env')) Ψ) -∗
      LAstWP ctx ci TermPost ci.entryMask [stmt]
        (post.withNormal (fun th' => iprop(∀ st₂ : AstState T ctx ci rest, ⌜st₂.th = th'⌝ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st₂))) st₁) :
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        match ← it_s env_exec with
        | .normal env' => it_ss env'
        | .brk d env' => pure (.brk d env')
        | .contLoop d env' => pure (.contLoop d env')
        | .ret env' => pure (.ret env')) Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (stmt :: rest) post st := by
  iintro Hwp
  ihave Hwp1 := wpWith_bind_inv (it_s env_exec) _ Ψ $$ Hwp
  iapply (last_cons (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  iintro %st₁ %hst₁
  iapply Hhead $$ [] Hwp1
  ipureintro; exact hst₁

/-- Soundness for `SymEval.consDiverge`. -/
theorem stmtSound_consDiverge
    {stmt : MiniRust.LLBC.Statement} {rest : List MiniRust.LLBC.Statement}
    (st : AstState T ctx ci (stmt :: rest))
    (post : LAstPost T GF) :
    (∀ st₁ : AstState T ctx ci [stmt], ⌜st₁.th = st.th⌝ -∗
      LAstWP ctx ci TermPost ci.entryMask [stmt] (post.withNormal (fun _ => iprop(False))) st₁) -∗
    LAstWP ctx ci TermPost ci.entryMask (stmt :: rest) post st := by
  iintro Hhead
  iapply (last_cons (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  iintro %st₁ %hst₁
  iapply (last_wand_normal (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  · iintro %_ HF; iexfalso; iexact HF
  · iapply Hhead $$ []; ipureintro; exact hst₁

/-- Soundness for `SymEval.storageLiveParam` (`loc ≤ argCount` preallocated skip). -/
theorem stmtSound_storageLiveParam
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {loc : LocalId} {rest : List MiniRust.LLBC.Statement}
    (hle : loc ≤ sc.argCount)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageLive loc :: rest))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      Ψ (.normal env_exec) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageLive loc :: rest) post st := by
  have hskip : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = true := by
    rw [← hypOps.hargCount]; simp [hle]
  iintro Hsim Hwp Hcont
  rw [wpWith_pure]
  iapply last_fupd
  imod Hwp with Hψ
  imodintro
  iapply (last_storageLive_skip (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hskip)
  iintro %st' %hst'
  iapply Hcont $$ [] Hsim Hψ
  ipureintro; exact hst'

/-- Soundness for `SymEval.storageLiveExtra` (`loc > argCount` fresh stack allocation & reuse). -/
theorem stmtSound_storageLiveExtra
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {loc : LocalId} {τ_d : SymTy} {Ω Ω₁ : SymState} {rest : List MiniRust.LLBC.Statement}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hgt : loc > sc.argCount)
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.storageLive loc τ_d) Ω₁ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageLive loc :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageLive loc :: rest) post st := by
  have hgt_ctx : loc > ctx.sb.argCount := by rw [← hypOps.hargCount]; exact hgt
  have hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false := by
    have hnz : loc ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_ctx)
    have hnle : ¬ (loc ≤ ctx.sb.argCount) := Nat.not_le.mpr hgt_ctx
    simp [hnz, hnle]
  have hloc_any : Ω.getLocal? loc = some (.dead τ_d) ∨ ∃ v, Ω.getLocal? loc = some (.live v) := by
    rcases hdead with h | h
    · exact .inl h
    · exact .inr ⟨.bot τ_d, h⟩
  obtain ⟨pty, rty, sz, al, hmem, hres, hlay, hwf, _⟩ := hypOps.local_info_ok loc τ_d Ω hloc_any
  iintro Hsim Hwp Hcont
  ihave Hacc := hypOps.storageLive_extra_acc fr Ω env_exec hgt_ctx hdead hres hlay $$ Hsim
  icases Hacc with (⟨%hnone, Hfresh_cl⟩ | ⟨%old_id, %old_ba, #Hloc_old, Hown_old, Hreuse_cl⟩)
  · let P : IProp GF := iprop(
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
        Ψ (.normal env₁) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') ∗
        (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T)),
        ⌜0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          fr'.func = ctx.mfn ∧
          fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
          (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
        localPlace T fr' loc id ba rty.ty sz al -∗
        locOwn (GF := GF) ci.γf (.alloc id) pty .bot -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec)))
    have hstep_fresh : P ⊢@{IProp GF}
        ∀ (fr_s : StackFrame (BasicMem T)),
          ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_s], state := .Enabled, unwind_payloads := ci.up } ∧
            fr_s.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_s.locals⌝ -∗
          ⌜fr_s.locals.get ⟨mkName loc⟩ = none⌝ ∗
          (∀ (id : AllocId) (ba : Address) (fr' : StackFrame (BasicMem T))
             (st' : AstState T ctx ci rest),
            ⌜0 < ba ∧ al.isAligned ba = true ∧
              SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
              LLBC.IrisExt.specMapSorted fr'.locals ∧
              fr'.func = ctx.mfn ∧
              fr'.locals = fr_s.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) } ∧
              (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr_s.locals.get y) ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            localPlace T fr' loc id ba rty.ty sz al -∗
            locOwn (GF := GF) ci.γf (.alloc id) pty .bot -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') := by
      iintro ⟨Hwp', Hcont', Hfresh_cl'⟩ %fr_s %⟨hfr_eq, hfn_s, hsort_s⟩
      have hfr_same : fr_s = fr := by
        have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hfr_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
        exact h1.1.symm
      subst hfr_same
      isplitr; · ipureintro; exact hnone
      iintro %id %ba %fr' %st' %⟨hpos, hal, hinb, _, hfn', hloc', hne', hst'⟩ #Hloc' Hown'
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hfresh_cl' Hown']
      · iapply Hfresh_cl' $$ [] Hloc' Hown'
        ipureintro; exact ⟨hpos, hal, hinb, hfn', hloc', fun y hy => hne' y hy⟩
      · iintro Hsim_mid
        ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp'
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim_mid Hwp_bind]
        · iapply (hypRel.stateRel_sound fr' (Ω.storageLive loc τ_d) Ω₁ env_exec xf_rel hrel _) $$ Hsim_mid Hwp_bind
        · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
          rw [wpWith_pure]
          iapply last_fupd
          imod Hwp_ret with Hψ
          imodintro
          iapply Hcont' $$ [] Hsim_fin Hψ
          ipureintro; exact hst'
    iapply (BI.later_intro.trans (last_storageLive_fresh (ctx := ctx) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask) hns pty rty sz al hmem hres hlay hwf P hstep_fresh))
    dsimp only [P]; iframe Hwp Hcont Hfresh_cl
  · let P : IProp GF := iprop(
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
        Ψ (.normal env₁) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') ∗
      locOwn (GF := GF) ci.γf (.alloc old_id) pty .bot ∗
      localPlace T fr loc old_id old_ba rty.ty sz al ∗
      (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
         (fr' : StackFrame (BasicMem T)),
        ⌜new_ptr.provenance = some (new_id, ()) ∧
          0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
          SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          fr'.func = ctx.mfn ∧
          fr'.locals = fr.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
          (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
        localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
        locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (CharonSimInv sc ci TermPost extPin fr' (Ω.storageLive loc τ_d) env_exec)))
    have hstep_reuse : P ⊢@{IProp GF}
        ∀ (fr_s : StackFrame (BasicMem T)),
          ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_s], state := .Enabled, unwind_payloads := ci.up } ∧
            fr_s.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_s.locals⌝ -∗
          ∃ (old_id' : AllocId) (old_ba' : Address),
            localPlace T fr_s loc old_id' old_ba' rty.ty sz al ∗
            locOwn (GF := GF) ci.γf (.alloc old_id') pty .bot ∗
            (∀ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit))
               (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜new_ptr.provenance = some (new_id, ()) ∧
                0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
                SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
                LLBC.IrisExt.specMapSorted fr'.locals ∧
                fr'.func = ctx.mfn ∧
                fr'.locals = fr_s.locals.insertOnly ⟨mkName loc⟩ new_ptr ∧
                (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr_s.locals.get y) ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗
              locOwn (GF := GF) ci.γf (.alloc new_id) pty .bot -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st') := by
      iintro ⟨Hwp', Hcont', Hown_old', Hloc_old', Hreuse_cl'⟩ %fr_s %⟨hfr_eq, hfn_s, hsort_s⟩
      have hfr_same : fr_s = fr := by
        have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hfr_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
        exact h1.1.symm
      subst fr_s
      iexists old_id, old_ba
      isplitl [Hloc_old']; · iexact Hloc_old'
      isplitl [Hown_old']; · iexact Hown_old'
      iintro %new_id %new_ptr %fr' %st' %⟨hnp, hpos, hal, hinb, _, hfn', hloc', hne', hst'⟩ #Hloc' Hown'
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hreuse_cl' Hown']
      · iapply Hreuse_cl' $$ [] Hloc' Hown'
        ipureintro; exact ⟨hnp, hpos, hal, hinb, hfn', hloc', fun y hy => hne' y hy⟩
      · iintro Hsim_mid
        ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp'
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim_mid Hwp_bind]
        · iapply (hypRel.stateRel_sound fr' (Ω.storageLive loc τ_d) Ω₁ env_exec xf_rel hrel _) $$ Hsim_mid Hwp_bind
        · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
          rw [wpWith_pure]
          iapply last_fupd
          imod Hwp_ret with Hψ
          imodintro
          iapply Hcont' $$ [] Hsim_fin Hψ
          ipureintro; exact hst'
    iapply (BI.later_intro.trans (last_storageLive_reuse (ctx := ctx) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask) hns pty rty sz al hmem hres hlay hwf P hstep_reuse))
    dsimp only [P]; iframe Hwp Hcont Hown_old Hloc_old Hreuse_cl

/-- Soundness for `SymEval.storageDeadParam` (`loc ≤ argCount` preallocated skip). -/
theorem stmtSound_storageDeadParam
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {loc : LocalId} {rest : List MiniRust.LLBC.Statement}
    (hle : loc ≤ sc.argCount)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageDead loc :: rest))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
      Ψ (.normal env_exec) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  have hskip : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = true := by
    rw [← hypOps.hargCount]; simp [hle]
  iintro Hsim Hwp Hcont
  rw [wpWith_pure]
  iapply last_fupd
  imod Hwp with Hψ
  imodintro
  have hle_ctx : loc ≤ ctx.sb.argCount := by rw [← hypOps.hargCount]; exact hle
  ihave Hsim' := hypOps.storageDead_param_ok fr Ω env_exec hle_ctx $$ Hsim
  iapply (last_storageDead_skip (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hskip)
  iintro %st' %hst'
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- Soundness for `SymEval.storageDead` (`loc > argCount` user local deallocation via
    `last_storageDead_deinit` or `last_storageDead_none`). -/
theorem stmtSound_storageDead
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {loc : LocalId} {τ : SymTy} {Ω Ω₁ Ω₂ : SymState} {rest : List MiniRust.LLBC.Statement}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hgt : loc > sc.argCount)
    (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
    (hty : Ω.localSymTy? loc = some τ)
    (hdead : Ω.storageDead loc τ = some Ω₁)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ Ω₂ xf_rel)
    (hgetLoc : ∃ v, Ω.getLocal? loc = some (.live v))
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageDead loc :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₂ env₁ -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  have hgt_ctx : loc > ctx.sb.argCount := by rw [← hypOps.hargCount]; exact hgt
  have hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false := by
    have hnz : loc ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_ctx)
    have hnle : ¬ (loc ≤ ctx.sb.argCount) := Nat.not_le.mpr hgt_ctx
    simp [hnz, hnle]
  obtain ⟨pty, rty, sz, al, _, hres, hlay, hwf, hmfn⟩ := hypOps.local_info_ok loc τ Ω (.inr hgetLoc)
  iintro Hsim Hwp Hcont
  ihave Hacc := hypOps.storageDead_extra_acc fr Ω Ω₁ env_exec hgt_ctx hbox hty hdead hres hlay $$ Hsim
  icases Hacc with (⟨%hnone, Hsim₁⟩ | ⟨%id, %ba, %v, Hloc, Hown, Hclean, Hclose⟩)
  · let P : IProp GF := iprop(
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₂ env₁ -∗
        Ψ (.normal env₁) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') ∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env_exec)
    have hstep_none : P ⊢@{IProp GF}
        ∀ (fr_s : StackFrame (BasicMem T)),
          ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_s], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          ⌜fr_s.locals.get ⟨mkName loc⟩ = none⌝ ∗
          (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') := by
      iintro ⟨Hwp', Hcont', Hsim₁'⟩ %fr_s %hfr_eq
      have hfr_same : fr_s = fr := by
        have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hfr_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
        exact h1.1.symm
      subst fr_s
      isplitr; · ipureintro; exact hnone
      iintro %st' %hsame
      obtain ⟨fr', hst', _⟩ := st'.exists_frame
      have hsame' : Thread.SameRuntime
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
        rw [← hth, ← hst']; exact hsame
      ihave Hsim₁_fr := CharonSimInv_frame_sameRuntime hsame' $$ Hsim₁'
      ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp'
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hsim₁_fr Hwp_bind]
      · iapply (hypRel.stateRel_sound fr' Ω₁ Ω₂ env_exec xf_rel hrel _) $$ Hsim₁_fr Hwp_bind
      · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
        rw [wpWith_pure]
        iapply last_fupd
        imod Hwp_ret with Hψ
        imodintro
        iapply Hcont' $$ [] Hsim_fin Hψ
        ipureintro; exact hst'
    iapply (BI.later_intro.trans (last_storageDead_none (ctx := ctx) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask) hns rty.ty sz al hmfn hlay hwf P hstep_none))
    dsimp only [P]; iframe Hwp Hcont Hsim₁
  · let P : IProp GF := iprop(
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₂ env₁ -∗
        Ψ (.normal env₁) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') ∗
      localPlace T fr loc id ba rty.ty sz al ∗
      locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
      (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
        live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty) ∗
      (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
         (fr' : StackFrame (BasicMem T)),
        ⌜fr.locals.remove ⟨mkName loc⟩ = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
          locals'.get ⟨mkName loc⟩ = none ∧
          (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr.locals.get y) ∧
          fr'.func = ctx.mfn ∧ fr'.locals = locals'⌝ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (CharonSimInv sc ci TermPost extPin fr' Ω₁ env_exec)))
    have hstep_deinit : P ⊢@{IProp GF}
        ∀ (fr_s : StackFrame (BasicMem T)),
          ⌜st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_s], state := .Enabled, unwind_payloads := ci.up } ∧
            fr_s.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_s.locals⌝ -∗
          ∃ (id' : AllocId) (ba' : Address) (v' : LLBCVal),
            localPlace T fr_s loc id' ba' rty.ty sz al ∗
            locOwn (GF := GF) ci.γf (.alloc id') pty v' ∗
            (ownValPlace ctx.κ ci.γt (stackPlace id' ba') pty v' ==∗
              live_place_pts_uninit T pc.env (stackPlace id' ba') (.own 1) rty.ty) ∗
            (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
               (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜fr_s.locals.remove ⟨mkName loc⟩ = (some { addr := ba', provenance := some (id', ()) }, locals') ∧
                LLBC.IrisExt.specMapSorted locals' ∧
                locals'.get ⟨mkName loc⟩ = none ∧
                (∀ y, y ≠ ⟨mkName loc⟩ → locals'.get y = fr_s.locals.get y) ∧
                fr'.func = ctx.mfn ∧
                fr'.locals = locals' ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st') := by
      iintro ⟨Hwp', Hcont', Hloc', Hown', Hclean', Hclose'⟩ %fr_s %⟨hfr_eq, _, _⟩
      have hfr_same : fr_s = fr := by
        have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hfr_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
        exact h1.1.symm
      subst fr_s
      iexists id, ba, v
      isplitl [Hloc']; · iexact Hloc'
      isplitl [Hown']; · iexact Hown'
      isplitl [Hclean']; · iexact Hclean'
      iintro %locals' %fr' %st' %⟨hrem, _, hnone', hne', hfn', hlocs', hst'⟩
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hclose']
      · iapply Hclose' $$ []
        ipureintro; exact ⟨hrem, hnone', fun y hy => hne' y hy, hfn', hlocs'⟩
      · iintro Hsim₁
        ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp'
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim₁ Hwp_bind]
        · iapply (hypRel.stateRel_sound fr' Ω₁ Ω₂ env_exec xf_rel hrel _) $$ Hsim₁ Hwp_bind
        · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
          rw [wpWith_pure]
          iapply last_fupd
          imod Hwp_ret with Hψ
          imodintro
          iapply Hcont' $$ [] Hsim_fin Hψ
          ipureintro; exact hst'
    iapply (BI.later_intro.trans (last_storageDead_deinit (ctx := ctx) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask) hns pty rty sz al hres hlay P hstep_deinit))
    dsimp only [P]; iframe Hwp Hcont Hloc Hown Hclean Hclose

/-- Statement-level `Deinit` transition (`LStmtWP ... (.Deinit mmPlace)`). -/
theorem lstmt_deinit_charon_sound
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Place) (mmPlace : PlaceExpr)
    {h_pl : SymHole} {τ_pl : SymTy} {Ω' : SymState}
    (hread : ∃ v_old, h_pl.read? Ω = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_pl.write? Ω (.bot τ_pl) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
      (fun th1 => iprop(⌜th1 = th⌝ ∗ CharonSimInv sc ci TermPost extPin fr Ω' env_exec)) :=
  hypOps.deinit_loc_stmt fr th hth Ω env_exec pl mmPlace hread hwrite

end BasicAndStorageStmts

/-! ## Section 4: `PlaceMention`, `SetDiscriminant`, & `Assign` (General / `BoxDerefTransmute` / `BoxAdt`) -/

section PlaceMentionSetDiscAndAssign

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}
  {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
  {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
  {extPin : CharonExtPinInv GF}
  {hypPlOp : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin}
  {hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin hypPlOp}

/-- Soundness for `SymEval.placeMention`. -/
theorem stmtSound_placeMention
    (hypPlOp : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin)
    {pl : MiniRust.LLBC.Place} {sp : SymPlace} {Ω Ω₁ : SymState}
    {rest : List MiniRust.LLBC.Statement}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.PlaceMention pl :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.PlaceMention pl :: rest) post st := by
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
    iintro ⟨Hsim', Hwp', Hcont'⟩ %mPlace %mmPlace %⟨hpl, hpi⟩
    ihave Hwp_bind := wpWith_bind_inv (it_pl env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp'
    iapply (hypPlOp.evalPlace_mention_sound fr st.th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbounds hpl hpi _ _) $$ Hsim' Hwp_bind
    iintro %env₁ Hwp_ret Hsim₁ %p %ty %st' %hsame
    obtain ⟨fr', hst', _⟩ := st'.exists_frame
    have hsame' : Thread.SameRuntime
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
      rw [← hth, ← hst']; exact hsame
    ihave Hsim₁' := CharonSimInv_frame_sameRuntime hsame' $$ Hsim₁
    rw [wpWith_pure]
    iapply last_fupd
    imod Hwp_ret with Hψ
    imodintro
    iapply Hcont' $$ [] Hsim₁' Hψ
    ipureintro; exact hst'
  iintro Hsim Hwp Hcont
  iapply (BI.later_intro.trans (last_placeMention (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) P hstep))
  dsimp only [P]; iframe Hsim Hwp Hcont

/-- Soundness for `SymEval.setDiscriminant`. -/
theorem stmtSound_setDiscriminant
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {dest : MiniRust.LLBC.Place} {vid : VariantId} {Ω Ω₁ Ω₂ Ω₃ : SymState}
    {rest : List MiniRust.LLBC.Statement} {sp : SymPlace} {h_dest : SymHole} {v_old : SymVal}
    {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp h_dest) (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (hnotInShr : h_dest.insideLoanShr = false) (hread : h_dest.read? Ω₁ = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hdestTy : placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs))
    (htd : (krate.typeDecls[tid]?).join = some td) (henum : td.kind = .Enum variants)
    (hvd : variants[vid]? = some vd) (hfieldless : vd.fields = [])
    (hwrite : h_dest.write? Ω₁ (.variant tid vid vd.discriminant.value []) = some Ω₂)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.SetDiscriminant dest vid :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₂,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₃ env₂ -∗
      Ψ (.normal env₂) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.SetDiscriminant dest vid :: rest) post st := by
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₂,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₃ env₂ -∗
      Ψ (.normal env₂) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (ref : MiniRust.LLBC.TypeDeclRef) (mDest : PolyPlaceExpr) (mmDest : PlaceExpr) (disc : Int),
        ⌜dest.ty = .Adt ref ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          variantDiscriminant? pc.bundle ref.id vid = .ok disc⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun p ty => iprop(∃ variants discr_ty disc0 size align var data,
            ⌜ty = .Enum variants discr_ty disc0 size align ∧
              ty.Wf T pc.env.prog ∧
              variants.get disc = some var ∧
              align.isAligned p.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_pts T pc.env p (.own 1) data var.ty ∗
            live_place_inbounds T p size ∗
            (live_place_pts T pc.env p (.own 1) (.Variant disc data) ty -∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost ci.entryMask rest post st'))) := by
    iintro ⟨Hsim', Hwp', Hcont'⟩ %ref %mDest %mmDest %disc %⟨hdest_ty, hpl, hpi, hvdisc⟩
    ihave Hwp_bind := wpWith_bind_inv (it_pl env_exec)
      (fun env₁ => do let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ $$ Hwp'
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₂ := ci.entryMask)
      (Φ := fun _ _ => iprop(∃ env₁,
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ ∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁))) $$ [Hsim' Hwp_bind]
    · iapply (hypPlOp.evalPlace_sound fr st.th hth Ω Ω₁ env_exec dest sp it_pl mDest mmDest false
        hexpr hbounds hpl hpi
        (fun _ _ => iprop(∃ env₁,
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ ∗
          CharonSimInv sc ci TermPost extPin fr Ω₁ env₁))
        (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ))
        $$ Hsim' Hwp_bind
      iintro %env₁ %p_mr %ty_mr Hwp_rel Hsim₁ _
      iexists env₁
      iframe Hwp_rel Hsim₁
    · iintro %p %ty ⟨%env₁, Hwp_rel, Hsim₁⟩
      ihave Hacc := hypOps.setDiscriminant_acc fr Ω Ω₁ Ω₂ env₁ hres hbox
        hnotInShr hread hnoLB hdestTy htd henum hvd hfieldless hwrite hdest_ty hvdisc $$ Hsim₁
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hwp_rel Hcont'] Hacc
      iintro ⟨%mrVs, %dt, %d0, %sz, %al, %var, %data, %hp, Hpts, #Hinb, Hclose⟩
      iexists mrVs, dt, d0, sz, al, var, data
      isplitr; · ipureintro; exact hp
      isplitl [Hpts]; · iexact Hpts
      isplitr; · iexact Hinb
      iintro Hpts' %st' %hsame
      obtain ⟨fr', hst', _⟩ := st'.exists_frame
      have hsame' : Thread.SameRuntime
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
        rw [← hth, ← hst']; exact hsame
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)) $$ [Hclose Hpts']
      · iapply Hclose $$ Hpts'
      · iintro Hsim₂
        ihave Hsim₂' := CharonSimInv_frame_sameRuntime hsame' $$ Hsim₂
        ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₁) (fun env₂ => pure (.normal env₂)) Ψ $$ Hwp_rel
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim₂' Hwp_rel2]
        · iapply (hypRel.stateRel_sound fr' Ω₂ Ω₃ env₁ xf_rel hrel _) $$ Hsim₂' Hwp_rel2
        · iintro ⟨%env₂, Hwp_ret, Hsim₃⟩
          rw [wpWith_pure]
          iapply last_fupd
          imod Hwp_ret with Hψ
          imodintro
          iapply Hcont' $$ [] Hsim₃ Hψ
          ipureintro; exact hst'
  iintro Hsim Hwp Hcont
  iapply (BI.later_intro.trans (last_setDiscriminant (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) P hstep))
  dsimp only [P]; iframe Hsim Hwp Hcont

/-- Core shared helper for `assignSimple` (`LPlaceWP mmDest` + `LValWP mmRval` + optional `Validate`),
    used uniformly by both `stmtSound_assign_simple` (`last_assign_uninit`) and
    `stmtSound_assign_boxAdt` (`last_assign_boxAdt_either.1`). -/
private theorem assignSimple_lstmt_core
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {dest : MiniRust.LLBC.Place} {rv : MiniRust.LLBC.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest rv :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest)
    (hmrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv dest.ty mRval)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') ⊢@{IProp GF}
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask st.th mmDest
      (fun p ty_dst =>
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th mmRval
          (fun v ty_src =>
            iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
              live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
              val_valid T pc.env v ty_dst ∗
              (if Bool.and (rvalueNeedsRetag rv) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                iprop(∃ D : IProp GF,
                  ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
                    langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                  D ∗
                  (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
                    ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                        ⌜Thread.SameRuntime st.th thV ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                          ⊤ ci.entryMask ci.entryMask thV mmDestV
                          (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                            live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                            (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
                      (∀ lid lty,
                        ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                          (!tyHasSafePtr lty) = true⌝ -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost ci.entryMask rest post st'))))
               else
                iprop(live_place_pts T pc.env p (.own 1) v ty_dst -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                    LAstWP ctx ci TermPost ci.entryMask rest post st'))))) := by
  iintro ⟨Hsim, Hwp, Hcont⟩
  ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec)
    (fun env₁ _ => do let env₂ ← it_pl env₁; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ $$ Hwp
  iapply (hypPlOp.evalDestPre_sound fr st.th hth Ω Ω₁ Ω₂ env_exec dest rv v_new τ_new sp h_dest
    it_rv it_pl hrv hexpr hbounds hres hbox mDest mmDest hpl hpi _) $$ Hsim
  iintro %p %tyd HdestPre Hsim0
  iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (F₂ := ci.entryMask)
    (Φ := fun mv tys => iprop(∃ env₁,
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁)
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ∗
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ ∗
      hypRval.ValWit v_new τ_new mv tys ∗
      val_valid T pc.env mv tys))) $$ [Hsim0 Hwp_bind]
  · have hwp_conv :
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun p =>
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₂ ← it_pl p.1; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ⊢@{IProp GF}
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun p =>
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl p.1) (fun env₂ =>
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)) := by
      iintro H0
      iapply (wpWith_wand (MSpecs := sc.MSpecs ci.γt) (TermPost := TermPost)) $$ [] H0
      iintro %p Hpl
      iapply (wpWith_bind_inv (it_pl p.1) (fun env₂ => do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)
      iexact Hpl
    ihave Hwp_bind' := hwp_conv $$ Hwp_bind
    iapply (hypRval.evalRval_sound fr st.th hth Ω Ω₁ env_exec rv dest.ty v_new τ_new
      it_rv mRval mmRval hrv hmrv hvi
      (fun mv tys => iprop(∃ env₁,
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁)
          (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ ∗
        hypRval.ValWit v_new τ_new mv tys ∗
        val_valid T pc.env mv tys))
      (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl p.1)
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)))
      $$ Hsim0 Hwp_bind'
    iintro %env₁ %a_new %mv %tys Hwp_pl Hsim₁ HvalWit #Hvv
    iexists env₁
    iframe Hwp_pl Hsim₁ HvalWit Hvv
  · iintro %mv %tys ⟨%env₁, Hwp_pl, Hsim₁, HvalWit, #Hvv⟩
    ihave Hpl_it := hypPlOp.evalPlaceITree_bind fr Ω Ω₁ Ω₂ env₁ dest sp it_pl hexpr hbounds p tyd
      (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) $$ HdestPre Hsim₁ Hwp_pl
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hpl_it
    iintro ⟨HdestPre, %env₂, Hwp_rel, Hsim₂⟩
    ihave Hacc := hypOps.assign_simple_uninit_acc fr st.th hth Ω Ω₁ Ω₂ Ω₃ env₂
      (rv := rv) p mv tyd tys hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hpl
      $$ HdestPre HvalWit Hvv Hsim₂
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hwp_rel Hcont] Hacc
    iintro ⟨%⟨htyeq, hwide, hwf⟩, Huninit, #Hvv_d, Hretag⟩
    isplitr; · ipureintro; exact ⟨htyeq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitr; · iexact Hvv_d
    by_cases hre : Bool.and (rvalueNeedsRetag rv) (!tyDefinitelyNoRetag ctx.krate dest.ty) = true
    · irevert Hretag; simp only [hre, ↓reduceIte]; iintro Hretag
      icases Hretag with ⟨%D, %hD, HD, Hwand⟩
      iexists D; isplitr; · ipureintro; exact hD
      isplitl [HD]; · iexact HD
      iintro Hpts HD'
      ihave Hboth := Hwand $$ Hpts HD'
      isplit
      · iintro %thV %mmDestV %⟨hsameV, hpiV⟩
        ihave Hval_l := BI.and_elim_l $$ Hboth
        ihave HplV := Hval_l $$ %thV %mmDestV []
        · ipureintro; exact ⟨hsameV, hpiV⟩
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$
          [Hwp_rel Hcont] HplV
        iintro %p' %ty' ⟨%hp', Hpts', HD'', Hcl_upd⟩
        isplitr; · ipureintro; exact hp'
        isplitl [Hpts']; · iexact Hpts'
        isplitl [HD'']; · iexact HD''
        iintro Hpts''' HD''' %st' %hsame'
        obtain ⟨fr', hst', _⟩ := st'.exists_frame
        have hsame_fr : Thread.SameRuntime
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
          rw [← hth, ← hst']; exact hsame'
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hcl_upd Hpts''' HD''']
        · iapply Hcl_upd $$ Hpts''' HD'''
        · iintro Hsim₃
          ihave Hsim₃' := CharonSimInv_frame_sameRuntime hsame_fr $$ Hsim₃
          ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₂) (fun env₃ => pure (.normal env₃)) Ψ $$ Hwp_rel
          iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
            $$ [Hsim₃' Hwp_rel2]
          · iapply (hypRel.stateRel_sound fr' Ω₃ Ω₄ env₂ xf_rel hrel _) $$ Hsim₃' Hwp_rel2
          · iintro ⟨%env₃, Hwp_ret, Hsim₄⟩
            rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
            iapply Hcont $$ [] Hsim₄ Hψ
            ipureintro; exact hst'
      · iintro %lid %lty %hlid %st' %hsame'
        obtain ⟨fr', hst', _⟩ := st'.exists_frame
        have hsame_fr : Thread.SameRuntime
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
            { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
          rw [← hth, ← hst']; exact hsame'
        ihave Hskip_r := BI.and_elim_r $$ Hboth
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hskip_r]
        · iapply Hskip_r $$ []
          ipureintro; exact hlid
        · iintro Hsim₃
          ihave Hsim₃' := CharonSimInv_frame_sameRuntime hsame_fr $$ Hsim₃
          ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₂) (fun env₃ => pure (.normal env₃)) Ψ $$ Hwp_rel
          iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
            $$ [Hsim₃' Hwp_rel2]
          · iapply (hypRel.stateRel_sound fr' Ω₃ Ω₄ env₂ xf_rel hrel _) $$ Hsim₃' Hwp_rel2
          · iintro ⟨%env₃, Hwp_ret, Hsim₄⟩
            rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
            iapply Hcont $$ [] Hsim₄ Hψ
            ipureintro; exact hst'
    · have hrf : Bool.and (rvalueNeedsRetag rv) (!tyDefinitelyNoRetag ctx.krate dest.ty) = false :=
        Bool.eq_false_iff.mpr hre
      irevert Hretag; simp only [hrf, Bool.false_eq_true, ↓reduceIte]; iintro Hretag
      iintro Hpts %st' %hsame'
      obtain ⟨fr', hst', _⟩ := st'.exists_frame
      have hsame_fr : Thread.SameRuntime
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
        rw [← hth, ← hst']; exact hsame'
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hretag Hpts]
      · iapply Hretag $$ Hpts
      · iintro Hsim₃
        ihave Hsim₃' := CharonSimInv_frame_sameRuntime hsame_fr $$ Hsim₃
        ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₂) (fun env₃ => pure (.normal env₃)) Ψ $$ Hwp_rel
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim₃' Hwp_rel2]
        · iapply (hypRel.stateRel_sound fr' Ω₃ Ω₄ env₂ xf_rel hrel _) $$ Hsim₃' Hwp_rel2
        · iintro ⟨%env₃, Hwp_ret, Hsim₄⟩
          rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
          iapply Hcont $$ [] Hsim₄ Hψ
          ipureintro; exact hst'

/-- Soundness for simple `SymEval.assign` (`assignSimple` lowering via `last_assign_uninit`). -/
theorem stmtSound_assign_simple
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {dest : MiniRust.LLBC.Place} {rv : MiniRust.LLBC.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (hsimple :
      (∀ (op : MiniRust.LLBC.Operand), rv ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand) (extraOps : List MiniRust.LLBC.Operand),
          rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest rv :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assign dest rv :: rest) post st := by
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun p ty_dst =>
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              ⊤ ci.entryMask ci.entryMask st.th mmRval
              (fun v ty_src =>
                iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                  live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                  val_valid T pc.env v ty_dst ∗
                  (if Bool.and (rvalueNeedsRetag rv) (!tyDefinitelyNoRetag ctx.krate dest.ty) then
                    iprop(∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
                        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
                        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                            ⌜Thread.SameRuntime st.th thV ∧
                              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                              ⊤ ci.entryMask ci.entryMask thV mmDestV
                              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                                live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                                (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                    LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
                          (∀ lid lty,
                            ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                              (!tyHasSafePtr lty) = true⌝ -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
                   else
                    iprop(live_place_pts T pc.env p (.own 1) v ty_dst -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost ci.entryMask rest post st'))))) := by
    iintro ⟨Hsim', Hwp', Hcont'⟩ %mDest %mRval %mmDest %mmRval %⟨hpl, hmrv, hpi, hvi⟩
    iapply (assignSimple_lstmt_core hypRel hypOps hrv hexpr hbounds hres hbox hnotInShr hread hnoLB
      htyDest htyEq hwrite hrel fr st hth env_exec post Ψ mDest mRval mmDest mmRval hpl hmrv hpi hvi)
    iframe Hsim' Hwp' Hcont'
  iintro Hsim Hwp Hcont
  iapply (BI.later_intro.trans (last_assign_uninit (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) hsimple P hstep))
  dsimp only [P]; iframe Hsim Hwp Hcont

/-- Soundness for `"BoxDerefTransmute"` `SymEval.assign` via `last_assign_boxDerefTransmute`. -/
theorem stmtSound_assign_boxDerefTransmute
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {dest : MiniRust.LLBC.Place} {op : MiniRust.LLBC.Operand}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
      (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T))
    (st : AstState T ctx ci (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest) post st := by
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (srcPlace boxPlace : MiniRust.LLBC.Place) (elem : MiniRust.LLBC.ProjectionElem)
        (mDest : PolyPlaceExpr) (tgt : PolyTyId) (innerVal : PolyValueExpr)
        (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜(op = .Copy srcPlace ∨ op = .Move srcPlace) ∧
          srcPlace.kind = .Projection boxPlace elem ∧
          ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty = true ∧
              PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
            OperandLowers ctx.krate ctx.ptrSize pc.bundle op innerVal) ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty tgt ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
            (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))) := by
    iintro ⟨Hsim', Hwp', Hcont'⟩ %srcPlace %boxPlace %elem %mDest %tgt %innerVal %mmDest %mmRval
      %⟨hop, hsrc, hinner, hpl, hty, hpi, hvi⟩
    ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec)
      (fun env₁ _ => do let env₂ ← it_pl env₁; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ $$ Hwp'
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun th1 => iprop(⌜th1 = st.th⌝ ∗ ∃ env₂,
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ ∗
        CharonSimInv sc ci TermPost extPin fr Ω₃ env₂)))
      $$ [Hcont'] [Hsim' Hwp_bind]
    · iintro %th1 ⟨%hth1, %env₂, Hwp_rel, Hsim₃⟩
      isplitr; · ipureintro; exact hth1
      iintro %st' %hsame
      obtain ⟨fr', hst', _⟩ := st'.exists_frame
      have hsame_fr : Thread.SameRuntime
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
        rw [← hth, ← hst']; exact hsame
      ihave Hsim₃' := CharonSimInv_frame_sameRuntime hsame_fr $$ Hsim₃
      ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₂) (fun env₃ => pure (.normal env₃)) Ψ $$ Hwp_rel
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hsim₃' Hwp_rel2]
      · iapply (hypRel.stateRel_sound fr' Ω₃ Ω₄ env₂ xf_rel hrel _) $$ Hsim₃' Hwp_rel2
      · iintro ⟨%env₃, Hwp_ret, Hsim₄⟩
        rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
        iapply Hcont' $$ [] Hsim₄ Hψ
        ipureintro; exact hst'
    · have hwp_conv :
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun p =>
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₂ ← it_pl p.1; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ⊢@{IProp GF}
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) (fun env₂ =>
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)) := by
        iintro H0
        iapply (wpWith_wand (MSpecs := sc.MSpecs ci.γt) (TermPost := TermPost)) $$ [] H0
        iintro %p Hpl
        rcases p with ⟨env₁, _⟩
        iapply (wpWith_bind_inv (it_pl env₁) (fun env₂ => do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)
        iexact Hpl
      ihave Hwp_bind' := hwp_conv $$ Hwp_bind
      iapply (hypOps.assign_boxDerefTransmute_stmt fr st.th hth Ω Ω₁ Ω₂ Ω₃ env_exec hrv hexpr hbounds hres
        hbox hnotInShr hread hnoLB htyDest htyEq hwrite hop hsrc hinner hpl hty hpi hvi
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ))
        $$ Hsim' Hwp_bind'
  iintro Hsim Hwp Hcont
  iapply (BI.later_intro.trans (last_assign_boxDerefTransmute (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) P hstep))
  dsimp only [P]; iframe Hsim Hwp Hcont

/-- Soundness for `Box` ADT aggregate `SymEval.assign` via `last_assign_boxAdt_either`
    (covering both `assignSimple` and multi-statement `assignBoxAdt` lowerings). -/
theorem stmtSound_assign_boxAdt
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {dest : MiniRust.LLBC.Place} {ref : MiniRust.LLBC.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Operand} {extraOps : List MiniRust.LLBC.Operand}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
      (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T))
    (st : AstState T ctx ci (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign dest (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :: rest) post st := by
  let Q : PolyPlaceExpr → IProp GF := fun mDestQ =>
    iprop(∃ (p : MrPlace) (ty_dst : MiniRust.Ty) (v : MrValue) (D : IProp GF),
      ⌜ty_dst.Wf T pc.env.prog ∧
        (D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang v ty_dst).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
      D ∗
      live_place_pts T pc.env p (.own 1) v ty_dst ∗
      (live_place_pts T pc.env p (.own 1) v ty_dst -∗ D -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDestQ mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              ⊤ ci.entryMask ci.entryMask thV mmDestV
              (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗
                live_place_pts T pc.env p' (.own 1) v ty' ∗ D ∗
                (live_place_pts T pc.env p' (.own 1) v ty' -∗ D -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                    LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
          (∀ lid lty,
            ⌜mDestQ = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep1 : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle
            (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) dest.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
          (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (if Bool.and (rvalueNeedsRetag (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
                  (!tyDefinitelyNoRetag ctx.krate dest.ty) then
              (Q mDest ∗
                ((∀ (mmDestV : PlaceExpr) (thV : Thread (BasicMem T)),
                    ⌜PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV ∧
                      Thread.SameRuntime st.th thV⌝ -∗
                    Q mDest -∗
                    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
                      ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false) (fun th2 => iprop(
                        ⌜th2 = thV⌝ ∗
                        (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
                  (∀ lid lty,
                    ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    Q mDest -∗
                    (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                      LAstWP ctx ci TermPost ci.entryMask rest post st'))))
             else
              (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost ci.entryMask rest post st')))) := by
    iintro ⟨Hsim', Hwp', Hcont'⟩ %mDest %mRval %mmDest %mmRval %⟨hpl, hmrv, hpi, hvi⟩
    have hcore := assignSimple_lstmt_core hypRel hypOps hrv hexpr hbounds hres hbox hnotInShr
      hread hnoLB htyDest htyEq hwrite hrel fr st hth env_exec post Ψ mDest mRval mmDest mmRval
      hpl hmrv hpi hvi
    iapply (lstmt_assign_uninit_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask) st.th mmDest mmRval _ _
      BI.entails_refl)
    ihave Hstep := hcore $$ [Hsim' Hwp' Hcont']
    · iframe Hsim' Hwp' Hcont'
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [] Hstep
    iintro %p %ty_dst Hvl
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [] Hvl
    iintro %v %ty_src ⟨%⟨heq, hwide, hwf⟩, Huninit, Hvv, Hafter⟩
    isplitr; · ipureintro; exact ⟨heq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitl [Hvv]; · iexact Hvv
    iintro Hpts
    isplitr; · ipureintro; rfl
    cases hre : Bool.and (rvalueNeedsRetag (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
        (!tyDefinitelyNoRetag ctx.krate dest.ty)
    · irevert Hafter; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hafter
      iapply Hafter $$ Hpts
    · irevert Hafter; simp only [↓reduceIte]; iintro Hafter
      icases Hafter with ⟨%D, %hD, HD, Hafter0⟩
      isplitl [HD Hpts Hafter0]
      · dsimp only [Q]; iexists p, ty_dst, v, D
        isplitr; · ipureintro; exact ⟨hwf, hD⟩
        iframe HD Hpts Hafter0
      · isplit
        · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨%p0, %ty0, %v0, %D0, %⟨hwf0, hD0⟩, HD0, Hpts0, Hafter0⟩
          rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩
          have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
          iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            (F₁ := ci.entryMask) (F₂ := ci.entryMask) thV mmDestV false _ _ BI.entails_refl)
          ihave Hafter_all := Hafter0 $$ Hpts0 HD0
          ihave Hafter_l := BI.and_elim_l $$ Hafter_all
          ihave HlocV := Hafter_l $$ %thV %mmDestV []
          · ipureintro; exact ⟨⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrest_same⟩, hpiV⟩
          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [] HlocV
          iintro %p' %ty' ⟨%⟨hp', hty'⟩, Hpts0', HD0', Hcont0⟩
          subst hp' hty'
          iexists v0, D0
          isplitr; · ipureintro; exact ⟨hwf0, ctx.hwide, ⟨cV, frV, hstkV⟩, hD0⟩
          isplitl [Hpts0']; · iexact Hpts0'
          isplitl [HD0']; · iexact HD0'
          iintro ⟨Hpts0'', HD0''⟩
          isplitr; · ipureintro; rfl
          iapply Hcont0 $$ Hpts0'' HD0''
        · iintro %lid %lty %hl ⟨%p0, %ty0, %v0, %D0, _, HD0, Hpts0, Hafter0⟩
          ihave Hafter_all := Hafter0 $$ Hpts0 HD0
          ihave Hafter_r := BI.and_elim_r $$ Hafter_all
          iapply Hafter_r $$ %lid %lty []
          ipureintro; exact hl
  have hstep2 : P ⊢@{IProp GF}
      ∀ (ptrTmp : Nat) (extraTmps : List Nat) (mDest : PolyPlaceExpr) (destTyId : PolyTyId)
        (withRetag : Bool) (initStmts boxSlice : List PolyStatement) (mRestBox : List _root_.MiniRust.Statement),
        ⌜isLoweredBoxTy ctx.krate dest.ty = true ∧
          withRetag = (!tyDefinitelyNoRetag ctx.krate dest.ty) ∧
          (ptrTmp :: extraTmps).Nodup ∧
          AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
            (ctx.sb.locals.map (·.index)) (ptrOp :: extraOps) (ptrTmp :: extraTmps) initStmts ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty destTyId ∧
          boxSlice = initStmts ++ [.Assign mDest (.UnOp (.Cast (.Transmute destTyId)) (.Load (.Local ptrTmp)))] ++
            ((ptrTmp :: extraTmps).map PolyStatement.StorageDead) ++
            (if withRetag then [.Validate mDest false] else []) ∧
          StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
            boxSlice (.StorageLive ⟨mkName ptrTmp⟩ :: mRestBox)⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th (.StorageLive ⟨mkName ptrTmp⟩) (fun th1 => iprop(
            ∃ callers1 fr1 callers0 fr0,
              ⌜st.th.stack = callers0 ++ [fr0] ∧
                th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
                fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
              MonoStmtsWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask
                { th1 with stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }] }
                mRestBox (fun th_end => iprop(
                  ∃ fr_end st',
                    ⌜Thread.SameRuntime st.th th_end ∧
                      th_end = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                                 state := .Enabled, unwind_payloads := ci.up } ∧
                      st'.th = th_end ∧
                      fr_end.func = ctx.mfn ∧
                      fr_end.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
                      fr_end.extra = () ∧
                      LLBC.IrisExt.specMapSorted fr_end.locals ∧
                      (∀ l p, fr_end.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩)⌝ ∗
                    LAstWP ctx ci TermPost ci.entryMask rest post st')))) := by
    iintro ⟨Hsim', Hwp', Hcont'⟩ %ptrTmp %extraTmps %mDest %destTyId %withRetag %initStmts %boxSlice %mRestBox
      %⟨hboxTy, hwt, hnodup, hops, hpl, hty, hslice, hinst⟩
    ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec)
      (fun env₁ _ => do let env₂ ← it_pl env₁; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ $$ Hwp'
    have hwp_conv :
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun p =>
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₂ ← it_pl p.1; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ⊢@{IProp GF}
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) (fun (env₁, _) =>
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) (fun env₂ =>
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)) := by
      iintro H0
      iapply (wpWith_wand (MSpecs := sc.MSpecs ci.γt) (TermPost := TermPost)) $$ [] H0
      iintro %p Hpl
      rcases p with ⟨env₁, _⟩
      iapply (wpWith_bind_inv (it_pl env₁) (fun env₂ => do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)
      iexact Hpl
    ihave Hwp_bind' := hwp_conv $$ Hwp_bind
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    rotate_left 1
    · iapply (hypOps.assign_boxAdt_slice_stmt fr Ω Ω₁ Ω₂ Ω₃ env_exec hth hrv hexpr hbounds hres hbox
        hnotInShr hread hnoLB htyDest htyEq hwrite hboxTy hwt hnodup hops hpl hty hslice hinst
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)
        (fun _ st' _ => LAstWP ctx ci TermPost ci.entryMask rest post st'))
        $$ Hsim' Hwp_bind' [Hcont']
      iintro %fr_end %st' %env₂ %⟨_, hst_end⟩ Hwp_rel Hsim_end
      ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₂) (fun env₃ => pure (.normal env₃)) Ψ $$ Hwp_rel
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hsim_end Hwp_rel2]
      · iapply (hypRel.stateRel_sound fr_end Ω₃ Ω₄ env₂ xf_rel hrel _) $$ Hsim_end Hwp_rel2
      · iintro ⟨%env₃, Hwp_ret, Hsim₄⟩
        rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
        iapply Hcont' $$ [] Hsim₄ Hψ
        ipureintro; exact hst_end
    · iintro %th1 ⟨%c1, %fr1, %c0, %fr0, %hp1, Hmwp⟩
      iexists c1, fr1, c0, fr0
      isplitr; · ipureintro; exact hp1
      iapply (monoStmtsWP_wand mRestBox _) $$ [] Hmwp
      iintro %th_end ⟨%fr_end, %st', %hp_end, ⟨%_, Hla⟩⟩
      iexists fr_end, st'
      isplitr; · ipureintro; exact hp_end
      iexact Hla
  iintro Hsim Hwp Hcont
  iapply (BI.later_intro.trans (last_assign_boxAdt_either (ctx := ctx) (ci := ci)
    (TermPost := TermPost) (F := ci.entryMask) P Q ⟨hstep1, hstep2⟩))
  dsimp only [P]; iframe Hsim Hwp Hcont

/-- Unified `SymEval.assign` soundness theorem routing `"BoxDerefTransmute"`, `Box` ADT
    aggregates, and general `assignSimple` automatically. -/
theorem stmtSound_assign
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin)
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {dest : MiniRust.LLBC.Place} {rv : MiniRust.LLBC.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true) (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest rv :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assign dest rv :: rest) post st := by
  by_cases hdt : ∃ op, rv = .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op
  · rcases hdt with ⟨op, rfl⟩
    exact stmtSound_assign_boxDerefTransmute hypRel hypOps hrv hexpr hbounds hres hbox hnotInShr
      hread hnoLB htyDest htyEq hwrite hrel fr st hth env_exec post Ψ
  · by_cases hba : isLoweredBoxTy ctx.krate dest.ty = true ∧
        ∃ (ref : MiniRust.LLBC.TypeDeclRef) (ptrOp : MiniRust.LLBC.Operand)
          (extraOps : List MiniRust.LLBC.Operand),
          rv = .Aggregate (.Adt ref none none) (ptrOp :: extraOps)
    · rcases hba with ⟨_, ref, ptrOp, extraOps, rfl⟩
      exact stmtSound_assign_boxAdt hypRel hypOps hrv hexpr hbounds hres hbox hnotInShr
        hread hnoLB htyDest htyEq hwrite hrel fr st hth env_exec post Ψ
    · have hsimple :
          (∀ op, rv ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
          (isLoweredBoxTy ctx.krate dest.ty = false ∨
            ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
        refine ⟨fun op h => hdt ⟨op, h⟩, ?_⟩
        by_cases hbx : isLoweredBoxTy ctx.krate dest.ty = true
        · right; intro ref ptrOp extraOps h; exact hba ⟨hbx, ref, ptrOp, extraOps, h⟩
        · left; exact Bool.eq_false_iff.mpr hbx
      exact stmtSound_assign_simple hypRel hypOps hrv hexpr hbounds hres hbox hnotInShr
        hread hnoLB htyDest htyEq hwrite hrel hsimple fr st hth env_exec post Ψ

end PlaceMentionSetDiscAndAssign

/-! ## Section 5: `Assert`, `Panic` / `Unwind*`, `UndefinedBehavior`, & `Return` -/

section AssertAbortAndReturn

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}
  {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
  {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
  {extPin : CharonExtPinInv GF}
  {hypPlOp : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin}
  {hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin hypPlOp}

/-- Soundness for `SymEval.assert`: evaluates condition via `evalOperand_bool_sound` and
    matches success (`b == data.expected`), `Abort` (`onFailureIsUb = false`), and `UB` (`hNoUb`). -/
theorem stmtSound_assert
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block}
    {Ω Ω₁ : SymState} {rest : List MiniRust.LLBC.Statement} {v_c : SymVal}
    {it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.cond v_c (.scalar .Bool) Ω₁ it_c)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assert data onUnwind :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, a_b) ← it_c env_exec
        let b : Bool := cast sc.ctx.carrier_bool a_b
        if b == data.expected then pure (.normal env₁)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assert data onUnwind :: rest) post st := by
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, a_b) ← it_c env_exec
        let b : Bool := cast sc.ctx.carrier_bool a_b
        if b == data.expected then pure (.normal env₁)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (mCond : PolyValueExpr) (mmCond : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.cond mCond ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th mmCond
          (fun v ty => iprop(∃ b : Bool,
            ⌜v = .Bool b ∧ ty = .Bool⌝ ∗
            if b = data.expected then
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost ci.entryMask rest post st'
            else
              if data.onFailureIsUb then iprop(False) else ▷ TermPost .Abort)) := by
    iintro ⟨Hsim0, Hwp0, Hcont0⟩ %mCond %mmCond %⟨hCondLow, hmmCond_inst⟩
    icases CharonSimInv_extract_noUb $$ Hsim0 with ⟨%hNoUb, Hsim0'⟩
    ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec)
      (fun env₁ a_b =>
        let b : Bool := cast sc.ctx.carrier_bool a_b
        if b == data.expected then pure (.normal env₁)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic) Ψ $$ Hwp0
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (hypPlOp.evalOperand_bool_sound fr st.th hth Ω Ω₁ env_exec data.cond v_c it_c
      mCond mmCond hcond hCondLow hmmCond_inst _ _) $$ Hsim0' Hwp_bind
    iintro %env₁ %a_b %b %hb_eq Hwp_branch Hsim₁
    by_cases hbeq : b = data.expected
    · have hbeq_b : (b == data.expected) = true := beq_iff_eq.mpr hbeq
      irevert Hwp_branch; dsimp only; rw [← hb_eq]; simp only [hbeq_b, ↓reduceIte, wpWith_pure]; iintro Hwp_branch
      imod Hwp_branch with Hψ
      imodintro
      iexists b
      isplitr; · ipureintro; simp
      simp only [hbeq, ↓reduceIte]
      iintro %st' %hsame
      obtain ⟨fr', hst', _⟩ := st'.exists_frame
      have hsame_fr : Thread.SameRuntime
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
        rw [← hth, ← hst']; exact hsame
      ihave Hsim₁' := CharonSimInv_frame_sameRuntime hsame_fr $$ Hsim₁
      iapply Hcont0 $$ [] Hsim₁' Hψ
      ipureintro; exact hst'
    · have hbeq_b : (b == data.expected) = false := beq_false_of_ne hbeq
      irevert Hwp_branch
      dsimp only
      rw [← hb_eq]
      rw [hbeq_b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro Hwp_branch
      by_cases hub : data.onFailureIsUb = true
      · irevert Hwp_branch; rw [hub]; simp only [↓reduceIte]; iintro Hwp_branch
        ihave Hfalse := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb
          "LLBC assert UB" Ψ $$ Hwp_branch
        imod Hfalse with %hf
        exact False.elim hf
      · have hub_f : data.onFailureIsUb = false := Bool.eq_false_iff.mpr hub
        irevert Hwp_branch; rw [hub_f]; simp only [Bool.false_eq_true, ↓reduceIte, wpWith_panic]; iintro Hwp_branch
        imod Hwp_branch with Hab
        imodintro
        iexists b
        isplitr; · ipureintro; simp
        simp only [hbeq, ↓reduceIte]
        inext; iexact Hab
  iintro Hsim Hwp Hcont
  icases hypOps.ret_slot_ptr fr Ω env_exec $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, Hsim'⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  iapply (BI.later_intro.trans (last_assert_may_abort (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) hfr_last hget0 P hstep))
  dsimp only [P]; iframe Hsim' Hwp Hcont

/-- Soundness for `SymEval.panicStmt` (`TermPost .Abort`). -/
theorem stmtSound_panic
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {c : MiniRust.LLBC.Call} {uw : MiniRust.LLBC.Block}
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Panic c uw :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost Aeneas.ITree.panic Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.Panic c uw :: deadRest) post st := by
  iintro Hsim Hwp
  icases hypOps.ret_slot_ptr fr Ω env_exec $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, _⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  rw [wpWith_panic]
  iapply last_fupd
  imod Hwp with Hab
  imodintro
  iapply (last_panic (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hfr_last hget0)
  inext; iexact Hab

/-- Soundness for `SymEval.unwindResume` (`TermPost .Abort`). -/
theorem stmtSound_unwindResume
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.UnwindResume :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost Aeneas.ITree.panic Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.UnwindResume :: deadRest) post st := by
  iintro Hsim Hwp
  icases hypOps.ret_slot_ptr fr Ω env_exec $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, _⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  rw [wpWith_panic]
  iapply last_fupd
  imod Hwp with Hab
  imodintro
  iapply (last_unwindResume (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hfr_last hget0)
  inext; iexact Hab

/-- Soundness for `SymEval.unwindTerminate` (`TermPost .Abort`). -/
theorem stmtSound_unwindTerminate
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    (fid : MiniRust.LLBC.FunDeclId)
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.UnwindTerminate fid :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost Aeneas.ITree.panic Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.UnwindTerminate fid :: deadRest) post st := by
  iintro Hsim Hwp
  icases hypOps.ret_slot_ptr fr Ω env_exec $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, _⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  rw [wpWith_panic]
  iapply last_fupd
  imod Hwp with Hab
  imodintro
  iapply (last_unwindTerminate (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hfr_last hget0)
  inext; iexact Hab

/-- Soundness for `SymEval.undefinedBehavior` (`hNoUb` + `last_unreachable`). -/
theorem stmtSound_undefinedBehavior
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.UndefinedBehavior :: deadRest))
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (Aeneas.ITree.ub "LLBC UndefinedBehavior") Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.UndefinedBehavior :: deadRest) post st := by
  iintro Hsim Hwp
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, _⟩
  ihave Hfalse := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb
    "LLBC UndefinedBehavior" Ψ $$ Hwp
  iapply last_fupd
  imod Hfalse with %hf
  exact False.elim hf

/-- Soundness for `SymEval.return` via `last_return_general`:
    keeps `LAstWP`'s mask at `F := ci.entryMask` (`CoPset.subseteq_refl`) so `AstRetToken`
    consumes `NaPool ci.γt ci.entryMask` with zero leakage, while `CharonSimInv` routes
    `NaPool ci.γt (↑unsyncN)` cleanly through `extract_return_slots` into `Post ret_val`! -/
theorem stmtSound_return
    (hypOps : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval)
    {Ω : SymState} {v_ret : SymVal} {deadRest : List MiniRust.LLBC.Statement}
    (hlive : Ω.getLocal? 0 = some (.live v_ret))
    (howned : v_ret.isOwnedReturned = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Return :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (Post : MrValue → IProp GF) (post : LAstPost T GF)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec -∗
    AstRetToken ctx ci TermPost Post -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.ret env_exec)) Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) post st := by
  iintro Hsim HretTok Hwp
  rw [wpWith_pure]
  iapply last_fupd
  imod Hwp with Hψ
  imodintro
  iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
    $$ [Hsim Hψ]
  · iapply (hypOps.extract_return_slots fr Ω env_exec hlive howned Ψ Post) $$ Hsim Hψ
  · iintro ⟨%ret_ptr, %ret_val, %ret_id, %ret_sz, %ret_al, %rest_slots, %D,
      %⟨hperm, hprov, hlay, hwf, hDeref⟩, HD, Htok, Hret_pts, Hslots, Hpost_fn⟩
    have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
    iapply (last_return_general (ctx := ctx) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask) CoPset.subseteq_refl fr hfr_last ret_ptr ret_val ret_id ret_sz ret_al
      rest_slots D hperm hprov hlay hwf hDeref)
    iframe HD Htok Hret_pts Hslots HretTok Hpost_fn

end AssertAbortAndReturn

/-! ## Section 6: Unified `StmtSoundBasicHyp` Dispatch Record (`M60` Interface) -/

section DispatchBundle

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Bundled `M59` statement-soundness hypotheses consumed cleanly by `M60` (`StmtSoundControl`). -/
structure StmtSoundBasicHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) : Type 2 where
  hypReorg : ReorgWithEnvSoundHyp sc ctx ci TermPost extPin
  hypRel   : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin
  hypPlOp  : EvalPlaceAndOpSoundHyp sc ctx ci TermPost extPin
  hypRval  : EvalRvalSoundHyp sc ctx ci TermPost extPin hypPlOp
  hypOps   : CharonStateOpsHyp sc ctx ci TermPost extPin hypPlOp hypRval

end DispatchBundle

end Aeneas.IrisWP
