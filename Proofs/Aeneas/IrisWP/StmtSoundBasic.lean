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
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound
import Proofs.Aeneas.IrisWP.StmtSoundControlCore
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.SymEvalWFPending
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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Fresh-Symbol Range Helpers over `pushPendingAnons` -/

section FreshSymPendingHelpers

theorem ssb_freshSym_le_of_pushPendingAnons
    {Ω : SymState} {ws : List SymVal} {s : SymId}
    (h : (pushPendingAnons Ω ws).freshSym ≤ s) :
    Ω.freshSym ≤ s := by
  refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos _) h) fun σ hσ => ?_
  have hσ_p : σ ∈ (pushPendingAnons Ω ws).allSyms := by
    rw [mem_allSyms_iff_containsSym] at hσ ⊢
    rcases hσ with ⟨x, w, hx, hw⟩ | ⟨u, w, hu, hw⟩ | ⟨A, hA, hAs⟩
    · exact Or.inl ⟨x, w, by rwa [pushPendingAnons_getLocal?], hw⟩
    · obtain ⟨u', hu'⟩ := (pushPendingAnons_exists_anon_iff Ω ws w).mpr (Or.inl ⟨u, hu⟩)
      exact Or.inr (Or.inl ⟨u', w, hu', hw⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [pushPendingAnons_abs], hAs⟩)
  exact Nat.lt_of_lt_of_le ((pushPendingAnons Ω ws).freshSym_gt_allSyms σ hσ_p) h

theorem ssb_noAliasedBoxDerefPtr_pushPendingAnon
    {Ω : SymState} {v : SymVal} {sp : SymPlace}
    (hΩ : noAliasedBoxDerefPtr Ω sp = true)
    (hv : noAliasedBoxDerefPtrInVal v sp = true) :
    noAliasedBoxDerefPtr (pushPendingAnons Ω [v]) sp = true := by
  have hsub : ∀ bp ∈ (pushPendingAnons Ω [v]).allBoxDerefPtrPlaces,
      bp ∈ Ω.allBoxDerefPtrPlaces ∨ bp ∈ boxDerefPtrPlacesInVal v := by
    intro bp hbp
    simp only [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon,
      SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hbp ⊢
    rcases hbp with hloc | ⟨⟨u, vu⟩, hu, hbp_u⟩
    · exact Or.inl (Or.inl hloc)
    · have hget := ((Ω.setAnon Ω.freshAnon v).getAnon?_eq_some_iff_mem_toList u vu).mpr hu
      by_cases heq : u = Ω.freshAnon
      · subst heq; rw [SymState.getAnon?_setAnon_self] at hget; cases hget; exact Or.inr hbp_u
      · rw [SymState.getAnon?_setAnon_ne Ω v (Ne.symm heq)] at hget
        exact Or.inl (Or.inr ⟨(u, vu), (Ω.getAnon?_eq_some_iff_mem_toList u vu).mp hget, hbp_u⟩)
  rw [noAliasedBoxDerefPtr, List.all_eq_true] at hΩ ⊢
  rw [noAliasedBoxDerefPtrInVal, List.all_eq_true] at hv
  intro bp hbp
  rcases hsub bp hbp with h1 | h2
  · exact hΩ bp h1
  · have h2' := hv bp h2; grind

end FreshSymPendingHelpers

/-! ## Section 2: Parametric `Reorg`, `StateRel`, & `EvalRvalRange` Interfaces -/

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
    (extPin : CharonExtPinInv GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  reorg_sound :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (_hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env', Ψ env' ∗ CharonSimInv sc ci TermPost extPin fr Ω' env' extHook))

/-- Soundness contract for `StateRelWithEnv` (`SymEval.stateRelPre` and post-statement
    coarsenings): executes symbolic state coarsening inside `LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask`. -/
structure StateRelWithEnvSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  stateRel_sound :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (_hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env', Ψ env' ∗ CharonSimInv sc ci TermPost extPin fr Ω' env' extHook))

/-- Phase-2 `M58` (`EvalRvalRange`) soundness contract over `CharonSimInvPending` (`[P1-SSB-2]`,
    `[P1-SSB-3]`): zero external `ValWit` (pending runtime match lives inside `CharonSimInvPending`)
    and tracks `[s₀, s₁)` fresh-symbol bounds for disjointness with `[s₁, s₂)`. -/
structure EvalRvalSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop := fun _ _ => True) : Type 2 where
  evalRvalRange_freshSym_le :
    ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {rv : MiniRust.LLBC.Reg.Rvalue}
      {v_new : SymVal} {τ_new : SymTy}
      {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)},
      Ω.freshSym ≤ s₀ →
      EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv →
      (pushPendingAnons Ω₁ [v_new]).freshSym ≤ s₁
  evalRval_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
      (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
      {s₀ s₁ : SymId} (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (rv : MiniRust.LLBC.Reg.Rvalue) (destTy : MiniRust.LLBC.Reg.Ty)
      (v_new : SymVal) (τ_new : SymTy)
      (it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new))
      (mRval : PolyValueExpr) (mmRval : ValueExpr)
      (hs₀ : Ω.freshSym ≤ s₀)
      (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
      (hrvWf : rvalWf rv destTy)
      (hmrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase destTy.erase mRval)
      (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
      (hdestTy : ∃ τ_dest,
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest ∧
        τ_new.eqUpToRegions τ_dest = true)
      (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_new) → IProp GF),
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec) Ψ -∗
      (∀ env₁ a_new mv ty_src,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env₁ ∧
          (pushPendingAnons Ω₁ [v_new]).freshSym ≤ s₁⌝ -∗
        Ψ (env₁, a_new) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁ [(v_new, τ_new, mv, ty_src)] env₁ extHook -∗
        val_valid T pc.env mv ty_src -∗
        Φ mv ty_src) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ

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
  {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}

/-- Soundness for `SymEval.reorgPre`: absorbs `ReorgWithEnv` into `LAstWP` via `last_lupd`. -/
theorem stmtSound_reorgPre
    (hypReorg : ReorgWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    {Ω Ω' : SymState} {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci stmts)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec >>= it) Ψ -∗
    (∀ env',
      CharonSimInv sc ci TermPost extPin fr Ω' env' extHook -∗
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
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    {Ω Ω' : SymState} {stmts : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci stmts)
    (env_exec : SymExecEnv sc.ctx) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec >>= it) Ψ -∗
    (∀ env',
      CharonSimInv sc ci TermPost extPin fr Ω' env' extHook -∗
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
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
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
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask [] (charonAstPost sc ci TermPost extPin Ψ extHook) st := by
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
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {loc : LocalId} {rest : List MiniRust.LLBC.Statement}
    (hle : loc ≤ sc.argCount)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageLive loc :: rest))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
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

/-- `▷ LUpd1` soundness for `SymEval.storageLiveExtra` (`loc > argCount` fresh stack allocation &
    reuse, `[P1-B37-SSB-2]`): strips `▷` across `LCfgWP_stmt` (`inext` + `LStmtWP_lupd_l`) and
    records `(∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)` for `CharonLocalDomInv`. -/
theorem stmtSound_storageLiveExtra_hdr
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {loc : LocalId} {τ_d : SymTy} {Ω Ω₁ : SymState} {rest : List MiniRust.LLBC.Statement}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hgt : loc > sc.argCount)
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.storageLive loc τ_d) Ω₁ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageLive loc :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
          Ψ (.normal env₁) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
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
  unfold LAstWP
  iintro Hlu %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageLive_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  have hfr_same : pos.fr = fr := by
    have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans pos.hth_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
    exact h1.1.symm
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  rw [← pos.hth_eq]
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ Hlu
  iintro ⟨%env_exec, Hsim, Hwp, Hcont⟩
  icases hypOps.local_info_ok fr Ω env_exec loc τ_d hloc_any $$ Hsim with
    ⟨%⟨pty, rty, sz, al, hmem, hres, hlay, hwf, hmfn⟩, Hsim⟩
  ihave Hacc := hypOps.storageLive_extra_acc fr Ω env_exec hgt_ctx hdead hmem hres hlay $$ Hsim
  icases Hacc with (⟨%hnone, Hfresh_cl⟩ | ⟨%old_id, %old_ba, #Hloc_old, Hown_old, Hreuse_cl⟩)
  · have hmfn_ty : pos.fr.func.locals.get ⟨mkName loc⟩ = some rty.ty := by
      rw [pos.hfr_func]; exact hmfn
    have hnone_p : pos.fr.locals.get ⟨mkName loc⟩ = none := hfr_same ▸ hnone
    ihave Hsl := lstmt_storageLive_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th
      (ci.callers ++ [ci.caller_fr]) pos.fr loc pty (congrArg Thread.stack pos.hth_eq)
      pos.hfr_sorted hres hlay hwf hmfn_ty hnone_p $$ []
    · itrivial
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf Htail Hwp Hcont Hfresh_cl] Hsl
    iintro %th1 ⟨%id, %ba, %⟨hgt_ba, hal, hinb, hsorted', hne_get, hth1⟩, Hloc, Hown⟩
    let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ { addr := ba, provenance := some (id, ()) }
    let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
    let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
    have hth1_eq : th1 =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hth1]
      exact congrArg (fun th : Thread (BasicMem T) =>
        ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
           state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
    have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
      fun_pf_locals_insertOnly_preserves pos.hlocals_pf hmem
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
        locs' hsorted' hlocs_pf'
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    have hloc' : localPlace T { pos.fr with locals := locs' } loc id ba rty.ty sz al ⊢@{IProp GF}
        localPlace T fr' loc id ba rty.ty sz al := by
      unfold localPlace; dsimp only [fr']; exact .rfl
    ihave Hloc' := hloc' $$ Hloc
    ihave Hwp_rest : LAstWP ctx ci TermPost ci.entryMask rest post st' $$ [Hwp Hcont Hfresh_cl Hloc' Hown]
    · iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hfresh_cl Hown]
      · iapply Hfresh_cl $$ [] Hloc' Hown
        ipureintro
        exact ⟨hgt_ba, hal, hinb, pos.hfr_func, hfr_same ▸ rfl, fun y hy => hfr_same ▸ hne_get y hy⟩
      · iintro Hsim_mid
        ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim_mid Hwp_bind]
        · iapply (hypRel.stateRel_sound fr' (Ω.storageLive loc τ_d) Ω₁ env_exec xf_rel hrel _) $$ Hsim_mid Hwp_bind
        · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
          rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
          iapply Hcont $$ [] Hsim_fin Hψ
          ipureintro; exact ⟨rfl, fun y hy => hfr_same ▸ hne_get y hy⟩
    rw [hth1_eq]
    iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf Hexits Htail
  · have hloc_old_eq : localPlace T fr loc old_id old_ba rty.ty sz al =
        localPlace T pos.fr loc old_id old_ba rty.ty sz al := by rw [hfr_same]
    ihave Hloc_old_p := (by rw [hloc_old_eq]; exact .rfl :
      localPlace T fr loc old_id old_ba rty.ty sz al ⊢ localPlace T pos.fr loc old_id old_ba rty.ty sz al) $$ Hloc_old
    ihave Hsl := lstmt_storageLive_reuse_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th
      (ci.callers ++ [ci.caller_fr]) pos.fr loc pty old_id old_ba (congrArg Thread.stack pos.hth_eq)
      pos.hfr_sorted hres hlay hwf $$ Hloc_old_p Hown_old
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf Htail Hwp Hcont Hreuse_cl] Hsl
    iintro %th1 ⟨%new_id, %new_ptr, %⟨hnp, hgt_ba, hal, hinb, hsorted', hne_get, hth1⟩, Hloc_new, Hown_new⟩
    let locs' := pos.fr.locals.insertOnly ⟨mkName loc⟩ new_ptr
    let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locs' }
    let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locs', next_stmt := pos.fr.next_stmt + 1 }
    have hth1_eq : th1 =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hth1]
      exact congrArg (fun th : Thread (BasicMem T) =>
        ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
           state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
    have hlocs_pf' : ∀ l p, locs'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
      fun_pf_locals_insertOnly_preserves pos.hlocals_pf hmem
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageLive loc) hmsuff hrest_inst pos.hret_none hrest
        locs' hsorted' hlocs_pf'
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    have hloc' : localPlace T { pos.fr with locals := locs' } loc new_id new_ptr.addr rty.ty sz al ⊢@{IProp GF}
        localPlace T fr' loc new_id new_ptr.addr rty.ty sz al := by
      unfold localPlace; dsimp only [fr']; exact .rfl
    ihave Hloc' := hloc' $$ Hloc_new
    ihave Hwp_rest : LAstWP ctx ci TermPost ci.entryMask rest post st' $$ [Hwp Hcont Hreuse_cl Hloc' Hown_new]
    · iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hreuse_cl Hown_new]
      · iapply Hreuse_cl $$ [] Hloc' Hown_new
        ipureintro
        exact ⟨hnp, hgt_ba, hal, hinb, pos.hfr_func, hfr_same ▸ rfl, fun y hy => hfr_same ▸ hne_get y hy⟩
      · iintro Hsim_mid
        ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp
        iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hsim_mid Hwp_bind]
        · iapply (hypRel.stateRel_sound fr' (Ω.storageLive loc τ_d) Ω₁ env_exec xf_rel hrel _) $$ Hsim_mid Hwp_bind
        · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
          rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
          iapply Hcont $$ [] Hsim_fin Hψ
          ipureintro; exact ⟨rfl, fun y hy => hfr_same ▸ hne_get y hy⟩
    rw [hth1_eq]
    iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locs' }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf Hexits Htail

/-- Soundness for `SymEval.storageLiveExtra` (`loc > argCount` fresh stack allocation & reuse). -/
theorem stmtSound_storageLiveExtra
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {loc : LocalId} {τ_d : SymTy} {Ω Ω₁ : SymState} {rest : List MiniRust.LLBC.Statement}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hgt : loc > sc.argCount)
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.storageLive loc τ_d) Ω₁ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageLive loc :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageLive loc :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_storageLiveExtra_hdr hypRel hypOps hgt hdead hrel fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₁ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- Soundness for `SymEval.storageDeadParam` (`loc ≤ argCount` preallocated skip). -/
theorem stmtSound_storageDeadParam
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {loc : LocalId} {rest : List MiniRust.LLBC.Statement}
    (hle : loc ≤ sc.argCount)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageDead loc :: rest))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env_exec)) Ψ -∗
    (∀ st' : AstState T ctx ci rest, ⌜st'.th = st.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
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
  ihave Hsim' := storageDead_param_ok_id fr Ω env_exec $$ Hsim
  iapply (last_storageDead_skip (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hskip)
  iintro %st' %hst'
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- `▷ LUpd1` soundness for `SymEval.storageDead` (`loc > argCount`, `[P1-B37-SSB-2]`): strips `▷`
    across `LCfgWP_stmt` (`inext` + `LStmtWP_lupd_l`), handles both `none` and `deinit`, and records
    `(∀ l ptr, fr'.locals.get l = some ptr → fr.locals.get l = some ptr)` for `CharonLocalDomInv`. -/
theorem stmtSound_storageDead_hdr
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {loc : LocalId} {τ : SymTy} {Ω Ω₁ Ω₂ : SymState} {rest : List MiniRust.LLBC.Statement}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hgt : loc > sc.argCount)
    (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
    (hty : Ω.localSymTy? loc = some τ)
    (hdead : Ω.storageDead loc τ = some Ω₁)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ Ω₂ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageDead loc :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            (∀ l ptr, fr'.locals.get l = some ptr → fr.locals.get l = some ptr) ∧
            (∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₂ env₁ extHook -∗
          Ψ (.normal env₁) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  have hgt_ctx : loc > ctx.sb.argCount := by rw [← hypOps.hargCount]; exact hgt
  have hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false := by
    have hnz : loc ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_ctx)
    have hnle : ¬ (loc ≤ ctx.sb.argCount) := Nat.not_le.mpr hgt_ctx
    simp [hnz, hnle]
  have hloc_any : Ω.getLocal? loc = some (.dead τ) ∨ ∃ v, Ω.getLocal? loc = some (.live v) := by
    cases hslot : Ω.getLocal? loc with
    | none => simp [SymState.localSymTy?, hslot] at hty
    | some slot =>
      cases slot with
      | dead ty_d =>
        simp [SymState.localSymTy?, hslot, LocalSlot.ty?] at hty
        subst hty
        exact .inl hslot
      | live v => exact .inr ⟨v, hslot⟩
  unfold LAstWP
  iintro Hlu %Rf %tail %pos %outerExits HRf #Hexits Htail
  rcases astStmtsLower_storageDead_inv (by simpa using pos.hlower) with ⟨hsk, _⟩ | ⟨_, _, hat, hrest⟩
  · rw [hsk] at hns; cases hns
  obtain ⟨mStmt, mRest, hdrop0, hlt0, hinst, hmsuff, hrest_inst, hbb_fr, hne, hstmt_at⟩ :=
    astPos_at_nonValidate_polyStmt pos hat (fun lid h => by cases h)
  cases hinst
  have hfr_same : pos.fr = fr := by
    have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans pos.hth_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
    exact h1.1.symm
  conv => rhs; rw [pos.hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageDead ⟨mkName loc⟩) hbb_fr hne hstmt_at)
  inext
  rw [← pos.hth_eq]
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ Hlu
  iintro ⟨%env_exec, Hsim, Hwp, Hcont⟩
  icases hypOps.local_info_ok fr Ω env_exec loc τ hloc_any $$ Hsim with
    ⟨%⟨pty, rty, sz, al, hmem, hres, hlay, _, hmfn⟩, Hsim⟩
  ihave Hacc := hypOps.storageDead_extra_acc fr Ω Ω₁ env_exec hgt_ctx hbox hty hdead hmem hres hlay $$ Hsim
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ Hacc
  iintro (⟨%hnone, Hsim₁⟩ | ⟨%id, %ba, %v, Hloc, Hown, Hclean, Hclose⟩)
  · have hmfn_fr : pos.fr.func.locals.get ⟨mkName loc⟩ = some rty.ty := by rw [pos.hfr_func]; exact hmfn
    have hnone_p : pos.fr.locals.get ⟨mkName loc⟩ = none := hfr_same ▸ hnone
    ihave Hsd := lstmt_storageDead_none ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th
      (ci.callers ++ [ci.caller_fr]) pos.fr loc rty.ty sz al (congrArg Thread.stack pos.hth_eq)
      hmfn_fr hlay hnone_p $$ []
    · itrivial
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf Htail Hwp Hcont Hsim₁] Hsd
    iintro %th1 %hth1; subst hth1
    let fr' : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    let pos' : AstPos T ctx ci
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
        (rest ++ tail) :=
      astPos_step_stmt_same_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
    let st' : AstState T ctx ci rest :=
      ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
       ⟨tail, ⟨pos'⟩⟩⟩
    have hsame_fr : Thread.SameRuntime
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } := by
      rw [← hfr_same]
      exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr', ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ihave Hsim₁_fr := CharonSimInv_frame_sameRuntime hsame_fr $$ Hsim₁
    ihave Hwp_rest : LAstWP ctx ci TermPost ci.entryMask rest post st' $$ [Hwp Hcont Hsim₁_fr]
    · ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hsim₁_fr Hwp_bind]
      · iapply (hypRel.stateRel_sound fr' Ω₁ Ω₂ env_exec xf_rel hrel _) $$ Hsim₁_fr Hwp_bind
      · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
        rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
        iapply Hcont $$ [] Hsim_fin Hψ
        ipureintro
        exact ⟨rfl, fun l ptr hg => by dsimp only [fr'] at hg; rwa [← hfr_same],
          fun y _ => by dsimp only [fr']; rw [hfr_same]⟩
    conv => rhs; rw [pos.hth_eq]
    iexists (ci.callers ++ [ci.caller_fr]), pos.fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [fr'] at pos' st'
    iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf Hexits Htail
  · have hloc_eq : localPlace T fr loc id ba rty.ty sz al = localPlace T pos.fr loc id ba rty.ty sz al := by
      rw [hfr_same]
    ihave Hloc_p := (by rw [hloc_eq]; exact .rfl :
      localPlace T fr loc id ba rty.ty sz al ⊢ localPlace T pos.fr loc id ba rty.ty sz al) $$ Hloc
    have hlp_elim : localPlace T pos.fr loc id ba rty.ty sz al ⊢@{IProp GF}
        (iprop(⌜pos.fr.func.locals.get ⟨mkName loc⟩ = some rty.ty ∧
            pos.fr.locals.get ⟨mkName loc⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
          alloc_info (GF := GF) (T := T) id .Stack ba sz al) : IProp GF) := by
      unfold localPlace; exact .rfl
    ihave Hloc_u := hlp_elim $$ Hloc_p
    icases Hloc_u with ⟨%hloc_pure, #Hinfo_old⟩
    iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hown Hclean]
    · iapply (lupd_loc_stack_deinit ctx.κ ci.γt ci.γf id pty v) $$ Hown
      iintro %ba' %sz' %al' %rty' %⟨hres', _⟩ #Hinfo' Hval
      have hrty : rty' = rty := by rw [hres] at hres'; cases hres'; rfl
      subst hrty
      icases alloc_info_agree (T := T) id .Stack .Stack ba' ba sz' sz al' al $$ Hinfo' Hinfo_old
        with ⟨_, %hba, _, _⟩
      subst hba
      iapply Hclean $$ Hval
    · iintro Hown_bot
      have hloc_re : alloc_info (GF := GF) (T := T) id .Stack ba sz al ⊢@{IProp GF}
          localPlace T pos.fr loc id ba rty.ty sz al := by
        iintro #Hi
        unfold localPlace
        isplitr
        · ipureintro; exact hloc_pure
        · iexact Hi
      ihave Hloc' := hloc_re $$ Hinfo_old
      ihave Hsd := lstmt_storageDead_uninit_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th
        (ci.callers ++ [ci.caller_fr]) pos.fr loc pty id ba (congrArg Thread.stack pos.hth_eq)
        pos.hfr_sorted hres $$ Hloc' Hown_bot
      iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        $$ [HRf Htail Hwp Hcont Hclose] Hsd
      iintro %th1 ⟨%locals', %⟨hrem, hsorted', hnone', hne_get, hth1⟩⟩
      let fr_step : StackFrame (BasicMem T) := { pos.fr with locals := locals' }
      let fr' : StackFrame (BasicMem T) := { pos.fr with locals := locals', next_stmt := pos.fr.next_stmt + 1 }
      have hth1_eq : th1 =
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step], state := .Enabled, unwind_payloads := ci.up } := by
        rw [hth1]
        exact congrArg (fun th : Thread (BasicMem T) =>
          ({ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_step],
             state := th.state, unwind_payloads := th.unwind_payloads } : Thread (BasicMem T))) pos.hth_eq
      have hlocs_pf' : ∀ l p, locals'.get l = some p → ∃ lid pty0, (lid, pty0) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩ :=
        fun_pf_locals_remove_preserves pos.hfr_sorted pos.hlocals_pf hrem
      let pos' : AstPos T ctx ci
          { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }
          (rest ++ tail) :=
        astPos_step_stmt_with_locals pos hdrop0 hlt0 (.storageDead loc) hmsuff hrest_inst pos.hret_none hrest
          locals' hsorted' hlocs_pf'
      let st' : AstState T ctx ci rest :=
        ⟨{ stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up },
         ⟨tail, ⟨pos'⟩⟩⟩
      ihave Hwp_rest : LAstWP ctx ci TermPost ci.entryMask rest post st' $$ [Hwp Hcont Hclose]
      · iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
          $$ [Hclose]
        · iapply Hclose $$ []
          ipureintro
          exact ⟨hfr_same ▸ hrem, hnone', fun y hy => hfr_same ▸ hne_get y hy, pos.hfr_func, rfl⟩
        · iintro Hsim₁
          ihave Hwp_bind := wpWith_bind_inv (xf_rel env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp
          iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
            $$ [Hsim₁ Hwp_bind]
          · iapply (hypRel.stateRel_sound fr' Ω₁ Ω₂ env_exec xf_rel hrel _) $$ Hsim₁ Hwp_bind
          · iintro ⟨%env₁, Hwp_ret, Hsim_fin⟩
            rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
            iapply Hcont $$ [] Hsim_fin Hψ
            ipureintro
            refine ⟨rfl, fun l ptr hg => ?_, fun y hy => hfr_same ▸ hne_get y hy⟩
            dsimp only [fr'] at hg
            by_cases hl : l = ⟨mkName loc⟩
            · subst hl; rw [hnone'] at hg; cases hg
            · rw [← hfr_same, ← hne_get l hl]; exact hg
      rw [hth1_eq]
      iexists (ci.callers ++ [ci.caller_fr]), { pos.fr with locals := locals' }
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only [fr'] at pos' st'
      iapply (last_wp_elim Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf Hexits Htail

/-- Soundness for `SymEval.storageDead` (`loc > argCount` user local deallocation). -/
theorem stmtSound_storageDead
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {loc : LocalId} {τ : SymTy} {Ω Ω₁ Ω₂ : SymState} {rest : List MiniRust.LLBC.Statement}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hgt : loc > sc.argCount)
    (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
    (hty : Ω.localSymTy? loc = some τ)
    (hdead : Ω.storageDead loc τ = some Ω₁)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ Ω₂ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.StorageDead loc :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← xf_rel env_exec; pure (.normal env₁)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₂ env₁ extHook -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_storageDead_hdr hypRel hypOps hgt hbox hty hdead hrel fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₁ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- General statement-level `.Deinit mmPlace` transition via `StmtStateOps.deinit_place_stmt`
    (`[P1-9]` / `[P1-SSB-4]`: works uniformly on stack locals, `*(&mut T)`, `*Box<T>`,
    `&mut [T]` elements, and `drop_glue`'s `(*_1).field`, without `v_old.ty?` or `HasHolePlace`). -/
theorem lstmt_deinit_charon_sound
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (mmPlace : PlaceExpr)
    {sp : SymPlace} {h_pl : SymHole} {τ_pl : SymTy} {Ω' : SymState}
    {mPlace : PolyPlaceExpr}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hplaceTy : placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (hread : ∃ v_old, h_pl.read? Ω₁ = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_pl.write? Ω₁ (.bot τ_pl) = some Ω')
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
      (fun th1 => iprop(⌜th1 = th⌝ ∗ ∃ env₁, Ψ env₁ ∗
        CharonSimInv sc ci TermPost extPin fr Ω' env₁ extHook)) :=
  hypOps.deinit_place_stmt fr th hth Ω Ω₁ Ω' env_exec pl mmPlace
    hexpr hbnd hres hbox hnotInShr hplaceTy hpl_ast hpl hpi hread hwrite Ψ

/-- Pure-ITree specialization of `lstmt_deinit_charon_sound` via `StmtStateOps.deinit_loc_stmt`. -/
theorem lstmt_deinit_loc_charon_sound
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (mmPlace : PlaceExpr)
    {sp : SymPlace} {h_pl : SymHole} {τ_pl : SymTy} {Ω' : SymState}
    {mPlace : PolyPlaceExpr}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω (fun env => pure env))
    (hbnd : PlaceBoundsOk Ω sp)
    (hres : ResolvePlace Ω sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hplaceTy : placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (hread : ∃ v_old, h_pl.read? Ω = some v_old ∧ v_old.hasNoLoansOrBorrows = true)
    (hwrite : h_pl.write? Ω (.bot τ_pl) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.Deinit mmPlace)
      (fun th1 => iprop(⌜th1 = th⌝ ∗ CharonSimInv sc ci TermPost extPin fr Ω' env_exec extHook)) :=
  hypOps.deinit_loc_stmt fr th hth Ω env_exec pl mmPlace
    hexpr hbnd hres hbox hnotInShr hplaceTy hpl_ast hpl hpi hread hwrite

end BasicAndStorageStmts

/-! ## Section 4: `PlaceMention`, `SetDiscriminant`, & `Assign` (General / `BoxDerefTransmute` / `BoxAdt`) -/

section PlaceMentionSetDiscAndAssign

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}
  {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
  {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
  {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}

/-- `▷ LUpd1` soundness for `SymEval.placeMention` (`[P1-B37-SSB-2]`) via `last_placeMention`,
    `LPlaceWP_lupd_l`, and `EvalPlaceAndOpSound.evalPlace_mention_sound`. -/
theorem stmtSound_placeMention_hdr
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω Ω₁ : SymState}
    {rest : List MiniRust.LLBC.Statement}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.PlaceMention pl.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            Thread.SameRuntime st.th st'.th⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
          Ψ (.normal env₁) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.PlaceMention pl.erase :: rest) post st := by
  let P : IProp GF := LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
    iprop(∃ env_exec : SymExecEnv sc.ctx,
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
          Thread.SameRuntime st.th st'.th⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
        Ψ (.normal env₁) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
    iintro Hupd %mPlace %mmPlace %⟨hpl, hpi⟩
    iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ Hupd
    iintro ⟨%env_exec, Hsim', Hwp', Hcont'⟩
    ihave Hwp_bind := wpWith_bind_inv (it_pl env_exec) (fun env₁ => pure (.normal env₁)) Ψ $$ Hwp'
    iapply (evalPlace_mention_sound hwf hstab fr st.th hth env_exec hexpr hbounds hpl_ast hpl hpi _ _)
      $$ Hsim' Hwp_bind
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
    ipureintro; exact ⟨hst', hsame⟩
  exact last_placeMention (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) P hstep

/-- Soundness for `SymEval.placeMention` via `stmtSound_placeMention_hdr`. -/
theorem stmtSound_placeMention
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω Ω₁ : SymState}
    {rest : List MiniRust.LLBC.Statement}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.PlaceMention pl.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.PlaceMention pl.erase :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_placeMention_hdr hwf hstab hexpr hbounds hpl_ast fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₁ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- `▷ LUpd1` soundness for `SymEval.setDiscriminant` (`[P1-B37-SSB-2]`) via `last_setDiscriminant`,
    `LPlaceWP_lupd_l`, and `StmtStateOps.setDiscriminant_acc`. -/
theorem stmtSound_setDiscriminant_hdr
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId} {Ω Ω₁ Ω₂ Ω₃ : SymState}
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
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.SetDiscriminant dest.erase vid :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₂,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            Thread.SameRuntime st.th st'.th⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₃ env₂ extHook -∗
          Ψ (.normal env₂) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.SetDiscriminant dest.erase vid :: rest) post st := by
  let P : IProp GF := LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
    iprop(∃ env_exec : SymExecEnv sc.ctx,
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₂,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
          Thread.SameRuntime st.th st'.th⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₃ env₂ extHook -∗
        Ψ (.normal env₂) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (ref : _root_.MiniRust.LLBC.TypeDeclRef) (mDest : PolyPlaceExpr) (mmDest : PlaceExpr) (disc : Int),
        ⌜dest.erase.ty = .Adt ref ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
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
    iintro Hupd %ref %mDest %mmDest %disc %⟨hdest_ty, hpl, hpi, hvdisc⟩
    have href_reg : ∃ ref_r : MiniRust.LLBC.Reg.TypeDeclRef, dest.ty = .Adt ref_r ∧ ref_r.id = ref.id := by
      rcases dest with ⟨dk, dty⟩
      cases dty <;> simp [MiniRust.LLBC.Reg.Place.erase, MiniRust.LLBC.Reg.erasePlace,
        MiniRust.LLBC.Reg.eraseTy, MiniRust.LLBC.Reg.eraseTypeDeclRef] at hdest_ty ⊢
      exact ⟨_, rfl, by rw [← hdest_ty]⟩
    rcases href_reg with ⟨ref_r, hdest_ty_r, href_id_eq⟩
    iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ Hupd
    iintro ⟨%env_exec, Hsim', Hwp', Hcont'⟩
    ihave Hwp_bind := wpWith_bind_inv (it_pl env_exec)
      (fun env₁ => do let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ $$ Hwp'
    ihave Hacc := hypOps.setDiscriminant_acc fr st.th hth Ω Ω₁ Ω₂ env_exec
      hexpr hbounds hres hbox hnotInShr hread hnoLB hdestTy htd henum hvd hfieldless
      hwrite hdest_ty_r (href_id_eq.symm ▸ hvdisc) hdest_ast hpl hpi
      (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ)
      $$ Hsim' Hwp_bind
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hcont'] Hacc
    iintro %p %ty ⟨%env₁, %mrVs, %dt, %d0, %sz, %al, %var, %data,
      Hwp_rel, %hp, Hpts, #Hinb, Hclose⟩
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
        ipureintro; exact ⟨hst', hsame⟩
  exact last_setDiscriminant (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) P hstep

/-- Soundness for `SymEval.setDiscriminant` via `stmtSound_setDiscriminant_hdr`. -/
theorem stmtSound_setDiscriminant
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {dest : MiniRust.LLBC.Reg.Place} {vid : VariantId} {Ω Ω₁ Ω₂ Ω₃ : SymState}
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
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.SetDiscriminant dest.erase vid :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₂,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₃ env₂ extHook -∗
      Ψ (.normal env₂) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.SetDiscriminant dest.erase vid :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_setDiscriminant_hdr hypRel hypOps hexpr hbounds hres hbox hnotInShr hread hnoLB
    hdestTy htd henum hvd hfieldless hwrite hdest_ast hrel fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₂ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- Core shared helper for `assignSimple` (`LPlaceWP mmDest` + `LValWP mmRval` + optional `Validate`),
    used uniformly by both `stmtSound_assign_simple` (`last_assign_uninit`) and
    `stmtSound_assign_boxAdt` (`last_assign_boxAdt_either.1`). -/
private theorem assignSimple_lstmt_core
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
    (hrvWf : rvalWf rv dest.ty)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest.erase rv.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
    (hmrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase dest.ty.erase mRval)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
        Thread.SameRuntime st.th st'.th⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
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
              (if Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.ty.erase) then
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
  have hs₁_push : (pushPendingAnons Ω₁ [v_new]).freshSym ≤ s₁ := hypRval.evalRvalRange_freshSym_le hs₀ hrv
  have hfresh₁ : Ω₁.freshSym ≤ s₁ := ssb_freshSym_le_of_pushPendingAnons hs₁_push
  have hrv_plain : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv :=
    ⟨s₀, s₁, hs₀, hrv⟩
  have hexpr_plain : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl :=
    ⟨s₁, s₂, hfresh₁, hexpr⟩
  iintro ⟨Hsim, Hwp, Hcont⟩
  ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec)
    (fun env₁ _ => do let env₂ ← it_pl env₁; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ $$ Hwp
  iapply (evalDestPre_sound hwf hstab fr st.th hth env_exec hrv_plain hexpr_plain
    hbounds hres hbox.1 hdest_ast hpl hpi _) $$ Hsim
  iintro %p %tyd #HdestPre Hsim0
  iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (F₂ := ci.entryMask)
    (Φ := fun mv tys => iprop(∃ env₁,
      ⌜(pushPendingAnons Ω₁ [v_new]).freshSym ≤ s₁⌝ ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁)
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₁ [(v_new, τ_new, mv, tys)] env₁ extHook ∗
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
      it_rv mRval mmRval hs₀ hrv hrvWf hmrv hvi ⟨τ_dest, htyDest, htyEq⟩
      (fun mv tys => iprop(∃ env₁,
        ⌜(pushPendingAnons Ω₁ [v_new]).freshSym ≤ s₁⌝ ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁)
          (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) ∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁ [(v_new, τ_new, mv, tys)] env₁ extHook ∗
        val_valid T pc.env mv tys))
      (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl p.1)
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)))
      $$ Hsim0 Hwp_bind'
    iintro %env₁ %a_new %mv %tys %⟨_, hs₁⟩ Hwp_pl HsimP₁ #Hvv
    iexists env₁
    isplitr; · ipureintro; exact hs₁
    iframe Hwp_pl HsimP₁ Hvv
  · iintro %mv %tys ⟨%env₁, %hs₁, Hwp_pl, HsimP₁, #Hvv⟩
    ihave Hpl_it := evalPlaceITree_pending_bind hwf hstab fr Ω Ω₁ Ω₂ env₁ [(v_new, τ_new, mv, tys)]
      dest sp it_pl hs₁ hexpr p tyd
      (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ) $$ HdestPre HsimP₁ Hwp_pl
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hpl_it
    iintro ⟨_, %env₂, %_, Hwp_rel, HsimP₂⟩
    ihave Hacc := hypOps.assign_simple_uninit_acc fr st.th hth Ω Ω₁ Ω₂ Ω₃ env₂
      (rv := rv) p mv tyd tys hrv_plain hexpr_plain hbounds hres
      (ssb_noAliasedBoxDerefPtr_pushPendingAnon hbox.1 hbox.2) hnotInShr hread hnoLB
      htyDest htyEq hwrite hpl $$ HdestPre Hvv HsimP₂
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hwp_rel Hcont] Hacc
    iintro ⟨%⟨htyeq, hwide, hwf⟩, Huninit, #Hvv_d, Hretag⟩
    isplitr; · ipureintro; exact ⟨htyeq, hwide, hwf⟩
    isplitl [Huninit]; · iexact Huninit
    isplitr; · iexact Hvv_d
    by_cases hre : Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.ty.erase) = true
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
            ipureintro; exact ⟨hst', hsame'⟩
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
            ipureintro; exact ⟨hst', hsame'⟩
    · have hrf : Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.ty.erase) = false :=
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
          ipureintro; exact ⟨hst', hsame'⟩

/-- `▷ LUpd1` soundness for simple `SymEval.assign` (`[P1-B37-SSB-2]`) via `last_assign_uninit`
    and `LPlaceWP_lupd_l`. -/
theorem stmtSound_assign_simple_hdr
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
    (hrvWf : rvalWf rv dest.ty)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (hsimple :
      (∀ (op : MiniRust.LLBC.Reg.Operand), rv ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty.erase = false ∨
        ∀ (ref : MiniRust.LLBC.Reg.TypeDeclRef) (ptrOp : MiniRust.LLBC.Reg.Operand) (extraOps : List MiniRust.LLBC.Reg.Operand),
          rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest.erase rv.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let (env₁, _) ← it_rv env_exec
            let env₂ ← it_pl env₁
            let env₃ ← xf_rel env₂
            pure (.normal env₃)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            Thread.SameRuntime st.th st'.th⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
          Ψ (.normal env₃) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assign dest.erase rv.erase :: rest) post st := by
  have hsimple_e :
      (∀ (op : _root_.MiniRust.LLBC.Operand), rv.erase ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.erase.ty = false ∨
        ∀ (ref : _root_.MiniRust.LLBC.TypeDeclRef) (ptrOp : _root_.MiniRust.LLBC.Operand)
          (extraOps : List _root_.MiniRust.LLBC.Operand),
          rv.erase ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
    refine ⟨fun op_e h => ?_, ?_⟩
    · cases rv with
      | UnaryOp uo op_r =>
        cases uo with
        | Cast ck =>
          cases ck with
          | Other tag =>
            simp [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, MiniRust.LLBC.Reg.CastKind.erase] at h
            exact hsimple.1 op_r (by rw [h.1])
          | _ => simp [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase, MiniRust.LLBC.Reg.CastKind.erase] at h
        | _ => simp [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.UnOp.erase] at h
      | _ => simp [MiniRust.LLBC.Reg.Rvalue.erase] at h
    · rcases hsimple.2 with hbx | hno
      · exact Or.inl hbx
      · right; intro ref_e ptrOp_e extraOps_e h
        cases rv with
        | Aggregate ak ops_r =>
          cases ak with
          | Adt ref_r v_r f_r =>
            cases ops_r with
            | nil => simp [MiniRust.LLBC.Reg.Rvalue.erase] at h
            | cons p_r es_r =>
              simp [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.AggregateKind.erase] at h
              exact hno ref_r p_r es_r (by rw [h.1.2.1, h.1.2.2])
          | _ => simp [MiniRust.LLBC.Reg.Rvalue.erase, MiniRust.LLBC.Reg.AggregateKind.erase] at h
        | _ => simp [MiniRust.LLBC.Reg.Rvalue.erase] at h
  let P : IProp GF := LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
    iprop(∃ env_exec : SymExecEnv sc.ctx,
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do
          let (env₁, _) ← it_rv env_exec
          let env₂ ← it_pl env₁
          let env₃ ← xf_rel env₂
          pure (.normal env₃)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
          Thread.SameRuntime st.th st'.th⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
        Ψ (.normal env₃) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle rv.erase dest.erase.ty mRval ∧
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
                  (if Bool.and (rvalueNeedsRetag rv.erase) (!tyDefinitelyNoRetag ctx.krate dest.erase.ty) then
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
    iintro Hupd %mDest %mRval %mmDest %mmRval %⟨hpl, hmrv, hpi, hvi⟩
    iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ Hupd
    iintro ⟨%env_exec, Hsim', Hwp', Hcont'⟩
    iapply (assignSimple_lstmt_core hwf hstab hypRel hypRval hypOps hs₀ hrv hrvWf hexpr
      hbounds hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hdest_ast hrel
      fr st hth env_exec post Ψ mDest mRval mmDest mmRval hpl hmrv hpi hvi)
    iframe Hsim' Hwp' Hcont'
  exact last_assign_uninit (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) hsimple_e P hstep

/-- Soundness for simple `SymEval.assign` (`assignSimple` lowering via `stmtSound_assign_simple_hdr`). -/
theorem stmtSound_assign_simple
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
    (hrvWf : rvalWf rv dest.ty)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (hsimple :
      (∀ (op : MiniRust.LLBC.Reg.Operand), rv ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty.erase = false ∨
        ∀ (ref : MiniRust.LLBC.Reg.TypeDeclRef) (ptrOp : MiniRust.LLBC.Reg.Operand) (extraOps : List MiniRust.LLBC.Reg.Operand),
          rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)))
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest.erase rv.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assign dest.erase rv.erase :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_assign_simple_hdr hwf hstab hypRel hypRval hypOps hs₀ hrv hrvWf hexpr hbounds hres
    hbox hnotInShr hread hnoLB htyDest htyEq hwrite hdest_ast hrel hsimple fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₃ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- `▷ LUpd1` soundness for `"BoxDerefTransmute"` `SymEval.assign` (`[P1-B37-SSB-2]`) via
    `last_assign_boxDerefTransmute` and `LStmtWP_lupd_l`. -/
theorem stmtSound_assign_boxDerefTransmute_hdr
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {op : MiniRust.LLBC.Reg.Operand}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω
      (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T))
    (st : AstState T ctx ci (.Assign dest.erase (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op.erase) :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let (env₁, _) ← it_rv env_exec
            let env₂ ← it_pl env₁
            let env₃ ← xf_rel env₂
            pure (.normal env₃)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            Thread.SameRuntime st.th st'.th⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
          Ψ (.normal env₃) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign dest.erase (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op.erase) :: rest) post st := by
  let P : IProp GF := LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
    iprop(∃ env_exec : SymExecEnv sc.ctx,
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do
          let (env₁, _) ← it_rv env_exec
          let env₂ ← it_pl env₁
          let env₃ ← xf_rel env₂
          pure (.normal env₃)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
          Thread.SameRuntime st.th st'.th⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
        Ψ (.normal env₃) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (srcPlace boxPlace : _root_.MiniRust.LLBC.Place) (elem : _root_.MiniRust.LLBC.ProjectionElem)
        (mDest : PolyPlaceExpr) (tgt : PolyTyId) (innerVal : PolyValueExpr)
        (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜(op.erase = .Copy srcPlace ∨ op.erase = .Move srcPlace) ∧
          srcPlace.kind = .Projection boxPlace elem ∧
          ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty = true ∧
              PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
            OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase innerVal) ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.erase.ty tgt ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
            (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))) := by
    iintro Hupd %srcPlace %boxPlace %elem %mDest %tgt %innerVal %mmDest %mmRval
      %⟨hop, hsrc, hinner, hpl, hty, hpi, hvi⟩
    have hop_reg : ∃ (srcPlace_r boxPlace_r : MiniRust.LLBC.Reg.Place) (elem_r : MiniRust.LLBC.Reg.ProjectionElem),
        (op = .Copy srcPlace_r ∨ op = .Move srcPlace_r) ∧
        srcPlace_r.kind = .Projection boxPlace_r elem_r ∧
        boxPlace_r.erase = boxPlace ∧
        elem_r.erase = elem ∧
        (elem = .Field none 0 → elem_r = .Field none 0) := by
      have hop_s : ∃ srcPlace_r : MiniRust.LLBC.Reg.Place,
          (op = .Copy srcPlace_r ∨ op = .Move srcPlace_r) ∧ srcPlace_r.erase = srcPlace := by
        cases op with
        | Copy p =>
          rcases hop with h | h
          · simp [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.eraseOperand] at h; exact ⟨p, Or.inl rfl, h⟩
          · simp [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.eraseOperand] at h
        | Move p =>
          rcases hop with h | h
          · simp [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.eraseOperand] at h
          · simp [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.eraseOperand] at h; exact ⟨p, Or.inr rfl, h⟩
        | Const c =>
          rcases hop with h | h <;> simp [MiniRust.LLBC.Reg.Operand.erase, MiniRust.LLBC.Reg.eraseOperand] at h
      rcases hop_s with ⟨srcPlace_r, hop_r, hsrc_eq⟩
      subst hsrc_eq
      rcases srcPlace_r with ⟨sk, sty⟩
      cases sk with
      | Local _ | Global _ _ =>
        simp [MiniRust.LLBC.Reg.Place.erase, MiniRust.LLBC.Reg.erasePlace, MiniRust.LLBC.Reg.erasePlaceKind] at hsrc
      | Projection bp_r el_r =>
        simp [MiniRust.LLBC.Reg.Place.erase, MiniRust.LLBC.Reg.erasePlace, MiniRust.LLBC.Reg.erasePlaceKind] at hsrc
        refine ⟨⟨.Projection bp_r el_r, sty⟩, bp_r, el_r, hop_r, rfl, hsrc.1, hsrc.2, fun hfe => ?_⟩
        rw [← hsrc.2] at hfe
        cases el_r <;> simp [MiniRust.LLBC.Reg.ProjectionElem.erase, MiniRust.LLBC.Reg.eraseProjectionElem] at hfe ⊢
        exact hfe
    rcases hop_reg with ⟨srcPlace_r, boxPlace_r, elem_r, hop_r, hsrc_r, hbp_eq, _, hel_fe⟩
    have hinner_r :
        (∃ mBox, elem_r = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace_r.ty.erase = true ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace_r.erase mBox ∧ innerVal = .Load mBox) ∨
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase innerVal := by
      rcases hinner with ⟨mBox, hfe, hbx, hpl_b, hin⟩ | hop_l
      · exact Or.inl ⟨mBox, hel_fe hfe, by simpa [← hbp_eq] using hbx, hbp_eq ▸ hpl_b, hin⟩
      · exact Or.inr hop_l
    iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ Hupd
    iintro ⟨%env_exec, Hsim', Hwp', Hcont'⟩
    ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_rv env_exec)
      (fun env₁ _ => do let env₂ ← it_pl env₁; let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ $$ Hwp'
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun th1 => iprop(⌜th1 = st.th⌝ ∗ ∃ env₂,
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ ∗
        CharonSimInv sc ci TermPost extPin fr Ω₃ env₂ extHook)))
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
        ipureintro; exact ⟨hst', hsame⟩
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
      have hrv_plain : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
          (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv :=
        ⟨s₀, s₁, hs₀, hrv⟩
      have hexpr_plain : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl :=
        ⟨s₁, s₂, ssb_freshSym_le_of_pushPendingAnons (hypRval.evalRvalRange_freshSym_le hs₀ hrv), hexpr⟩
      iapply (hypOps.assign_boxDerefTransmute_stmt fr st.th hth Ω Ω₁ Ω₂ Ω₃ env_exec hrv_plain hexpr_plain
        hbounds hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hop_r hsrc_r hinner_r hpl hty hpi hvi
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ))
        $$ Hsim' Hwp_bind'
  iintro HP
  iapply (last_assign_boxDerefTransmute (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) P hstep) $$ HP

/-- Soundness for `"BoxDerefTransmute"` `SymEval.assign` via `stmtSound_assign_boxDerefTransmute_hdr`. -/
theorem stmtSound_assign_boxDerefTransmute
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {op : MiniRust.LLBC.Reg.Operand}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω
      (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T))
    (st : AstState T ctx ci (.Assign dest.erase (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op.erase) :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign dest.erase (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op.erase) :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_assign_boxDerefTransmute_hdr hypRel hypRval hypOps hs₀ hrv hexpr hbounds hres
    hbox hnotInShr hread hnoLB htyDest htyEq hwrite hrel fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₃ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- `▷ LUpd1` soundness for `Box` ADT aggregate `SymEval.assign` (`[P1-B37-SSB-2]`) via
    `last_assign_boxAdt_either` and `LStmtWP_lupd_l`. -/
theorem stmtSound_assign_boxAdt_hdr
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (_hwf : CharonEvalStaticWf sc ctx) (_hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {ref : MiniRust.LLBC.Reg.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Reg.Operand} {extraOps : List MiniRust.LLBC.Reg.Operand}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω
      (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
    (hboxTy : isLoweredBoxTy ctx.krate dest.ty.erase = true)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T))
    (st : AstState T ctx ci (.Assign dest.erase (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let (env₁, _) ← it_rv env_exec
            let env₂ ← it_pl env₁
            let env₃ ← xf_rel env₂
            pure (.normal env₃)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            Thread.SameRuntime st.th st'.th⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
          Ψ (.normal env₃) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign dest.erase (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) :: rest) post st := by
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
  let P : IProp GF := LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
    iprop(∃ env_exec : SymExecEnv sc.ctx,
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do
          let (env₁, _) ← it_rv env_exec
          let env₂ ← it_pl env₁
          let env₃ ← xf_rel env₂
          pure (.normal env₃)) Ψ ∗
      (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
        ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
          Thread.SameRuntime st.th st'.th⌝ -∗
        CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
        Ψ (.normal env₃) -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep1 : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr) (mRval : PolyValueExpr) (mmDest : PlaceExpr) (mmRval : ValueExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          RvalueLowers ctx.krate ctx.ptrSize pc.bundle
            (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) dest.erase.ty mRval ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
          (.Assign mmDest mmRval) (fun th1 => iprop(
            ⌜th1 = st.th⌝ ∗
            (if Bool.and (rvalueNeedsRetag (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)))
                  (!tyDefinitelyNoRetag ctx.krate dest.erase.ty) then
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
    iintro _ %mDest %mRval %mmDest %mmRval %⟨_, hmrv, _, hvi⟩
    exfalso
    have hty_ex : ∃ destTyId, TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase destTyId ∧
        ((∃ v, mRval = .UnOp (.Cast (.Transmute destTyId)) v) ∨ (∃ vals, mRval = .Tuple vals destTyId)) := by
      unfold RvalueLowers checkRvalueLowers at hmrv
      dsimp only at hmrv
      split at hmrv
      · split at hmrv <;> first | exact ⟨_, ((Bool.and_eq_true _ _).mp hmrv).1, Or.inl ⟨_, rfl⟩⟩ | cases hmrv
      · split at hmrv
        · split at hmrv <;> first | exact ⟨_, ((Bool.and_eq_true _ _).mp hmrv).1, Or.inl ⟨_, rfl⟩⟩ | cases hmrv
        · split at hmrv <;> first | exact ⟨_, ((Bool.and_eq_true _ _).mp hmrv).1, Or.inr ⟨_, rfl⟩⟩ | cases hmrv
    obtain ⟨destTyId, hty, hmrv_shape⟩ := hty_ex
    have hres_ty : ∃ mTy, resolvePolyTy? T pc.bundle ctx.κ.monoEnv destTyId = .ok mTy := by
      rcases hmrv_shape with ⟨v, rfl⟩ | ⟨vals, rfl⟩
      · cases hvi with
        | unOp _ _ _ _ _ hlow =>
          unfold lowerUnOpExpr? at hlow; dsimp only at hlow
          cases hr : resolvePolyTy? T pc.bundle ctx.κ.monoEnv destTyId with
          | error _ => simp [hr, Bind.bind, Except.bind] at hlow
          | ok mTy => exact ⟨mTy, rfl⟩
      · cases hvi with
        | tuple _ _ _ mTy hr _ => exact ⟨mTy, hr⟩
    obtain ⟨mTy, hr_ty⟩ := hres_ty
    have hres_ex : ∃ rty, ctx.κ.resolvePoly? destTyId false 64 = .ok rty := by
      unfold resolvePolyTy? at hr_ty
      cases hr : ctx.κ.resolvePoly? destTyId false 64 with
      | error _ =>
        have hr' : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv destTyId false 64 = .error _ := hr
        simp [hr', Functor.map, Except.map] at hr_ty
      | ok rty => exact ⟨rty, rfl⟩
    exact hypOps.assign_boxAdt_tyLowers_impossible ⟨s₀, s₁, hs₀, hrv⟩ htyDest htyEq hboxTy hty hres_ex
  have hstep2 : P ⊢@{IProp GF}
      ∀ (ptrTmp : Nat) (extraTmps : List Nat) (mDest : PolyPlaceExpr) (destTyId : PolyTyId)
        (withRetag : Bool) (initStmts boxSlice : List PolyStatement) (mRestBox : List _root_.MiniRust.Statement),
        ⌜isLoweredBoxTy ctx.krate dest.erase.ty = true ∧
          withRetag = (!tyDefinitelyNoRetag ctx.krate dest.erase.ty) ∧
          (ptrTmp :: extraTmps).Nodup ∧
          AstBoxAdtOpsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf.locals
            (ctx.sb.locals.map (·.index)) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase) (ptrTmp :: extraTmps) initStmts ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.erase.ty destTyId ∧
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
    iintro Hupd %ptrTmp %extraTmps %mDest %destTyId %withRetag %initStmts %boxSlice %mRestBox
      %⟨hboxTy, hwt, hnodup, hops, hpl, hty, hslice, hinst⟩
    iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ Hupd
    iintro ⟨%env_exec, Hsim', Hwp', Hcont'⟩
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
    have hrv_plain : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
        (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv :=
      ⟨s₀, s₁, hs₀, hrv⟩
    have hexpr_plain : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl :=
      ⟨s₁, s₂, ssb_freshSym_le_of_pushPendingAnons (hypRval.evalRvalRange_freshSym_le hs₀ hrv), hexpr⟩
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    rotate_left 1
    · iapply (hypOps.assign_boxAdt_slice_stmt fr Ω Ω₁ Ω₂ Ω₃ env_exec hth hrv_plain hexpr_plain
        hbounds hres hbox hnotInShr hread hnoLB htyDest htyEq hwrite hboxTy hwt hnodup hops
        hpl hty hslice hinst
        (fun env₂ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₃ ← xf_rel env₂; pure (.normal env₃)) Ψ)
        (fun _ st' _ => LAstWP ctx ci TermPost ci.entryMask rest post st'))
        $$ Hsim' Hwp_bind' [Hcont']
      iintro %fr_end %st' %env₂ %⟨hsame_end, hst_end⟩ Hwp_rel Hsim_end
      ihave Hwp_rel2 := wpWith_bind_inv (xf_rel env₂) (fun env₃ => pure (.normal env₃)) Ψ $$ Hwp_rel
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hsim_end Hwp_rel2]
      · iapply (hypRel.stateRel_sound fr_end Ω₃ Ω₄ env₂ xf_rel hrel _) $$ Hsim_end Hwp_rel2
      · iintro ⟨%env₃, Hwp_ret, Hsim₄⟩
        rw [wpWith_pure]; iapply last_fupd; imod Hwp_ret with Hψ; imodintro
        iapply Hcont' $$ [] Hsim₄ Hψ
        ipureintro; exact ⟨hst_end, hsame_end⟩
    · iintro %th1 ⟨%c1, %fr1, %c0, %fr0, %hp1, Hmwp⟩
      iexists c1, fr1, c0, fr0
      isplitr; · ipureintro; exact hp1
      iapply (monoStmtsWP_wand mRestBox _) $$ [] Hmwp
      iintro %th_end ⟨%fr_end, %st', %hp_end, ⟨%_, Hla⟩⟩
      iexists fr_end, st'
      isplitr; · ipureintro; exact hp_end
      iexact Hla
  iintro HP
  iapply (last_assign_boxAdt_either (ctx := ctx) (ci := ci)
    (TermPost := TermPost) (F := ci.entryMask) P Q ⟨hstep1, hstep2⟩) $$ HP

/-- Soundness for `Box` ADT aggregate `SymEval.assign` via `stmtSound_assign_boxAdt_hdr`. -/
theorem stmtSound_assign_boxAdt
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {ref : MiniRust.LLBC.Reg.TypeDeclRef}
    {ptrOp : MiniRust.LLBC.Reg.Operand} {extraOps : List MiniRust.LLBC.Reg.Operand}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω
      (.Aggregate (.Adt ref none none) (ptrOp :: extraOps)) v_new τ_new Ω₁ it_rv)
    (hboxTy : isLoweredBoxTy ctx.krate dest.ty.erase = true)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T))
    (st : AstState T ctx ci (.Assign dest.erase (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign dest.erase (.Aggregate (.Adt ref.erase none none) (ptrOp.erase :: extraOps.map MiniRust.LLBC.Reg.Operand.erase)) :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_assign_boxAdt_hdr hwf hstab hypRel hypRval hypOps hs₀ hrv hboxTy hexpr hbounds hres
    hbox hnotInShr hread hnoLB htyDest htyEq hwrite hrel fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₃ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

/-- Unified `▷ LUpd1` `SymEval.assign` soundness (`[P1-B37-SSB-2]`) routing `"BoxDerefTransmute"`,
    `Box` ADT aggregates, and general `assignSimple` automatically over ranged `[s₀, s₁)` / `[s₁, s₂)`. -/
theorem stmtSound_assign_hdr
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
    (hrvWf : (isLoweredBoxTy krate.erase dest.ty.erase = false ∨
      ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) →
      rvalWf rv dest.ty)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest.erase rv.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let (env₁, _) ← it_rv env_exec
            let env₂ ← it_pl env₁
            let env₃ ← xf_rel env₂
            pure (.normal env₃)) Ψ ∗
        (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
          ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up } ∧
            Thread.SameRuntime st.th st'.th⌝ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
          Ψ (.normal env₃) -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assign dest.erase rv.erase :: rest) post st := by
  by_cases hdt : ∃ op, rv = .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op
  · rcases hdt with ⟨op, rfl⟩
    exact stmtSound_assign_boxDerefTransmute_hdr hypRel hypRval hypOps hs₀ hrv hexpr hbounds hres hbox
      hnotInShr hread hnoLB htyDest htyEq hwrite hrel fr st hth post Ψ
  · by_cases hba : isLoweredBoxTy ctx.krate dest.ty.erase = true ∧
        ∃ (ref : MiniRust.LLBC.Reg.TypeDeclRef) (ptrOp : MiniRust.LLBC.Reg.Operand)
          (extraOps : List MiniRust.LLBC.Reg.Operand),
          rv = .Aggregate (.Adt ref none none) (ptrOp :: extraOps)
    · rcases hba with ⟨hboxTy, ref, ptrOp, extraOps, rfl⟩
      exact stmtSound_assign_boxAdt_hdr hwf hstab hypRel hypRval hypOps hs₀ hrv hboxTy hexpr hbounds hres hbox
        hnotInShr hread hnoLB htyDest htyEq hwrite hrel fr st hth post Ψ
    · have hsimple :
          (∀ op, rv ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
          (isLoweredBoxTy ctx.krate dest.ty.erase = false ∨
            ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
        refine ⟨fun op h => hdt ⟨op, h⟩, ?_⟩
        by_cases hbx : isLoweredBoxTy ctx.krate dest.ty.erase = true
        · right; intro ref ptrOp extraOps h; exact hba ⟨hbx, ref, ptrOp, extraOps, h⟩
        · left; exact Bool.eq_false_iff.mpr hbx
      exact stmtSound_assign_simple_hdr hwf hstab hypRel hypRval hypOps hs₀ hrv
        (hrvWf (hwf.hkrate ▸ hsimple.2)) hexpr hbounds hres hbox
        hnotInShr hread hnoLB htyDest htyEq hwrite hdest_ast hrel hsimple fr st hth post Ψ

/-- Unified `SymEval.assign` soundness theorem via `stmtSound_assign_hdr`. -/
theorem stmtSound_assign
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hwf : CharonEvalStaticWf sc ctx) (hstab : CharonExtPinExprStable sc extHook)
    (hypRel : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook)
    (hypRval : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {s₀ s₁ s₂ : SymId}
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ : SymState} {rest : List MiniRust.LLBC.Statement}
    {sp : SymPlace} {h_dest : SymHole} {v_old v_new : SymVal} {τ_new τ_dest : SymTy}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rv v_new τ_new Ω₁ it_rv)
    (hrvWf : (isLoweredBoxTy krate.erase dest.ty.erase = false ∨
      ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) →
      rvalWf rv dest.ty)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (hbounds : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest)
    (hbox : noAliasedBoxDerefPtr Ω₂ sp = true ∧ noAliasedBoxDerefPtrInVal v_new sp = true)
    (hnotInShr : h_dest.insideLoanShr = false)
    (hread : h_dest.read? Ω₂ = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (htyEq : τ_new.eqUpToRegions τ_dest = true)
    (hwrite : h_dest.write? Ω₂ v_new = some Ω₃)
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₃ Ω₄ xf_rel)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assign dest.erase rv.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, _) ← it_rv env_exec
        let env₂ ← it_pl env₁
        let env₃ ← xf_rel env₂
        pure (.normal env₃)) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₃,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₄ env₃ extHook -∗
      Ψ (.normal env₃) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assign dest.erase rv.erase :: rest) post st := by
  iintro Hsim Hwp Hcont
  iapply (stmtSound_assign_hdr hwf hstab hypRel hypRval hypOps hs₀ hrv hrvWf hexpr hbounds hres
    hbox hnotInShr hread hnoLB htyDest htyEq hwrite hdest_ast hrel fr st hth post Ψ)
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  isplitl [Hsim]; · iexact Hsim
  isplitl [Hwp]; · iexact Hwp
  iintro %fr' %st' %env₃ %⟨hst', _⟩ Hsim' Hψ
  iapply Hcont $$ [] Hsim' Hψ
  ipureintro; exact hst'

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
  {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}

/-- Soundness for `SymEval.assert`: evaluates condition via `evalOperand_bool_sound` and
    matches success (`b == data.expected`), `Abort` (`onFailureIsUb = false`), and `UB` (`hNoUb`). -/
theorem stmtSound_assert
    {ctx : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ctx}
    (hwf : CharonEvalStaticWf sc ctx)
    (hstab : CharonExtPinExprStable sc extHook)
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {data : MiniRust.LLBC.Reg.AssertData} {onUnwind : MiniRust.LLBC.Reg.Block}
    {Ω Ω₁ : SymState} {rest : List MiniRust.LLBC.Statement} {v_c : SymVal}
    {it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    (hret0 : (Ω.getLocal? 0).isSome = true)
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.cond v_c (.scalar .Bool) Ω₁ it_c)
    (hcond_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel data.cond = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Assert data.erase onUnwind.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, a_b) ← it_c env_exec
        let b : Bool := cast sc.ctx.carrier_bool a_b
        if b == data.expected then pure (.normal env₁)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic) Ψ -∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Assert data.erase onUnwind.erase :: rest) post st := by
  let P : IProp GF := iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let (env₁, a_b) ← it_c env_exec
        let b : Bool := cast sc.ctx.carrier_bool a_b
        if b == data.expected then pure (.normal env₁)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic) Ψ ∗
    (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest) env₁,
      ⌜st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      CharonSimInv sc ci TermPost extPin fr' Ω₁ env₁ extHook -∗
      Ψ (.normal env₁) -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st'))
  have hstep : P ⊢@{IProp GF}
      ∀ (mCond : PolyValueExpr) (mmCond : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.erase.cond mCond ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask st.th mmCond
          (fun v ty => iprop(∃ b : Bool,
            ⌜v = .Bool b ∧ ty = .Bool⌝ ∗
            if b = data.erase.expected then
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost ci.entryMask rest post st'
            else
              if data.erase.onFailureIsUb then iprop(False) else ▷ TermPost .Abort)) := by
    iintro ⟨Hsim0, Hwp0, Hcont0⟩ %mCond %mmCond %⟨hCondLow, hmmCond_inst⟩
    icases CharonSimInv_extract_noUb $$ Hsim0 with ⟨%hNoUb, Hsim0'⟩
    ihave Hwp_bind := wpWith_bind_prod_inv (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec)
      (fun env₁ a_b =>
        let b : Bool := cast sc.ctx.carrier_bool a_b
        if b == data.expected then pure (.normal env₁)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic) Ψ $$ Hwp0
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalOperand_bool_sound hwf hstab fr st.th hth env_exec hcond hcond_ast hCondLow hmmCond_inst _ _)
      $$ Hsim0' Hwp_bind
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
  icases hypOps.ret_slot_ptr fr Ω env_exec hret0 $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, Hsim'⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  iapply (BI.later_intro.trans (last_assert_may_abort (ctx := ctx) (ci := ci) (TermPost := TermPost)
    (F := ci.entryMask) hfr_last hget0 P hstep))
  dsimp only [P]; iframe Hsim' Hwp Hcont

/-- Soundness for `SymEval.panicStmt` (`TermPost .Abort`). -/
theorem stmtSound_panic
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (hret0 : (Ω.getLocal? 0).isSome = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Panic c.erase uw.erase :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost Aeneas.ITree.panic Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.Panic c.erase uw.erase :: deadRest) post st := by
  iintro Hsim Hwp
  icases hypOps.ret_slot_ptr fr Ω env_exec hret0 $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, _⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  rw [wpWith_panic]
  iapply last_fupd
  imod Hwp with Hab
  imodintro
  iapply (last_panic (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hfr_last hget0)
  inext; iexact Hab

/-- Soundness for `SymEval.unwindResume` (`TermPost .Abort`). -/
theorem stmtSound_unwindResume
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (hret0 : (Ω.getLocal? 0).isSome = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.UnwindResume :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost Aeneas.ITree.panic Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.UnwindResume :: deadRest) post st := by
  iintro Hsim Hwp
  icases hypOps.ret_slot_ptr fr Ω env_exec hret0 $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, _⟩
  have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
  rw [wpWith_panic]
  iapply last_fupd
  imod Hwp with Hab
  imodintro
  iapply (last_unwindResume (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask) hfr_last hget0)
  inext; iexact Hab

/-- Soundness for `SymEval.unwindTerminate` (`TermPost .Abort`). -/
theorem stmtSound_unwindTerminate
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    (fid : MiniRust.LLBC.FunDeclId)
    {Ω : SymState} {deadRest : List MiniRust.LLBC.Statement}
    (hret0 : (Ω.getLocal? 0).isSome = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.UnwindTerminate fid :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost Aeneas.ITree.panic Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.UnwindTerminate fid :: deadRest) post st := by
  iintro Hsim Hwp
  icases hypOps.ret_slot_ptr fr Ω env_exec hret0 $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, _⟩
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
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (Aeneas.ITree.ub "LLBC UndefinedBehavior") Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.UndefinedBehavior :: deadRest) post st := by
  iintro Hsim Hwp
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, _⟩
  ihave Hfalse := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb
    "LLBC UndefinedBehavior" Ψ $$ Hwp
  iapply last_fupd
  imod Hfalse with %hf
  exact False.elim hf

/-- Soundness for `SymEval.unsupported` (`[P2-SSB-1]` via `hNoUb` + `last_fupd`). -/
theorem stmtSound_unsupported
    {Ω : SymState} {stmt : MiniRust.LLBC.Reg.Statement} {deadRest : List MiniRust.LLBC.Statement}
    {msg : String}
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (stmt.erase :: deadRest))
    (env_exec : SymExecEnv sc.ctx)
    (post : LAstPost T GF) (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (Aeneas.ITree.ub msg) Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (stmt.erase :: deadRest) post st := by
  iintro Hsim Hwp
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, _⟩
  ihave Hfalse := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb msg Ψ $$ Hwp
  iapply last_fupd
  imod Hfalse with %hf
  exact False.elim hf

/-- Soundness for `SymEval.return` via `StmtStateOps.extract_return_slots` and `last_return_general`:
    extracts `hfn`, `hsorted`, and `hdom` from `st.exists_frame` + `hth`, threads `hrestClean`,
    and routes `NaPool ci.γt (↑unsyncN)` cleanly into `Post ret_val`. -/
theorem stmtSound_return
    (hypOps : StmtStateOps sc ctx ci TermPost extPin extHook)
    {Ω : SymState} {v_ret : SymVal} {deadRest : List MiniRust.LLBC.Statement}
    (hlive : Ω.getLocal? 0 = some (.live v_ret))
    (howned : v_ret.isOwnedReturned = true)
    (hrestClean : ∀ x v, x ≠ 0 → Ω.getLocal? x = some (.live v) → v.hasNoLoansOrBorrows = true)
    (fr : StackFrame (BasicMem T)) (st : AstState T ctx ci (.Return :: deadRest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (Post : MrValue → IProp GF) (post : LAstPost T GF)
    (Ψ : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hPost :
      ∀ ret_val : MrValue,
        val_valid T pc.env ret_val ci.callee_ret_ty -∗
        NaPool ci.γt (↑unsyncN) -∗
        extPin.pinInv -∗
        Ψ (.ret env_exec) -∗
        Post ret_val) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
    AstRetToken ctx ci TermPost Post -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.ret env_exec)) Ψ -∗
    LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) post st := by
  obtain ⟨fr_s, hst_s, hfn_s, _, _, hsort_s, hdom_s⟩ := st.exists_frame
  have hfr_same : fr_s = fr := by
    have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hst_s)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
    exact h1.1.symm
  subst hfr_same
  iintro Hsim HretTok Hwp
  rw [wpWith_pure]
  iapply last_fupd
  imod Hwp with Hψ
  imodintro
  iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
    $$ [Hsim Hψ]
  · iapply (hypOps.extract_return_slots fr Ω env_exec hfn_s hsort_s hdom_s
      hlive howned hrestClean Ψ Post hPost) $$ Hsim Hψ
  · iintro ⟨%ret_ptr, %ret_val, %ret_id, %ret_sz, %ret_al, %rest_slots, %D,
      %⟨hperm, hprov, hlay, hwf, hDeref⟩, HD, Htok, Hret_pts, Hslots, Hpost_fn⟩
    have hfr_last : st.th.stack.getLast? = some fr := by rw [hth]; simp
    iapply (last_return_general (ctx := ctx) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask) CoPset.subseteq_refl fr hfr_last ret_ptr ret_val ret_id ret_sz ret_al
      rest_slots D hperm hprov hlay hwf hDeref)
    iframe HD Htok Hret_pts Hslots HretTok Hpost_fn

end AssertAbortAndReturn

/-! ## Section 6: Unified `StmtSoundBasicHyp` Dispatch Record (`M60` Interface) & Sanity Canaries -/

section DispatchBundle

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Bundled `M59` statement-soundness hypotheses over canonical `CharonStateOps.StmtStateOps`,
    `EvalPlaceAndOpSound`, and `EvalRvalSoundHyp` consumed cleanly by `M60` (`StmtSoundControl`). -/
structure StmtSoundBasicHyp
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop := fun _ _ => True) : Type 2 where
  hwf      : CharonEvalStaticWf sc ctx
  hstab    : CharonExtPinExprStable sc extHook
  hypReorg : ReorgWithEnvSoundHyp sc ctx ci TermPost extPin extHook
  hypRel   : StateRelWithEnvSoundHyp sc ctx ci TermPost extPin extHook
  hypRval  : EvalRvalSoundHyp sc ctx ci TermPost extPin extHook rvalWf
  hypOps   : StmtStateOps sc ctx ci TermPost extPin extHook

/-! ### `M59 → M60` `CharonLocalDomInv` Preservation & `ControlLeafHyps.basic_stmt_sound` (`[P1-B37-SSB-2]`) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_symHole_write?_localKeys_eq {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    (hw : h.write? Ω w = some Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases h with
  | localHole y C =>
    simp only [SymHole.write?] at hw
    cases hg : Ω.getLocal? y <;> simp only [hg] at hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hw <;> try contradiction
    split at hw <;> try contradiction
    injection hw with hEq; subst hEq
    by_cases hyx : y = x
    · subst hyx; simp [SymState.getLocal?_setLocal_self, hg]
    · rw [SymState.getLocal?_setLocal_ne Ω _ hyx]
  | anonHole u C =>
    simp only [SymHole.write?] at hw
    cases hg : Ω.getAnon? u <;> simp only [hg] at hw <;> try contradiction
    split at hw <;> try contradiction
    injection hw with hEq; subst hEq
    rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_evalPlaceExprAtRange_localKeys_eq
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {opaqueAdts : List TypeDeclId} :
    ∀ (n : Nat) {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {Ω' : SymState} {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it →
      ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome
  | 0, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, s₀, s₁, Ω, pl, sp, Ω', it, h => by
    have hOp : ∀ {a b : SymId} {Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal}
        {τ : SymTy} {Ω₂ : SymState}
        {it' : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
        EvalOperandWithRange krate opaqueAdts ctx sglob
          (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n) a b Ω₁ op v τ Ω₂ it' →
        ∀ x, (Ω₂.getLocal? x).isSome = (Ω₁.getLocal? x).isSome := by
      intro a b Ω₁ op v τ Ω₂ it' ho x
      cases ho with
      | copy _ hex | copyStatic hex | copyDynStatic hex =>
        exact ssb_evalPlaceExprAtRange_localKeys_eq n hex x
      | move _ hex _ _ _ _ _ _ _ _ _ _ _ hw _ =>
        exact (ssb_symHole_write?_localKeys_eq hw x).trans (ssb_evalPlaceExprAtRange_localKeys_eq n hex x)
      | constBool | constUInt | constSInt | constChar
      | constFn | constUnit | constRefGlobal | constStr => rfl
    induction h with
    | «local» | global => intro _; rfl
    | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
    | index _ hidx _ ih => intro x; exact (hOp hidx x).trans (ih x)
    | subslice _ hf ht _ _ ih => intro x; exact ((hOp ht x).trans (hOp hf x)).trans (ih x)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_evalPlaceExprRange_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {s₀ s₁ : SymId}
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  rcases h with ⟨n, hn⟩
  exact ssb_evalPlaceExprAtRange_localKeys_eq n hn x

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_evalPlaceExpr_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  rcases h with ⟨_, _, _, hex⟩
  exact ssb_evalPlaceExprRange_localKeys_eq hex x

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_evalOperandRange_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {s₀ s₁ : SymId}
    {Ω Ω' : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (h : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  rcases h with ⟨n, ho⟩
  cases ho with
  | copy _ hex | copyStatic hex | copyDynStatic hex =>
    exact ssb_evalPlaceExprAtRange_localKeys_eq n hex x
  | move _ hex _ _ _ _ _ _ _ _ _ _ _ hw _ =>
    exact (ssb_symHole_write?_localKeys_eq hw x).trans (ssb_evalPlaceExprAtRange_localKeys_eq n hex x)
  | constBool | constUInt | constSInt | constChar
  | constFn | constUnit | constRefGlobal | constStr => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_evalOperandsRange_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {s₀ s₁ : SymId}
    {Ω Ω' : SymState} {ops : List MiniRust.LLBC.Reg.Operand} {vs : List SymVal} {τs : List SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (h : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  induction h with
  | nil => rfl
  | single hop _ _ => exact ssb_evalOperandRange_localKeys_eq hop x
  | cons hop _ _ _ ih => exact ih.trans (ssb_evalOperandRange_localKeys_eq hop x)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_evalRvalRange_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {s₀ s₁ : SymId}
    {Ω Ω' : SymState} {rv : MiniRust.LLBC.Reg.Rvalue} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (h : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases h with
  | use hop | unsizeArrayShr hop | unsizeArrayMut hop | unsizeArrayRes hop
  | unaryScalar hop | repeatArray hop =>
    exact ssb_evalOperandRange_localKeys_eq hop x
  | refSharedReuse _ hex | refSharedStatic hex | refFake _ _ hex
  | discriminantConcrete hex | discriminantSym hex | lenArray hex | lenSlice _ hex =>
    exact ssb_evalPlaceExprRange_localKeys_eq hex x
  | refSharedAlloc _ hex _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw _ =>
    exact (ssb_symHole_write?_localKeys_eq hw x).trans (ssb_evalPlaceExprRange_localKeys_eq hex x)
  | refMut _ _ hex _ _ _ _ _ _ _ _ _ _ _ _ _ hw _ =>
    exact (ssb_symHole_write?_localKeys_eq hw x).trans (ssb_evalPlaceExprRange_localKeys_eq hex x)
  | refTwoPhase _ hex _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw _ =>
    exact (ssb_symHole_write?_localKeys_eq hw x).trans (ssb_evalPlaceExprRange_localKeys_eq hex x)
  | boxDerefTransmute => rfl
  | binaryScalar hlhs hrhs | binaryChecked _ hlhs hrhs =>
    exact (ssb_evalOperandRange_localKeys_eq hrhs x).trans (ssb_evalOperandRange_localKeys_eq hlhs x)
  | aggregateTuple _ hops | aggregateStruct _ _ _ _ hops
  | aggregateEnum _ _ _ _ hops | aggregateArray _ hops =>
    exact ssb_evalOperandsRange_localKeys_eq hops x

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_storageDead_localKeys_eq {Ω Ω' : SymState} {loc : LocalId} {τ : SymTy}
    (hd : Ω.storageDead loc τ = some Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  have hkill : ∀ {Ω₀ Ω₁ : SymState} {v₀ : SymVal},
      Ω₀.getLocal? loc = some (.live v₀) → Ω₀.killLocal loc τ = some Ω₁ →
      (Ω₁.getLocal? x).isSome = (Ω₀.getLocal? x).isSome := by
    intro Ω₀ Ω₁ v₀ hg hk
    simp only [SymState.killLocal, hg] at hk
    split at hk <;> try contradiction
    injection hk with hEq; subst hEq
    by_cases hlx : loc = x
    · subst hlx; simp [SymState.getLocal?_setLocal_self, hg]
    · rw [SymState.getLocal?_setLocal_ne Ω₀ _ hlx]
  simp only [SymState.storageDead] at hd
  cases hg : Ω.getLocal? loc with
  | none => simp [hg] at hd
  | some slot =>
    cases slot with
    | dead _ =>
      simp only [hg, Option.some.injEq] at hd
      subst hd; rfl
    | live v =>
      simp only [hg] at hd
      split at hd
      · exact hkill hg hd
      · simp only [SymState.allocAnon, SymState.allocAnonAt, hg, Option.bind_map] at hd
        split at hd <;> try contradiction
        dsimp only [Option.bind] at hd
        have hg_mid :
            (((Ω.setAnon Ω.freshAnon v).setLocal loc (.live (.bot τ))).getLocal? loc) =
              some (.live (.bot τ)) :=
          SymState.getLocal?_setLocal_self _ _ _
        refine (hkill hg_mid hd).trans ?_
        by_cases hlx : loc = x
        · subst hlx; simp [SymState.getLocal?_setLocal_self, hg]
        · rw [SymState.getLocal?_setLocal_ne _ _ hlx, SymState.getLocal?_setAnon]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_replaceWithVal?_localKeys_eq {Ω Ω' : SymState} {t : SymLoanTarget} {w : SymVal}
    (hr : t.replaceWithVal? Ω w = some Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases t with
  | symHole h => exact ssb_symHole_write?_localKeys_eq hr x
  | absHole aid idx C =>
    simp only [SymLoanTarget.replaceWithVal?] at hr
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> try contradiction
    split at hr <;> simp only [Option.map_eq_some_iff] at hr <;> rcases hr with ⟨_, _, rfl⟩ <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_releaseAbsEntries_localKeys_eq {allowNested : Bool} {aid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry}
    (hrel : ReleaseAbsEntries allowNested aid Ω es Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  induction hrel with
  | nil => rfl
  | borrowShr _ _ ih | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih
  | @borrowMut _ _ _ _ ty _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hb : ty.hasBorrows = true
    · simp only [hb, ↓reduceIte] at ih; exact ih
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ih; exact ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_reorgOne_localKeys_eq {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} (hs : ReorgOne krate opaqueAdts Ω Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases hs with
  | endMutLoan _ _ _ _ _ _ _ _ h1 _ h2 =>
    exact (ssb_replaceWithVal?_localKeys_eq h2 x).trans (ssb_symHole_write?_localKeys_eq h1 x)
  | endShrLoan _ _ _ _ hu | expandSymTuple _ _ _ _ _ _ _ hu
  | expandSymStruct _ _ _ _ _ _ _ _ hu | expandSymBox _ _ _ _ _ hu =>
    exact ssb_replaceWithVal?_localKeys_eq hu x
  | expandSymBTuple _ _ _ _ _ _ _ hu | expandSymBStruct _ _ _ _ _ _ _ _ _ hu
  | expandSymBBox _ _ _ _ _ hu | expandSymRefShr _ _ _ _ _ _ _ _ _ hu =>
    exact ssb_replaceWithVal?_localKeys_eq hu x
  | endShrBorHole _ _ _ hw | expandSymRefMut _ _ _ _ _ _ _ _ hw =>
    exact ssb_symHole_write?_localKeys_eq hw x
  | activateResBor _ _ _ _ _ _ _ _ _ h1 h2 =>
    exact (ssb_symHole_write?_localKeys_eq h2 x).trans (ssb_symHole_write?_localKeys_eq h1 x)
  | splitPendingMutBorrow _ _ _ _ _ _ _ _ _ h1 _ h2 _ _ _ _
  | splitPendingMutBorrowMulti _ _ _ _ _ _ _ _ _ _ _ _ _ h1 _ h2 _ _ =>
    exact (ssb_replaceWithVal?_localKeys_eq h2 x).trans (ssb_symHole_write?_localKeys_eq h1 x)
  | endAbsFlat _ _ _ _ hrel | endAbsDag _ _ _ hrel =>
    exact ssb_releaseAbsEntries_localKeys_eq hrel x

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_reorgWithEnv_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hr : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  have hre := hr.to_reorg.1
  clear hr
  induction hre with
  | nil => rfl
  | cons hs _ ih => exact ih.trans (ssb_reorgOne_localKeys_eq hs x)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_stateRelStepRel_localKeys_eq {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {step : StateRelStep}
    (hs : StateRelStepRel krate opaqueAdts Ω step Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases hs with
  | valToSym _ _ _ _ _ _ hw | valToSymB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
  | weakenToBot _ _ _ _ _ hw | moveToAnon _ _ _ _ _ _ _ hw
  | borToAbs _ _ _ _ _ _ _ _ _ hw | freshMutLoanAbs _ _ _ _ _ _ _ _ _ _ hw
  | reborrowMutBorAbs _ _ _ _ _ _ _ _ _ hw | reborrowMutLoanAbs _ _ _ _ _ _ _ hw
  | freshSharedLoan _ _ _ _ _ _ _ _ _ _ hw =>
    exact ssb_symHole_write?_localKeys_eq hw x
  | substSymB => rw [SymState.substSymB_getLocal?]; cases Ω.getLocal? x <;> rfl
  | substLoan => rw [SymState.substLoan_getLocal?]; cases Ω.getLocal? x <;> rfl
  | eraseAnon | anonToAbs | freshSharedBorrow | splitProjTuple | splitProjAdt
  | splitProjRegions | mergeAbs | mergeParentChild | absEndSharedLoanDrop
  | absEndDupSharedBorrow | absPerm | clearAbs | pushEmptyAbs => rfl
  | eraseAllAnons hclean => subst hclean; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_stateRelWithEnv_localKeys_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  induction hrel with
  | nil => rfl
  | cons hs _ ih => exact ih.trans (ssb_stateRelStepRel_localKeys_eq hs.to_stepRel x)

theorem ssb_astState_frame_props
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {ss : List MiniRust.LLBC.Statement} (st : AstState T ctx ci ss)
    (fr : StackFrame (BasicMem T))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up }) :
    fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals := by
  obtain ⟨fr_s, hst_s, hfn_s, _, _, hsort_s, _⟩ := st.exists_frame
  have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hst_s)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
  rcases h1 with ⟨rfl, _⟩
  exact ⟨hfn_s, hsort_s⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem ssb_localDom_of_sameRuntime_and_keys
    {callers : SpecList (StackFrame (BasicMem T))} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr fr' : StackFrame (BasicMem T)} {th₁ th₂ : Thread (BasicMem T)}
    {Ω Ω' : SymState}
    (hth₁ : th₁ = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })
    (hth₂ : th₂ = { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })
    (hsame : Thread.SameRuntime th₁ th₂)
    (hdom : CharonLocalDomInv Ω fr)
    (hkeys : ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome) :
    CharonLocalDomInv Ω' fr' := by
  have hloc := hsame.curFrame_locals_eq
  rw [hth₁, hth₂] at hloc
  simp only [List.getLast?_concat, Option.map_some, Option.some.injEq] at hloc
  have hdom' : CharonLocalDomInv Ω fr' :=
    ⟨hdom.1, fun l ptr hg => hdom.2.1 l ptr (hloc ▸ hg), hloc ▸ hdom.2.2⟩
  exact hdom'.of_sameKeys hkeys

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_mkName_zero_ne {loc : LocalId} (hgt : 0 < loc) (hlt : loc < UInt32.size) :
    ({ raw := mkName 0 } : LocalName) ≠ ⟨mkName loc⟩ := by
  intro heq
  injection heq with hnm
  injection hnm with hu32
  have h0 := congrArg UInt32.toNat hu32
  rw [UInt32.toNat_ofNat_of_lt (by decide), UInt32.toNat_ofNat_of_lt hlt] at h0
  exact Nat.ne_of_gt hgt h0

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_localDom_of_storageLive
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {loc : LocalId} {τ_d : SymTy}
    (hdom : CharonLocalDomInv Ω fr)
    (hgt : 0 < loc)
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    (hne : ∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)
    (hrelKeys : ∀ x, (Ω'.getLocal? x).isSome = ((Ω.storageLive loc τ_d).getLocal? x).isSome) :
    CharonLocalDomInv Ω' fr' := by
  have hlt : loc < UInt32.size := by
    rcases hdead with h0 | h0
    · exact hdom.1 loc _ h0
    · exact hdom.1 loc _ h0
  have hkeys : ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
    intro x
    rw [hrelKeys x]
    by_cases hlx : loc = x
    · subst hlx
      rw [SymState.storageLive_getLocal?_self]
      rcases hdead with h0 | h0 <;> rw [h0]
    · rw [SymState.storageLive_getLocal?_ne Ω τ_d hlx]
  have hdom_fr' : CharonLocalDomInv Ω fr' := by
    refine ⟨hdom.1, fun l ptr hg => ?_, ?_⟩
    · by_cases hl : l = ⟨mkName loc⟩
      · subst hl
        rcases hdead with h0 | h0
        · exact ⟨loc, .dead τ_d, h0, rfl⟩
        · exact ⟨loc, .live (.bot τ_d), h0, rfl⟩
      · exact hdom.2.1 l ptr (hne l hl ▸ hg)
    · rw [hne { raw := mkName 0 } (ssb_mkName_zero_ne hgt hlt)]
      exact hdom.2.2
  exact hdom_fr'.of_sameKeys hkeys

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ssb_localDom_of_storageDead
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {loc : LocalId} {τ : SymTy}
    (hdom : CharonLocalDomInv Ω fr)
    (hgt : 0 < loc)
    (hty : Ω.localSymTy? loc = some τ)
    (hsub : ∀ l ptr, fr'.locals.get l = some ptr → fr.locals.get l = some ptr)
    (hne : ∀ y, y ≠ ⟨mkName loc⟩ → fr'.locals.get y = fr.locals.get y)
    (hkeys : ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome) :
    CharonLocalDomInv Ω' fr' := by
  have hlt : loc < UInt32.size := by
    cases hs : Ω.getLocal? loc with
    | none => simp [SymState.localSymTy?, hs] at hty
    | some s => exact hdom.1 loc s hs
  refine CharonLocalDomInv.of_sameKeys ⟨hdom.1, fun l ptr hg => hdom.2.1 l ptr (hsub l ptr hg), ?_⟩ hkeys
  rw [hne { raw := mkName 0 } (ssb_mkName_zero_ne hgt hlt)]
  exact hdom.2.2

private theorem ssb_simInvCtrl_to_simInv_empty
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extHook : CharonExtPinHook T GF sc} :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook ⊢@{IProp GF}
      ⌜CharonLocalDomInv Ω fr⌝ ∗
      CharonSimInv sc ci TermPost .empty fr Ω env_exec extHook := by
  unfold CharonSimInvCtrl CharonSimInv CharonExtPinInv.empty
  iintro ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
  isplitr; · ipureintro; exact hdom
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hcsi]; · iexact Hcsi
  isplitl [Hpool]; · iexact Hpool
  itrivial

private theorem ssb_simInv_to_simInvCtrl
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extHook : CharonExtPinHook T GF sc}
    (hdom : CharonLocalDomInv Ω fr) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ⊢@{IProp GF}
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook := by
  unfold CharonSimInv CharonSimInvCtrl
  iintro ⟨%hNoUb, Hcsi, Hpool, _⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr; · ipureintro; exact hdom
  iframe Hcsi Hpool

/-- Lift `ReorgWithEnvSoundHyp` (`.empty`) directly to `ControlLeafHyps.reorg_sound` (`CharonSimInvCtrl`). -/
theorem StmtSoundBasicHyp.reorg_sound_ctrl
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hyp : StmtSoundBasicHyp sc ctx ci TermPost .empty extHook rvalWf)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Φ : SymExecEnv sc.ctx → IProp GF)
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extHook) := by
  iintro Hctrl Hwp
  icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  ihave Hupd := hyp.hypReorg.reorg_sound fr Ω Ω' env_exec xf hreorg Φ $$ Hsim Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
  iintro ⟨%env', Hφ, Hsim'⟩
  have hdom' := hdom.of_sameKeys (ssb_reorgWithEnv_localKeys_eq hreorg)
  ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
  iexists env'; iframe Hφ Hctrl'

/-- Lift `StateRelWithEnvSoundHyp` (`.empty`) directly to `ControlLeafHyps.stateRel_sound` (`CharonSimInvCtrl`). -/
theorem StmtSoundBasicHyp.stateRel_sound_ctrl
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    (hyp : StmtSoundBasicHyp sc ctx ci TermPost .empty extHook rvalWf)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Φ : SymExecEnv sc.ctx → IProp GF)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extHook) := by
  iintro Hctrl Hwp
  icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  ihave Hupd := hyp.hypRel.stateRel_sound fr Ω Ω' env_exec xf hrel Φ $$ Hsim Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
  iintro ⟨%env', Hφ, Hsim'⟩
  have hdom' := hdom.of_sameKeys (ssb_stateRelWithEnv_localKeys_eq hrel)
  ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
  iexists env'; iframe Hφ Hctrl'

/-- Direct `M59 → M60` basic-statement leaf dispatcher (`[P1-B37-SSB-2]`) matching
    `ControlLeafHyps.basic_stmt_sound` and `BodySoundLinkBundle.basic_stmt_sound` verbatim:
    strips `▷ LUpd1` across all 5 stepping basic statements (`assign`, `setDiscriminant`,
    `storageLiveExtra`, `storageDead`, `placeMention`) as well as `reorgPre`, `stateRelPre`,
    and `postWeaken`, while preserving `CharonLocalDomInv Ω' fr'` into `charonCtrlAstPost`. -/
theorem stmtSound_basic_ctrl
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    {rvalWf : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Prop}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hyp : StmtSoundBasicHyp sc ctx ci TermPost .empty extHook rvalWf)
    (hstmtToRval : ∀ dest rv,
      (isLoweredBoxTy krate.erase dest.ty.erase = false ∨
        ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) →
      stmtWf (.Assign dest rv) →
      rvalWf rv dest.ty)
    (hstmtToPlaceWf :
      (∀ dest rv, stmtWf (.Assign dest rv) → fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true) ∧
      (∀ dest vid, stmtWf (.SetDiscriminant dest vid) → fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true) ∧
      (∀ pl, stmtWf (.PlaceMention pl) → fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true))
    {dropOracle : DropSpecOracle Eff krate sc.ctx}
    {callOracle : CallSpecOracle Eff krate sc.ctx}
    {Ω : SymState} {s : MiniRust.LLBC.Reg.Statement} {post : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (fr : StackFrame (BasicMem T))
    (rest : List MiniRust.LLBC.Statement)
    (st : AstState T ctx ci (s.erase :: rest)) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hbasic : isBasicCharonStmt ctx.sb.argCount s)
    (hstmtWf : stmtWf s)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hsym : SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
      Ω (.stmt s) post it_s) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
        (∀ th' (st_rest : AstState T ctx ci rest),
          ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
          (charonCtrlAstPost sc ctx ci TermPost post Φ_s extHook).normal th' -∗
          LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
    LAstWP ctx ci TermPost ci.entryMask (s.erase :: rest) laPost st := by
  generalize ht_eq : SymEvalTarget.stmt s = tgt at hsym
  induction hsym generalizing s fr st laPost Φ_s with
  | assign hs₀ hrv hexpr hb hr hbx hns hrd hnl hty heq hw hp hrel =>
    injection ht_eq with hs_eq; subst hs_eq
    iintro Hlu
    iapply (stmtSound_assign_hdr hyp.hwf hyp.hstab hyp.hypRel hyp.hypRval hyp.hypOps
      hs₀ hrv (fun hnotBox => hstmtToRval _ _ hnotBox hstmtWf) hexpr hb hr hbx hns hrd hnl hty heq hw
      (hstmtToPlaceWf.1 _ _ hstmtWf) hrel fr st hth laPost Φ_s)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %fr' %st' %env₃ %⟨hth', hsame⟩ Hsim' Hφ
    have ⟨hfn', hsort'⟩ := ssb_astState_frame_props st' fr' hth'
    have hdom' := ssb_localDom_of_sameRuntime_and_keys hth hth' hsame hdom fun x =>
      (ssb_stateRelWithEnv_localKeys_eq hrel x).trans <|
      (ssb_symHole_write?_localKeys_eq hw x).trans <|
      (ssb_evalPlaceExprRange_localKeys_eq hexpr x).trans
      (ssb_evalRvalRange_localKeys_eq hrv x)
    ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hctrl']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₃
      isplitr; · ipureintro; exact ⟨hp, hth', hfn', hsort'⟩
      iframe Hctrl' Hφ
  | setDiscriminant hexpr hb hr hbx hns hrd hnl hdt _ htd hen hvd hfl hw hp hrel =>
    injection ht_eq with hs_eq; subst hs_eq
    iintro Hlu
    iapply (stmtSound_setDiscriminant_hdr hyp.hypRel hyp.hypOps
      hexpr hb hr hbx hns hrd hnl hdt htd hen hvd hfl hw (hstmtToPlaceWf.2.1 _ _ hstmtWf) hrel fr st hth laPost Φ_s)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %fr' %st' %env₂ %⟨hth', hsame⟩ Hsim' Hφ
    have ⟨hfn', hsort'⟩ := ssb_astState_frame_props st' fr' hth'
    have hdom' := ssb_localDom_of_sameRuntime_and_keys hth hth' hsame hdom fun x =>
      (ssb_stateRelWithEnv_localKeys_eq hrel x).trans <|
      (ssb_symHole_write?_localKeys_eq hw x).trans
      (ssb_evalPlaceExpr_localKeys_eq hexpr x)
    ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hctrl']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₂
      isplitr; · ipureintro; exact ⟨hp, hth', hfn', hsort'⟩
      iframe Hctrl' Hφ
  | storageLiveExtra hgt hdead hp hrel =>
    injection ht_eq with hs_eq; subst hs_eq
    have hgt_sc : _ > sc.argCount := hyp.hypOps.hargCount ▸ hgt
    iintro Hlu
    iapply (stmtSound_storageLiveExtra_hdr hyp.hypRel hyp.hypOps hgt_sc hdead hrel fr st hth laPost Φ_s)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %fr' %st' %env₁ %⟨hth', hne_loc⟩ Hsim' Hφ
    have ⟨hfn', hsort'⟩ := ssb_astState_frame_props st' fr' hth'
    have hdom' := ssb_localDom_of_storageLive hdom (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_sc)
      hdead hne_loc (ssb_stateRelWithEnv_localKeys_eq hrel)
    ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hctrl']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₁
      isplitr; · ipureintro; exact ⟨hp, hth', hfn', hsort'⟩
      iframe Hctrl' Hφ
  | storageDead hgt hbox hty hdead hp hrel =>
    injection ht_eq with hs_eq; subst hs_eq
    have hgt_sc : _ > sc.argCount := hyp.hypOps.hargCount ▸ hgt
    iintro Hlu
    iapply (stmtSound_storageDead_hdr hyp.hypRel hyp.hypOps hgt_sc hbox hty hdead hrel fr st hth laPost Φ_s)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %fr' %st' %env₁ %⟨hth', hsub_loc, hne_loc⟩ Hsim' Hφ
    have ⟨hfn', hsort'⟩ := ssb_astState_frame_props st' fr' hth'
    have hdom' := ssb_localDom_of_storageDead hdom (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_sc)
      hty hsub_loc hne_loc fun x =>
      (ssb_stateRelWithEnv_localKeys_eq hrel x).trans (ssb_storageDead_localKeys_eq hdead x)
    ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hctrl']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₁
      isplitr; · ipureintro; exact ⟨hp, hth', hfn', hsort'⟩
      iframe Hctrl' Hφ
  | placeMention hexpr hbounds hp =>
    injection ht_eq with hs_eq; subst hs_eq
    iintro Hlu
    iapply (stmtSound_placeMention_hdr hyp.hwf hyp.hstab hexpr hbounds (hstmtToPlaceWf.2.2 _ hstmtWf) fr st hth laPost Φ_s)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    icases ssb_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %fr' %st' %env₁ %⟨hth', hsame⟩ Hsim' Hφ
    have ⟨hfn', hsort'⟩ := ssb_astState_frame_props st' fr' hth'
    have hdom' := ssb_localDom_of_sameRuntime_and_keys hth hth' hsame hdom
      (ssb_evalPlaceExpr_localKeys_eq hexpr)
    ihave Hctrl' := ssb_simInv_to_simInvCtrl hdom' $$ Hsim'
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hctrl']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₁
      isplitr; · ipureintro; exact ⟨hp, hth', hfn', hsort'⟩
      iframe Hctrl' Hφ
  | storageLiveParam hle _ _ | storageDeadParam hle _ =>
    injection ht_eq with hs_eq; subst hs_eq
    exact False.elim (Nat.not_le_of_gt hbasic hle)
  | reorgPre hreorg _ _ ih =>
    subst ht_eq
    iintro Hlu
    iapply (ih fr st laPost Φ_s hbasic hstmtWf hth rfl)
    inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := hyp.reorg_sound_ctrl fr env_exec _ hreorg $$ Hsim Hwp_b
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hupd
    iintro ⟨%env', Hwp', Hsim'⟩
    iexists env'; iframe Hsim' Hwp' Hk
  | stateRelPre hrel _ _ ih =>
    subst ht_eq
    iintro Hlu
    iapply (ih fr st laPost Φ_s hbasic hstmtWf hth rfl)
    inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := hyp.stateRel_sound_ctrl fr env_exec _ hrel $$ Hsim Hwp_b
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hupd
    iintro ⟨%env', Hwp', Hsim'⟩
    iexists env'; iframe Hsim' Hwp' Hk
  | @postWeaken _ _ post₁ post₂ xf it _ hweak _ ih =>
    subst ht_eq
    let Φ_inner : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun ex =>
      match ex with
      | .normal env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .cont_normal env'; pure (.normal e'')) Φ_s
      | .brk d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.brk d) env'; pure (.brk d e'')) Φ_s
      | .contLoop d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.cont_loop d) env'; pure (.contLoop d e'')) Φ_s
      | .ret env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .ret env'; pure (.ret e'')) Φ_s
    iintro Hlu
    iapply (ih fr st laPost Φ_inner hbasic hstmtWf hth rfl)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]
    · iapply (wpWith_bind_inv (it env_exec) _ Φ_s); iexact Hwp
    · iintro %th' %st_rest %hsame Hnorm₁
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hnorm₁]
      · iapply ((charonCtrlAstPost_weaken sc ctx ci TermPost
          (fun fr' env' Φ' hr => hyp.stateRel_sound_ctrl fr' env' Φ' hr) hweak Φ_s).1 th')
        iexact Hnorm₁
      · iintro Hnorm₂
        iapply Hk $$ %th' %st_rest [] Hnorm₂
        ipureintro; exact hsame
  | dropConditionalBot .. | dropActive .. | «assert» .. | call .. | panicStmt ..
  | switchConcreteBool .. | switchSymBool .. | switchInt .. | switchEnumConcrete ..
  | switchEnumSym .. | loop .. | «break» .. | «continue» .. | «return» ..
  | unwindTerminate .. | unwindResume .. | undefinedBehavior .. | nop .. | unsupported .. =>
    injection ht_eq with hs_eq; subst hs_eq
    exact False.elim hbasic
  | intArmsNil .. | intArmsCons .. | enumArmsNil .. | enumArmsCons ..
  | nil .. | cons .. | consDiverge .. | shallowBoxDrop .. =>
    cases ht_eq

abbrev StmtSoundBasicHyp.basic_stmt_sound := @stmtSound_basic_ctrl

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} :=
  (@stmtSound_storageLiveExtra_hdr T _ GF hlc _ _ _ _ _ _ Eff pc _ krate fd,
   @stmtSound_storageDead_hdr T _ GF hlc _ _ _ _ _ _ Eff pc _ krate fd,
   @stmtSound_placeMention_hdr T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_setDiscriminant_hdr T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_assign_hdr T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_basic_ctrl T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_placeMention T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_setDiscriminant T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_assign T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_assert T _ GF hlc _ _ _ _ _ _ Eff pc krate fd,
   @stmtSound_unsupported T _ GF hlc _ _ _ _ _ _ Eff pc _ krate fd,
   @stmtSound_return T _ GF hlc _ _ _ _ _ _ Eff pc _ krate fd)

end DispatchBundle

end Aeneas.IrisWP
