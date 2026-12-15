/-
  Wave-3C `M61`: `Drop` & Shallow `Box::drop` Statement Soundness
  (`Proofs.Aeneas.IrisWP.StmtSoundDrop`).

  Handles all 3 drop forms in `SemanticsITreeStmts.SymEval`:
  1. `SymEval.dropConditionalBot` → `AstWPCall.last_drop_conditional` + `evalPlace_mention_sound`.
  2. `SymEval.dropActive` (for both `kind = .Conditional` and `kind = .Precise`):
     - `kind = .Conditional` (`isNoopDestructFnPtr fnPtr = true`) → `last_drop_conditional` +
       `dropPlace_conditional_deinit` + trailing `StateRelWithEnv`.
     - `kind = .Precise`:
       * `NoopDestruct` (`dropCalleeNeedsDropTotal? = .ok false`) → `last_drop_precise` left branch,
         place write to `.bot ty`, and trailing `StateRelWithEnv`.
       * Standard drop glue (`dropCalleeNeedsDropTotal? = .ok true`) → `last_drop_precise` right branch
         via `dropGlueContFnSpec` + `CrateFnSpecsCharon.lookup_dropGlue` (`dropGlueFnSpec`),
         `Thread.ExtendsLocals` frame transport, `H.ownHiPlace` + `PlaceInboundsFor` +
         `NaPool γt (↑unsyncN)` + `wpWith (H.dropItree a)`, place deinitialization to `.bot ty`,
         and trailing `StateRelWithEnv`.
  3. `SymEval.shallowBoxDrop` (`Assign tmp (&mut b) :: Call(Box::drop, [Move tmp], dest) :: rest`) →
     `CalleeSpecsSound.shallowBoxDropSound` + `CrateFnSpecsCharon.lookup_shallowBoxDrop`
     (`shallowBoxDropFnSpec`) + `shallowBoxDrop_exec`.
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

/-! ## Section 1: Shared Simulation Invariant, 4-Conjunct `CharonSimInv` Bridge, & Sub-Contracts -/

section DropSharedInterfaces

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Wave-3B/3C simulation invariant bundling `CharonStateInterp` with the unsynchronized
    non-atomic invariant pool slice `NaPool ci.γt (↑unsyncN)`. -/
noncomputable def CharonSimInvDrop
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : IProp GF :=
  iprop(CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗ NaPool ci.γt (↑unsyncN))

/-- Direct 4-conjunct bridge connecting `StmtSoundBasic.CharonSimInv`
    (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝ ∗ CharonStateInterp ∗ NaPool ∗ pinInv`)
    with `CharonSimInvDrop` + framed `pinInv`. -/
theorem charonSimInvDrop_bridge_4conj
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
      NaPool ci.γt (↑unsyncN) ∗
      pinInv) ⊣⊢@{IProp GF}
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInvDrop sc ci fr Ω env_exec ∗
      pinInv) := by
  unfold CharonSimInvDrop
  isplit
  · iintro ⟨%hNoUb, Hcsi, Hpool, Hpin⟩
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hcsi Hpool]; · iframe Hcsi Hpool
    iexact Hpin
  · iintro ⟨%hNoUb, ⟨Hcsi, Hpool⟩, Hpin⟩
    isplitr; · ipureintro; exact hNoUb
    iframe Hcsi Hpool Hpin

/-- Transport `CharonSimInvDrop` across `Thread.SameRuntime` (which preserves `fr.locals`). -/
theorem charonSimInvDrop_sameRuntime
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {fr : StackFrame (BasicMem T)} {th' : Thread (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      th') :
    CharonSimInvDrop sc ci fr Ω env_exec ⊢@{IProp GF}
      ∃ fr' : StackFrame (BasicMem T),
        ⌜th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                 state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInvDrop sc ci fr' Ω env_exec := by
  rcases hsame with ⟨callers', fr₁, fr', up', h1, h2, hfunc, hloc, _, _⟩
  injection h1 with hstk1 _ hu1
  have happ : callers' = ci.callers ++ [ci.caller_fr] ∧ [fr₁] = [fr] :=
    List.append_inj' hstk1.symm rfl
  rcases happ with ⟨hcall_eq, hfr⟩
  subst hcall_eq
  injection hfr with hfr_eq
  cases hfr_eq
  subst hu1
  unfold CharonSimInvDrop
  iintro ⟨Hcsi, Hpool⟩
  iexists fr'
  isplitr; · ipureintro; exact h2
  isplitl [Hcsi]
  · iapply (CharonStateInterp_frame sc ci.γt ci.γf (fr := fr) (fr' := fr') Ω env_exec
      (fun _ => by unfold FramePreservesLocal; rw [hfunc, hloc]; exact ⟨rfl, rfl⟩))
    iexact Hcsi
  · iexact Hpool

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem drop_wpWith_pure_fupd
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {R : Type} (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (pure r) Φ ⊢@{IProp GF} |={⊤}=> Φ r := by
  rw [wpWith_pure]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Strict-UB elimination under `hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝`. -/
theorem drop_wpWith_ub_elim_noUb
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Φ ⊢@{IProp GF} |={⊤}=> ⌜False⌝ := by
  rw [wpWith_ub]
  iintro >Hub
  ihave %hf := hNoUb msg $$ Hub
  exact False.elim hf

/-- CPS existential wrapper around `dropGlueFnSpec` allowing `(p, a, Ψ_d)` to be chosen after
    `LPlaceWP` and `it_pl` evaluate inside `last_drop_precise`, while fixing a single `LFnSpec GF`
    at `last_drop_precise` entrance. -/
noncomputable def dropGlueContFnSpec (pc : ProgCtx T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind)
    (Q_post : LLBCThreadId → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ (p : MrPlace) (a : H.HiTy) (Ψ_d : Unit → IProp GF),
    (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ_d).Pre γt args ∗
    (H.deinitPlace p -∗ NaPool γt (↑unsyncN) -∗ Ψ_d () -∗ Q_post γt))
  Post γt rv := iprop(⌜rv = .Tuple []⌝ ∗ Q_post γt)

/-- Lift universally quantified `lfn_spec` over `dropGlueFnSpec` (`CrateFnSpecsCharon.lookup_dropGlue`)
    into `lfn_spec` for `dropGlueContFnSpec`. -/
theorem dropGlueContFnSpec_lfn_spec (pc : ProgCtx T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H : HiTyRel T GF Eff pc) (mk : PointerMetaKind)
    (Q_post : LLBCThreadId → IProp GF) (mfn : Function) :
    (∀ (p : MrPlace) (a : H.HiTy) (Ψ_d : Unit → IProp GF),
      lfn_spec pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost H mk p a Ψ_d)) ⊢@{IProp GF}
    lfn_spec pc TermPost mfn (dropGlueContFnSpec pc MSpecs TermPost H mk Q_post) := by
  unfold lfn_spec lfn_wp live_fn_wp dropGlueContFnSpec
  iintro #Hall
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%p, %a, %Ψ_d, Hpre_d, Hwand_Q⟩, Hpool_F⟩
    Hret Hargs Hdst Hcont
  iapply Hall $$ %p %a %Ψ_d %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre_d Hpool_F] Hret Hargs Hdst [Hwand_Q Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre_d]; · iexact Hpre_d
    iexact Hpool_F
  · dsimp only [dropGlueFnSpec]
    iintro %rv %cth %hjmp ⟨⟨%hrv, Hdeinit, Hpool_u, Hψ_d⟩, Hpool_F'⟩ Hpts
    ihave HQ := Hwand_Q $$ Hdeinit Hpool_u Hψ_d
    iapply Hcont $$ [] [HQ Hpool_F'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool_F']
      · isplitr; · ipureintro; exact hrv
        iexact HQ
      · iexact Hpool_F'

/-- Decoupled `StateRelWithEnv` soundness contract (`LUpd1`-wrapped so local/anon hole focus
    absorbs directly via `last_lupd`). -/
def DropStateRelSoundHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) : Prop :=
  ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Φ : SymExecEnv sc.ctx → IProp GF),
    StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
    CharonSimInvDrop sc ci fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env', Φ env' ∗ CharonSimInvDrop sc ci fr Ω' env')

/-- Decoupled `EvalPlaceExpr` + hole read/deinit contract for `M61` (subset of `M57`/`M58`). -/
structure DropPlaceOpsHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) : Type 2 where
  evalPlace_mention_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Place) (sp : SymPlace)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace →
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace →
        ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvDrop sc ci fr Ω₁ env₁ -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  dropPlace_conditional_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
        noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
        h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true →
        v.isBot = false → placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace →
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace →
        ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvDrop sc ci fr Ω₂ env₁ -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  dropPlace_noop_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
        (fnPtr : MiniRust.LLBC.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
        noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
        h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true →
        v.isBot = false → placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace →
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace →
        ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvDrop sc ci fr Ω₂ env₁ -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  dropPlace_glue_focus :
    ∀ (fr : StackFrame (BasicMem T)) (th th1 : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      Thread.ExtendsLocals th th1 →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy) (pt : PolyTyId) (mk : PointerMetaKind)
        (fnPtr : MiniRust.LLBC.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (argPlace : PlaceExpr)
        (H : HiTyRel T GF Eff pc),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
        noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
        h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true →
        v.isBot = false → placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
        v.srHasNoBot = true →
        valMatchesErasedTy krate sc.opaqueAdts v ty = true →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPlace →
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty pt →
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace →
        resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk →
        ∀ (hresH : sc.env.resolve? ty = some H)
          (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁ p_mr ty_mr,
            Ψ env₁ -∗
            (∃ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy) (v_llbc : LLBCVal),
              ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_l1 ∧
                sc.bridge.rel ty H hresH a_l1 a_hi ∧
                PlaceMetaOkFor mk p_mr ∧
                p_mr.aligned = true ∧
                p_mr.ptr.thin_pointer.addr ≠ 0 ∧
                SpecInt.inBounds p_mr.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                validRawPtrMeta pc.env mk p_mr.ptr.metadata⌝ ∗
              H.ownHiPlace ci.γt p_mr a_hi v_llbc ∗
              PlaceInboundsFor H p_mr ∗
              NaPool ci.γt (↑unsyncN) ∗
              (H.deinitPlace p_mr -∗ NaPool ci.γt (↑unsyncN) -∗
                LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (CharonSimInvDrop sc ci fr Ω₂ env₁))) -∗
            Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th1 argPlace Φ

  shallowBoxDrop_exec :
    ∀ (fr : StackFrame (BasicMem T))
      (Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState)
      (env_exec : SymExecEnv sc.ctx)
      (tmpPl bPl destPl : MiniRust.LLBC.Place) (c : MiniRust.LLBC.Call) (uw : MiniRust.LLBC.Block)
      (rest : List MiniRust.LLBC.Statement) (post : LAstPost T GF)
      (st : AstState T ctx ci (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest))
      (sp_b sp_dest : SymPlace) (tmpLoc : LocalId)
      (it_b it_tmp it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (h_b h_tmp h_dest : SymHole) (innerTy : SymTy) (v_tmp_old v_dest_old : SymVal)
      (Φ : SymExecEnv sc.ctx → IProp GF),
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
      (□ ∀ (boxPointee : PointeeInfo) (boxTy innerMrTy : _root_.MiniRust.Ty) (p_b : MrPlace),
        ∃ (fnName : FnName) (mfn_sh : Function),
          ⌜pc.env.prog.functions.get fnName = some mfn_sh⌝ ∗
          lfn_spec pc TermPost mfn_sh (shallowBoxDropFnSpec pc boxPointee boxTy innerMrTy p_b)) -∗
      CharonSimInvDrop sc ci fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ -∗
      (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
        ⌜Thread.SameRuntime st.th st'.th ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                     state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        Φ env₃ -∗
        CharonSimInvDrop sc ci fr' Ω₃ env₃ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest) post st

end DropSharedInterfaces

/-! ## Section 2: `StmtSoundDrop` Proofs (`dropConditionalBot`, `dropActive`, `shallowBoxDrop`) -/

section StmtSoundDropProofs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- **1. `SymEval.dropConditionalBot` Soundness**: executes `last_drop_conditional` (`.PlaceMention`)
    via `evalPlace_mention_sound` while preserving `Ω₁` and `CharonSimInvDrop` cleanly. -/
theorem stmtSound_dropConditionalBot
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
    {uw : MiniRust.LLBC.Block} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_pl : SymHole} {ty : SymTy} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Drop pl fnPtr .Conditional uw :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (_hres : ResolvePlace Ω₁ sp h_pl)
    (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (_hbot : h_pl.read? Ω₁ = some (.bot ty))
    (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInvDrop sc ci fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Φ -∗
    (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                   state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Φ (.normal env₁) -∗
      CharonSimInvDrop sc ci fr' Ω₁ env₁ -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl fnPtr .Conditional uw :: rest) post st := by
  iintro Hsim Hwp Hk
  ihave Hwp_sp := wpWith_bind_inv (it_pl env_exec) (fun env₁ => pure (.normal env₁)) Φ $$ Hwp
  iapply (last_drop_conditional (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
    iprop(CharonSimInvDrop sc ci fr Ω env_exec ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec)
        (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (.normal env₁)) Φ) ∗
      (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
        ⌜Thread.SameRuntime st.th st'.th ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                     state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        Φ (.normal env₁) -∗
        CharonSimInvDrop sc ci fr' Ω₁ env₁ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')))
  · iintro ⟨Hsim', Hwp', Hk'⟩ %mPlace %mmPlace %⟨hpl, hpi⟩
    iapply (dropOps.evalPlace_mention_sound fr st.th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbounds hpl hpi) $$ Hsim' Hwp'
    iintro %env₁ Hpure Hsim1 %p_mr %ty_mr
    iintro %st' %hsame
    iapply last_fupd
    ihave Hpure' := drop_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₁) Φ $$ Hpure
    imod Hpure'
    ihave ⟨%fr', %hth', Hsim1'⟩ := charonSimInvDrop_sameRuntime (hth ▸ hsame) $$ Hsim1
    imodintro
    iapply Hk' $$ %env₁ %fr' %st' [] Hpure' Hsim1'
    ipureintro; exact ⟨hsame, hth'⟩
  · inext; iframe Hsim Hwp_sp Hk

private theorem eq_rec_dropItree {krate : Crate} {fd : FunDecl}
    {c₁ c₂ : PolyTyCtx Eff krate fd} (hc : c₁ = c₂)
    (d : DropSpecOracle Eff krate c₁) (fnPtr : MiniRust.LLBC.FnPtr) (ty : SymTy)
    (a₂ : c₂.carrier ty) :
    (@Eq.rec (PolyTyCtx Eff krate fd) c₁ (fun c _ => DropSpecOracle Eff krate c) d c₂ hc).dropItree fnPtr ty a₂ =
      d.dropItree fnPtr ty (cast (by rw [hc]) a₂) := by
  subst hc; rfl

/-- **2. `SymEval.dropActive` Soundness** (for both `kind = .Conditional` and `kind = .Precise`):
    - `kind = .Conditional`: `last_drop_conditional` + `dropPlace_conditional_deinit` + `StateRelWithEnv`
    - `kind = .Precise`: dispatches via `last_drop_precise` between:
      * `dropCalleeNeedsDropTotal? = .ok false` (`NoopDestruct` / `HiPureDrop H`)
      * `dropCalleeNeedsDropTotal? = .ok true` (`dropGlueContFnSpec` + `CrateFnSpecsCharon.lookup_dropGlue`),
      followed by trailing `StateRelWithEnv` coarsening (`DropStateRelSoundHyp`). -/
theorem stmtSound_dropActive
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost)
    (relSound : DropStateRelSoundHyp sc ctx ci TermPost)
    (hsc_env : sc.env = hvalid.env)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
    {kind : DropKind} {uw : MiniRust.LLBC.Block} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_pl : SymHole} {v : SymVal} {ty : SymTy}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (hnotInShr : h_pl.insideLoanShr = false)
    (hread : h_pl.read? Ω₁ = some v)
    (hnoLB : v.hasNoLoansOrBorrows = true)
    (hnotBot : v.isBot = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
    (hnonNoop :
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      v.srHasNoBot = true ∧ valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel)
    (hval : ∀ env (a : sc.ctx.carrier ty),
      valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    (hcond_noop : kind = .Conditional →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true)
    (hneed_align : ∀ callee resolvedCallee,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true)
    (hglue_align :
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ∃ (H : HiTyRel T GF Eff pc), sc.env.resolve? ty = some H ∧ ∃ (mk₀ : PointerMetaKind),
        ∀ callee resolvedCallee pt fnName callee_fn mk,
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
          resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
          dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
          TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty pt →
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
          pc.env.prog.functions.get fnName = some callee_fn →
          resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk →
          mk = mk₀ ∧
          hcallees.dropCalleeResolvesTo fnPtr ty fnName mk₀ ∧
          Function.Wf T callee_fn pc.env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          callee_fn.calling_convention = .Rust ∧
          callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
          (∃ loc, callee_fn.args = [loc] ∧
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility (.Ptr (.Raw mk₀)) aty = .ret true ∧
              (.Ptr (.Raw mk₀) : _root_.MiniRust.Ty).Wf T pc.env.prog))
    (hneeds_contra :
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true →
      ∀ callee resolvedCallee,
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee ≠ .ok true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Drop pl fnPtr kind uw :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    let dOracle : DropSpecOracle Eff krate sc.ctx :=
      @Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c _ => DropSpecOracle Eff krate c)
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm
    CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    CharonSimInvDrop sc ci fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let env₁ ← it_pl env_exec
        if dOracle.isNoopDrop fnPtr ty then do
          let env₂ ← xf_rel env₁
          pure (.normal env₂)
        else
          match valOf env₁ with
          | none => Aeneas.ITree.ub "missing sym drop val"
          | some a => do
            dOracle.dropItree fnPtr ty a
            let env₂ ← xf_rel env₁
            pure (.normal env₂)) Φ -∗
    (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                   state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Φ (.normal env₂) -∗
      CharonSimInvDrop sc ci fr' Ω₃ env₂ -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl fnPtr kind uw :: rest) post st := by
  intro dOracle
  have hd_noop_eq : dOracle.isNoopDrop fnPtr ty =
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty := by
    have h_eq : hvalid.stdCtx = sc.ctx := (hsc_ctx.trans hcallees.hstd).symm
    rcases sc with ⟨_, _, _, _, sc_ctx, _, _, _, _, _, _, _, _⟩
    dsimp only at h_eq hsc_ctx dOracle
    subst h_eq
    rfl
  cases kind with
  | Conditional =>
    have hnoop : dOracle.isNoopDrop fnPtr ty = true := hd_noop_eq.trans (hcond_noop rfl)
    simp only [hnoop, ↓reduceIte]
    iintro #Hcrate Hsim Hwp Hk
    ihave Hwp1 := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp
    iapply (last_drop_conditional (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
      iprop(CharonSimInvDrop sc ci fr Ω env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec)
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ) ∗
        (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₂) -∗
          CharonSimInvDrop sc ci fr' Ω₃ env₂ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')))
    · iintro ⟨Hsim', Hwp', Hk'⟩ %mPlace %mmPlace %⟨hpl, hpi⟩
      iapply (dropOps.dropPlace_conditional_deinit fr st.th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
        it_pl mPlace mmPlace hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hwrite hpl hpi)
        $$ Hsim' Hwp'
      iintro %env₁ Hpost1 Hsim2 %_ %_ %st' %hsame
      ihave Hwp_rel := wpWith_bind_inv (xf_rel env₁) (fun env₂ => pure (.normal env₂)) Φ $$ Hpost1
      ihave Hupd_rel := relSound fr env₁ _ hrel $$ Hsim2 Hwp_rel
      iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_rel
      iintro ⟨%env₂, Hpure2, Hsim3⟩
      iapply last_fupd
      ihave Hpure2' := drop_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₂) Φ $$ Hpure2
      imod Hpure2'
      ihave ⟨%fr', %hth', Hsim3'⟩ := charonSimInvDrop_sameRuntime (hth ▸ hsame) $$ Hsim3
      imodintro
      iapply Hk' $$ %env₂ %fr' %st' [] Hpure2' Hsim3'
      ipureintro; exact ⟨hsame, hth'⟩
    · inext; iframe Hsim Hwp1 Hk
  | Precise =>
    by_cases hnoop_raw :
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true
    · have hnoop : dOracle.isNoopDrop fnPtr ty = true := hd_noop_eq.trans hnoop_raw
      simp only [hnoop, ↓reduceIte]
      iintro #Hcrate Hsim Hwp Hk
      let dummySpec : LFnSpec GF := { Pre := fun _ _ => iprop(False), Post := fun _ _ => iprop(False) }
      iapply (last_drop_precise (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
        hfn_dom dummySpec
        iprop(CharonSimInvDrop sc ci fr Ω env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ ∗
          (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Φ (.normal env₂) -∗
            CharonSimInvDrop sc ci fr' Ω₃ env₂ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st')))
      rotate_left 1
      · inext; iframe Hsim Hwp Hk
      · iintro ⟨Hsim', Hwp', Hk'⟩
        isplit
        · iintro %mPlace %callee %mmPlace %⟨hpl, hfn, ⟨resolvedCallee, hresC, hnoopC⟩, hpi⟩
          ihave Hwp1 := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp'
          iapply (dropOps.dropPlace_noop_deinit fr st.th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
            it_pl mPlace mmPlace fnPtr callee resolvedCallee hexpr hbounds hres hbox hnotInShr
            hread hnoLB hnotBot hty hwrite hpl hfn hresC hnoopC hpi) $$ Hsim' Hwp1
          iintro %env₁ Hpost1 Hsim2 %_ %_ %st' %hsame
          ihave Hwp_rel := wpWith_bind_inv (xf_rel env₁) (fun env₂ => pure (.normal env₂)) Φ $$ Hpost1
          ihave Hupd_rel := relSound fr env₁ _ hrel $$ Hsim2 Hwp_rel
          iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_rel
          iintro ⟨%env₂, Hpure2, Hsim3⟩
          iapply last_fupd
          ihave Hpure2' := drop_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₂) Φ $$ Hpure2
          imod Hpure2'
          ihave ⟨%fr', %hth', Hsim3'⟩ := charonSimInvDrop_sameRuntime (hth ▸ hsame) $$ Hsim3
          imodintro
          iapply Hk' $$ %env₂ %fr' %st' [] Hpure2' Hsim3'
          ipureintro; exact ⟨hsame, hth'⟩
        · iintro %_ %callee %_ %_ %_ %_ %_ %⟨_, _, hfn, ⟨resolvedCallee, hresC, hneedsC⟩, _⟩
          exact False.elim (hneeds_contra hnoop_raw callee resolvedCallee hfn hresC hneedsC)
    · have hnotNoop_raw :
          (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false :=
        Bool.eq_false_iff.mpr hnoop_raw
      have hnotNoop : dOracle.isNoopDrop fnPtr ty = false := hd_noop_eq.trans hnotNoop_raw
      have ⟨hsrNoBot, hmatchTy⟩ := hnonNoop hnotNoop_raw
      obtain ⟨H, hresH, mk₀, hglue_info⟩ := hglue_align hnotNoop_raw
      have hresH_v : hvalid.env.resolve? ty = some H := hsc_env ▸ hresH
      simp only [hnotNoop, Bool.false_eq_true, ↓reduceIte]
      iintro #Hcrate Hsim Hwp Hk
      let Q_post : LLBCThreadId → IProp GF := fun _ =>
        iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')
      let glueSpec : LFnSpec GF := dropGlueContFnSpec pc sc.MSpecs TermPost H mk₀ Q_post
      iapply (last_drop_precise (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
        hfn_dom glueSpec
        iprop(CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv ∗
          CharonSimInvDrop sc ci fr Ω env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₁ ← it_pl env_exec
              match valOf env₁ with
              | none => Aeneas.ITree.ub "missing sym drop val"
              | some a => do
                dOracle.dropItree fnPtr ty a
                let env₂ ← xf_rel env₁
                pure (.normal env₂)) Φ ∗
          (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Φ (.normal env₂) -∗
            CharonSimInvDrop sc ci fr' Ω₃ env₂ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st')))
      rotate_left 1
      · inext; iframe Hcrate Hsim Hwp Hk
      · iintro ⟨#Hcrate', Hsim', Hwp', Hk'⟩
        isplit
        · iintro %_ %callee %_ %⟨_, hfn, ⟨resolvedCallee, hresC, hnoopC⟩, _⟩
          have ht := hneed_align callee resolvedCallee hfn hresC hnoopC
          rw [hnotNoop_raw] at ht; cases ht
        · iintro %mPlace %callee %pt %fnName %callee_fn %argPlace %mk
            %⟨hpl, htyLow, hfn, ⟨resolvedCallee, hresC, hneedsC⟩, hcal, hfn_get, hpi, hmk⟩
          obtain ⟨hmk_eq, hresDrop, hwf_fn, hlvs_fn, hcc_fn, hret_fn, harg_fn⟩ :=
            hglue_info callee resolvedCallee pt fnName callee_fn mk hfn hresC hneedsC htyLow hcal hfn_get hmk
          cases hmk_eq
          have hds := hcallees.dropSound fnPtr ty H hresH_v
          simp only [hnotNoop_raw, Bool.false_eq_true, ↓reduceIte] at hds
          obtain ⟨e, he_mem, he_fn, he_H, he_mk, hmodel_eq⟩ :=
            hds fnName mk₀ callee_fn hresDrop hfn_get
          isplitr
          · iapply (dropGlueContFnSpec_lfn_spec pc sc.MSpecs TermPost H mk₀ Q_post callee_fn)
            iintro %p_d %a_d %Ψ_d
            rcases e with ⟨e_fn, e_H, e_mk⟩
            dsimp only at he_fn he_H he_mk
            subst he_fn he_H he_mk
            iapply (CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost sc.MSpecs krate fnEnv he_mem
              p_d a_d Ψ_d hfn_get) $$ Hcrate'
          · iintro %th1 %hext1
            ihave Hwp1 := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp'
            iapply (dropOps.dropPlace_glue_focus fr st.th th1 hth hext1 Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
              pt mk₀ fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbounds hres hbox
              hnotInShr hread hnoLB hnotBot hty hsrNoBot hmatchTy hwrite hpl htyLow hfn hresC hneedsC hpi hmk hresH)
              $$ Hsim' Hwp1
            iintro %env₁ %p_mr %_ Hpost1
              ⟨%a_l1, %a_hi, %v_llbc, %⟨heval, hrel_br, hmetaOk_p, hal_p, hnz_p, hinb_p, hmeta_p⟩,
               Hhi, #Hinb, Hpool, Hclose⟩
            have hval_eq : valOf env₁ = some a_l1 := (hval env₁ a_l1).mpr heval
            have hdrop_itree_eq : dOracle.dropItree fnPtr ty a_l1 = H.dropItree a_hi := by
              refine (eq_rec_dropItree ((hsc_ctx.trans hcallees.hstd).symm)
                (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
                  (layouts := hvalid.layouts) (dicts := hvalid.dicts)
                  (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
                  (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
                fnPtr ty a_l1).trans ?_
              rcases sc with ⟨_, _, sc_env, _, sc_ctx, sc_bridge, _, _, _, _, _, _, _⟩
              dsimp only at hsc_env hsc_ctx hsc_bridge a_l1 hrel_br hresH
              cases hsc_env; cases hsc_ctx; cases hsc_bridge
              exact hmodel_eq a_l1 a_hi hrel_br
            have hmatch_eq :
                (match valOf env₁ with
                 | none => (Aeneas.ITree.ub "missing sym drop val" :
                     _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
                 | some a => do
                   dOracle.dropItree fnPtr ty a
                   let env₂ ← xf_rel env₁
                   pure (SymExitVal.normal env₂)) =
                (do
                   H.dropItree a_hi
                   let env₂ ← xf_rel env₁
                   pure (SymExitVal.normal env₂)) := by
              rw [hval_eq]; dsimp only; rw [hdrop_itree_eq]
            ihave Hpost1' := (by rw [hmatch_eq] :
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                (match valOf env₁ with
                 | none => Aeneas.ITree.ub "missing sym drop val"
                 | some a => do
                   dOracle.dropItree fnPtr ty a
                   let env₂ ← xf_rel env₁
                   pure (.normal env₂)) Φ ⊢@{IProp GF}
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                (do
                  H.dropItree a_hi
                  let env₂ ← xf_rel env₁
                  pure (.normal env₂)) Φ) $$ Hpost1
            let Ψ_d : Unit → IProp GF := fun _ =>
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ
            ihave Hwp_drop := wpWith_bind_inv (H.dropItree a_hi)
              (fun _ => do let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ $$ Hpost1'
            isplitr
            · ipureintro; exact ⟨hinb_p, hmeta_p, hwf_fn, hlvs_fn, hcc_fn, hret_fn, harg_fn⟩
            isplitl [Hhi Hpool Hwp_drop Hclose Hk']
            · dsimp only [glueSpec, dropGlueContFnSpec]
              iexists p_mr, a_hi, Ψ_d
              isplitl [Hhi Hpool Hwp_drop]
              · unfold dropGlueFnSpec
                iexists v_llbc
                isplitr; · ipureintro; exact ⟨rfl, hmetaOk_p, hal_p, hnz_p⟩
                iframe Hhi Hinb Hpool Hwp_drop
              · iintro Hdeinit Hpool_d Hψ_d
                dsimp only [Q_post, Ψ_d]
                iintro %st' %hsame
                ihave Hupd_close := Hclose $$ Hdeinit Hpool_d
                iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_close
                iintro Hsim2
                ihave Hwp_rel := wpWith_bind_inv (xf_rel env₁) (fun env₂ => pure (.normal env₂)) Φ $$ Hψ_d
                ihave Hupd_rel := relSound fr env₁ _ hrel $$ Hsim2 Hwp_rel
                iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd_rel
                iintro ⟨%env₂, Hpure2, Hsim3⟩
                iapply last_fupd
                ihave Hpure2' := drop_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₂) Φ $$ Hpure2
                imod Hpure2'
                ihave ⟨%fr', %hth', Hsim3'⟩ := charonSimInvDrop_sameRuntime (hth ▸ hsame) $$ Hsim3
                imodintro
                iapply Hk' $$ %env₂ %fr' %st' [] Hpure2' Hsim3'
                ipureintro; exact ⟨hsame, hth'⟩
            · dsimp only [glueSpec, dropGlueContFnSpec]
              iintro %_ ⟨_, HQ⟩; iexact HQ

/-- **3. `SymEval.shallowBoxDrop` Soundness**: combines `CalleeSpecsSound.shallowBoxDropSound`,
    `CrateFnSpecsCharon.lookup_shallowBoxDrop`, and `DropPlaceOpsHyp.shallowBoxDrop_exec`. -/
theorem stmtSound_shallowBoxDrop
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Place} {c : MiniRust.LLBC.Call} {uw : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest))
    {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
    {it_b it_tmp it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hdropCall : isShallowBoxDropCall krate c.func = true)
    (hargs : c.args = [.Move tmpPl])
    (hb_expr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω bPl sp_b Ω_b it_b)
    (hb_bounds : PlaceBoundsOk Ω_b sp_b) (hb_res : ResolvePlace Ω_b sp_b h_b)
    (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true) (hb_notInShr : h_b.insideLoanShr = false)
    (hb_ty : placeSymTy? krate sc.ctx.aliasFuel bPl = some (.box innerTy))
    (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
    (htmp_expr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
    (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc))
    (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
    (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true)
    (htmp_notInShr : h_tmp.insideLoanShr = false)
    (htmp_ty : ∃ ρ, placeSymTy? krate sc.ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
    (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
    (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
    (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
    (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
    (hdest_expr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ destPl sp_dest Ω_destPre it_dest)
    (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest)
    (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest)
    (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true)
    (hdest_notInShr : h_dest.insideLoanShr = false)
    (hdest_ty : placeSymTy? krate sc.ctx.aliasFuel destPl = some .unit)
    (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
    (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
    (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
    (env_exec : SymExecEnv sc.ctx) (Φ : SymExecEnv sc.ctx → IProp GF) :
    CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    CharonSimInvDrop sc ci fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ -∗
    (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                   state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Φ env₃ -∗
      CharonSimInvDrop sc ci fr' Ω₃ env₃ -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest) post st := by
  iintro #Hcrate Hsim Hwp Hk
  iapply (dropOps.shallowBoxDrop_exec fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ env_exec
    tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest
    innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr
    hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
    hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read
    hdest_noLB hw_dest)
    $$ [] Hsim Hwp Hk
  · imodintro
    iintro %boxPointee %boxTy %innerMrTy %p_b
    obtain ⟨e_sh, mfn_sh, he_mem, hbp, hbt, hit, hfn_sh⟩ :=
      hcallees.shallowBoxDropSound boxPointee boxTy innerMrTy
    rcases e_sh with ⟨fn_sh, bp_sh, bt_sh, it_sh⟩
    dsimp only at hbp hbt hit hfn_sh
    subst hbp hbt hit
    iexists fn_sh, mfn_sh
    isplitr; · ipureintro; exact hfn_sh
    iapply (CrateFnSpecsCharon.lookup_shallowBoxDrop pc tbl TermPost sc.MSpecs krate fnEnv he_mem
      p_b hfn_sh) $$ Hcrate

/-- Exported Wave-3C drop-statement soundness bundle (`M61`), consumed by `M60` (`StmtSoundControl`). -/
structure StmtSoundDropHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (dropOracle : DropSpecOracle Eff krate sc.ctx) : Type 2 where
  dropConditionalBot_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
      {uw : MiniRust.LLBC.Block} {sp : SymPlace}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_pl : SymHole} {ty : SymTy} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ctx ci (.Drop pl fnPtr .Conditional uw :: rest)),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
      noAliasedBoxDerefPtr Ω₁ sp = true →
      h_pl.read? Ω₁ = some (.bot ty) →
      ∀ (env_exec : SymExecEnv sc.ctx) (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
        CharonSimInvDrop sc ci fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Φ -∗
        (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₁) -∗
          CharonSimInvDrop sc ci fr' Ω₁ env₁ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LAstWP ctx ci TermPost ci.entryMask (.Drop pl fnPtr .Conditional uw :: rest) post st
  dropActive_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
      {kind : DropKind} {uw : MiniRust.LLBC.Block} {sp : SymPlace}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_pl : SymHole} {v : SymVal} {ty : SymTy}
      {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
      {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ctx ci (.Drop pl fnPtr kind uw :: rest)),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
      noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
      h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true → v.isBot = false →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (dropOracle.isNoopDrop fnPtr ty = false →
        v.srHasNoBot = true ∧ valMatchesErasedTy krate sc.opaqueAdts v ty = true) →
      h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel →
      (∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a) →
      ∀ (env_exec : SymExecEnv sc.ctx) (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
        CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
        CharonSimInvDrop sc ci fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₁ ← it_pl env_exec
            if dropOracle.isNoopDrop fnPtr ty then do
              let env₂ ← xf_rel env₁
              pure (.normal env₂)
            else
              match valOf env₁ with
              | none => Aeneas.ITree.ub "missing sym drop val"
              | some a => do
                dropOracle.dropItree fnPtr ty a
                let env₂ ← xf_rel env₁
                pure (.normal env₂)) Φ -∗
        (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₂) -∗
          CharonSimInvDrop sc ci fr' Ω₃ env₂ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LAstWP ctx ci TermPost ci.entryMask (.Drop pl fnPtr kind uw :: rest) post st
  shallowBoxDrop_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Place} {c : MiniRust.LLBC.Call} {uw : MiniRust.LLBC.Block}
      {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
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
      ∀ (env_exec : SymExecEnv sc.ctx) (Φ : SymExecEnv sc.ctx → IProp GF),
        CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
        CharonSimInvDrop sc ci fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ -∗
        (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ env₃ -∗
          CharonSimInvDrop sc ci fr' Ω₃ env₃ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LAstWP ctx ci TermPost ci.entryMask
          (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest) post st

end StmtSoundDropProofs

end Aeneas.IrisWP
