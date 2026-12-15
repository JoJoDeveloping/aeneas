/-
  Wave-3C `M61` (Phase-2 Stage): `Drop` & Shallow `Box::drop` Statement Soundness
  (`Proofs.Aeneas.IrisWP.StmtSoundDrop`).

  Phase-2 adversarial review & cross-module syncs:
  1. `[P1-1]` (`66423a45` / `af96a00c`): Aligns `stmtSound_dropActive(_hdr)` and
     `DropLoweringAlignHyp` with the 2-branch `CalleeSpecsSound.dropSound`:
     - `dropNoopResolvesTo` for `dropCalleeNeedsDropTotal? = .ok false` (handling both
       `isNoopDrop = true` via `dropPlace_noop_deinit` and polymorphic `fn g<T>(x: T) {}` at
       `T = u32` where `isNoopDrop = false` statically via `dropPlace_noop_pure_deinit` +
       `HiPureDrop H` + `CalleeSpecsSound.dropSound.1`, while preventing `isNoopDrop = true`
       on custom-drop `Bomb` types);
     - `dropCalleeResolvesTo` for `dropCalleeNeedsDropTotal? = .ok true` (`dropGlueContFnSpec` +
       `CrateFnSpecsCharon.lookup_dropGlue` + `CalleeSpecsSound.dropSound.2`).
  2. `[P1-2]` (`543f30c6`) & `[P1-XMOD-1]` (`a2e955f0`): Threads
     `(extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)` as the 7th argument
     of `CharonStateInterp` across `CharonSimInvDrop`, `charonSimInvDrop_bridge_4conj`,
     `charonSimInvDrop_sameRuntime`, `DropStateRelSoundHyp`, `DropPlaceOpsHyp`,
     `stmtSound_drop*`, `StmtSoundDropHyp`, and `mkStmtSoundDropHyp`.
  3. `[P1-11]` (`66423a45`): Fixed-target `(c.func, innerTy)` `shallowBoxDrop_exec` +
     `CalleeSpecsSound.shallowBoxDropSound` (never quantifying `∀ innerMrTy, ∃ fnName, ...`),
     weakening `CrateFnSpecsCharon` to Löb-guarded `□ ▷ CrateFnSpecsCharon` across both
     `stmtSound_dropActive(_hdr)` and `stmtSound_shallowBoxDrop(_hdr)` + `▷ LUpd1` entry points
     for `M60` (`ControlLeafHyps`) and `M63` (`mkSymEvalStmtsSound`).
  4. `[P1-7.1]` (`543f30c6` & `a52f6951`): Passes `v.hasNoLoansOrBorrows = true`,
     `v.srHasNoBot = true`, `valMatchesErasedTy krate sc.opaqueAdts v ty = true`, and
     `ty.hasBorrows = false` into `DropPlaceOpsHyp.dropPlace_ty_resolves` so `CharonStateOpsDropInst`
     never claims `sc.env.resolve?` on borrow-bearing noop-drop types (`&T`, `&mut T`).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.CharonStateOps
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

/-! ## Section 1: Shared Simulation Invariant, 4-Conjunct `CharonSimInv` Bridge, & Sub-Contracts -/

section DropSharedInterfaces

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Wave-3B/3C simulation invariant bundling `CharonStateInterp` (parameterized by `extPin` so
    `M64`'s `charonExtPinHook` is preserved intact across `.Drop` and `shallowBoxDrop`) with the
    unsynchronized non-atomic invariant pool slice `NaPool ci.γt (↑unsyncN)`. -/
noncomputable def CharonSimInvDrop
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin ∗ NaPool ci.γt (↑unsyncN))

/-- Direct 4-conjunct bridge connecting `StmtSoundBasic.CharonSimInv`
    (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝ ∗ CharonStateInterp ... extPin ∗ NaPool ∗ pinInv`)
    with `CharonSimInvDrop ... extPin` + framed `pinInv`. -/
theorem charonSimInvDrop_bridge_4conj
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin ∗
      NaPool ci.γt (↑unsyncN) ∗
      pinInv) ⊣⊢@{IProp GF}
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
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

/-- Transport `CharonSimInvDrop` across `Thread.SameRuntime` (which preserves `fr.locals` and `extPin`). -/
theorem charonSimInvDrop_sameRuntime
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {fr : StackFrame (BasicMem T)} {th' : Thread (BasicMem T)}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {extPin : CharonExtPinHook T GF sc}
    (hsame : Thread.SameRuntime
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      th') :
    CharonSimInvDrop sc ci fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ fr' : StackFrame (BasicMem T),
        ⌜th' = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                 state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInvDrop sc ci fr' Ω env_exec extPin := by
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
      (fun _ => by unfold FramePreservesLocal; rw [hfunc, hloc]; exact ⟨rfl, rfl⟩) extPin)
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

/-- Extract `isNoopDestructFnPtr fnPtr = true` directly from any structured `.Conditional`
    `Drop` `AstState` witness via `astStmtsLower_dropConditional_inv`. -/
theorem astState_dropConditional_isNoop
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement}
    (st : AstState T ctx ci (.Drop place fnPtr .Conditional onUnwind :: rest)) :
    isNoopDestructFnPtr fnPtr = true := by
  rcases st.pos with ⟨_, ⟨p⟩⟩
  rcases astStmtsLower_dropConditional_inv p.hlower with ⟨_, _, _, hnoop, _⟩
  exact hnoop

/-- Pure `ci`-independent CFG-lowering witness that `(.Drop pl fnPtr .Precise _)` appears in `pf`,
    coupling `(pl, fnPtr)` to a concrete `.Drop` terminator in `pf.blocks`. -/
def DropPreciseInPf (krate : MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (pf : PolyFunction)
    (pl : MiniRust.LLBC.Place) (fnPtr : MiniRust.LLBC.FnPtr) : Prop :=
  ∃ curBb fullSs expectedKind mPlace pt callee nextOut uwOpt packAlign? packedSub?,
    lookupBlock? pf.blocks curBb =
      some { statements := fullSs,
             terminator := .Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? [],
             kind := expectedKind } ∧
    PlaceLowers krate ptrSize bundle pl mPlace ∧
    TyLowers krate ptrSize bundle pl.ty pt ∧
    FnPtrLowers krate ptrSize bundle fnPtr callee

/-- Extract `DropPreciseInPf` directly from any `.Precise` `Drop` `AstState` witness via
    `astStmtsLower_dropPrecise_inv`. -/
theorem astState_dropPrecise_inPf
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement}
    (st : AstState T ctx ci (.Drop place fnPtr .Precise onUnwind :: rest)) :
    DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf place fnPtr := by
  rcases st.pos with ⟨_, ⟨p⟩⟩
  obtain ⟨nextOut, uwOpt, fullSs, mPlace, pt, callee, packAlign?, packedSub?,
    hblk, _, _, hpl, hty, hfn, _⟩ := astStmtsLower_dropPrecise_inv p.hlower
  exact ⟨p.curBb, fullSs, p.expectedKind, mPlace, pt, callee, nextOut, uwOpt, packAlign?, packedSub?,
    hblk, hpl, hty, hfn⟩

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
    absorbs directly via `last_lupd`; instantiated under `hNoUb` via `csdi_dropStateRelSoundHyp`). -/
def DropStateRelSoundHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Prop :=
  ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Φ : SymExecEnv sc.ctx → IProp GF),
    StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
    CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env', Φ env' ∗ CharonSimInvDrop sc ci fr Ω' env' extPin)

/-- Decoupled `EvalPlaceExpr` + hole read/deinit contract for `M61` (subset of `M57`/`M58`),
    parameterized by `extPin : CharonExtPinHook T GF sc` (`StmtSoundDrop` omits importing
    `CharonStateOps` for wave independence; `CharonStateOps.DropPlaceOps ... .empty extPin`
    converts 1-for-1 under `hNoUb` via `DropPlaceOps.toDropPlaceOpsHyp` /
    `CharonStateOpsDropInst.mkDropPlaceOpsHyp`). -/
structure DropPlaceOpsHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  evalPlace_mention_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp →
        fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace →
        ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvDrop sc ci fr Ω₁ env₁ extPin -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  dropPlace_conditional_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
        noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
        h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true →
        v.isBot = false → placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace →
        ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvDrop sc ci fr Ω₂ env₁ extPin -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  dropPlace_noop_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
        (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
        noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
        h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true →
        v.isBot = false → placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace →
        ∀ (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvDrop sc ci fr Ω₂ env₁ extPin -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  /-- Polymorphic pure-drop deinit (`[P1-1]`, e.g. `fn g<T>(x: T) {}` instantiated at `T = u32`
      where `dOracle.isNoopDrop fnPtr (.typeVar 0) = false` statically while MiniRust's
      `dropCalleeNeedsDropTotal?` evaluates to `.ok false` at runtime): additionally exposes the
      `(a_l1, a_hi)` `EvalSymVal` + `sc.bridge.rel` witness so `CalleeSpecsSound.dropSound.1`
      rewrites `dOracle.dropItree fnPtr ty a_l1` to `H.dropItree a_hi = pure ()`. -/
  dropPlace_noop_pure_deinit :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
        (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
        (H : HiTyRel T GF Eff pc),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
        noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
        h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true →
        v.isBot = false → placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
        v.srHasNoBot = true →
        valMatchesErasedTy krate sc.opaqueAdts v ty = true →
        (boxDerefPtrPlacesInVal v).isEmpty = true →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace →
        ∀ (hresH : sc.env.resolve? ty = some H)
          (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy),
            ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_l1 ∧
              sc.bridge.rel ty H hresH a_l1 a_hi⌝ -∗
            Ψ env₁ -∗
            CharonSimInvDrop sc ci fr Ω₂ env₁ extPin -∗
            ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmPlace Φ

  dropPlace_glue_focus :
    ∀ (fr : StackFrame (BasicMem T)) (th th1 : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      Thread.ExtendsLocals th th1 →
      ∀ (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
        (v : SymVal) (ty : SymTy) (pt : PolyTyId) (mk : PointerMetaKind)
        (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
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
        (boxDerefPtrPlacesInVal v).isEmpty = true →
        h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
        fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt →
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace →
        resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk →
        ∀ (hresH : sc.env.resolve? ty = some H)
          (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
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
                LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (CharonSimInvDrop sc ci fr Ω₂ env₁ extPin))) -∗
            Φ p_mr ty_mr) -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th1 argPlace Φ

  /-- `[P1-11]` Fixed-target `(c.func, innerTy)` shallow `Box::drop` slice execution, accepting
      Löb-guarded `□ ▷ ∀ fnName ... lfn_spec` and `▷ LUpd1` (since `.Assign` takes a MiniRust
      step before `.Call`). -/
  shallowBoxDrop_exec :
    ∀ (callResolvesTo : FnOperand → FnName → Prop)
      (fr : StackFrame (BasicMem T))
      (Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState)
      (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : MiniRust.LLBC.Reg.Call) (uw : MiniRust.LLBC.Reg.Block)
      (rest : List MiniRust.LLBC.Statement) (post : LAstPost T GF)
      (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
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
      (□ ▷ ∀ (fnName : FnName) (mfn_sh : Function) (H_box H_in : HiTyRel T GF Eff pc) (p_b : MrPlace),
        ⌜callResolvesTo c.func fnName ∧
          pc.env.prog.functions.get fnName = some mfn_sh ∧
          sc.env.resolve? (.box innerTy) = some H_box ∧
          sc.env.resolve? innerTy = some H_in⌝ -∗
        lfn_spec pc TermPost mfn_sh
          (shallowBoxDropFnSpec pc
            H_box.semInterp.resolvedTy.pointee
            H_box.semInterp.resolvedTy.ty
            H_in.semInterp.resolvedTy.ty
            p_b)) -∗
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
          (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Φ env₃ -∗
            CharonSimInvDrop sc ci fr' Ω₃ env₃ extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st

end DropSharedInterfaces

/-! ## Section 2: `StmtSoundDrop` Proofs (`dropConditionalBot`, `dropActive`, `shallowBoxDrop`) -/

section StmtSoundDropProofs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- **1a. `SymEval.dropConditionalBot` Soundness (`▷ LUpd1` form for `M60`)**:
    executes `last_drop_conditional` (`.PlaceMention`) via `LPlaceWP_lupd_l` + `evalPlace_mention_sound`
    while preserving `Ω₁`, `CharonSimInvDrop`, and `extPin` cleanly. -/
theorem stmtSound_dropConditionalBot_hdr
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
    {uw : MiniRust.LLBC.Reg.Block} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_pl : SymHole} {ty : SymTy} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase .Conditional uw.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (_hres : ResolvePlace Ω₁ sp h_pl)
    (_hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (_hbot : h_pl.read? Ω₁ = some (.bot ty))
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Φ ∗
        (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₁) -∗
          CharonSimInvDrop sc ci fr' Ω₁ env₁ extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase .Conditional uw.erase :: rest) post st := by
  iintro Hlu
  iapply (last_drop_conditional (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Φ ∗
        (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₁) -∗
          CharonSimInvDrop sc ci fr' Ω₁ env₁ extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  · iintro Hupd %mPlace %mmPlace %⟨hpl, hpi⟩
    iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
    iintro ⟨%env_exec, Hsim', Hwp, Hk'⟩
    ihave Hwp' := wpWith_bind_inv (it_pl env_exec) (fun env₁ => pure (.normal env₁)) Φ $$ Hwp
    iapply (dropOps.evalPlace_mention_sound fr st.th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbounds hpl_ast hpl hpi) $$ Hsim' Hwp'
    iintro %env₁ Hpure Hsim1 %p_mr %ty_mr %st' %hsame
    iapply last_fupd
    ihave Hpure' := drop_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₁) Φ $$ Hpure
    imod Hpure'
    ihave ⟨%fr', %hth', Hsim1'⟩ := charonSimInvDrop_sameRuntime (hth ▸ hsame) $$ Hsim1
    imodintro
    iapply Hk' $$ %env₁ %fr' %st' [] Hpure' Hsim1'
    ipureintro; exact ⟨hsame, hth'⟩
  · iexact Hlu

/-- **1b. `SymEval.dropConditionalBot` Soundness (direct form)**. -/
theorem stmtSound_dropConditionalBot
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
    {uw : MiniRust.LLBC.Reg.Block} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_pl : SymHole} {ty : SymTy} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase .Conditional uw.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (env_exec : SymExecEnv sc.ctx)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
    (hbot : h_pl.read? Ω₁ = some (.bot ty))
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Φ -∗
    (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                   state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Φ (.normal env₁) -∗
      CharonSimInvDrop sc ci fr' Ω₁ env₁ extPin -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase .Conditional uw.erase :: rest) post st := by
  iintro Hsim Hwp Hk
  iapply (stmtSound_dropConditionalBot_hdr sc ctx ci TermPost dropOps fr st hth hexpr hbounds hres hbox hbot hpl_ast Φ)
  inext; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec; iframe Hsim Hwp Hk

private theorem eq_rec_dropItree {krate : Crate} {fd : FunDecl}
    {c₁ c₂ : PolyTyCtx Eff krate fd} (hc : c₁ = c₂)
    (d : DropSpecOracle Eff krate c₁) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy)
    (a₂ : c₂.carrier ty) :
    (@Eq.rec (PolyTyCtx Eff krate fd) c₁ (fun c _ => DropSpecOracle Eff krate c) d c₂ hc).dropItree fnPtr ty a₂ =
      d.dropItree fnPtr ty (cast (by rw [hc]) a₂) := by
  subst hc; rfl

/-- **2a. `SymEval.dropActive` Soundness (`▷ LUpd1` + Löb-guarded `□ ▷ CrateFnSpecsCharon` form)**:
    - `kind = .Conditional`: extracts `isNoopDestructFnPtr fnPtr = true` from `st` via
      `astState_dropConditional_isNoop`, steps `last_drop_conditional` + `LPlaceWP_lupd_l` +
      `dropPlace_conditional_deinit` + `StateRelWithEnv`
    - `kind = .Precise`: dispatches via `last_drop_precise` (consuming `▷` on both
      `□ ▷ CrateFnSpecsCharon` and `▷ LUpd1`) across both branches of `CalleeSpecsSound.dropSound` (`[P1-1]`):
      * `dropCalleeNeedsDropTotal? = .ok false` (`dropNoopResolvesTo`: either `isNoopDrop = true`
        via `dropPlace_noop_deinit`, or polymorphic `isNoopDrop = false` via
        `dropPlace_noop_pure_deinit` + `HiPureDrop H` + `CalleeSpecsSound.dropSound.1`),
      * `dropCalleeNeedsDropTotal? = .ok true` (`dropCalleeResolvesTo`: `dropGlueContFnSpec` +
        `CrateFnSpecsCharon.lookup_dropGlue` + `CalleeSpecsSound.dropSound.2`),
      followed by trailing `StateRelWithEnv` coarsening (`DropStateRelSoundHyp`). -/
theorem stmtSound_dropActive_hdr
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MiniRust.Poly.MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (relSound : DropStateRelSoundHyp sc ctx ci TermPost extPin)
    (hsc_env : sc.env = hvalid.env)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
    {kind : DropKind} {uw : MiniRust.LLBC.Reg.Block} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_pl : SymHole} {v : SymVal} {ty : SymTy}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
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
      v.srHasNoBot = true ∧ valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel)
    (hval : ∀ env (a : sc.ctx.carrier ty),
      valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    (hcond_noop : isNoopDestructFnPtr fnPtr.erase = true →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true)
    (hnonNoop_noBor :
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ty.hasBorrows = false ∧ ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H)
    (hnoop_align :
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ∀ callee resolvedCallee,
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
        hcallees.dropNoopResolvesTo fnPtr ty)
    (hglue_align :
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      ∀ (H : HiTyRel T GF Eff pc),
        sc.env.resolve? ty = some H →
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
        ∃ (mk₀ : PointerMetaKind),
          ∀ callee resolvedCallee pt fnName callee_fn mk,
            FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
            resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
            dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
            TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt →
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
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true →
      ∀ callee resolvedCallee,
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee ≠ .ok true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase kind uw.erase :: rest))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    let dOracle : DropSpecOracle Eff krate sc.ctx :=
      @Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c _ => DropSpecOracle Eff krate c)
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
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
                pure (.normal env₂)) Φ ∗
        (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₂) -∗
          CharonSimInvDrop sc ci fr' Ω₃ env₂ extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase kind uw.erase :: rest) post st := by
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
    have hnoop_fn : isNoopDestructFnPtr fnPtr.erase = true := astState_dropConditional_isNoop st
    have hnoop : dOracle.isNoopDrop fnPtr ty = true := hd_noop_eq.trans (hcond_noop hnoop_fn)
    simp only [hnoop, ↓reduceIte]
    iintro #_Hcrate Hlu
    iapply (last_drop_conditional (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
      (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ ∗
          (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Φ (.normal env₂) -∗
            CharonSimInvDrop sc ci fr' Ω₃ env₂ extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))))
    · iintro Hupd %mPlace %mmPlace %⟨hpl, hpi⟩
      iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
      iintro ⟨%env_exec, Hsim', Hwp, Hk'⟩
      ihave Hwp' := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp
      iapply (dropOps.dropPlace_conditional_deinit fr st.th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
        it_pl mPlace mmPlace hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hwrite hpl_ast hpl hpi)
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
    · iexact Hlu
  | Precise =>
    have hprec : DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase :=
      astState_dropPrecise_inPf st
    by_cases hnoop_raw :
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true
    · have hnoop : dOracle.isNoopDrop fnPtr ty = true := hd_noop_eq.trans hnoop_raw
      simp only [hnoop, ↓reduceIte]
      iintro #_Hcrate Hlu
      let dummySpec : LFnSpec GF := { Pre := fun _ _ => iprop(False), Post := fun _ _ => iprop(False) }
      iapply (last_drop_precise (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
        hfn_dom dummySpec
        (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₁ ← it_pl env_exec; let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ ∗
            (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Φ (.normal env₂) -∗
              CharonSimInvDrop sc ci fr' Ω₃ env₂ extPin -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
      rotate_left 1
      · iexact Hlu
      · iintro Hupd
        isplit
        · iintro %mPlace %callee %mmPlace %⟨hpl, hfn, ⟨resolvedCallee, hresC, hnoopC⟩, hpi⟩
          iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
          iintro ⟨%env_exec, Hsim', Hwp', Hk'⟩
          ihave Hwp1 := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp'
          iapply (dropOps.dropPlace_noop_deinit fr st.th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
            it_pl mPlace mmPlace fnPtr callee resolvedCallee hexpr hbounds hres hbox hnotInShr
            hread hnoLB hnotBot hty hwrite hpl_ast hpl hfn hresC hnoopC hpi) $$ Hsim' Hwp1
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
          exact False.elim (hneeds_contra hprec hnoop_raw callee resolvedCallee hfn hresC hneedsC)
    · have hnotNoop_raw :
          (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false :=
        Bool.eq_false_iff.mpr hnoop_raw
      have hnotNoop : dOracle.isNoopDrop fnPtr ty = false := hd_noop_eq.trans hnotNoop_raw
      have ⟨hsrNoBot, hmatchTy, hnoBoxPtr⟩ := hnonNoop hnotNoop_raw
      obtain ⟨_hnoBor, H, hresH⟩ := hnonNoop_noBor hprec hnotNoop_raw
      simp only [hnotNoop, Bool.false_eq_true, ↓reduceIte]
      iintro #Hcrate Hlu
      -- Existentially index `glueSpec` over `{ H : HiTyRel // sc.env.resolve? ty = some H }`
      -- with `mkOf idx := Classical.choose (hglue_align hprec idx.1 idx.2 hnotNoop_raw)` so
      -- `dropOps.dropPlace_ty_resolves` runs cleanly AFTER `LUpd1` opens!
      let Q_cont : LLBCThreadId → IProp GF := fun _ =>
        iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')
      let glueIdx := { H : HiTyRel T GF Eff pc // sc.env.resolve? ty = some H }
      let mkOf (idx : glueIdx) : PointerMetaKind :=
        Classical.choose (hglue_align hprec idx.1 idx.2 hnotNoop_raw)
      have hmkOf (idx : glueIdx) :=
        Classical.choose_spec (hglue_align hprec idx.1 idx.2 hnotNoop_raw)
      let glueFam (idx : glueIdx) : LFnSpec GF :=
        dropGlueContFnSpec pc sc.MSpecs TermPost idx.1 (mkOf idx) Q_cont
      let glueSpec : LFnSpec GF :=
        { Pre := fun γt args => iprop(∃ idx : glueIdx, (glueFam idx).Pre γt args)
          Post := fun γt rv => iprop(⌜rv = .Tuple []⌝ ∗ Q_cont γt) }
      iapply (last_drop_precise (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
        hfn_dom glueSpec
        iprop(CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv ∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            iprop(∃ env_exec : SymExecEnv sc.ctx,
              CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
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
                CharonSimInvDrop sc ci fr' Ω₃ env₂ extPin -∗
                LAstWP ctx ci TermPost ci.entryMask rest post st'))))
      rotate_left 1
      · inext; iframe Hcrate Hlu
      · iintro ⟨#Hcrate', Hupd⟩
        isplit
        · -- Branch 1 (`[P1-1]`): `dropCalleeNeedsDropTotal? = .ok false` with `isNoopDrop = false`
          -- (polymorphic `fn g<T>(x: T) {}` instantiated at pure-drop `T = u32`!).
          iintro %mPlace %callee %mmPlace %⟨hpl, hfn, ⟨resolvedCallee, hresC, hnoopC⟩, hpi⟩
          iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
          iintro ⟨%env_exec, Hsim', Hwp', Hk'⟩
          have hresH_v : hvalid.env.resolve? ty = some H := hsc_env ▸ hresH
          have hresNoop := hnoop_align hprec hnotNoop_raw callee resolvedCallee hfn hresC hnoopC
          obtain ⟨hpureH, hmodel_noop⟩ := (hcallees.dropSound fnPtr ty H hresH_v).1 hresNoop
          simp only [hnotNoop_raw, Bool.false_eq_true, ↓reduceIte] at hmodel_noop
          ihave Hwp1 := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp'
          iapply (dropOps.dropPlace_noop_pure_deinit fr st.th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
            it_pl mPlace mmPlace fnPtr callee resolvedCallee H hexpr hbounds hres hbox hnotInShr
            hread hnoLB hnotBot hty hsrNoBot hmatchTy hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH)
            $$ Hsim' Hwp1
          iintro %env₁ %a_l1 %a_hi %⟨heval, hrel_br⟩ Hpost1 Hsim2 %_ %_ %st' %hsame
          have hval_eq : valOf env₁ = some a_l1 := (hval env₁ a_l1).mpr heval
          have hdrop_pure : dOracle.dropItree fnPtr ty a_l1 = pure () := by
            refine (eq_rec_dropItree ((hsc_ctx.trans hcallees.hstd).symm)
              (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
                (layouts := hvalid.layouts) (dicts := hvalid.dicts)
                (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
                (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
              fnPtr ty a_l1).trans ?_
            have hm : (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
                (layouts := hvalid.layouts) (dicts := hvalid.dicts)
                (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
                (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).dropItree
                fnPtr ty (cast (congrArg (fun c => c.carrier ty) (hsc_ctx.trans hcallees.hstd)) a_l1) = H.dropItree a_hi := by
              rcases sc with ⟨_, _, sc_env, _, sc_ctx, sc_bridge, _, _, _, _, _, _, _⟩
              dsimp only at hsc_env hsc_ctx hsc_bridge a_l1 hrel_br hresH
              cases hsc_env; cases hsc_ctx; cases hsc_bridge
              exact hmodel_noop a_l1 a_hi hrel_br
            exact hm.trans (hpureH.dropItree_eq a_hi)
          have hmatch_eq :
              (match valOf env₁ with
               | none => (Aeneas.ITree.ub "missing sym drop val" :
                   _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
               | some a => do
                 dOracle.dropItree fnPtr ty a
                 let env₂ ← xf_rel env₁
                 pure (SymExitVal.normal env₂)) =
              Bind.bind (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
                (fun _ => do let env₂ ← xf_rel env₁; pure (SymExitVal.normal env₂)) := by
            rw [hval_eq]; dsimp only; rw [hdrop_pure]
          ihave Hpost1' := (by rw [hmatch_eq] :
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (match valOf env₁ with
               | none => Aeneas.ITree.ub "missing sym drop val"
               | some a => do
                 dOracle.dropItree fnPtr ty a
                 let env₂ ← xf_rel env₁
                 pure (.normal env₂)) Φ ⊢@{IProp GF}
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (Bind.bind (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
                (fun _ => do let env₂ ← xf_rel env₁; pure (.normal env₂))) Φ) $$ Hpost1
          ihave Hwp_u := wpWith_bind_inv (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
            (fun _ => do let env₂ ← xf_rel env₁; pure (.normal env₂)) Φ $$ Hpost1'
          iapply last_fupd
          ihave Hwp_u' := drop_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost () _ $$ Hwp_u
          imod Hwp_u' with Hpost_rel
          imodintro
          ihave Hwp_rel := wpWith_bind_inv (xf_rel env₁) (fun env₂ => pure (.normal env₂)) Φ $$ Hpost_rel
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
        · -- Branch 2: `dropCalleeNeedsDropTotal? = .ok true` (`dropCalleeResolvesTo` + `dropGlueFnSpec`)
          iintro %mPlace %callee %pt %fnName %callee_fn %argPlace %mk
            %⟨hpl, htyLow, hfn, ⟨resolvedCallee, hresC, hneedsC⟩, hcal, hfn_get, hpi, hmk⟩
          isplitr [Hupd]
          · unfold lfn_spec lfn_wp live_fn_wp glueSpec
            imodintro
            iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st_c %up
            iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
              ⟨⟨%idx, Hpre_i⟩, Hpool_F⟩ Hret Hargs Hdst Hcont
            obtain ⟨_, hresDrop, _⟩ :=
              hmkOf idx callee resolvedCallee pt fnName callee_fn mk hfn hresC hneedsC htyLow hcal hfn_get hmk
            have hresH_v : hvalid.env.resolve? ty = some idx.1 := hsc_env ▸ idx.2
            obtain ⟨e, he_mem, he_fn, he_H, he_mk, _⟩ :=
              (hcallees.dropSound fnPtr ty idx.1 hresH_v).2 fnName (mkOf idx) callee_fn hresDrop hfn_get
            ihave #Hspec_i : lfn_spec pc TermPost callee_fn (glueFam idx) $$ []
            · iapply (dropGlueContFnSpec_lfn_spec pc sc.MSpecs TermPost idx.1 (mkOf idx) Q_cont callee_fn)
              iintro %p_d %a_d %Ψ_d
              rcases e with ⟨e_fn, e_H, e_mk⟩
              dsimp only at he_fn he_H he_mk
              subst he_fn he_H he_mk
              iapply (CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost sc.MSpecs krate fnEnv he_mem
                p_d a_d Ψ_d hfn_get) $$ Hcrate'
            iunfold lfn_spec at Hspec_i
            iunfold lfn_wp at Hspec_i
            iunfold live_fn_wp at Hspec_i
            iapply Hspec_i $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st_c %up
              %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre_i Hpool_F]
              Hret Hargs Hdst [Hcont]
            · ipureintro; exact hp
            · isplitl [Hpre_i]
              · iexact Hpre_i
              · iexact Hpool_F
            · dsimp only [glueFam, dropGlueContFnSpec]
              iexact Hcont
          · iintro %th1 %hext1
            iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
              _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
            iintro ⟨%env_exec, Hsim', Hwp', Hk'⟩
            let idx : glueIdx := ⟨H, hresH⟩
            obtain ⟨hmk_eq_raw, hresDrop, hwf_fn, hlvs_fn, hcc_fn, hret_fn, harg_fn⟩ :=
              hmkOf idx callee resolvedCallee pt fnName callee_fn mk hfn hresC hneedsC htyLow hcal hfn_get hmk
            have hmk_eq : mk = mkOf idx := hmk_eq_raw
            have hresH_v : hvalid.env.resolve? ty = some H := hsc_env ▸ hresH
            obtain ⟨_, _, _, _, _, hmodel_eq⟩ :=
              (hcallees.dropSound fnPtr ty H hresH_v).2 fnName (mkOf idx) callee_fn hresDrop hfn_get
            simp only [hnotNoop_raw, Bool.false_eq_true, ↓reduceIte] at hmodel_eq
            ihave Hwp1 := wpWith_bind_inv (it_pl env_exec) _ Φ $$ Hwp'
            iapply (dropOps.dropPlace_glue_focus fr st.th th1 hth hext1 Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
              pt mk fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbounds hres hbox
              hnotInShr hread hnoLB hnotBot hty hsrNoBot hmatchTy hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC hpi hmk hresH)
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
            · ipureintro; exact ⟨hinb_p, hmeta_p, hwf_fn, hlvs_fn, hcc_fn, hret_fn, hmk_eq ▸ harg_fn⟩
            isplitl [Hhi Hpool Hwp_drop Hclose Hk']
            · dsimp only [glueSpec, glueFam, dropGlueContFnSpec]
              iexists idx, p_mr, a_hi, Ψ_d
              isplitl [Hhi Hpool Hwp_drop]
              · unfold dropGlueFnSpec
                iexists v_llbc
                isplitr; · ipureintro; exact ⟨congrArg (fun m => [(Value.Ptr p_mr.ptr, Ty.Ptr (.Raw m))]) hmk_eq, hmk_eq ▸ hmetaOk_p, hal_p, hnz_p⟩
                iframe Hhi Hinb Hpool Hwp_drop
              · iintro Hdeinit Hpool_d Hψ_d
                dsimp only [Q_cont, Ψ_d]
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
            · dsimp only [glueSpec]
              iintro %_ ⟨_, HQ⟩; iexact HQ

/-- **2b. `SymEval.dropActive` Soundness (direct form)**. -/
theorem stmtSound_dropActive
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MiniRust.Poly.MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (relSound : DropStateRelSoundHyp sc ctx ci TermPost extPin)
    (hsc_env : sc.env = hvalid.env)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
    {kind : DropKind} {uw : MiniRust.LLBC.Reg.Block} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_pl : SymHole} {v : SymVal} {ty : SymTy}
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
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
      v.srHasNoBot = true ∧ valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel)
    (hval : ∀ env (a : sc.ctx.carrier ty),
      valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a)
    (hcond_noop : isNoopDestructFnPtr fnPtr.erase = true →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true)
    (hnonNoop_noBor :
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ty.hasBorrows = false ∧ ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H)
    (hnoop_align :
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ∀ callee resolvedCallee,
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
        hcallees.dropNoopResolvesTo fnPtr ty)
    (hglue_align :
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      ∀ (H : HiTyRel T GF Eff pc),
        sc.env.resolve? ty = some H →
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
        ∃ (mk₀ : PointerMetaKind),
          ∀ callee resolvedCallee pt fnName callee_fn mk,
            FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
            resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
            dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
            TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt →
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
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true →
      ∀ callee resolvedCallee,
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee ≠ .ok true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase kind uw.erase :: rest))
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
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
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
      CharonSimInvDrop sc ci fr' Ω₃ env₂ extPin -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase kind uw.erase :: rest) post st := by
  intro dOracle
  iintro #Hcrate Hsim Hwp Hk
  iapply (stmtSound_dropActive_hdr sc ctx ci TermPost tbl fnEnv hvalid callees dropOps relSound
    hsc_env hsc_ctx hsc_bridge hcallees fr valOf hfn_dom hexpr hbounds hres hbox hnotInShr
    hread hnoLB hnotBot hty hnonNoop hwrite hpl_ast hrel hval hcond_noop hnonNoop_noBor hnoop_align
    hglue_align hneeds_contra st hth Φ) $$ Hcrate
  inext; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec; iframe Hsim Hwp Hk

/-- **3a. `SymEval.shallowBoxDrop` Soundness (`▷ LUpd1` + Löb-guarded `□ ▷ CrateFnSpecsCharon` form)**:
    combines Phase-2 guarded `CalleeSpecsSound.shallowBoxDropSound`,
    `CrateFnSpecsCharon.lookup_shallowBoxDrop`, and `DropPlaceOpsHyp.shallowBoxDrop_exec`. -/
theorem stmtSound_shallowBoxDrop_hdr
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MiniRust.Poly.MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (hsc_env : sc.env = hvalid.env)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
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
    (Φ : SymExecEnv sc.ctx → IProp GF) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
        (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ env₃ -∗
          CharonSimInvDrop sc ci fr' Ω₃ env₃ extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st := by
  iintro #Hcrate Hlu
  iapply (dropOps.shallowBoxDrop_exec hcallees.callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
    tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest
    innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr
    hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
    hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read
    hdest_noLB hw_dest)
    $$ [] Hlu
  · imodintro; inext
    iintro %fnName %mfn_sh %H_box %H_in %p_b %⟨hcal_res, hfn_sh, hres_box, hres_in⟩
    obtain ⟨e_sh, he_mem, hfn_eq, hbp, hbt, hit⟩ :=
      hcallees.shallowBoxDropSound c.func fnName mfn_sh innerTy H_box H_in
        hdropCall hcal_res hfn_sh (hsc_env ▸ hres_box) (hsc_env ▸ hres_in)
    rcases e_sh with ⟨fn_sh, bp_sh, bt_sh, it_sh⟩
    dsimp only at hfn_eq hbp hbt hit
    subst hfn_eq hbp hbt hit
    iapply (CrateFnSpecsCharon.lookup_shallowBoxDrop pc tbl TermPost sc.MSpecs krate fnEnv he_mem
      p_b hfn_sh) $$ Hcrate

/-- **3b. `SymEval.shallowBoxDrop` Soundness (direct form)**. -/
theorem stmtSound_shallowBoxDrop
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MiniRust.Poly.MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (hsc_env : sc.env = hvalid.env)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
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
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    CharonSimInvDrop sc ci fr Ω env_exec extPin -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ -∗
    (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                   state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Φ env₃ -∗
      CharonSimInvDrop sc ci fr' Ω₃ env₃ extPin -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st := by
  iintro #Hcrate Hsim Hwp Hk
  iapply (stmtSound_shallowBoxDrop_hdr sc ctx ci TermPost tbl fnEnv hvalid callees dropOps hsc_env
    hcallees fr st hth hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr
    hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
    hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read
    hdest_noLB hw_dest Φ) $$ Hcrate
  inext; iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec; iframe Hsim Hwp Hk

/-- Body-level LLBC/MiniRust drop-lowering alignment bundle connecting `FnPtrLowers` +
    `dropCalleeNeedsDropTotal?` to `callees.dropOracle`, `hcallees.dropNoopResolvesTo`, and
    `hcallees.dropCalleeResolvesTo` (`[P1-1]` & `[P1-7.1]`). -/
structure DropLoweringAlignHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees) : Prop where
  fn_dom :
    ∀ (fnPtr : MiniRust.LLBC.Reg.FnPtr) callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal
  cond_noop :
    ∀ (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy),
      isNoopDestructFnPtr fnPtr.erase = true →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true
  nonNoop_noBorrows :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy),
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ty.hasBorrows = false ∧ ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H
  noop_align :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy) callee resolvedCallee,
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
      hcallees.dropNoopResolvesTo fnPtr ty
  glue_align :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy)
      (H : HiTyRel T GF Eff pc),
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      sc.env.resolve? ty = some H →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ∃ (mk₀ : PointerMetaKind),
        ∀ callee resolvedCallee pt fnName callee_fn mk,
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
          resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
          dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
          TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt →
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
              (.Ptr (.Raw mk₀) : _root_.MiniRust.Ty).Wf T pc.env.prog)
  needs_contra :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy),
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true →
      ∀ callee resolvedCallee,
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee ≠ .ok true

/-- Exported Wave-3C drop-statement soundness bundle (`M61`), consumed by `M60` (`StmtSoundControl`)
    and `M63` (`mkSymEvalStmtsSound`), preserving `extPin : CharonExtPinHook T GF sc` and accepting
    `▷ LUpd1` + Löb-guarded `□ ▷ CrateFnSpecsCharon`. -/
structure StmtSoundDropHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MiniRust.Poly.MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  dropConditionalBot_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
      {uw : MiniRust.LLBC.Reg.Block} {sp : SymPlace}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_pl : SymHole} {ty : SymTy} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase .Conditional uw.erase :: rest)),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
      noAliasedBoxDerefPtr Ω₁ sp = true →
      h_pl.read? Ω₁ = some (.bot ty) →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      ∀ (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
        ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₁ ← it_pl env_exec; pure (.normal env₁)) Φ ∗
            (∀ env₁ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Φ (.normal env₁) -∗
              CharonSimInvDrop sc ci fr' Ω₁ env₁ extPin -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
        LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase .Conditional uw.erase :: rest) post st
  dropActive_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω₁ Ω₂ Ω₃ : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
      {kind : DropKind} {uw : MiniRust.LLBC.Reg.Block} {sp : SymPlace}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_pl : SymHole} {v : SymVal} {ty : SymTy}
      {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
      {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase kind uw.erase :: rest)),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
      PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_pl →
      noAliasedBoxDerefPtr Ω₁ sp = true → h_pl.insideLoanShr = false →
      h_pl.read? Ω₁ = some v → v.hasNoLoansOrBorrows = true → v.isBot = false →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (dropOracle.isNoopDrop fnPtr ty = false →
        v.srHasNoBot = true ∧ valMatchesErasedTy krate sc.opaqueAdts v ty = true ∧
          (boxDerefPtrPlacesInVal v).isEmpty = true) →
      h_pl.write? Ω₁ (.bot ty) = some Ω₂ →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Ω₃ xf_rel →
      (∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v ty a) →
      ∀ (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
        □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
        ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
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
                    pure (.normal env₂)) Φ ∗
            (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Φ (.normal env₂) -∗
              CharonSimInvDrop sc ci fr' Ω₃ env₂ extPin -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
        LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase kind uw.erase :: rest) post st
  shallowBoxDrop_sound :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
      {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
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
        □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
        ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvDrop sc ci fr Ω env_exec extPin ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
            (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Φ env₃ -∗
              CharonSimInvDrop sc ci fr' Ω₃ env₃ extPin -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
        LAstWP ctx ci TermPost ci.entryMask
          (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st

/-- Canonical constructor instantiating `StmtSoundDropHyp` from `stmtSound_dropConditionalBot_hdr`,
    `stmtSound_dropActive_hdr`, and `stmtSound_shallowBoxDrop_hdr`. -/
noncomputable def mkStmtSoundDropHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MiniRust.Poly.MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    {extPin : CharonExtPinHook T GF sc}
    (dropOps : DropPlaceOpsHyp sc ctx ci TermPost extPin)
    (relSound : DropStateRelSoundHyp sc ctx ci TermPost extPin)
    (hsc_env : sc.env = hvalid.env)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (align : DropLoweringAlignHyp sc ctx tbl TermPost hvalid fnEnv callees hcallees) :
    StmtSoundDropHyp sc ctx ci TermPost tbl fnEnv
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c _ => DropSpecOracle Eff krate c)
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm)
      extPin where
  dropConditionalBot_sound :=
    stmtSound_dropConditionalBot_hdr sc ctx ci TermPost dropOps
  dropActive_sound := fun fr {_ _ _ _ pl fnPtr _ _ _ _ _ _ ty _}
      valOf {_ _} st hth hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot
      hty hnonNoop hwrite hpl_ast hrel hval Φ => by
    have hd_noop_eq :
        (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c _ => DropSpecOracle Eff krate c)
          (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
          sc.ctx (hsc_ctx.trans hcallees.hstd).symm).isNoopDrop fnPtr ty =
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty := by
      have h_eq : hvalid.stdCtx = sc.ctx := (hsc_ctx.trans hcallees.hstd).symm
      rcases sc with ⟨_, _, _, _, sc_ctx, _, _, _, _, _, _, _, _⟩
      dsimp only at h_eq hsc_ctx
      subst h_eq
      rfl
    exact stmtSound_dropActive_hdr sc ctx ci TermPost tbl fnEnv hvalid callees dropOps relSound
      hsc_env hsc_ctx hsc_bridge hcallees fr valOf
      (align.fn_dom fnPtr) hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty
      (fun h => hnonNoop (hd_noop_eq.trans h)) hwrite hpl_ast hrel hval
      (align.cond_noop fnPtr ty)
      (fun hp => align.nonNoop_noBorrows pl fnPtr ty hp hty)
      (fun hp hnot callee rCallee => align.noop_align pl fnPtr ty callee rCallee hp hty hnot)
      (fun hp H => align.glue_align pl fnPtr ty H hp hty)
      (fun hp => align.needs_contra pl fnPtr ty hp hty)
      st hth Φ
  shallowBoxDrop_sound :=
    stmtSound_shallowBoxDrop_hdr sc ctx ci TermPost tbl fnEnv hvalid callees dropOps hsc_env hcallees

end StmtSoundDropProofs

end Aeneas.IrisWP
