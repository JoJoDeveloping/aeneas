/-
  Wave-3C / Wave-3D Concrete Whole-Body & Per-Function Linker
  (`Proofs.Aeneas.IrisWP.BodySoundLinker`).

  Bridges all concrete Wave-3B (`M52..M58`) and Wave-3C (`M59..M65`) proof engines into:
  1. **`BodySoundLinkBundle` & `mkSymEvalStmtsSound_concrete`** (`StmtSoundCallDag` →
     `FnSoundDropGlue.SymEvalStmtsSoundHyp`), and
  2. **`SafePolyFnCert`, `Mode2FnCert`, `CrateDropGlueCert`, `CrateVerificationBundle`, &
     `CrateFnSpecsSoundHyp`** (`FnSoundInitAndFinalExit` + `FnSoundDropGlue` →
     `FnSoundTop.crateFnSpecsCharon_sound` → `LinkedCrate` `M78` → `AeneasAdequacy` `M79`).

  Cross-Module Connectability Audit Summary (14 fields of `BodySoundLinkBundle`):
  - `reorg_sound`: Discharged unconditionally via `ReorgSound.reorgWithEnv_sound` +
    `LUpd1_run_with_unsyncPool` + `ssb_reorgWithEnv_localKeys_eq`.
  - `callStageOps.stateRel_sound`: Discharged via `StateRelSound.stateRelWithEnv_sound` +
    `LUpd1_run_with_unsyncPool` + `ssb_stateRelWithEnv_localKeys_eq` for arbitrary `extHook`
    (cleanly bypassing `[MISMATCH-3]` where `StateRelSound.stateRelWithEnv_entryLUpd1` omitted
    `{extHook}`).
  - `basic_stmt_sound`: Discharged concretely via `StmtSoundBasic.stmtSound_basic_ctrl`,
    wiring `CharonStateOpsStmtInst.mkStmtStateOps`, `EvalRvalSound.evalRvalRange_freshSym_le`,
    and `EvalRvalSound.evalRvalRange_sound` (`mkStmtSoundBasicHyp_concrete`).
  - `evalBool_scrut_sound`: Discharged concretely via `EvalPlaceAndOpSound.evalOperand_bool_shape_sound`
    + `ssb_evalOperandRange_localKeys_eq` (`mkEvalBoolScrutSound`).
  - `evalIntOrChar_scrut_sound`: Discharged concretely with zero extra hypotheses via
    4-constructor `SwitchScrutLowers` inversion (`bsl_switchScrutLowers_int_direct` +
    `bsl_ofLLBCTy?_enum_not_scalar`) + `EvalPlaceAndOpSound.evalOperand_sound` +
    `CharonEvalStaticWf.dropPlainScalarPending_p2` + `bsl_carrierToScalarVal?_intVal`
    (`mkEvalIntOrCharScrutSound`).
  - `hswitch_bool_ty`, `hswitch_bool_tgt`, `hswitch_int_tgt`: Discharged concretely via
    `StmtSoundCallDag.charonSwitchTriplet_of_krate_eq` from `hrwf.base.hkrate`.
  - `dropHyp`: Discharged via 6-field `CharonStateOps.DropPlaceOps` (`CharonStateOpsDropInst.mkDropPlaceOps`) +
    `StmtSoundCallDag.DropPlaceOps.toDropPlaceOpsHyp` + `StmtSoundDrop.mkStmtSoundDropHyp`.
  - `callStageOps`: Assembled via `mkCallDagStageOps_concrete` / `mkCallDagStageOps_regular`
    (`StmtSoundCallDag.mkExecCallCore_regular_unpacked`).
  - `evalEnumDiscr_concrete_sound` & `expandSymEnum_sound` (`[MISMATCH-4]`): Executes Stage 1
    (`evalPlace_pending_focus_p2` + `lval_getDiscriminant_live` + `ssb_evalPlaceExpr_localKeys_eq`)
    and Stage 3 (`StateRelSoundJoin.CharonStateInterp_expandSymEnum_withExtPin` +
    `bsl_expandSymEnum_localKeys_eq`), reducing both fields strictly to post-place enum-variant
    focus at `(p_sub, subTy)` (`EnumSwitchConcreteFocusHyp` / `EnumSwitchSymFocusHyp`).
  - `symState_fr_ret0` (`[MISMATCH-1]`): `symState_fr_ret0_of_astState` proves the exact guarded
    form (`st : AstState`, `hth`, `(Ω.getLocal? 0).isSome = true`) via `cssi_ret_slot_ptr` +
    `ssb_astState_frame_props`; `BodySoundLinkInputs` takes the unguarded field until
    `StmtSoundControlCore.ControlLeafHyps.symState_fr_ret0` / `CharonLocalDomInv` threads
    `(st, hth)` and `(Ω.getLocal? 0).isSome = true`.
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallDag
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound
import Proofs.Aeneas.IrisWP.EvalRvalSound
import Proofs.Aeneas.IrisWP.CharonStateOpsStmtInst
import Proofs.Aeneas.IrisWP.CharonStateOpsDropInst
import Proofs.Aeneas.IrisWP.ReorgSound
import Proofs.Aeneas.IrisWP.StateRelSound
import Proofs.Aeneas.IrisWP.StateRelSoundJoin
import Proofs.Aeneas.IrisWP.FnSoundInitAndFinalExit
import Proofs.Aeneas.IrisWP.FnSoundTop
import Proofs.Aeneas.LinkedCrate

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonSimInvCtrl` Bridges & `ReorgSound` / `StateRelSound` `LUpd1` Adapters -/

section SimInvAndReorgStateRelAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Unpack `CharonSimInvCtrl` into pure `CharonLocalDomInv Ω fr` and `CharonSimInv ... .empty`. -/
theorem bsl_simInvCtrl_to_simInv_empty
    {sem : SemCtx T GF pc}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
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

/-- Repack `CharonSimInv` and `CharonLocalDomInv Ω fr` into `CharonSimInvCtrl`. -/
theorem bsl_simInv_to_simInvCtrl
    {sem : SemCtx T GF pc}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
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

/-- Concrete `ReorgWithEnvSoundHyp` derived directly from `ReorgSound.reorgWithEnv_sound`
    and `LUpd1_run_with_unsyncPool` for arbitrary `extPin` and `extHook`. -/
noncomputable def mkReorgWithEnvSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (leaves : ReorgFreezeLeafHandlers sc extHook) :
    ReorgWithEnvSoundHyp sc ac ci TermPost extPin extHook where
  reorg_sound fr Ω Ω' env_exec xf hreorg Ψ := by
    unfold CharonSimInv
    iintro ⟨%hNoUb, Hcsi, Hpool, Hext⟩ Hwp
    ihave Hupd := reorgWithEnv_sound sc leaves ci.γt ci.γf fr TermPost hreorg env_exec Ψ
      $$ Hcsi Hwp
    rw [hκ] at Hupd
    ihave Hupd' := LUpd1_run_with_unsyncPool ac.κ ci.γt ci.γf ci.entryMask _ $$ Hupd Hpool
    iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hext] Hupd'
    iintro ⟨⟨%env', %_, Hψ, Hcsi'⟩, Hpool'⟩
    iexists env'
    isplitl [Hψ]; · iexact Hψ
    isplitr; · ipureintro; exact hNoUb
    iframe Hcsi' Hpool' Hext

/-- Concrete `StateRelWithEnvSoundHyp` derived directly from `StateRelSound.stateRelWithEnv_sound`
    and `LUpd1_run_with_unsyncPool` for arbitrary `extPin` and `extHook` (resolving `[MISMATCH-3]`). -/
noncomputable def mkStateRelWithEnvSoundHyp
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (leaves : StateRelLeafHandlers sc extHook)
    (hside : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec) :
    StateRelWithEnvSoundHyp sc ac ci TermPost extPin extHook where
  stateRel_sound fr Ω Ω' env_exec xf hrel Ψ := by
    unfold CharonSimInv
    iintro ⟨%hNoUb, Hcsi, Hpool, Hext⟩ Hwp
    ihave Hupd := stateRelWithEnv_sound sc leaves ci.γt ci.γf fr TermPost hrel env_exec Ψ
      (hside fr hrel env_exec) $$ Hcsi Hwp
    rw [hκ] at Hupd
    ihave Hupd' := LUpd1_run_with_unsyncPool ac.κ ci.γt ci.γf ci.entryMask _ $$ Hupd Hpool
    iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hext] Hupd'
    iintro ⟨⟨%env', %_, Hψ, Hcsi'⟩, Hpool'⟩
    iexists env'
    isplitl [Hψ]; · iexact Hψ
    isplitr; · ipureintro; exact hNoUb
    iframe Hcsi' Hpool' Hext

/-- Lift `ReorgFreezeLeafHandlers` directly to `BodySoundLinkBundle.reorg_sound` (`CharonSimInvCtrl`). -/
theorem reorg_sound_ctrl_of_leaves
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ac}
    {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (leaves : ReorgFreezeLeafHandlers sc extHook)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Φ : SymExecEnv sc.ctx → IProp GF)
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
    LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extHook) := by
  let hypReorg := mkReorgWithEnvSoundHyp sc ac ci TermPost .empty extHook hκ leaves
  iintro Hctrl Hwp
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  ihave Hupd := hypReorg.reorg_sound fr Ω Ω' env_exec xf hreorg Φ $$ Hsim Hwp
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [] Hupd
  iintro ⟨%env', Hφ, Hsim'⟩
  have hdom' := hdom.of_sameKeys (ssb_reorgWithEnv_localKeys_eq hreorg)
  ihave Hctrl' := bsl_simInv_to_simInvCtrl hdom' $$ Hsim'
  iexists env'; iframe Hφ Hctrl'

/-- Lift `StateRelLeafHandlers` directly to `CallDagStageOps.stateRel_sound` (`CharonSimInvCall`). -/
theorem stateRel_sound_call_of_leaves
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ac}
    {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (leaves : StateRelLeafHandlers sc extHook)
    (hside : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    {Ω_d Ω_f : SymState}
    {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_d Ω_f xf) :
    CharonSimInvCall sc ci TermPost fr Ω_d env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env', Ψ env' ∗ CharonSimInvCall sc ci TermPost fr Ω_f env' extHook) := by
  let hypRel := mkStateRelWithEnvSoundHyp sc ac ci TermPost .empty extHook hκ leaves hside
  iintro Hctrl Hwp
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  ihave Hupd := hypRel.stateRel_sound fr Ω_d Ω_f env_exec xf hrel Ψ $$ Hsim Hwp
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [] Hupd
  iintro ⟨%env', Hψ, Hsim'⟩
  have hdom' := hdom.of_sameKeys (ssb_stateRelWithEnv_localKeys_eq hrel)
  ihave Hctrl' := bsl_simInv_to_simInvCtrl hdom' $$ Hsim'
  iexists env'; iframe Hψ Hctrl'

/-- Lift `StateRelLeafHandlers` directly to `StmtSoundDrop.DropStateRelSoundHyp` under `hNoUb`. -/
theorem dropStateRelSound_of_leaves
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ac}
    {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (leaves : StateRelLeafHandlers sc extHook)
    (hside : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    DropStateRelSoundHyp sc ac ci TermPost extHook :=
  (mkStateRelWithEnvSoundHyp sc ac ci TermPost .empty extHook hκ leaves hside).toDropStateRelSoundHyp hNoUb

end SimInvAndReorgStateRelAdapters

/-! ## Section 2: Concrete `EvalRvalSoundHyp`, `StmtSoundBasicHyp`, & `basic_stmt_sound` (`M57..M59 → M60`) -/

section ConcreteBasicStmtAssembly

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Package `EvalRvalSound.evalRvalRange_freshSym_le` and `EvalRvalSound.evalRvalRange_sound`
    directly into `StmtSoundBasic.EvalRvalSoundHyp` with
    `rvalWf := fun rv destTy => checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true ∧ ∃ pty, LLBC.TyLowers krate.erase 8 pc.bundle destTy.erase pty`,
    discharging `hdestCompat` via `hwf.exprWf.tyLowers_compat` with zero `placeSymTy_compat`. -/
noncomputable def mkEvalRvalSoundHyp_concrete
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook) :
    EvalRvalSoundHyp sc ac ci TermPost extPin extHook
      (fun rv destTy =>
        checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true ∧
        ∃ pty, LLBC.TyLowers krate.erase 8 pc.bundle destTy.erase pty) where
  evalRvalRange_freshSym_le hs₀ hrv := evalRvalRange_freshSym_le hs₀ hrv
  evalRval_sound fr th hth _ _ env_exec _ destTy _ _ _ _ _ hs₀ hrv hrvWf hmrv hvi hdestTy Φ Ψ :=
    evalRvalRange_sound hrwf hstab hunsizeStab fr th hth env_exec hs₀ hrv hrvWf.1 hmrv hvi hdestTy
      (fun τ_dest hof =>
        let ⟨pty, hlow_k⟩ := hrvWf.2
        have hlow : LLBC.TyLowers ac.krate ac.ptrSize pc.bundle destTy.erase pty := by
          simpa [hwf.hkrate, hwf.hptr8] using hlow_k
        ⟨TyApp.ofPoly ac.κ pty, hwf.exprWf.tyLowers_compat destTy pty τ_dest hlow hof⟩)
      Φ Ψ

/-- Assemble `StmtSoundBasicHyp` concretely from `CharonFunStaticWf`, `CharonRvalStaticWf`,
    `ReorgFreezeLeafHandlers`, and `StateRelLeafHandlers` via `mkStmtStateOps`,
    `mkReorgWithEnvSoundHyp`, `mkStateRelWithEnvSoundHyp`, and `mkEvalRvalSoundHyp_concrete`. -/
noncomputable def mkStmtSoundBasicHyp_concrete
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (hrefId : ∀ (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int),
      dest.ty = .Adt ref →
      placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs) →
      variantDiscriminant? pc.bundle ref.id vid = .ok disc →
      ref.id = tid)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (hrelSide : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec) :
    StmtSoundBasicHyp sc ac ci TermPost extPin extHook
      (fun rv destTy =>
        checkRvalAstWf krate fd sc.ctx.aliasFuel rv destTy = true ∧
        ∃ pty, LLBC.TyLowers krate.erase 8 pc.bundle destTy.erase pty) where
  hwf      := hrwf.base
  hstab    := hstab
  hypReorg := mkReorgWithEnvSoundHyp sc ac ci TermPost extPin extHook hrwf.base.hκ reorgLeaves
  hypRel   := mkStateRelWithEnvSoundHyp sc ac ci TermPost extPin extHook hrwf.base.hκ relLeaves hrelSide
  hypRval  := mkEvalRvalSoundHyp_concrete hwf hrwf ci TermPost extPin hstab hunsizeStab
  hypOps   := mkStmtStateOps hwf hdropArg ci TermPost extPin hstab hrefId

/-- Concrete `BodySoundLinkBundle.basic_stmt_sound` dispatcher instantiated from
    `mkStmtSoundBasicHyp_concrete` + `StmtSoundBasic.stmtSound_basic_ctrl`. -/
theorem mkBasicStmtSound_ctrl
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (hrefId : ∀ (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vid : VariantId) (disc : Int),
      dest.ty = .Adt ref →
      placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs) →
      variantDiscriminant? pc.bundle ref.id vid = .ok disc →
      ref.id = tid)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (hrelSide : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstmtToRval : ∀ dest rv,
      (LLBC.isLoweredBoxTy krate.erase dest.ty.erase = false ∨
        ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) →
      stmtWf (.Assign dest rv) →
      checkRvalAstWf krate fd sc.ctx.aliasFuel rv dest.ty = true ∧
      ∃ pty, LLBC.TyLowers krate.erase 8 pc.bundle dest.ty.erase pty)
    {dropOracle : DropSpecOracle Eff krate sc.ctx}
    {callOracle : CallSpecOracle Eff krate sc.ctx}
    {Ω : SymState} {s : MiniRust.LLBC.Reg.Statement} {post : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (fr : StackFrame (BasicMem T))
    (rest : List _root_.MiniRust.LLBC.Statement)
    (st : AstState T ac ci (s.erase :: rest)) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hbasic : isBasicCharonStmt ac.sb.argCount s)
    (hstmtWf : stmtWf s)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hsym : SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ac.sb.argCount
      Ω (.stmt s) post it_s) :
    ▷ LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
        (∀ th' (st_rest : AstState T ac ci rest),
          ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
          (charonCtrlAstPost sc ac ci TermPost post Φ_s extHook).normal th' -∗
          LAstWP ac ci TermPost ci.entryMask rest laPost st_rest)) -∗
    LAstWP ac ci TermPost ci.entryMask (s.erase :: rest) laPost st :=
  stmtSound_basic_ctrl
    (mkStmtSoundBasicHyp_concrete hwf hrwf hdropArg hrefId ci TermPost .empty hstab hunsizeStab
      reorgLeaves relLeaves hrelSide)
    hstmtToRval fr rest st laPost Φ_s hbasic hstmtWf hth hsym

end ConcreteBasicStmtAssembly

/-! ## Section 3: Concrete Switch Scrutinee Soundness, `ExpandSymEnum`, & `symState_fr_ret0` -/

section SwitchScrutineeAndFrameAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Concrete `BodySoundLinkBundle.evalBool_scrut_sound` wrapping
    `EvalPlaceAndOpSound.evalOperand_bool_shape_sound` and transporting `CharonLocalDomInv`
    across `EvalOperand` via `ssb_evalOperandRange_localKeys_eq`. -/
theorem mkEvalBoolScrutSound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ac)
    {ci : AstCallerInfo T ac} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstmtToSwitchOp : ∀ d brs, stmtWf (.Switch d brs) →
      checkOperandAstWf krate fd sc.ctx.aliasFuel d.scrutinee = true)
    (hstmtToAssertOp : ∀ a uw, stmtWf (.Assert a uw) →
      fdOperandAstWf krate fd sc.ctx.aliasFuel a.cond = true)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (op : MiniRust.LLBC.Reg.Operand) (v_s : SymVal)
    (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)))
    (mOp : PolyValueExpr) (mmOp : ValueExpr)
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar .Bool) Ω₁ it_s)
    (hstmtOp : (∃ d brs, stmtWf (.Switch d brs) ∧ op = d.scrutinee) ∨
      (∃ a uw, stmtWf (.Assert a uw) ∧ op = a.cond))
    (hop : OperandLowers ac.krate ac.ptrSize pc.bundle op.erase mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ac.tbl ac.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
    (∀ env₁ a_b,
      ⌜v_s = .bool (cast sc.ctx.carrier_bool a_b) ∨ (∃ σ, v_s = .sym σ (.scalar .Bool))⌝ -∗
      Ψ (env₁, a_b) -∗
      CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extHook -∗
      Φ (.Bool (cast sc.ctx.carrier_bool a_b)) .Bool) -∗
    LValWP ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hcond
  have hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true := by
    rcases hstmtOp with ⟨d, brs, hs, rfl⟩ | ⟨a, uw, ha, rfl⟩
    · exact checkOperandAstWf_to_fd (hstmtToSwitchOp d brs hs)
    · exact hstmtToAssertOp a uw ha
  iintro Hctrl Hwp Hk
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  iapply (evalOperand_bool_shape_sound hwf hstab fr th hth env_exec ⟨s₀, s₁, hs₀, hrange⟩ hop_ast hop hvi Φ Ψ)
    $$ Hsim Hwp
  iintro %env₁ %a_b %b %⟨hb_eq, hshape⟩ Hψ Hsim₁
  subst hb_eq
  have hdom₁ := hdom.of_sameKeys (ssb_evalOperandRange_localKeys_eq hrange)
  ihave Hctrl₁ := bsl_simInv_to_simInvCtrl hdom₁ $$ Hsim₁
  iapply Hk $$ %env₁ %a_b [] Hψ Hctrl₁
  ipureintro; exact hshape

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem bsl_ofLLBCTy?_enum_not_scalar
    {fuel : Nat} {ty : MiniRust.LLBC.Reg.Ty} {τ : SymTy} {s : ScalarTy}
    (henum : isEnumPlaceTy krate.erase ty.erase = true)
    (hof : (SymTy.ofLLBCTy? krate fuel ty).map (·.substRegion RegionVar.normalizeSig) = some τ)
    (heq : (SymTy.scalar s).eqUpToRegions τ = true) : False := by
  rcases Option.map_eq_some_iff.mp hof with ⟨τ₁, hpl₁, rfl⟩
  cases ty with
  | Adt ref =>
    rcases ref with ⟨id, ⟨ts, cs, trs, rs⟩, b⟩
    dsimp only [MiniRust.LLBC.Reg.Ty.erase, MiniRust.LLBC.Reg.eraseTy,
      MiniRust.LLBC.Reg.eraseTypeDeclRef, isEnumPlaceTy] at henum
    have hget_e : LLBC.getTypeDecl? krate.erase id =
        ((krate.typeDecls[id]?).join).map MiniRust.LLBC.Reg.TypeDecl.erase := by
      simp [LLBC.getTypeDecl?, MiniRust.LLBC.Reg.Crate.erase, Array.getElem?_map, Option.join]
      cases krate.typeDecls[id]? <;> rfl
    rw [hget_e] at henum
    cases htd : (krate.typeDecls[id]?).join with
    | none => simp [htd] at henum
    | some td =>
      rw [htd] at henum
      dsimp only [Option.map, MiniRust.LLBC.Reg.TypeDecl.erase] at henum
      cases hkind : td.kind with
      | Enum vs =>
        rw [SymTy.ofLLBCTy?.eq_def] at hpl₁; dsimp only at hpl₁
        split at hpl₁
        · rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, rfl⟩
          simp [SymTy.substRegion, SymTy.eqUpToRegions] at heq
        · split at hpl₁
          · contradiction
          · split at hpl₁
            · injection hpl₁ with h1; subst h1
              simp [SymTy.substRegion, SymTy.eqUpToRegions] at heq
            · simp only [htd, Option.map_some, hkind, bind, Option.bind] at hpl₁
              split at hpl₁
              · split at hpl₁
                · rcases Option.map_eq_some_iff.mp hpl₁ with ⟨_, _, rfl⟩
                  simp [SymTy.substRegion, SymTy.eqUpToRegions] at heq
                · cases hpl₁
              · split at hpl₁
                · cases hpl₁
                · dsimp only at hpl₁; split at hpl₁
                  · cases hpl₁
                  · dsimp only at hpl₁; split at hpl₁
                    · cases hpl₁
                    · dsimp only [pure] at hpl₁; injection hpl₁ with h1; subst h1
                      simp [SymTy.substRegion, SymTy.eqUpToRegions] at heq
      | _ => simp [hkind, MiniRust.LLBC.Reg.TypeDeclKind.erase] at henum
  | _ => simp [MiniRust.LLBC.Reg.Ty.erase, MiniRust.LLBC.Reg.eraseTy, isEnumPlaceTy] at henum

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Invert `SwitchScrutLowers` on an integer-typed `EvalOperandRange`: `.boolTransmute`,
    `.charTransmute`, and `.enumDiscriminant` are impossible, so `SwitchScrutLowers` reduces
    directly to `OperandLowers`. -/
theorem bsl_switchScrutLowers_int_direct
    {ctxKrate : _root_.MiniRust.LLBC.Crate} {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {ptrSize : Nat} {bundle : PolyBundle}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand}
    {v_s : SymVal} {ity : IntegerTy} {mScrut : PolyValueExpr}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
    (hkrate : ctxKrate = krate.erase)
    (hevalTy : ∀ {mOp : PolyValueExpr},
      OperandLowers ctxKrate ptrSize bundle op.erase mOp →
      unwrapPatternTy (operandTy op.erase) = .Scalar (.Integer ity))
    (hrange : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v_s (.scalar (.Integer ity)) Ω₁ it_s)
    (hscrut : SwitchScrutLowers ctxKrate ptrSize bundle op.erase mScrut) :
    OperandLowers ctxKrate ptrSize bundle op.erase mScrut := by
  generalize hop_e : op.erase = op_e at hscrut
  cases hscrut with
  | direct _ _ _ hop => exact hop
  | boolTransmute _ _ _ hty hop =>
    subst hop_e
    have h1 := hevalTy hop
    rw [hty] at h1; simp [unwrapPatternTy] at h1
  | charTransmute _ _ _ hty hop =>
    subst hop_e
    have h1 := hevalTy hop
    rw [hty] at h1; simp [unwrapPatternTy] at h1
  | enumDiscriminant p isMove _ _ henum _ _ =>
    subst hkrate
    have hex_pl : ∃ p_reg : MiniRust.LLBC.Reg.Place,
        ((op = .Move p_reg ∧ isMove = true) ∨ (op = .Copy p_reg ∧ isMove = false)) ∧
        p = p_reg.erase := by
      cases op with
      | Copy p_reg =>
        cases isMove <;> simp [MiniRust.LLBC.Reg.Operand.erase] at hop_e
        exact ⟨p_reg, Or.inr ⟨rfl, rfl⟩, hop_e.symm⟩
      | Move p_reg =>
        cases isMove <;> simp [MiniRust.LLBC.Reg.Operand.erase] at hop_e
        exact ⟨p_reg, Or.inl ⟨rfl, rfl⟩, hop_e.symm⟩
      | Const _ =>
        cases isMove <;> simp [MiniRust.LLBC.Reg.Operand.erase] at hop_e
    rcases hex_pl with ⟨p_reg, hkind, rfl⟩
    rcases hrange with ⟨n, hn⟩
    have hpl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel p_reg = some ty_pl ∧
        (SymTy.scalar (.Integer ity)).eqUpToRegions ty_pl = true := by
      rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hn with
        | move _ _ _ _ _ _ _ _ hty _ heq => exact ⟨_, hty, heq⟩
      · cases hn with
        | copy _ _ _ _ _ _ _ hty heq => exact ⟨_, hty, heq⟩
        | copyStatic _ _ _ _ _ hty heq => exact ⟨_, hty, heq⟩
        | copyDynStatic _ _ _ _ _ _ hty heq => exact ⟨_, hty, heq⟩
    rcases hpl with ⟨ty_pl, hty, heq⟩
    have henum' : isEnumPlaceTy krate.erase p_reg.ty.erase = true := by
      simpa [MiniRust.LLBC.Reg.Place.erase] using henum
    exact False.elim (bsl_ofLLBCTy?_enum_not_scalar henum' hty heq)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem bsl_carrierToScalarVal?_intVal
    (sc : CharonStateCtx T GF Eff pc krate fd) (ity : IntegerTy)
    (a_i : sc.ctx.carrier (.scalar (.Integer ity))) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (hrel : CharonEvalScalarRel sc (.Integer ity) a_i mv ty_mr) :
    ∃ sv n,
      carrierToScalarVal? sc.ctx (.Integer ity) a_i = some sv ∧
      sv.intVal? = some n ∧
      mv = .Int n := by
  cases ity with
  | Unsigned uty =>
    dsimp only [CharonEvalScalarRel] at hrel
    exact ⟨.unsigned uty (cast (sc.ctx.carrier_uint uty) a_i),
      (cast (sc.ctx.carrier_uint uty) a_i).val, rfl, rfl, hrel.1⟩
  | Signed sity =>
    dsimp only [CharonEvalScalarRel] at hrel
    exact ⟨.signed sity (cast (sc.ctx.carrier_int sity) a_i),
      (cast (sc.ctx.carrier_int sity) a_i).val, rfl, rfl, hrel.1⟩

/-- Integer operand soundness over `CharonSimInv`, dropping the pending scalar `[v_s]` back to
    plain `CharonSimInv` and exposing `carrierToScalarVal?` + `sv.intVal?`. -/
theorem evalOperand_int_scrut_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ac)
    {ci : AstCallerInfo T ac} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_s : SymVal} {ity : IntegerTy}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity)))}
    {mScrut : PolyValueExpr} {mmScrut : ValueExpr}
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar (.Integer ity)) Ω₁ it_s)
    (hopWf : checkOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hscrut : SwitchScrutLowers ac.krate ac.ptrSize pc.bundle op.erase mScrut)
    (hvi : ValueInst T pc.bundle pc.env.prog ac.tbl ac.κ.monoEnv mScrut mmScrut)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
      (∀ env₁ a_i sv n,
        ⌜carrierToScalarVal? sc.ctx (.Integer ity) a_i = some sv ∧
          sv.intVal? = some n⌝ -∗
        Ψ (env₁, a_i) -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
        ∀ ty_m, Φ (.Int n) ty_m) -∗
      LValWP ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmScrut Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hcond
  have hopLow : OperandLowers ac.krate ac.ptrSize pc.bundle op.erase mScrut :=
    bsl_switchScrutLowers_int_direct hrwf.base.hkrate
      (fun h => hrwf.evalOperandRange_scalar_ty hrange hopWf h) hrange hscrut
  iintro Hsim Hwp Hk
  iapply (evalOperand_sound hrwf.base hstab fr th hth env_exec ⟨s₀, s₁, hs₀, hrange⟩
    (checkOperandAstWf_to_fd hopWf) hopLow hvi Φ Ψ)
    $$ Hsim Hwp
  iintro %env₁ %a_i %mv %ty_mr %⟨_, hsc⟩ Hψ HsimP #_
  obtain ⟨sv, n, hcar, hint, rfl⟩ :=
    bsl_carrierToScalarVal?_intVal sc ity a_i mv ty_mr (hsc (.Integer ity) rfl)
  icases CharonSimInvPending_stateWF $$ HsimP with ⟨%hwfP, HsimP⟩
  have hv_wf : ValWF krate false v_s :=
    hwfP.partialWF.anonsWF Ω₁.freshAnon v_s (SymState.getAnon?_setAnon_self Ω₁ Ω₁.freshAnon v_s)
  obtain ⟨hnl_s, hnb_s⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hrange hv_wf
  have hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁ :=
    hwfP.drop_noBorrows (pre := []) hnl_s hnb_s
  unfold CharonSimInvPending CharonStateInterpPending
  icases HsimP with ⟨%hNoUb, ⟨%wit_p, Hbody_p, _⟩, Hpool, Hext⟩
  icases hrwf.base.dropPlainScalarPending_p2 ci.γt ci.γf fr Ω₁ env₁ v_s wit_p extHook
    hstab hwf₁ hnl_s hnb_s $$ Hbody_p with ⟨%wit₀, Hbody₀⟩
  ihave Hsim₁ : CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook $$ [Hbody₀ Hpool Hext]
  · unfold CharonSimInv
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hbody₀]; · iapply (CharonStateInterp_intro wit₀); iexact Hbody₀
    iframe Hpool Hext
  iapply Hk $$ %env₁ %a_i %sv %n [] Hψ Hsim₁ %ty_mr
  ipureintro; exact ⟨hcar, hint⟩

/-- Concrete `BodySoundLinkBundle.evalIntOrChar_scrut_sound` over `CharonSimInvCtrl` from
    `(hrwf : CharonRvalStaticWf sc ac)`, `hstab`, and `hstmtToSwitchOp`. -/
theorem mkEvalIntOrCharScrutSound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ac)
    {ci : AstCallerInfo T ac} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstmtToSwitchOp : ∀ d brs, stmtWf (.Switch d brs) →
      checkOperandAstWf krate fd sc.ctx.aliasFuel d.scrutinee = true)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (op : MiniRust.LLBC.Reg.Operand) (v_s : SymVal) (ity : IntegerTy)
    (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))))
    (mScrut : PolyValueExpr) (mmScrut : ValueExpr)
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar (.Integer ity)) Ω₁ it_s)
    (hsw : ∃ d brs, stmtWf (.Switch d brs) ∧ op = d.scrutinee)
    (hscrut : SwitchScrutLowers ac.krate ac.ptrSize pc.bundle op.erase mScrut)
    (hvi : ValueInst T pc.bundle pc.env.prog ac.tbl ac.κ.monoEnv mScrut mmScrut)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))) → IProp GF) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
    (∀ env₁ a_i sv n,
      ⌜carrierToScalarVal? sc.ctx (.Integer ity) a_i = some sv ∧
        sv.intVal? = some n⌝ -∗
      Ψ (env₁, a_i) -∗
      CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extHook -∗
      ∀ ty_m, Φ (.Int n) ty_m) -∗
    LValWP ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmScrut Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hcond
  have hopWf : checkOperandAstWf krate fd sc.ctx.aliasFuel op = true := by
    rcases hsw with ⟨d, brs, hs, rfl⟩; exact hstmtToSwitchOp d brs hs
  iintro Hctrl Hwp Hk
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  iapply (evalOperand_int_scrut_sound hrwf hstab fr th hth env_exec ⟨s₀, s₁, hs₀, hrange⟩ hopWf hscrut hvi Φ Ψ)
    $$ Hsim Hwp
  iintro %env₁ %a_i %sv %n %hpure Hψ Hsim₁ %ty_m
  have hdom₁ := hdom.of_sameKeys (ssb_evalOperandRange_localKeys_eq hrange)
  ihave Hctrl₁ := bsl_simInv_to_simInvCtrl hdom₁ $$ Hsim₁
  iapply Hk $$ %env₁ %a_i %sv %n [] Hψ Hctrl₁ %ty_m
  ipureintro; exact hpure

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Every branch `br ∈ branches` produced by `ExpandSymEnum` (both `.expandSym` and `.expandSymB`)
    preserves the exact set of allocated local keys `(getLocal? x).isSome`. -/
theorem bsl_expandSymEnum_localKeys_eq
    {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId}
    {branches : List ExpandEnumBranch}
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches)
    {br : ExpandEnumBranch} (hbr : br ∈ branches) (x : LocalId) :
    (br.state.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  have hrep : ∀ {Ω' : SymState} {w : SymVal},
      t.replaceWithVal? Ω w = some Ω' →
      (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
    intro Ω' w hr
    cases t with
    | symHole h => exact ssb_symHole_write?_localKeys_eq hr x
    | absHole aid idx C =>
      simp only [SymLoanTarget.replaceWithVal?] at hr
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> try contradiction
      split at hr <;> simp only [Option.map_eq_some_iff] at hr <;> rcases hr with ⟨_, _, rfl⟩ <;> rfl
  have hex_mem : ∃ i, i < branches.length ∧ branches[i]? = some br := by
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hbr
    exact ⟨i, (List.getElem?_eq_some_iff.mp hget).1, hget⟩
  cases hex with
  | expandSym _ _ _ _ _ _ _ _ hlen hspec =>
    obtain ⟨i, hi, hget⟩ := hex_mem
    have hi_v : i < _ := hlen ▸ hi
    have hsp := hspec i hi_v br hget
    exact hrep hsp.2.2.2.2.2.2.2
  | expandSymB _ _ _ _ _ _ _ _ hlen hspec =>
    obtain ⟨i, hi, hget⟩ := hex_mem
    have hi_v : i < _ := hlen ▸ hi
    obtain ⟨_, _, _, _, _, _, Ω_mid, hr, hst⟩ := hspec i hi_v br hget
    have hloc_eq : br.state.getLocal? x = Ω_mid.getLocal? x := by
      rw [hst]; rfl
    rw [hloc_eq]
    exact hrep hr

/-- Post-place-evaluation enum-variant read obligation at `(p_sub, subTy)` for concrete
    `Switch` discriminant scrutinees (`[MISMATCH-4]`, `CharonSimInvFocused` — untied from
    `Rvalue.Discriminant`'s `destTy`/`it` scalar cast). -/
def EnumSwitchConcreteFocusHyp
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ac)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
    (t : SymReadTarget) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (adtTy : SymTy),
    (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
    isEnumPlaceTy ac.krate pl.ty.erase = true →
    PlaceBoundsOk Ω₁ sp →
    ResolvePlaceRead Ω₁ sp t →
    ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
    CharonSimInvFocused hrwf.base.placeStepPin sc ci TermPost .empty fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
    LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ variants discr_ty disc_e size align dq data,
        ⌜subTy = .Enum variants discr_ty disc_e size align ∧
          subTy.Wf T pc.env.prog ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        live_place_pts T pc.env p_sub dq (.Variant disc data) subTy ∗
        live_place_inbounds T p_sub size ∗
        (live_place_pts T pc.env p_sub dq (.Variant disc data) subTy -∗
          LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInv sc ci TermPost .empty fr Ω₁ env₁ extHook))))

/-- Stage-1 + Stage-2 concrete reducer for `BodySoundLinkBundle.evalEnumDiscr_concrete_sound`:
    steps `EvalPlaceExpr` and `LPlaceWP` in lockstep via `evalPlace_pending_focus_p2` +
    `lval_getDiscriminant_live`, preserves `CharonLocalDomInv` via `ssb_evalPlaceExpr_localKeys_eq`,
    and closes `.GetDiscriminant mmPlace` from `EnumSwitchConcreteFocusHyp`. -/
theorem mkEvalEnumDiscrConcreteSound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ac)
    {ci : AstCallerInfo T ac} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hstmtToSwitchOp : ∀ d brs, stmtWf (.Switch d brs) →
      checkOperandAstWf krate fd sc.ctx.aliasFuel d.scrutinee = true)
    (hfoc : EnumSwitchConcreteFocusHyp hrwf ci TermPost extHook stmtWf)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (t : SymReadTarget)
    (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) (adtTy : SymTy)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy)
    (hsw : ∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl)
    (henum : isEnumPlaceTy ac.krate pl.ty.erase = true)
    (hpl_l : PlaceLowers ac.krate ac.ptrSize pc.bundle pl.erase mPlace)
    (hpl_i : PlaceInstCore T pc.bundle pc.env.prog ac.tbl ac.κ.monoEnv false mPlace mmPlace)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    (∀ env₁, Ψ env₁ -∗ CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extHook -∗ ∀ ty_m, Φ (.Int disc) ty_m) -∗
    LValWP ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ := by
  obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
  have hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true := by
    rcases hsw with ⟨d, brs, hs, hscrut⟩
    have hop := hstmtToSwitchOp d brs hs
    rw [hscrut] at hop
    simpa [checkOperandAstWf] using hop
  have hkeys : ∀ x, (Ω₁.getLocal? x).isSome = (Ω.getLocal? x).isSome :=
    ssb_evalPlaceExprRange_localKeys_eq hexpr_r
  iintro Hctrl Hwp Hk
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  have hdom₁ : CharonLocalDomInv Ω₁ fr := hdom.of_sameKeys hkeys
  iapply (LValWP_lupd_r ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (Φ := fun mv mty => LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv mty))) $$ [Hsim Hwp Hk]
  · iapply (lval_getDiscriminant_live ac.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid th mmPlace _ _ ?_) $$ [Hsim Hwp Hk]
    · iintro ⟨Hsim', Hwp', Hk'⟩
      subst hth
      iapply (LPlaceWP_lupd_r ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr_r hbounds hpl_l hpl_i _ Ψ)
        $$ Hsim' Hwp'
      iintro %env₁ %p_sub %subTy %_ Hψ HsimF
      ihave Hfoc := hfoc fr Ω₁ env₁ pl sp p_sub subTy t tyId vid disc fs adtTy
        hsw henum hbounds hres hread $$ HsimF
      iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
      iintro ⟨%variants, %discr_ty, %disc_e, %size, %align, %dq, %data, %hpure, Hpts, Hinb, Hclose⟩
      iexists variants, discr_ty, disc_e, size, align, dq, disc, data
      isplitr; · ipureintro; exact hpure
      isplitl [Hpts]; · iexact Hpts
      isplitl [Hinb]; · iexact Hinb
      iintro Hpts'
      ihave Hcl := Hclose $$ Hpts'
      iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
      iintro Hsim_out
      ihave Hctrl₁ := bsl_simInv_to_simInvCtrl hdom₁ $$ Hsim_out
      iapply Hk' $$ %env₁ Hψ Hctrl₁ %(.Int discr_ty)
    · iframe Hsim Hwp Hk
  · iintro %mv %mty Hlu; iexact Hlu

/-- Post-place-evaluation symbolic enum focus & `ExpandSymEnumBridge` obligation at `(p_sub, subTy)`
    for `SymEval.switchEnumSym` (`[MISMATCH-4]`, `CharonSimInvFocused`), after `mkExpandSymEnumSound`
    eliminates missing `env₁.vals`, `unpackVariant?`, and `enumBranches.find?` outcomes via `hpost_ub`. -/
def EnumSwitchSymFocusHyp
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ac)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (fr : StackFrame (BasicMem T)) (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_sub : MrPlace) (subTy : _root_.MiniRust.Ty)
    (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (enumBranches : List ExpandEnumBranch)
    (a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs))
    (vid : VariantId) (disc : Int) (fieldTys : List SymTy)
    (tup : rightProdType (fieldTys.map sc.ctx.carrier))
    (br : ExpandEnumBranch),
    (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
    isEnumPlaceTy ac.krate pl.ty.erase = true →
    PlaceBoundsOk Ω₁ sp →
    ResolvePlace Ω₁ sp h_scrut →
    (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
      h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) →
    ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
    env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum →
    sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
    enumBranches.find? (fun b => b.disc == disc) = some br →
    CharonSimInvFocused hrwf.base.placeStepPin sc ci TermPost .empty fr Ω₁ env₁ extHook pl sp p_sub subTy -∗
    LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ variants discr_ty disc_e size align dq data,
        ⌜subTy = .Enum variants discr_ty disc_e size align ∧
          subTy.Wf T pc.env.prog ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p_sub.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p_sub.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
          br ∈ enumBranches ∧ br.disc = disc ∧
          (∀ br' ∈ enumBranches, br'.disc = disc → br' = br) ∧
          (h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
            ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches) ∧
          ExpandSymEnumBridge sc ci.γt ci.γf fr Ω₁ h_scrut tyId σ rs ts cs trs
            enumBranches env₁ br fieldTys tup extHook⌝ ∗
        live_place_pts T pc.env p_sub dq (.Variant disc data) subTy ∗
        live_place_inbounds T p_sub size ∗
        (live_place_pts T pc.env p_sub dq (.Variant disc data) subTy -∗
          LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInv sc ci TermPost .empty fr Ω₁ env₁ extHook))))

/-- Stage-1 + Stage-2 + Stage-3 concrete reducer for `BodySoundLinkBundle.expandSymEnum_sound`:
    1. Steps `EvalPlaceExpr` and `LPlaceWP` in lockstep via `evalPlace_pending_focus_p2` +
       `lval_getDiscriminant_live` and eliminates UB `none` branches of `env₁.vals`, `unpackVariant?`,
       and `enumBranches.find?` via `hpost_ub`,
    2. Focuses the enum discriminant `(p_sub, subTy)` via `EnumSwitchSymFocusHyp`, and
    3. Executes the $N$-variant ghost state transition `(Ω₁, env₁) → (br.state, env_br)` via
       `StateRelSoundJoin.CharonStateInterp_expandSymEnum_withExtPin` while preserving
       `CharonLocalDomInv` across `ExpandSymEnum` via `bsl_expandSymEnum_localKeys_eq`. -/
theorem mkExpandSymEnumSound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ac)
    {ci : AstCallerInfo T ac} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstab : CharonExtPinExprStable sc extHook)
    (hstmtToSwitchOp : ∀ d brs, stmtWf (.Switch d brs) →
      checkOperandAstWf krate fd sc.ctx.aliasFuel d.scrutinee = true)
    (hfoc : EnumSwitchSymFocusHyp hrwf ci TermPost extHook stmtWf)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_scrut : SymHole)
    (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef)
    (enumBranches : List ExpandEnumBranch)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_scrut)
    (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
             h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (hsw : ∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl)
    (henum : isEnumPlaceTy ac.krate pl.ty.erase = true)
    (hpl_l : PlaceLowers ac.krate ac.ptrSize pc.bundle pl.erase mPlace)
    (hpl_i : PlaceInstCore T pc.bundle pc.env.prog ac.tbl ac.κ.monoEnv false mPlace mmPlace)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    (hpost_ub : ∀ env₁,
      (env₁.vals σ (.adt tyId rs ts cs trs) = none ∨
        (∃ a_enum, env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
          sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = none) ∨
        (∃ a_enum vid d p_ft,
          env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
          sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, p_ft) ∧
          enumBranches.find? (fun b => b.disc == d) = none)) →
      Ψ env₁ ⊢@{IProp GF} |={⊤}=> ⌜False⌝) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook -∗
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
          | _ => env₁).withVals (fun _ => Γ_br)) extHook -∗
      ∀ ty_m, Φ (.Int d) ty_m) -∗
    LValWP ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ := by
  obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
  have hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true := by
    rcases hsw with ⟨d, brs, hs, hscrut⟩
    have hop := hstmtToSwitchOp d brs hs
    rw [hscrut] at hop
    simpa [checkOperandAstWf] using hop
  have hkeys₁ : ∀ x, (Ω₁.getLocal? x).isSome = (Ω.getLocal? x).isSome :=
    ssb_evalPlaceExprRange_localKeys_eq hexpr_r
  iintro Hctrl Hwp Hk
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  have hdom₁ : CharonLocalDomInv Ω₁ fr := hdom.of_sameKeys hkeys₁
  iapply (LValWP_lupd_r ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (Φ := fun mv mty => LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv mty))) $$ [Hsim Hwp Hk]
  · iapply (lval_getDiscriminant_live ac.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid th mmPlace _ _ ?_) $$ [Hsim Hwp Hk]
    · iintro ⟨Hsim', Hwp', Hk'⟩
      subst hth
      iapply (LPlaceWP_lupd_r ac.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr_r hbounds hpl_l hpl_i _ Ψ)
        $$ Hsim' Hwp'
      iintro %env₁ %p_sub %subTy %_ Hψ HsimF
      cases ha : env₁.vals σ (.adt tyId rs ts cs trs) with
      | none =>
        iapply (LUpd_fupd ac.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave HF := hpost_ub env₁ (Or.inl ha) $$ Hψ
        imod HF with %hf
        exact False.elim hf
      | some a_enum =>
        cases hunp : sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
        | none =>
          iapply (LUpd_fupd ac.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
          ihave HF := hpost_ub env₁ (Or.inr (Or.inl ⟨a_enum, ha, hunp⟩)) $$ Hψ
          imod HF with %hf
          exact False.elim hf
        | some vdp =>
          rcases vdp with ⟨vid, disc, ⟨fieldTys, tup⟩⟩
          cases hfind : enumBranches.find? (fun b => b.disc == disc) with
          | none =>
            iapply (LUpd_fupd ac.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
            ihave HF := hpost_ub env₁ (Or.inr (Or.inr ⟨a_enum, vid, disc, ⟨fieldTys, tup⟩, ha, hunp, hfind⟩)) $$ Hψ
            imod HF with %hf
            exact False.elim hf
          | some br =>
            ihave Hfoc := hfoc fr Ω₁ env₁ pl sp p_sub subTy h_scrut tyId σ rs ts cs trs enumBranches
              a_enum vid disc fieldTys tup br hsw henum hbounds hres hread hex ha hunp hfind $$ HsimF
            iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
            iintro ⟨%variants, %discr_ty, %disc_e, %size, %align, %dq, %data,
              %⟨hsub, hwf_e, hb1, hb2, hb3, hbr_mem, hbr_d, hbr_u, halign, hbridge⟩,
              Hpts, Hinb, Hclose⟩
            iexists variants, discr_ty, disc_e, size, align, dq, disc, data
            isplitr; · ipureintro; exact ⟨hsub, hwf_e, hb1, hb2, hb3⟩
            isplitl [Hpts]; · iexact Hpts
            isplitl [Hinb]; · iexact Hinb
            iintro Hpts'
            ihave Hcl := Hclose $$ Hpts'
            iapply (LUpd_bind ac.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
            iintro Hsim_closed
            obtain ⟨Γ_br, hbind, hstep_br⟩ :=
              CharonStateInterp_expandSymEnum_withExtPin sc ci.γt ci.γf fr Ω₁ h_scrut
                tyId σ rs ts cs trs enumBranches env₁ hread hex halign ha hunp hbr_mem hbr_d extHook hbridge
            unfold CharonSimInv at Hsim_closed
            icases Hsim_closed with ⟨%hNoUb, Hcsi₁, Hpool₁, _⟩
            icases hstep_br $$ Hcsi₁ with ⟨%_, Hfupd_br⟩
            iapply (LUpd_fupd ac.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
            imod Hfupd_br with Hcsi_br
            imodintro
            have hdom_br : CharonLocalDomInv br.state fr :=
              hdom₁.of_sameKeys (bsl_expandSymEnum_localKeys_eq hex hbr_mem)
            ihave Hctrl_br : CharonSimInvCtrl sc ci TermPost fr br.state
                ((match h_scrut.read? Ω₁ with
                  | some (.symB _ _) =>
                    prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
                  | _ => env₁).withVals (fun _ => Γ_br)) extHook $$ [Hcsi_br Hpool₁]
            · unfold CharonSimInvCtrl
              isplitr; · ipureintro; exact hNoUb
              isplitr; · ipureintro; exact hdom_br
              iframe Hcsi_br Hpool₁
            iapply Hk' $$ %env₁ %a_enum %vid %disc %⟨fieldTys, tup⟩ %br %Γ_br [] Hψ Hctrl_br %(.Int discr_ty)
            ipureintro
            exact ⟨ha, hunp, hfind, hbr_mem, hbr_d, hbr_u, hbind⟩
    · iframe Hsim Hwp Hk
  · iintro %mv %mty Hlu; iexact Hlu

/-- Concrete proof of the `[MISMATCH-1]`-guarded `symState_fr_ret0` obligation:
    given `hwf : CharonFunStaticWf sc ac`, `st : AstState T ac ci ss` at `hth`, and
    `hret0 : (Ω.getLocal? 0).isSome = true`, extracts `ret_ptr`, `fr.func = ac.mfn`,
    and `specMapSorted fr.locals` directly from `cssi_ret_slot_ptr` + `ssb_astState_frame_props`. -/
theorem symState_fr_ret0_of_astState
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    {ci : AstCallerInfo T ac} {TermPost : TerminationInfo → IProp GF}
    {extHook : CharonExtPinHook T GF sc}
    {ss : List _root_.MiniRust.LLBC.Statement} (st : AstState T ac ci ss)
    (fr : StackFrame (BasicMem T))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (hret0 : (Ω.getLocal? 0).isSome = true) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook ⊢@{IProp GF}
      ∃ ret_ptr : ThinPointer (BasicProvenance Unit),
        ⌜fr.locals.get { raw := mkName 0 } = some ret_ptr ∧
          fr.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals⌝ ∗
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extHook := by
  have ⟨hfn, hsort⟩ := ssb_astState_frame_props st fr hth
  iintro Hctrl
  icases bsl_simInvCtrl_to_simInv_empty $$ Hctrl with ⟨%hdom, Hsim⟩
  icases cssi_ret_slot_ptr hwf fr Ω env_exec hret0 $$ Hsim with ⟨⟨%ret_ptr, %hget0⟩, Hsim'⟩
  ihave Hctrl' := bsl_simInv_to_simInvCtrl hdom $$ Hsim'
  iexists ret_ptr
  isplitr; · ipureintro; exact ⟨hget0, hfn, hsort⟩
  iexact Hctrl'

end SwitchScrutineeAndFrameAdapters

/-! ## Section 4: Concrete `BodySoundLinkBundle` & `mkSymEvalStmtsSound_concrete` (`M59..M63 → M65/M66`) -/

section ConcreteBodySoundLink

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Assemble `CallDagStageOps` concretely from `StateRelLeafHandlers` (for Stage-8
    `stateRel_sound`) and a Stage-1..7 `exec_call_core` implementation. -/
noncomputable def mkCallDagStageOps_concrete
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extHook : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (hrelSide : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    (hinst : fnEnv.instValid hvalid)
    (hnbox_of_callOracle :
      ∀ (fnOp : FnOperand) (entry : CallSpecEntry Eff krate hvalid.stdCtx),
        callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          fnOp = some entry →
        isShallowBoxDropCall krate fnOp = false)
    (exec_call_core :
      ∀ (fr : StackFrame (BasicMem T))
        {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest : SymState}
        {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
        {entry : CallSpecEntry Eff krate sc.ctx}
        {sp_dest : SymPlace}
        {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
        {argVals : List SymVal} {v_ret : SymVal}
        {it_args : SymExecEnv sc.ctx →
          _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
        (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
        {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
        (st : AstState T ac ci (.Call c.erase dest.erase uw.erase :: rest))
        (hsc_ctx : sc.ctx = hvalid.ctx),
        st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up } →
        (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
          (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
          sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
        isShallowBoxDropCall krate c.func = false →
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest →
        PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest h_destPre →
        noAliasedBoxDerefPtr Ω_destPre sp_dest = true → h_destPre.insideLoanShr = false →
        h_destPre.read? Ω_destPre = some v_old → v_old.hasNoLoansOrBorrows = true →
        placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest →
        h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs →
        EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args →
        ResolvePlace Ω_mid sp_dest h_destPost → h_destPost.insideLoanShr = false →
        entry.outputTy.eqUpToRegions τ_dest = true →
        h_destPost.write? Ω_mid v_ret = some Ω_dest →
        fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true →
        ∀ (Ψ_call : SymExecEnv sc.ctx → IProp GF),
          let hc := hsc_ctx.trans hcallees.hstd
          let e_std := callSpecEntryToStd hc entry
          let f_std := fun a_args =>
            cast (by simp only [CallSpecResult, e_std.hsigOut])
              (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
          (□ ▷ ∀ (fnName : FnName) (mfn : Function)
              (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
            ⌜hcallees.callResolvesTo c.func fnName ∧
              pc.env.prog.functions.get fnName = some mfn⌝ -∗
            lfn_spec pc TermPost mfn
              (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
          ▷ LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
            iprop(∃ env_exec : SymExecEnv sc.ctx,
              CharonSimInvCall sc ci TermPost fr Ω env_exec extHook ∗
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                (do
                  let env₀ ← it_dest env_exec
                  let (env₁, argTup) ← it_args env₀
                  let callRes ← entry.callModel argTup
                  pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
              (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ac ci rest),
                ⌜Thread.SameRuntime st.th st'.th ∧
                  st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                             state := .Enabled, unwind_payloads := ci.up }⌝ -∗
                Ψ_call env_call -∗
                CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extHook -∗
                LAstWP ac ci TermPost ci.entryMask rest post st')) -∗
          LAstWP ac ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st) :
    CallDagStageOps sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook where
  hinst               := hinst
  hnbox_of_callOracle := hnbox_of_callOracle
  stateRel_sound      := fun fr env_exec Ψ hrel =>
    stateRel_sound_call_of_leaves hκ relLeaves hrelSide fr env_exec Ψ hrel
  exec_call_core      := exec_call_core

/-- Assemble `StmtSoundDropHyp` concretely from 6-field `CharonStateOps.DropPlaceOps`
    (`DropPlaceOps.toDropPlaceOpsHyp` / `CharonStateOpsDropInst.mkDropPlaceOps`),
    `StateRelLeafHandlers`, and `DropLoweringAlignHyp`. -/
noncomputable def mkStmtSoundDropHyp_concrete
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extHook : CharonExtPinHook T GF sc}
    (hκ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_env : sc.env = hvalid.env)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (hrelSide : ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
      (env_exec : SymExecEnv sc.ctx),
      StateRelTraceSideCond sc ci.γt ci.γf fr hrel env_exec)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees) :
    StmtSoundDropHyp sc ac ci TermPost tbl fnEnv
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c _ => DropSpecOracle Eff krate c)
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm)
      extHook :=
  mkStmtSoundDropHyp sc ac ci TermPost tbl fnEnv hvalid callees
    (dropOps.toDropPlaceOpsHyp hNoUb)
    (dropStateRelSound_of_leaves hκ relLeaves hrelSide hNoUb)
    hsc_env hsc_ctx hsc_bridge hcallees dropAlign

/-- Unified Wave-3B/3C input record assembling all fields of `BodySoundLinkBundle` without
    re-proving any discharged Wave-3B/3C engine (`reorg_sound`, `stateRel_sound`,
    `basic_stmt_sound`, `evalBool_scrut_sound`, `evalIntOrChar_scrut_sound`,
    `hswitch_bool_ty`, `hswitch_bool_tgt`, `hswitch_int_tgt`, or `dropHyp`). -/
structure BodySoundLinkInputs
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Type 2 where
  hwf             : CharonFunStaticWf sc ac
  hrwf            : CharonRvalStaticWf sc ac
  hsc_env         : sc.env = hvalid.env
  hsc_bridge      : HEq sc.bridge hvalid.bridge
  hinst           : fnEnv.instValid hvalid
  hNoUb           : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝
  hstab           : CharonExtPinExprStable sc extHook
  hunsizeStab     : CharonExtPinUnsizeMutStable sc extHook
  hclosed         : StmtPredClosed stmtWf
  hbodyWf         : ∀ s ∈ (fd.body.map (fun sb => sb.body.statements)).getD [], stmtWf s
  hstmtToDropAst  : ∀ pl fnPtr kind uw, stmtWf (.Drop pl fnPtr kind uw) →
    fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true
  hstmtToCallAst  : ∀ c dest uw, stmtWf (.Call c dest uw) →
    fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true
  hstmtToRval     : ∀ dest rv,
    (LLBC.isLoweredBoxTy krate.erase dest.ty.erase = false ∨
      ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) →
    stmtWf (.Assign dest rv) →
    checkRvalAstWf krate fd sc.ctx.aliasFuel rv dest.ty = true ∧
    ∃ pty, LLBC.TyLowers krate.erase 8 pc.bundle dest.ty.erase pty
  hstmtToSwitchOp : ∀ d brs, stmtWf (.Switch d brs) →
    checkOperandAstWf krate fd sc.ctx.aliasFuel d.scrutinee = true
  hstmtToAssertOp : ∀ a uw, stmtWf (.Assert a uw) →
    fdOperandAstWf krate fd sc.ctx.aliasFuel a.cond = true
  hdropArg        : ∀ cfg, sc.dropRoot? = some cfg →
    1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
    ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty
  hrefId          : ∀ (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid : VariantId) (disc : Int),
    dest.ty = .Adt ref →
    placeSymTy? krate sc.ctx.aliasFuel dest = some (.adt tid rs ts cs trs) →
    variantDiscriminant? pc.bundle ref.id vid = .ok disc →
    ref.id = tid
  reorgLeaves     : ReorgFreezeLeafHandlers sc extHook
  relLeaves       : StateRelLeafHandlers sc extHook
  hrelStaticOk    : StateRelStaticSideOk sc
  dropOps         : DropPlaceOps sc ac ci TermPost .empty extHook :=
    mkDropPlaceOps hwf ci TermPost .empty hstab
  dropAlign       : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees
  hnbox_oracle    :
    ∀ (fnOp : FnOperand) (entry : CallSpecEntry Eff krate hvalid.stdCtx),
      callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        fnOp = some entry →
      isShallowBoxDropCall krate fnOp = false
  exec_call_core  :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest : SymState}
      {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
      {entry : CallSpecEntry Eff krate sc.ctx}
      {sp_dest : SymPlace}
      {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
      {argVals : List SymVal} {v_ret : SymVal}
      {it_args : SymExecEnv sc.ctx →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
      (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
      {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ac ci (.Call c.erase dest.erase uw.erase :: rest))
      (hsc : sc.ctx = hvalid.ctx),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest →
      PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest h_destPre →
      noAliasedBoxDerefPtr Ω_destPre sp_dest = true → h_destPre.insideLoanShr = false →
      h_destPre.read? Ω_destPre = some v_old → v_old.hasNoLoansOrBorrows = true →
      placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest →
      h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs →
      EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args →
      ResolvePlace Ω_mid sp_dest h_destPost → h_destPost.insideLoanShr = false →
      entry.outputTy.eqUpToRegions τ_dest = true →
      h_destPost.write? Ω_mid v_ret = some Ω_dest →
      fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true →
      ∀ (Ψ_call : SymExecEnv sc.ctx → IProp GF),
        let hc := hsc.trans hcallees.hstd
        let e_std := callSpecEntryToStd hc entry
        let f_std := fun a_args =>
          cast (by simp only [CallSpecResult, e_std.hsigOut])
            (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
        (□ ▷ ∀ (fnName : FnName) (mfn : Function)
            (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
          ⌜hcallees.callResolvesTo c.func fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          lfn_spec pc TermPost mfn
            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
              sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
        ▷ LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvCall sc ci TermPost fr Ω env_exec extHook ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do
                let env₀ ← it_dest env_exec
                let (env₁, argTup) ← it_args env₀
                let callRes ← entry.callModel argTup
                pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
            (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ac ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Ψ_call env_call -∗
              CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extHook -∗
              LAstWP ac ci TermPost ci.entryMask rest post st')) -∗
        LAstWP ac ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st
  enumConcreteFocus : EnumSwitchConcreteFocusHyp hrwf ci TermPost extHook stmtWf
  enumSymFocus      : EnumSwitchSymFocusHyp hrwf ci TermPost extHook stmtWf
  hswitch_enum_ty   : CharonSwitchEnumTyHyp sc ac ci TermPost extHook stmtWf
  hswitch_enum_m    : CharonSwitchEnumMHyp ac ci stmtWf

/-- Assemble all fields of `StmtSoundCallDag.BodySoundLinkBundle` concretely from
    `BodySoundLinkInputs`. -/
noncomputable def mkBodySoundLinkBundle
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ac}
    {TermPost : TerminationInfo → IProp GF}
    {tbl : MonoTables} {fnEnv : CrateFnEnv T GF Eff pc krate}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {callees : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees}
    {hsc_ctx : sc.ctx = hvalid.ctx}
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (inp : BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook stmtWf) :
    BodySoundLinkBundle sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook stmtWf where
  hclosed := inp.hclosed
  hbodyWf := inp.hbodyWf
  hstmtToDropAst := inp.hstmtToDropAst
  hstmtToCallAst := inp.hstmtToCallAst
  reorg_sound fr env_exec Φ hreorg :=
    reorg_sound_ctrl_of_leaves inp.hrwf.base.hκ inp.reorgLeaves fr env_exec Φ hreorg
  basic_stmt_sound fr rest st laPost Φ_s hbasic hstmtWf hth hsym :=
    mkBasicStmtSound_ctrl inp.hwf inp.hrwf inp.hdropArg inp.hrefId ci TermPost
      inp.hstab inp.hunsizeStab inp.reorgLeaves inp.relLeaves
      (fun fr _ _ _ hrel env_exec => inp.hrelStaticOk.traceSideCond ci.γt ci.γf fr hrel env_exec)
      inp.hstmtToRval fr rest st laPost Φ_s hbasic hstmtWf hth hsym
  evalBool_scrut_sound fr th hth Ω Ω₁ env_exec op v_s it_s mOp mmOp hcond hstmtOp hop hvi Φ Ψ :=
    mkEvalBoolScrutSound inp.hrwf.base inp.hstab inp.hstmtToSwitchOp inp.hstmtToAssertOp
      fr th hth Ω Ω₁ env_exec op v_s it_s mOp mmOp hcond hstmtOp hop hvi Φ Ψ
  evalIntOrChar_scrut_sound fr th hth Ω Ω₁ env_exec op v_s ity it_s mScrut mmScrut hcond hsw hscrut hvi Φ Ψ :=
    mkEvalIntOrCharScrutSound inp.hrwf inp.hstab inp.hstmtToSwitchOp fr th hth Ω Ω₁ env_exec op v_s ity it_s
      mScrut mmScrut hcond hsw hscrut hvi Φ Ψ
  evalEnumDiscr_concrete_sound fr th hth Ω Ω₁ env_exec pl sp t tyId vid disc fs adtTy
      it_pl mPlace mmPlace hexpr hbounds hres hread hsw henum hpl_l hpl_i Φ Ψ :=
    mkEvalEnumDiscrConcreteSound inp.hrwf inp.hstab inp.hstmtToSwitchOp inp.enumConcreteFocus fr th hth
      Ω Ω₁ env_exec pl sp t tyId vid disc fs adtTy it_pl mPlace mmPlace
      hexpr hbounds hres hread hsw henum hpl_l hpl_i Φ Ψ
  expandSymEnum_sound fr th hth Ω Ω₁ env_exec pl sp h_scrut tyId σ rs ts cs trs
      enumBranches it_pl mPlace mmPlace hexpr hbounds hres hread hex hsw henum hpl_l hpl_i Φ Ψ hpost_ub :=
    mkExpandSymEnumSound inp.hrwf inp.hstab inp.hstmtToSwitchOp inp.enumSymFocus fr th hth
      Ω Ω₁ env_exec pl sp h_scrut tyId σ rs ts cs trs enumBranches it_pl mPlace mmPlace
      hexpr hbounds hres hread hex hsw henum hpl_l hpl_i Φ Ψ hpost_ub
  dropHyp :=
    mkStmtSoundDropHyp_concrete sc ac ci TermPost tbl fnEnv hvalid callees hcallees
      inp.hrwf.base.hκ inp.hsc_env hsc_ctx inp.hsc_bridge inp.hNoUb
      inp.dropOps inp.relLeaves
      (fun fr _ _ _ hrel env_exec => inp.hrelStaticOk.traceSideCond ci.γt ci.γf fr hrel env_exec)
      inp.dropAlign
  callStageOps :=
    mkCallDagStageOps_concrete sc ac ci TermPost tbl fnEnv hvalid callees hcallees
      inp.hrwf.base.hκ inp.relLeaves
      (fun fr _ _ _ hrel env_exec => inp.hrelStaticOk.traceSideCond ci.γt ci.γf fr hrel env_exec)
      inp.hinst inp.hnbox_oracle inp.exec_call_core
  hswitch_bool_ty  := (charonSwitchTriplet_of_krate_eq sc ac ci inp.hrwf.base.hkrate).1
  hswitch_bool_tgt := (charonSwitchTriplet_of_krate_eq sc ac ci inp.hrwf.base.hkrate).2.1
  hswitch_int_tgt  := (charonSwitchTriplet_of_krate_eq sc ac ci inp.hrwf.base.hkrate).2.2
  hswitch_enum_ty  := inp.hswitch_enum_ty
  hswitch_enum_m   := inp.hswitch_enum_m

/-- Concrete whole-body `SymEvalStmtsSoundHyp` linker invoking `StmtSoundCallDag.mkSymEvalStmtsSound`
    over `mkBodySoundLinkBundle` (`M59..M63 → FnSoundDropGlue.SymEvalStmtsSoundHyp`). -/
theorem mkSymEvalStmtsSound_concrete
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (inputsOf :
      ∀ (ci : AstCallerInfo T ac)
        (hsc_ctx : sc.ctx = hvalid.ctx)
        (hcallees_sc : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
        (_hac_krate : ac.krate = krate.erase)
        (_hac_fd : ac.fd = fd.erase)
        (_hκ : sc.env.hκ.toInstCtx = ac.κ)
        (_hmsp : sc.MSpecs = MSpecs)
        (_hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝),
        BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees_sc hsc_ctx extHook stmtWf) :
    SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees extHook :=
  mkSymEvalStmtsSound sc ac TermPost tbl MSpecs fnEnv hvalid callees extHook
    (fun ci hsc_ctx hcallees_sc hac_krate hac_fd hκ hmsp hNoUb =>
      mkBodySoundLinkBundle (inputsOf ci hsc_ctx hcallees_sc hac_krate hac_fd hκ hmsp hNoUb))

end ConcreteBodySoundLink

/-! ## Section 5: Per-Function & Whole-Crate Linkers (`SafePolyFnCert`, `Mode2FnCert`, `CrateVerificationBundle`, `M78`) -/

section WholeCrateConcreteLinkers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Per-instantiation Mode-1 / Mode-2 linking payload pairing `(sc, ac, extStable)` with
    `BodySoundLinkInputs` (for `mkSymEvalStmtsSound_concrete`), `CalleeSpecsSound`, and
    `FnInitAndFinalHyp` (e.g. built via `FnSoundInitAndFinalExit.mkFnInitAndFinalHyp_of_decompAndPureExit`). -/
structure PolyFnInstLinkWitness
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    {krate : Crate} (fnEnv : CrateFnEnv T GF Eff pc krate)
    {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (opaqueAdts : List TypeDeclId) (initRes : InitSymResult)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (mfn : Function) : Type 2 where
  sc         : CharonStateCtx T GF Eff pc krate fd
  ac         : AstFunCtx T GF pc SemCtx.empty
  extStable  : CharonExtPinHook T GF sc → Prop := fun _ => True
  stmtWf     : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True
  hsglob     : sc.sglob = sglob
  hmfn       : ac.mfn = mfn
  hkrate     : ac.krate = krate.erase
  hfd        : ac.fd = fd.erase
  hctx       : sc.ctx = hvalid.ctx
  hopaque    : sc.opaqueAdts = opaqueAdts
  hsglobSig  : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
  hκ         : sc.env.hκ.toInstCtx = ac.κ
  hmspecs    : sc.MSpecs = MSpecs
  hcallees   : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees
  bodyInputs :
    ∀ (extHook : CharonExtPinHook T GF sc), extStable extHook →
      ∀ (ci : AstCallerInfo T ac)
        (hsc_ctx : sc.ctx = hvalid.ctx)
        (hcallees_sc : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
        (_hac_krate : ac.krate = krate.erase)
        (_hac_fd : ac.fd = fd.erase)
        (_hκ : sc.env.hκ.toInstCtx = ac.κ)
        (_hmsp : sc.MSpecs = MSpecs)
        (_hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝),
        BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees_sc hsc_ctx extHook stmtWf
  initFinal  :
    FnInitAndFinalHyp hvalid opaqueAdts initRes sc ac TermPost MSpecs fnEnv.opaqueSpec
      info hinf hadt extStable

/-- Assemble `FnSoundTop.SafePolyFnCert` concretely for a Mode-1 polymorphic function `e ∈ fnEnv.safeFns`,
    wiring `mkSymEvalStmtsSound_concrete` directly into `SafePolyFnCert.forInst`. -/
noncomputable def mkSafePolyFnCert
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CratePolyFnEntry Eff krate)
    (opaqueAdts : List TypeDeclId)
    (callees : CalleeSpecTable Eff krate e.fd e.adtMap e.aliasFuel)
    (bc : BorrowChecksCharonGen krate e.fd e.adtMap e.aliasFuel e.fModel opaqueAdts callees e.l1Env)
    (witOf :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (fnName : FnName) (mfn : Function),
        tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        PolyFnInstLinkWitness pc sglob tbl TermPost MSpecs fnEnv opaqueAdts bc.initRes
          callees e.info e.hinf hvalid hadt mfn) :
    SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e where
  opaqueAdts := opaqueAdts
  callees    := callees
  bc         := bc
  forInst hvalid hinst hadt fnName mfn hkey hfn :=
    let w := witOf hvalid hinst hadt fnName mfn hkey hfn
    ⟨w.sc, w.ac, w.extStable,
      ⟨⟨w.hsglob, w.hmfn, w.hkrate, w.hfd, w.hctx, w.hopaque, w.hsglobSig, w.hκ, w.hmspecs,
        fun extHook hext =>
          mkSymEvalStmtsSound_concrete w.sc w.ac TermPost tbl MSpecs fnEnv hvalid callees extHook
            (w.bodyInputs extHook hext)⟩⟩,
      w.hcallees, w.initFinal⟩

/-- Assemble `FnSoundTop.Mode2FnCert` concretely for a Mode-2 function `e ∈ fnEnv.mode2Fns`,
    wiring `mkSymEvalStmtsSound_concrete` directly into `Mode2FnCert.forInst`. -/
noncomputable def mkMode2FnCert
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CrateMode2FnEntry Eff krate)
    (hinf_inst : inferSigSlots? krate e.aliasFuel e.fd_inst =
      some (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (opaqueAdts : List TypeDeclId)
    (callees : CalleeSpecTable Eff krate e.fd_inst e.adtMap e.aliasFuel)
    (bc : BorrowChecksCharonGen krate e.fd_inst e.adtMap e.aliasFuel
      (mode2PolyITreeModel e hinf_inst) opaqueAdts callees e.l1Env)
    (witOf :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (mfn : Function),
        pc.env.prog.functions.get e.fnName = some mfn →
        PolyFnInstLinkWitness pc sglob tbl TermPost MSpecs fnEnv opaqueAdts bc.initRes callees
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)
          hinf_inst hvalid hadt mfn) :
    Mode2FnCert pc sglob tbl TermPost MSpecs krate fnEnv e where
  hinf_inst  := hinf_inst
  opaqueAdts := opaqueAdts
  callees    := callees
  bc         := bc
  forInst hvalid hinst hadt mfn hfn :=
    let w := witOf hvalid hinst hadt mfn hfn
    ⟨w.sc, w.ac, w.extStable,
      ⟨⟨w.hsglob, w.hmfn, w.hkrate, w.hfd, w.hctx, w.hopaque, w.hsglobSig, w.hκ, w.hmspecs,
        fun extHook hext =>
          mkSymEvalStmtsSound_concrete w.sc w.ac TermPost tbl MSpecs fnEnv hvalid callees extHook
            (w.bodyInputs extHook hext)⟩⟩,
      w.hcallees, w.initFinal⟩

/-- Assemble `FnSoundTop.CrateDropGlueCert` (`.sizedCert`) concretely for a sized
    `e ∈ fnEnv.dropGlues` via `FnSoundDropGlue.crateDropGlue_fn_sound_concrete` +
    `mkSymEvalStmtsSound_concrete` (`[P1-DG-2]`). -/
noncomputable def mkCrateDropGlueCert_sized
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CrateDropGlueEntry T GF Eff pc)
    (hFuel : BundleFuelStable T pc.bundle)
    (hsized : e.H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hmk : e.metaKind = .None)
    {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {dropModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {opaqueAdts : List TypeDeclId}
    {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      dropModel opaqueAdts calleeSpecs l1Env)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv calleeSpecs)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (forCall :
      ∀ (mfn : Function) (p : MrPlace) (a : e.H.HiTy),
        pc.env.prog.functions.get e.fnName = some mfn →
        Σ (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty),
          PLift (sc.sglob = sglob ∧ ac.mfn = mfn ∧ ac.krate = krate.erase ∧ ac.fd = fd.erase ∧
            sc.ctx = hvalid.ctx ∧ sc.opaqueAdts = opaqueAdts ∧
            HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
            sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = MSpecs ∧
            ac.mfn.locals.get ac.mfn.ret = some MiniRust.unitTy ∧
            (∃ argLoc, ac.mfn.args = [argLoc] ∧
              ac.mfn.locals.get argLoc = some (.Ptr (.Raw e.metaKind))) ∧
            (Ty.Ptr (.Raw e.metaKind)).Wf T pc.env.prog ∧
            ∃ (hres_ty : sc.env.resolve? ty = some e.H),
              (∀ (a_l1 : sc.ctx.carrier ty) (a_hi : e.H.HiTy),
                sc.bridge.rel ty e.H hres_ty a_l1 a_hi →
                dropModel hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
                  (cast (by rw [‹sc.ctx = hvalid.ctx›, hcallees.hstd]; rfl) a_l1) =
                  e.H.dropItree a_hi) ∧
              InstCtxDeinitOk sc.env.hκ.toInstCtx) ×
          DropGlueEntryInit sc ty ptrLoan v_init bc.Ω₀ e.H e.metaKind p a ×
          (∀ (ci : AstCallerInfo T ac)
            (hsc_ctx : sc.ctx = hvalid.ctx)
            (hcallees_sc : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv calleeSpecs)
            (_hac_krate : ac.krate = krate.erase)
            (_hac_fd : ac.fd = fd.erase)
            (_hκ : sc.env.hκ.toInstCtx = ac.κ)
            (_hmsp : sc.MSpecs = MSpecs)
            (_hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝),
            BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid calleeSpecs hcallees_sc hsc_ctx
              (fun _ _ _ _ _ _ _ _ _ _ => True) stmtWf)) :
    CrateDropGlueCert pc sglob tbl TermPost MSpecs krate fnEnv e :=
  .sizedCert hsized hmk fun mfn p a Ψ hNoUb hfn => by
    rcases forCall mfn p a hfn with
      ⟨sc, ac,
        ⟨⟨hsglob, hmfn, hkrate, hfd, hctx, hopaque, hsglobSig, hκ, hmspecs,
          hmfn_ret, hargLoc, hwf_ptr, hres_ty, hdrop_eq, hDeinit⟩⟩,
        init, bodyInputs⟩
    rw [← hsglob, ← hmfn]
    exact crateDropGlue_fn_sound_concrete hFuel bc sc ac tbl MSpecs TermPost hNoUb fnEnv e hvalid
      p a Ψ hsized hmk hkrate hfd hctx hopaque hsglobSig hκ hmspecs hcallees
      hmfn_ret hargLoc hwf_ptr hres_ty hdrop_eq hDeinit init
      (mkSymEvalStmtsSound_concrete sc ac TermPost tbl MSpecs fnEnv hvalid calleeSpecs
        (fun _ _ _ _ _ _ _ _ _ _ => True) bodyInputs)

/-- Assemble `FnSoundTop.CrateVerificationBundle` directly across all 6 `CrateFnEnv` categories. -/
def mkCrateVerificationBundle
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (safeCert : ∀ e ∈ fnEnv.safeFns, SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e)
    (externCert : ∀ e ∈ fnEnv.externFns,
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = e.adtMap)
          (fnName : FnName) (mfn : Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
          ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          lfn_wp pc TermPost mfn
            (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec))
    (mode2Cert : ∀ e ∈ fnEnv.mode2Fns, Mode2FnCert pc sglob tbl TermPost MSpecs krate fnEnv e)
    (dropGlueCert : ∀ e ∈ fnEnv.dropGlues, CrateDropGlueCert pc sglob tbl TermPost MSpecs krate fnEnv e)
    (shallowBoxDropCert : ∀ e ∈ fnEnv.shallowBoxDrops,
      ∀ (mfn : Function) (p_b : MrPlace),
        pc.env.prog.functions.get e.fnName = some mfn →
        sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b))
    (rawUnsafeCert : ∀ fnName spec, (fnName, spec) ∈ fnEnv.rawUnsafeSpecs →
      ∀ mfn, pc.env.prog.functions.get fnName = some mfn →
        sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_wp pc TermPost mfn spec) :
    CrateVerificationBundle pc sglob tbl TermPost MSpecs krate fnEnv where
  hNoUb              := hNoUb
  safeCert           := safeCert
  externCert         := externCert
  mode2Cert          := mode2Cert
  dropGlueCert       := dropGlueCert
  shallowBoxDropCert := shallowBoxDropCert
  rawUnsafeCert      := rawUnsafeCert

/-- End-to-end `M66 → M78` bridge: discharges `LinkedCrate.CrateFnSpecsSoundHyp` directly
    from a `CrateVerificationBundle` via `FnSoundTop.crateFnSpecsCharon_sound`, ready to plug
    into `LinkedCharonCrate.allSpecsSound` (`M78` → `M79` `AeneasAdequacy`). -/
theorem crateFnSpecsSoundHyp_of_verificationBundle
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (vb : CrateVerificationBundle pc sglob tbl TermPost MSpecs krate fnEnv) :
    CrateFnSpecsSoundHyp pc sglob tbl TermPost MSpecs krate fnEnv :=
  crateFnSpecsCharon_sound pc sglob tbl TermPost MSpecs krate fnEnv vb

end WholeCrateConcreteLinkers

/-! ## Section 6: Silent Kernel Sanity Canaries (`private example`) -/

section BodySoundLinkerCanaries

private noncomputable example : @mkReorgWithEnvSoundHyp = @mkReorgWithEnvSoundHyp := rfl
private noncomputable example : @mkStateRelWithEnvSoundHyp = @mkStateRelWithEnvSoundHyp := rfl
private noncomputable example : @reorg_sound_ctrl_of_leaves = @reorg_sound_ctrl_of_leaves := rfl
private noncomputable example : @stateRel_sound_call_of_leaves = @stateRel_sound_call_of_leaves := rfl
private noncomputable example : @mkEvalRvalSoundHyp_concrete = @mkEvalRvalSoundHyp_concrete := rfl
private noncomputable example : @mkStmtSoundBasicHyp_concrete = @mkStmtSoundBasicHyp_concrete := rfl
private noncomputable example : @mkBasicStmtSound_ctrl = @mkBasicStmtSound_ctrl := rfl
private noncomputable example : @mkEvalBoolScrutSound = @mkEvalBoolScrutSound := rfl
private noncomputable example : @mkEvalIntOrCharScrutSound = @mkEvalIntOrCharScrutSound := rfl
private noncomputable example : @mkEvalEnumDiscrConcreteSound = @mkEvalEnumDiscrConcreteSound := rfl
private noncomputable example : @mkExpandSymEnumSound = @mkExpandSymEnumSound := rfl
private noncomputable example : @symState_fr_ret0_of_astState = @symState_fr_ret0_of_astState := rfl
private noncomputable example : @mkBodySoundLinkBundle = @mkBodySoundLinkBundle := rfl
private noncomputable example : @mkSymEvalStmtsSound_concrete = @mkSymEvalStmtsSound_concrete := rfl
private noncomputable example : @mkSafePolyFnCert = @mkSafePolyFnCert := rfl
private noncomputable example : @mkMode2FnCert = @mkMode2FnCert := rfl
private noncomputable example : @mkCrateDropGlueCert_sized = @mkCrateDropGlueCert_sized := rfl
private noncomputable example : @mkCrateVerificationBundle = @mkCrateVerificationBundle := rfl
private noncomputable example : @crateFnSpecsSoundHyp_of_verificationBundle = @crateFnSpecsSoundHyp_of_verificationBundle := rfl

end BodySoundLinkerCanaries

end Aeneas.IrisWP
