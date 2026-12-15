/-
  Phase-2 Concrete Place & Statement Core Infrastructure
  (`Aeneas.IrisWP.CharonStateOpsPlaceCore`, Wave-3B/3C `M57`/`M58`).

  Target module path: `Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore`
  Imports:
  - `Proofs.Aeneas.IrisWP.CharonStateOps` (`CharonStateOps_p2_stage.lean`)
  - `Proofs.Aeneas.IrisWP.OwnStatePlaceHole`
  - `Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon`
  - `Proofs.Aeneas.IrisWP.OwnStateSlotRes`
  - `Proofs.Aeneas.IrisWP.OwnValReorgAux`
  - `Proofs.LLBC.ExprValWP`, `Proofs.LLBC.AstTactics`, `Proofs.LLBC.CallWP`

  Incorporates all Round-1/Batch-6 audit fixes:
  - `[P1-7]`: `CharonStateInterpPending` / `CharonSimInvPending` (`PendingRuntimeMatch` coupled
    inside `∃ wit`), `cspi_popPending_shrFrac_conservation` (`stateShrFracSumPhys` &
    `stateShrFracSumSym` conservation when popping a loan-free pending anon `u_pend := Ω.freshAnon`
    into `h_dest : SymHole`).
  - `[P1-8]`: `cspi_findLoanShr_preserves_snap_of_noLoanShr_write` &
    `cspi_anonMutPayloads_congr_noLoanShr` preserving `EvalSymVal` and `AnonMutPayloads` even when
    writing a sibling field of a tuple/ADT containing `.loanShr ℓ snap`.
  - `[P1-9]` & `[P1-B2]`: Deletes `HasHolePlace`-restricted `deinitHole_decode`; general `.Deinit`
    uses linear `resolvePlace_focus_wf` (covering `.localHole`, `&mut [T]` slice elements,
    `*Box<T>`, `*(&mut T)`) + `compat_ownPlace_bot_iff` + `lstmt_deinit_uninit_live`.
  - `[P1-10]`: Deletes global `sglob_literal_only` (which refuted `CharonFunStaticWf` whenever a
    crate registered a `.lazy` static such as `SpinMutex`); literal backing (`eg.backing = .literal ..`)
    is returned locally only for `gid`s lowered directly as 0-step global places/constants.
  - `[P1-11]`: Call-site `shallowBoxDrop_ast_exec` matching `DropPlaceOps.shallowBoxDrop_exec` and
    `ShallowBoxDropAstExecP2` (avoiding universal quantification over all `innerMrTy : MiniRust.Ty`).
  - `[P1-B1]`: ZERO persistent `□ LPlaceWP` / `□ LValWP` (`emp ⊢ LPlaceWP` is `False` on `*p` &
    `a[i]`)! Replaces `operandPtrMetadata_inv`, `placeTrace_lplaceWP`, `resolvePlace_focus_wf`,
    `readCopy_focus_wf`, `copyDynStatic_decode`, and `destPre_place_stable` with linear
    context-threading (`P_pl_ctx ∗ NaPool`) contracts and synchronous lockstep projection rules.
  - Phase-2 `wit.vals_symB`: Completely eliminates `SymBEntryEvalValsIndep` via
    `CharonStateInterpBody_evacuateSyms` + `wit.vals_symB`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.OwnValReorgAux
import Proofs.LLBC.ExprValWP
import Proofs.LLBC.AstTactics
import Proofs.LLBC.CallWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg hiding TypePattern FnPtr
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonFunStaticWf` & Linear Expression-Lowering Contracts -/

section StaticWfContracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Pure static alignment record for a single LLBC local `loc` in `(sc, ctx)`. -/
structure CharonLocalStaticInfo
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty)
    (loc : LocalId) (τ : SymTy) : Type where
  pty     : PolyTyId
  rty     : ResolvedTy
  sz      : Size
  al      : Align
  hpty    : sc.localPty? loc = some pty
  hmemPf  : (loc, pty) ∈ ctx.pf.locals
  hcompat : (loc ≠ 1 ∨ sc.dropRoot? = none) → SymTyAppCompat sc.env τ (TyApp.ofPoly ctx.κ pty)
  hres    : ctx.κ.resolvePoly? pty false 64 = .ok rty
  hlay    : rty.ty.layout? T = some (.Sized sz al)
  hwf     : rty.ty.Wf T pc.env.prog
  hmfn    : ctx.mfn.locals.get ⟨mkName loc⟩ = some rty.ty
  hretEq  : loc = 0 → ctx.mfn.ret = ⟨mkName 0⟩

/-- Pure static `HiTypeEnv` / `HiCarrierBridge` structural resolution invariants holding for
    `ValidHiInst`, consumed by `OwnValReorgAux.OwnValLoanFrac_evalSymVal_to_hiOwnRel`. -/
structure CharonHiEnvBridgeWf
    (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  eraseRes :
    ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true →
      sc.env.resolve? τ₁ = sc.env.resolve? τ₂
  eraseCoh :
    ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H)
      (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
      sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b
  patternTy :
    ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty
  tupResolves :
    ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs
  structResolves :
    ∀ id rs ts cs trs fieldTys H,
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
      sc.env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs
  enumResolves :
    ∀ id vid disc rs ts cs trs vd fieldTys H,
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel =
        some (vd, fieldTys) →
      sc.env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem)
        (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
        H = enumHiTyRelWithSem vars hne enumSem br ∧
        FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields

/-- Pure static scalar value correlation between `(s, a_l1)` and MiniRust `(mv, ty_mr)`. -/
def CharonScalarStaticRel (sc : CharonStateCtx T GF Eff pc krate fd) :
    (s : ScalarTy) → sc.ctx.carrier (.scalar s) → MrValue → _root_.MiniRust.Ty → Prop
  | .Bool, a, mv, ty =>
    mv = .Bool (cast sc.ctx.carrier_bool a) ∧ ty = .Bool
  | .Integer (.Unsigned uty), a, mv, ty =>
    mv = .Int (cast (sc.ctx.carrier_uint uty) a).val ∧ ty = .Int (UIntTy.toMiniIntType T uty)
  | .Integer (.Signed ity), a, mv, ty =>
    mv = .Int (cast (sc.ctx.carrier_int ity) a).val ∧ ty = .Int (IntTy.toMiniIntType T ity)
  | .Char, a, mv, ty =>
    mv = .Int (Int.ofNat (cast sc.ctx.carrier_char a).toNat) ∧ ty = IntType.charType
  | .Float _, _, _, _ => False

/-- Runtime witness slice indexing `placeStepPin` (`[P0-PIN-WIT]`): captures `(L, S, llbcLoc, llbcAnon)`
    so `placeStepPin` distinguishes distinct heap pointers `Box<T>` holding identical Rust values. -/
structure CharonPlaceValWit (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) : Type 2 where
  L        : LLBC.Loan → LLBC.Loan
  S        : ShrLoanPin T GF Eff pc
  llbcLoc  : LocalId → LLBCVal
  llbcAnon : LLBC.Unnamed → LLBCVal

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
def CharonStateWit.placeValWit {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) : CharonPlaceValWit T GF Eff pc :=
  ⟨wit.L, wit.S, wit.llbcLoc, wit.llbcAnon⟩

/-- Witness-pinned `CharonSimInvPending` at explicit `wit` so `placeStep_lockstep_wf` and
    `placeStep_lockstep_p2` couple `placeStepPin wit.placeValWit` with the exact post-step witness. -/
noncomputable def CharonSimInvPendingAt
    (sc : CharonStateCtx T GF Eff pc krate fd) {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (pending : List (PendingEntry T))
    (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω (pending.map Prod.fst)) env_exec)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    (CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω (pending.map Prod.fst) env_exec wit extPinHook ∗
      PendingRuntimeMatch sc ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
        wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω pending) ∗
    NaPool ci.γt (↑unsyncN) ∗
    extPin.pinInv)

theorem CharonSimInvPendingAt.toPending
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω (pending.map Prod.fst)) env_exec)
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInvPendingAt sc ci TermPost extPin fr Ω pending env_exec wit extPinHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook := by
  unfold CharonSimInvPendingAt CharonSimInvPending CharonStateInterpPending
  iintro ⟨%hNoUb, ⟨Hbody, Hpend⟩, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hbody Hpend]; · { iexists wit; iframe Hbody Hpend }
  iframe Hpool Hext

/-- Linear expression, place, and statement lowering contracts for `(sc, ctx)` (`Type 2`).
    Contains ZERO persistent `□ LPlaceWP` / `□ LValWP` (`[P1-B1]`), ZERO global
    `sglob_literal_only` (`[P1-10]`), ZERO `HasHolePlace` `deinitHole_decode` (`[P1-9]`),
    `CharonPlaceValWit`-indexed `placeStepPin` (`[P0-PIN-WIT]`), and call-site-scoped
    `shallowBoxDrop_ast_exec` (`[P1-11]`). -/
structure CharonExprLoweringWf
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty) : Type 2 where
  /-- Persistent place-step trace witness indexed by `CharonPlaceValWit` connecting a lockstep
      `EvalPlaceExprAt` step at `Ω₁` to its resolved `(p_mr, ty_mr)`. -/
  placeStepPin :
    CharonPlaceValWit T GF Eff pc → StackFrame (BasicMem T) → SymState →
      MiniRust.LLBC.Reg.Place → SymPlace → MrPlace → _root_.MiniRust.Ty → IProp GF
  placeStepPin_persistent :
    ∀ vw fr Ω₁ pl sp p_mr ty_mr,
      Persistent (PROP := IProp GF) (placeStepPin vw fr Ω₁ pl sp p_mr ty_mr)
  placeStepPin_agree :
    ∀ vw fr Ω₁ pl sp p₁ ty₁ p₂ ty₂,
      placeStepPin vw fr Ω₁ pl sp p₁ ty₁ ∗ placeStepPin vw fr Ω₁ pl sp p₂ ty₂ ⊢@{IProp GF}
        ⌜p₁ = p₂ ∧ ty₁ = ty₂⌝
  /-- Every lowered LLBC `Ty` (`TyLowers`) that resolves in `ctx.κ` has a compatible `TyApp.ofPoly`
      when `SymTy.ofLLBCTy?` succeeds (`[P0-TYLOWERS-RESOLVES]`). -/
  tyLowers_compat :
    ∀ (llbcTy : MiniRust.LLBC.Reg.Ty) (pty : PolyTyId) (τ : SymTy),
      TyLowers ctx.krate ctx.ptrSize pc.bundle llbcTy.erase pty →
      (∃ rty, ctx.κ.resolvePoly? pty false 64 = .ok rty) →
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel llbcTy).map (·.substRegion RegionVar.normalizeSig) = some τ →
      SymTyAppCompat sc.env τ (TyApp.ofPoly ctx.κ pty)
  /-- Every `SymTyAppCompat sc.env τ t` resolves at fuel 64 to a well-formed MiniRust `ResolvedTy`. -/
  compat_resolves_wf :
    ∀ (τ : SymTy) (t : TyApp),
      SymTyAppCompat sc.env τ t →
      ∃ rty : ResolvedTy,
        TyApp.TraitRefsWf T pc.env.prog t ∧
        TyAppNoCycleStubs t ∧
        TyApp.resolve? T pc ctx.κ t false 64 = .ok rty ∧
        rty.ty.Wf T pc.env.prog
  /-- Region-erased equality preserves resolved MiniRust `Ty` and `ownPlace`/`shrPlace`/`ownNoAddr`/`concretizesApp`. -/
  compat_eqUpToRegions :
    ∀ {τ₁ τ₂ : SymTy} {t₁ t₂ : TyApp} {rty₁ rty₂ : ResolvedTy},
      τ₁.eqUpToRegions τ₂ = true →
      SymTyAppCompat sc.env τ₁ t₁ →
      SymTyAppCompat sc.env τ₂ t₂ →
      TyApp.resolve? T pc ctx.κ t₁ false 64 = .ok rty₁ →
      TyApp.resolve? T pc ctx.κ t₂ false 64 = .ok rty₂ →
      rty₁.ty = rty₂.ty ∧
      rty₁.pointee = rty₂.pointee ∧
      (∀ γt p v, (evalTyAppPreds ctx.κ t₁).ownPlace γt p v ⊣⊢@{IProp GF}
        (evalTyAppPreds ctx.κ t₂).ownPlace γt p v) ∧
      (∀ γt q p v, (evalTyAppPreds ctx.κ t₁).shrPlace γt q p v ⊣⊢@{IProp GF}
        (evalTyAppPreds ctx.κ t₂).shrPlace γt q p v) ∧
      (∀ γt v, (evalTyAppPreds ctx.κ t₁).ownNoAddr γt v ⊣⊢@{IProp GF}
        (evalTyAppPreds ctx.κ t₂).ownNoAddr γt v) ∧
      (∀ v mv, concretizesApp ctx.κ t₁ v mv 64 ⊣⊢@{IProp GF}
        concretizesApp ctx.κ t₂ v mv 64) ∧
      (∀ L Γ Γ_symB S γt F v_sym v_llbc,
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v_sym τ₁ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ Γ_symB S γt F v_sym τ₂ v_llbc)
  /-- `SymTyAppCompat.ownPlace_to_hiSem` (`[P1-1]`, `[P0-HISEM-RESOLVEDTY]`, `[P0-SLICE-COH]`):
      `t` resolves to `rty` agreeing on `(ty, pointee)` with `H.semInterp.resolvedTy`, and for sized
      types `evalTyAppPreds ctx.κ t` agrees with `H.semInterp`. -/
  compat_hiSem_eq :
    ∀ {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc},
      SymTyAppCompat sc.env τ t →
      sc.env.resolve? τ = some H →
      (∃ rty : ResolvedTy,
        TyApp.resolve? T pc ctx.κ t false 64 = .ok rty ∧
        rty.ty = H.semInterp.resolvedTy.ty ∧
        rty.pointee = H.semInterp.resolvedTy.pointee) ∧
      (H.semInterp.resolvedTy.pointee.layout.isSized = true →
        (∀ γt p v, (evalTyAppPreds ctx.κ t).ownPlace γt p v ⊣⊢@{IProp GF}
          H.semInterp.ownPlace γt p v) ∧
        (∀ γt q p v, (evalTyAppPreds ctx.κ t).shrPlace γt q p v ⊣⊢@{IProp GF}
          H.semInterp.shrPlace γt q p v) ∧
        (∀ γt v, (evalTyAppPreds ctx.κ t).ownNoAddr γt v ⊣⊢@{IProp GF}
          H.semInterp.ownNoAddr γt v) ∧
        (∀ v mv, concretizesApp ctx.κ t v mv 64 ⊣⊢@{IProp GF}
          H.semInterp.concretizes v mv))
  /-- `SymTyAppCompat.ownPlace_bot_iff` (`[P1-1]`): sized `.bot` place ownership is `live_place_pts_uninit`. -/
  compat_ownPlace_bot_iff :
    ∀ {τ : SymTy} {t : TyApp} {rty : ResolvedTy},
      SymTyAppCompat sc.env τ t →
      TyApp.resolve? T pc ctx.κ t false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      ∀ γt p, (evalTyAppPreds ctx.κ t).ownPlace γt p .bot ⊣⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) rty.ty
  /-- Combine `H.ownRel` + `(evalTyAppPreds ctx.κ t).ownPlace` into `H.ownHiPlace`, and convert
      `H.deinitPlace p` back to `(evalTyAppPreds ctx.κ t).ownPlace γt p .bot` (`[P0-SLICE-COH]`). -/
  compat_ownPlace_to_ownHiPlace :
    ∀ {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc},
      SymTyAppCompat sc.env τ t →
      sc.env.resolve? τ = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true →
      (∀ γt p a_hi v_llbc,
        H.ownRel γt a_hi v_llbc ∗ (evalTyAppPreds ctx.κ t).ownPlace γt p v_llbc ⊢@{IProp GF}
          H.ownHiPlace γt p a_hi v_llbc) ∧
      (∀ γt p, H.deinitPlace p ⊢@{IProp GF} (evalTyAppPreds ctx.κ t).ownPlace γt p .bot)
  /-- Sealed `CharonStateInterpBody`-guarded `StorageDead` deinitialization (`[P1-2]`):
      extracts `(wit.llbcLoc loc).hasNoLoans = true` for loan-free `v_sym` (`v_sym.hasLoans = false`)
      and, when `v_sym.isPlainOrBot = false`, splits `ownValPlace` into `live_place_pts_uninit` plus
      either Mode-B `ownValNoAddrAppOpt` (`optApp = some t_u`, e.g. `v_sym.srHasNoBot = true`) or
      Mode-A `AnonValMutPayloads` (`optApp = none`, covering partially-moved borrow-bearing tuples/ADTs). -/
  ownValPlace_deinit_of_loanFrac :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt Ω env_exec)
      {extPinHook : CharonExtPinHook T GF sc}
      {loc : LocalId} {v_sym : SymVal},
      InstCtxDeinitOk ctx.κ →
      (loc ≠ 1 ∨ sc.dropRoot? = none) →
      Ω.getLocal? loc = some (.live v_sym) →
      v_sym.hasLoans = false →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPinHook ⊢@{IProp GF}
        ⌜(wit.llbcLoc loc).hasNoLoans = true⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPinHook ∗
        (⌜v_sym.isPlainOrBot = false⌝ -∗
          ∀ (id : AllocId) (ba : Address) (pty : PolyTyId) (rty : ResolvedTy)
            (sz : Size) (al : Align) (τ_loc : SymTy),
            ⌜sc.localTy? loc = some τ_loc ∧
              sc.localPty? loc = some pty ∧
              SymTyAppCompat sc.env τ_loc (TyApp.ofPoly ctx.κ pty) ∧
              ctx.κ.resolvePoly? pty false 64 = .ok rty ∧
              rty.ty.layout? T = some (.Sized sz al)⌝ -∗
            ownValPlace ctx.κ γt (stackPlace id ba) pty (wit.llbcLoc loc) ==∗
              ∃ optApp : Option TyApp,
                live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) rty.ty ∗
                match optApp with
                | some t_u =>
                  ⌜SymTyAppCompat sc.env τ_loc t_u⌝ ∗
                  ownValNoAddrAppOpt ctx.κ γt t_u (wit.llbcLoc loc)
                | none =>
                  AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                    sc.opaqueAdts sc.sglobSig Ω env_exec (fun _ => []) v_sym τ_loc (wit.llbcLoc loc))
  /-- `[P1-10]`: Static global uniqueness, table-to-signature coverage, & signature backing
      WITHOUT global `sglob_literal_only`. -/
  sglob_loans_nodup :
    sc.sglob.LoansNodup
  tbl_global_sglobSig :
    ∀ gid, (ctx.tbl.globalOfId gid).isSome = true → (sc.sglobSig gid).isSome = true
  sglobSig_backed :
    ∀ gid entry, sc.sglobSig gid = some entry →
      ∃ (eg : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc)
        (hresH : sc.env.resolve? entry.symTy = some eg.H),
        eg ∈ sc.sglob.entries ∧
        eg.staticLoan = entry.loanId ∧
        eg.symTy = entry.symTy ∧
        sc.bridge.rel entry.symTy eg.H hresH entry.layer1 eg.hiVal
  /-- Non-`.PtrMetadata`, non-packed-subslice `.Copy pl` / `.Move pl` operands lower to `.Load mmPl`. -/
  operandLoad_inv :
    ∀ (pl : _root_.MiniRust.LLBC.Place) (isCopy : Bool) (mOp : PolyValueExpr) (mmOp : ValueExpr),
      (∀ base, pl.kind ≠ .Projection base .PtrMetadata) →
      packedSubsliceInfoAny? ctx.krate pl = none →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle (if isCopy then .Copy pl else .Move pl) mOp →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
      ∃ mPl mmPl,
        mOp = .Load mPl ∧
        mmOp = .Load mmPl ∧
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPl ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPl mmPl
  /-- `[P1-B1]` + `[XM-EPO-1]` + `[P0-PIN-WIT]` Synchronous lockstep `EvalPlaceExprRange` + `LPlaceWP` rule:
      steps `LPlaceWP ... mmPlace` and `it_pl` in lockstep from `(Ω, env_exec)` to `(Ω₁, env₁)`,
      witnessing post-step `wit₁` and emitting `placeStepPin wit₁.placeValWit` coupled with
      `CharonSimInvPendingAt ... wit₁`. -/
  placeStep_lockstep_wf :
    ∀ (pending : List (PendingEntry T))
      (fr : StackFrame (BasicMem T))
      {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
      {s₀ s₁ : SymId} (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr) (isAddrOf : Bool)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      (∀ {Ωa Ωb : SymState}, Ωb.abs = Ωa.abs → Ωb.staticLoans = Ωa.staticLoans →
        ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
          extPinHook Ωa L S slotRes U edges ectx F_abs shrReqs extShrRetired →
          extPinHook Ωb L S slotRes U edges ectx F_abs shrReqs extShrRetired) →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl →
      (∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false) →
      PlaceBoundsOk Ω₁ sp →
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
      PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace →
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ (wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω₁ (pending.map Prod.fst)) env₁)
         p_mr ty_mr,
        ⌜(∀ σ ∈ (pushPendingAnons Ω₁ (pending.map Prod.fst)).allSyms, ∀ τ,
            env₁.vals.sym σ τ = env_exec.vals.sym σ τ) ∧
          (∀ ℓ ∈ (pushPendingAnons Ω₁ (pending.map Prod.fst)).allLoans, ∀ τ,
            env₁.vals.stat ℓ τ = env_exec.vals.stat ℓ τ) ∧
          env₁.innerOrigin = env_exec.innerOrigin⌝ -∗
        Ψ env₁ -∗
        placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω₁ (pending.map Prod.fst)) pl sp p_mr ty_mr -∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω₁ pending env₁ wit₁ extPinHook -∗
        Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
        mmPlace Φ
  /-- `[P1-9]` + `[P1-B1]` + `[P1-B2]` + `[P1-4]` + `[XM-EPO-1]` + `[P1-1]` Linear `ResolvePlace`
      `.localHole x C` focusing (leaving `OwnAnonSlots` and `OwnAnonPolyVals` untouched outside `P_pl_ctx`
      and imposing zero `hasNoOuterUnsafeCell` / `freeze` requirements on `v_sub`): -/
  localHole_focus_wf :
    ∀ (fr : StackFrame (BasicMem T)) (Ω₁ : SymState)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (F_loc : LocalId → BorShrFracMap)
      (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
      (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (x : LocalId) (C : SymValCtx) (v_hole : SymVal) (τ_pl : SymTy)
      (γt : LLBCThreadId) (γf : GName) (F_upd : CoPset),
      StateWF krate sc.opaqueAdts sc.ext Ω₁ →
      symPlaceMatchesPlace pl sp = true →
      PlaceBoundsOk Ω₁ sp →
      ResolvePlace Ω₁ sp (.localHole x C) →
      (noAliasedBoxDerefPtr Ω₁ sp = true ∨
        ∃ s, τ_pl = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v_hole (.scalar s) = true) →
      C.insideLoanShr = false →
      (SymHole.localHole x C).read? Ω₁ = some v_hole →
      placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl →
      sc.sglob.inv ∗
      OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω₁ ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω₁ ∗
      LoanPlaceBounds T loanTy? ⊢@{IProp GF}
      LUpd1 ctx.κ γt γf ⊤ F_upd
        (iprop(∃ (p_mr : MrPlace) (t_sub : TyApp) (rty_sub : ResolvedTy) (v_sub : LLBCVal)
            (P_pl_ctx : IProp GF),
          ⌜SymTyAppCompat sc.env τ_pl t_sub ∧
            TyApp.TraitRefsWf T pc.env.prog t_sub ∧
            TyAppNoCycleStubs t_sub ∧
            TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub ∧
            rty_sub.pointee.layout.isSized = true ∧
            rty_sub.ty.Wf T pc.env.prog ∧
            (v_hole.isBot = false → v_hole.hasLoans = false → v_hole.srHasNoBot = true →
              v_sub ≠ .bot ∧ v_sub.hasNoLoans = true ∧ v_sub.hasNoBot = true) ∧
            (v_hole.hasLoans = false → v_sub.hasNoLoans = true)⌝ ∗
          PlaceInboundsForTy T rty_sub.ty p_mr ∗
          placeStepPin ⟨L, S, llbcLoc, llbcAnon⟩ fr Ω₁ pl sp p_mr rty_sub.ty ∗
          P_pl_ctx ∗
          (evalTyAppPreds ctx.κ t_sub).ownPlace γt p_mr v_sub ∗
          OwnValLoanFrac sc.env L Γ Γ_symB S γt ((F_loc x).atCtx C) v_hole τ_pl v_sub ∗
          (∀ (Ω₂ : SymState) (v_new : SymVal) (v_sub' : LLBCVal)
             (Γ' : SymValTypedEnv T GF Eff pc) (F_sub' : BorShrFracMap),
            ⌜(SymHole.localHole x C).write? Ω₁ v_new = some Ω₂ ∧
              (∀ bp ∈ boxDerefPtrPlacesInVal v_new, bp ∈ Ω₁.allBoxDerefPtrPlaces) ∧
              (∀ p_h v_in, v_sub' = .box p_h v_in →
                (∃ inner_s, v_new = .box inner_s) ∨
                (∃ σ ty_b, v_new = .sym σ ty_b) ∨
                (∃ σ ty_b, v_new = .symB σ ty_b)) ∧
              (∀ σ H_s a_s, Γ.Binds σ H_s a_s → Γ'.Binds σ H_s a_s) ∧
              (∀ σ, σ ∈ Ω₁.allSyms → Γ'.get? σ = Γ.get? σ) ∧
              (∀ σ_b e σ, Ω₁.containsSymB σ_b → Γ_symB.get? σ_b = some e →
                (e.valSym.containsSym σ = true ∨ e.inner.containsPlainSym σ = true) →
                Γ'.get? σ = Γ.get? σ)⌝ -∗
            P_pl_ctx -∗
            (evalTyAppPreds ctx.κ t_sub).ownPlace γt p_mr v_sub' -∗
            OwnValLoanFrac sc.env L Γ' Γ_symB S γt F_sub' v_new τ_pl v_sub' -∗
            LUpd1 ctx.κ γt γf ⊤ F_upd
              (iprop(∃ (llbcLoc₂ : LocalId → LLBCVal),
                OwnLocalSlots sc.env L Γ' Γ_symB S γt γf fr
                  sc.localTy? sc.localPty? sc.argCount
                  (fun y => if y = x then (F_loc x).plugCtx C F_sub' else F_loc y) sc.dropRoot? llbcLoc₂ Ω₂ ∗
                BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₂ llbcAnon Ω₂)))))
  /-- Pure static enum variant tag layout decoding (`SetDiscriminant` on a fieldless variant `vid`). -/
  setDiscriminant_decode :
    ∀ {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl}
      {ref : MiniRust.LLBC.Reg.TypeDeclRef} {vid : VariantId} {disc : Int}
      {t_sub : TyApp} {rty_sub : ResolvedTy},
      SymTyAppCompat sc.env (.adt tid rs ts cs trs) t_sub →
      TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
      (krate.typeDecls[tid]?).join = some td →
      td.kind = .Enum variants →
      variants[vid]? = some vd →
      vd.fields = [] →
      ref.id = tid →
      variantDiscriminant? pc.bundle ref.id vid = .ok disc →
      ∀ (γt : LLBCThreadId) (p : MrPlace) (v_sub : LLBCVal),
        v_sub.hasNoLoans = true →
        PlaceInboundsForTy T rty_sub.ty p ∗
          (evalTyAppPreds ctx.κ t_sub).ownPlace γt p v_sub ⊢@{IProp GF}
          ∃ mrVariants discr_ty disc0 size align var data,
            ⌜rty_sub.ty = .Enum mrVariants discr_ty disc0 size align ∧
              mrVariants.get disc = some var ∧
              align.isAligned p.ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
            live_place_pts T pc.env p (.own 1) data var.ty ∗
            live_place_inbounds T p size ∗
            (∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
               (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc),
              live_place_pts T pc.env p (.own 1) (.Variant disc data) rty_sub.ty -∗
                ∃ v_sub' : LLBCVal,
                  ⌜v_sub' ≠ .bot ∧ v_sub'.hasOuterLoan = false ∧
                    (∀ p_h v_in, v_sub' ≠ .box p_h v_in)⌝ ∗
                  (evalTyAppPreds ctx.κ t_sub).ownPlace γt p v_sub' ∗
                  concretizesApp ctx.κ t_sub v_sub' (.Variant disc data) 64 ∗
                  OwnValLoanFrac sc.env L Γ Γ_symB S γt BorShrFracMap.empty
                    (.variant tid vid vd.discriminant.value []) (.adt tid rs ts cs trs) v_sub')
  /-- Static `BoxDerefTransmute` raw-pointer assignment decoding (`assign_boxDerefTransmute_stmt`). -/
  boxDerefTransmute_decode :
    ∀ (fr : StackFrame (BasicMem T)) (Ω Ω₂ Ω₃ : SymState)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (anonTy? : LLBC.Unnamed → Option SymTy)
      (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
      (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
      (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
      {dest srcPlace boxPlace boxPl : MiniRust.LLBC.Reg.Place} {op : MiniRust.LLBC.Reg.Operand}
      {elem : MiniRust.LLBC.Reg.ProjectionElem} {sp boxSp : SymPlace}
      {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {x : LocalId} {C : SymValCtx} {h_box : SymHole} {v_old inner : SymVal}
      {innerTy τ_dest : SymTy} {rk : RefKind}
      {mDest : PolyPlaceExpr} {tgt : PolyTyId} {innerVal : PolyValueExpr}
      {mmDest : PlaceExpr} {mmRval : ValueExpr}
      (γt : LLBCThreadId) (γf : GName)
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (tid : ThreadId) (F_mask : CoPset)
      (callers : SpecList (StackFrame (BasicMem T)))
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      StateWF krate sc.opaqueAdts sc.ext Ω₂ →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp Ω₂ it_pl →
      extractBoxPlaceAndTy? krate sc.ctx.aliasFuel op = some (boxPl, boxSp, innerTy) →
      PlaceBoundsOk Ω boxSp →
      ResolvePlace Ω boxSp h_box →
      h_box.read? Ω = some (.box inner) →
      PlaceBoundsOk Ω₂ sp →
      ResolvePlace Ω₂ sp (.localHole x C) →
      (noAliasedBoxDerefPtr Ω₂ sp = true ∧
        noAliasedBoxDerefPtrInVal (.boxDerefPtr boxSp innerTy) sp = true) →
      C.insideLoanShr = false →
      (SymHole.localHole x C).read? Ω₂ = some v_old →
      v_old.hasNoLoansOrBorrows = true →
      placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest →
      (SymTy.rawPtr innerTy rk).eqUpToRegions τ_dest = true →
      (SymHole.localHole x C).write? Ω₂ (.boxDerefPtr boxSp innerTy) = some Ω₃ →
      (op = .Copy srcPlace ∨ op = .Move srcPlace) →
      srcPlace.kind = .Projection boxPlace elem →
      ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty.erase = true ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace.erase mBox ∧ innerVal = .Load mBox) ∨
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase innerVal) →
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest →
      TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase tgt →
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
        (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval →
      sc.sglob.inv ∗
      OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω₂ ∗
      OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₂ ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω₂ ∗
      LoanPlaceBounds T loanTy? ∗
      NaPool γt (↑unsyncN) ⊢@{IProp GF}
      LStmtWP ctx.κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F_mask F_mask
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        (.Assign mmDest mmRval)
        (fun th1 => iprop(
          ⌜th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
          ∃ (repl : LLBCVal → LLBCVal) (p_heap : MrPlace),
            OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr
              sc.localTy? sc.localPty? sc.argCount
              (fun y => if y = x then (F_loc x).plugCtx C BorShrFracMap.empty else F_loc y)
              sc.dropRoot?
              (fun y => if y = x then repl (.rawPtr p_heap.ptr) else llbcLoc y) Ω₃ ∗
            OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₂ ∗
            BoxDerefPtrCoherence sc.env fr sc.localPty?
              (fun y => if y = x then repl (.rawPtr p_heap.ptr) else llbcLoc y) llbcAnon Ω₃ ∗
            NaPool γt (↑unsyncN)))
  /-- Static `OwnLocalSlots` exit teardown (`extract_return_slots` at `Return` terminator). -/
  returnSlots_decode :
    ∀ (fr : StackFrame (BasicMem T)) (Ω : SymState)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
      {v_ret : SymVal} (ci : AstCallerInfo T ctx)
      (TermPost : TerminationInfo → IProp GF),
      fr.func = ctx.mfn →
      LLBC.IrisExt.specMapSorted fr.locals →
      (∀ l p, fr.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩) →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.getLocal? 0 = some (.live v_ret) →
      v_ret.isOwnedReturned = true →
      (∀ x v, x ≠ 0 → Ω.getLocal? x = some (.live v) → v.hasNoLoansOrBorrows = true) →
      OwnLocalSlots sc.env L Γ Γ_symB S ci.γt ci.γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω ∗
      NaPool ci.γt (↑unsyncN) ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
            (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
            (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit))) (D_core : IProp GF),
          ⌜List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots) ∧
            ret_local_ptr.provenance = some (ret_id, ()) ∧
            ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
            ci.callee_ret_ty.Wf T pc.env.prog ∧
            (iprop(D_core ∗ NaPool ci.γt (↑unsyncN)) ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                {{ fun () => iprop(D_core ∗ NaPool ci.γt (↑unsyncN)) }})⌝ ∗
          val_valid T pc.env ret_val ci.callee_ret_ty ∗
          D_core ∗
          NaPool ci.γt (↑unsyncN) ∗
          stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
            ret_val ci.callee_ret_ty ∗
          listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots))
  /-- Static pointer-metadata, `PlaceInboundsFor`, and `Thread.ExtendsLocals` `LPlaceWP` lifting
      for `Drop` glue argument places (`dropPlace_glue_focus`, `M61`). -/
  dropGluePlace_meta_ok :
    ∀ {vw : CharonPlaceValWit T GF Eff pc}
      {fr : StackFrame (BasicMem T)} {Ω₁ : SymState} {sp : SymPlace}
      {th th1 : Thread (BasicMem T)} {pl : MiniRust.LLBC.Reg.Place}
      {pt : PolyTyId} {mk : PointerMetaKind}
      {mPlace : PolyPlaceExpr} {argPlace : PlaceExpr}
      {ty : SymTy} {t_sub : TyApp} {rty_sub : ResolvedTy} {H : HiTyRel T GF Eff pc}
      {p_mr : MrPlace}
      (γt : LLBCThreadId) (γf : GName)
      (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
      (tid : ThreadId) (F_mask : CoPset),
      Thread.ExtendsLocals th th1 →
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt →
      PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace →
      resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk →
      sc.env.resolve? ty = some H →
      SymTyAppCompat sc.env ty t_sub →
      TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub →
      (∀ Φ,
        LPlaceWP ctx.κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F_mask F_mask th argPlace Φ ⊢@{IProp GF}
          LPlaceWP ctx.κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F_mask F_mask th1 argPlace Φ) ∧
      (PlaceInboundsForTy T rty_sub.ty p_mr ∗
        placeStepPin vw fr Ω₁ pl sp p_mr rty_sub.ty ⊢@{IProp GF}
        ⌜PlaceMetaOkFor mk p_mr ∧ p_mr.aligned = true ∧ p_mr.ptr.thin_pointer.addr ≠ 0 ∧
          SpecInt.inBounds p_mr.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          validRawPtrMeta pc.env mk p_mr.ptr.metadata⌝ ∗
        PlaceInboundsFor H p_mr)
  /-- Static `SymValTypedForEval` extraction from `ownPlace ∗ OwnValLoanFrac` on any plain `v`
      (unconditionally true across all resolved `HiTyRel`s, including `.rawPtr`/`.boxDerefPtr`
      and both `dropCalleeNeedsDropTotal? = .ok true` and `.ok false`). -/
  ownVal_plain_typedForEval :
    ∀ {v : SymVal} {ty : SymTy} {t_sub : TyApp} {H : HiTyRel T GF Eff pc}
      {p_mr : MrPlace} {v_sub : LLBCVal}
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (vals : SymValEnv sc.ctx) (γt : LLBCThreadId) (F : BorShrFracMap),
      sc.env.resolve? ty = some H →
      SymTyAppCompat sc.env ty t_sub →
      v.isPlain = true →
      v.srHasNoBot = true →
      valMatchesErasedTy krate sc.opaqueAdts v ty = true →
      (evalTyAppPreds ctx.κ t_sub).ownPlace γt p_mr v_sub ∗
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v ty v_sub ⊢@{IProp GF}
      ⌜SymValTypedForEval krate sc.opaqueAdts sc.ctx vals v ty⌝ ∗
      (evalTyAppPreds ctx.κ t_sub).ownPlace γt p_mr v_sub ∗
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F v ty v_sub
  /-- `[P1-11]` + `[P1-4]` Call-site-scoped 2-statement shallow `Box::drop` AST slice execution
      (aligned 1-for-1 with `DropPlaceOps.shallowBoxDrop_exec`: `.Assign` takes a language step
      before `.Call`, stripping `▷` on both `□ ▷ ∀ fnName ...` and `▷ LUpd1`). -/
  shallowBoxDrop_ast_exec :
    ∀ (callResolvesTo : FnOperand → FnName → Prop)
      (fr : StackFrame (BasicMem T))
      (Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState)
      (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : MiniRust.LLBC.Reg.Call) (uw : MiniRust.LLBC.Reg.Block)
      (rest : List _root_.MiniRust.LLBC.Statement) (post : LAstPost T GF)
      (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
      (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
      (sp_b sp_dest : SymPlace) (tmpLoc : LocalId)
      (x_b : LocalId) (C_b : SymValCtx) (x_d : LocalId) (C_d : SymValCtx)
      (innerTy : SymTy) (v_tmp_old v_dest_old : SymVal),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      isShallowBoxDropCall krate c.func = true →
      c.args = [.Move tmpPl] →
      PlaceBoundsOk Ω_b sp_b → ResolvePlace Ω_b sp_b (.localHole x_b C_b) →
      noAliasedBoxDerefPtr Ω_b sp_b = true → C_b.insideLoanShr = false →
      placeSymTy? krate sc.ctx.aliasFuel bPl = some (.box innerTy) →
      (SymHole.localHole x_b C_b).read? Ω_b = some (.box (.bot innerTy)) →
      PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc) →
      ResolvePlace Ω_tmp (.ofLocal tmpLoc) (.localHole tmpLoc .hole) →
      noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true →
      (∃ ρ, placeSymTy? krate sc.ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut)) →
      (SymHole.localHole tmpLoc .hole).read? Ω_tmp = some v_tmp_old →
      v_tmp_old.hasNoLoansOrBorrows = true →
      (SymHole.localHole x_b C_b).write? Ω_tmp (.bot (.box innerTy)) = some Ω₁ →
      (SymHole.localHole tmpLoc .hole).write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂ →
      PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest (.localHole x_d C_d) →
      noAliasedBoxDerefPtr Ω_destPre sp_dest = true → C_d.insideLoanShr = false →
      placeSymTy? krate sc.ctx.aliasFuel destPl = some .unit →
      (SymHole.localHole x_d C_d).read? Ω_destPre = some v_dest_old →
      v_dest_old.hasNoLoansOrBorrows = true →
      (SymHole.localHole x_d C_d).write? Ω_destPre (.tuple []) = some Ω₃ →
      ⊢@{IProp GF}
        iprop((□ ▷ ∀ (fnName : FnName) (mfn_sh : Function) (H_box H_in : HiTyRel T GF Eff pc) (p_b : MrPlace),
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
          (iprop(∃ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
              (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
              (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
              (llbcAnon : LLBC.Unnamed → LLBCVal)
              (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
              (P_frame : IProp GF),
            ⌜StateWF krate sc.opaqueAdts sc.ext Ω_b ∧
              StateWF krate sc.opaqueAdts sc.ext Ω_tmp⌝ ∗
            sc.sglob.inv ∗
            OwnLocalSlots sc.env L Γ Γ_symB S ci.γt ci.γf fr
              sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω_tmp ∗
            BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω_tmp ∗
            LoanPlaceBounds T loanTy? ∗
            NaPool ci.γt (↑unsyncN) ∗
            P_frame ∗
            (∀ (fr_mid : StackFrame (BasicMem T)) (repl_b : LLBCVal → LLBCVal),
              let F_loc₁ := fun y => if y = x_b then (F_loc x_b).plugCtx C_b BorShrFracMap.empty else F_loc y
              let llbcLoc₁ := fun y => if y = x_b then repl_b .bot else llbcLoc y
              let F_loc₂ := fun y => if y = tmpLoc then BorShrFracMap.empty else F_loc₁ y
              let llbcLoc₂ := fun y => if y = tmpLoc then .bot else llbcLoc₁ y
              iprop(OwnLocalSlots sc.env L Γ Γ_symB S ci.γt ci.γf fr_mid
                sc.localTy? sc.localPty? sc.argCount F_loc₂ sc.dropRoot? llbcLoc₂ Ω₂ -∗
              BoxDerefPtrCoherence sc.env fr_mid sc.localPty? llbcLoc₂ llbcAnon Ω₂ -∗
              NaPool ci.γt (↑unsyncN) -∗
              P_frame -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
                (iprop(∃ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
                    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
                    (F_loc_d : LocalId → BorShrFracMap) (llbcLoc_d : LocalId → LLBCVal)
                    (llbcAnon' : LLBC.Unnamed → LLBCVal)
                    (loanTy'? : LLBC.Loan → Option _root_.MiniRust.Ty)
                    (P_frame' : IProp GF),
                  ⌜StateWF krate sc.opaqueAdts sc.ext Ω_destPre⌝ ∗
                  OwnLocalSlots sc.env L' Γ' Γ_symB' S' ci.γt ci.γf fr_mid
                    sc.localTy? sc.localPty? sc.argCount F_loc_d sc.dropRoot? llbcLoc_d Ω_destPre ∗
                  BoxDerefPtrCoherence sc.env fr_mid sc.localPty? llbcLoc_d llbcAnon' Ω_destPre ∗
                  LoanPlaceBounds T loanTy'? ∗
                  NaPool ci.γt (↑unsyncN) ∗
                  P_frame' ∗
                  (∀ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest)
                     (repl_d : LLBCVal → LLBCVal),
                    ⌜Thread.SameRuntime st.th st'.th ∧
                      st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                                 state := .Enabled, unwind_payloads := ci.up }⌝ -∗
                    OwnLocalSlots sc.env L' Γ' Γ_symB' S' ci.γt ci.γf fr'
                      sc.localTy? sc.localPty? sc.argCount
                      (fun y => if y = x_d then (F_loc_d x_d).plugCtx C_d BorShrFracMap.empty else F_loc_d y)
                      sc.dropRoot?
                      (fun y => if y = x_d then repl_d (.tuple []) else llbcLoc_d y) Ω₃ -∗
                    BoxDerefPtrCoherence sc.env fr' sc.localPty?
                      (fun y => if y = x_d then repl_d (.tuple []) else llbcLoc_d y) llbcAnon' Ω₃ -∗
                    NaPool ci.γt (↑unsyncN) -∗
                    P_frame' -∗
                    LAstWP ctx ci TermPost ci.entryMask rest post st'))))))) -∗
        LAstWP ctx ci TermPost ci.entryMask
          (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st)

/-- Static function-entry invariant bundle for `(sc, ctx)` (`Type 2` carrying `exprWf`). -/
structure CharonFunStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty) : Type 2 where
  hkrate             : ctx.krate = krate.erase
  hfd                : ctx.fd = fd.erase
  hptr8              : ctx.ptrSize = 8
  hPtrBytes8         : (Target.ptrSize T).bytesNat = 8
  hWidePtrWf         : Target.WidePtrWf T
  hκ                 : sc.env.hκ.toInstCtx = ctx.κ
  henvKrate          : sc.env.krate = krate
  hargCount          : sc.argCount = ctx.sb.argCount
  hFuel              : BundleFuelStable T pc.bundle
  hDeinit            : InstCtxDeinitOk ctx.κ
  hdropLoanExt       : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans
  hdropCompat        : ∀ cfg, sc.dropRoot? = some cfg → sc.env.resolve? cfg.innerSymTy = some cfg.H_ty
  hSemWf             : SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc))
  hShareWf           : SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc))
  hz0                : ctx.κ.ShareStepsZero
  hiPolyCoh          : HiEnvPolyCoherent sc.env
  adtCoh             : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge
  hiBridge           : CharonHiEnvBridgeWf sc
  retLocalTy_some    : ∃ τ₀, sc.localTy? 0 = some τ₀
  retType_eq         : ∀ (ci : AstCallerInfo T ctx) (τ₀ : SymTy) (info : CharonLocalStaticInfo sc ctx 0 τ₀),
                         sc.localTy? 0 = some τ₀ → info.rty.ty = ci.callee_ret_ty
  localInfo          : ∀ (loc : LocalId) (τ : SymTy),
                         sc.localTy? loc = some τ → CharonLocalStaticInfo sc ctx loc τ
  pfLocals_localTy   : ∀ (loc : LocalId) (pty : PolyTyId),
                         (loc, pty) ∈ ctx.pf.locals → ∃ τ, sc.localTy? loc = some τ
  pfLocals_localPty  : ∀ (loc : LocalId) (pty : PolyTyId),
                         (loc, pty) ∈ ctx.pf.locals → sc.localPty? loc = some pty
  pfLocals_bound     : ∀ (loc : LocalId) (pty : PolyTyId),
                         (loc, pty) ∈ ctx.pf.locals → loc < UInt32.size / 2
  exprWf             : CharonExprLoweringWf sc ctx

attribute [instance] CharonExprLoweringWf.placeStepPin_persistent

/-- Derived general `ResolvePlace` focusing wrapper (`resolvePlace_focus_wf`) from `localHole_focus_wf`,
    framing `OwnAnonSlots ∗ OwnAnonPolyVals` and transporting them across `(SymHole.localHole x C).write?`. -/
theorem CharonExprLoweringWf.resolvePlace_focus_wf
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (ewf : CharonExprLoweringWf sc ctx)
    (fr : StackFrame (BasicMem T)) (Ω₁ : SymState)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (h : SymHole) (v_hole : SymVal) (τ_pl : SymTy)
    (γt : LLBCThreadId) (γf : GName) (F_upd : CoPset)
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hmatch : symPlaceMatchesPlace pl sp = true)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp h)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true ∨
      ∃ s, τ_pl = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v_hole (.scalar s) = true)
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_hole)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ_pl) :
    sc.sglob.inv ∗
    OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω₁ ∗
    OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₁ ∗
    OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω₁ ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω₁ ∗
    LoanPlaceBounds T loanTy? ⊢@{IProp GF}
    LUpd1 ctx.κ γt γf ⊤ F_upd
      (iprop(∃ (p_mr : MrPlace) (t_sub : TyApp) (rty_sub : ResolvedTy) (v_sub : LLBCVal)
          (P_pl_ctx : IProp GF),
        ⌜SymTyAppCompat sc.env τ_pl t_sub ∧
          TyApp.TraitRefsWf T pc.env.prog t_sub ∧
          TyAppNoCycleStubs t_sub ∧
          TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub ∧
          rty_sub.pointee.layout.isSized = true ∧
          rty_sub.ty.Wf T pc.env.prog ∧
          (v_hole.isBot = false → v_hole.hasLoans = false → v_hole.srHasNoBot = true →
            v_sub ≠ .bot ∧ v_sub.hasNoLoans = true ∧ v_sub.hasNoBot = true) ∧
          (v_hole.hasLoans = false → v_sub.hasNoLoans = true)⌝ ∗
        PlaceInboundsForTy T rty_sub.ty p_mr ∗
        ewf.placeStepPin ⟨L, S, llbcLoc, llbcAnon⟩ fr Ω₁ pl sp p_mr rty_sub.ty ∗
        P_pl_ctx ∗
        (evalTyAppPreds ctx.κ t_sub).ownPlace γt p_mr v_sub ∗
        OwnValLoanFrac sc.env L Γ Γ_symB S γt
          (match h with
           | .localHole x C => (F_loc x).atCtx C
           | .anonHole u C => (F_anon u).atCtx C)
          v_hole τ_pl v_sub ∗
        (∀ (Ω₂ : SymState) (v_new : SymVal) (v_sub' : LLBCVal)
           (Γ' : SymValTypedEnv T GF Eff pc) (F_sub' : BorShrFracMap),
          ⌜h.write? Ω₁ v_new = some Ω₂ ∧
            (∀ bp ∈ boxDerefPtrPlacesInVal v_new, bp ∈ Ω₁.allBoxDerefPtrPlaces) ∧
            (∀ p_h v_in, v_sub' = .box p_h v_in →
              (∃ inner_s, v_new = .box inner_s) ∨
              (∃ σ ty_b, v_new = .sym σ ty_b) ∨
              (∃ σ ty_b, v_new = .symB σ ty_b)) ∧
            (∀ σ H_s a_s, Γ.Binds σ H_s a_s → Γ'.Binds σ H_s a_s) ∧
            (∀ σ, σ ∈ Ω₁.allSyms → Γ'.get? σ = Γ.get? σ) ∧
            (∀ σ_b e σ, Ω₁.containsSymB σ_b → Γ_symB.get? σ_b = some e →
              (e.valSym.containsSym σ = true ∨ e.inner.containsPlainSym σ = true) →
              Γ'.get? σ = Γ.get? σ)⌝ -∗
          P_pl_ctx -∗
          (evalTyAppPreds ctx.κ t_sub).ownPlace γt p_mr v_sub' -∗
          OwnValLoanFrac sc.env L Γ' Γ_symB S γt F_sub' v_new τ_pl v_sub' -∗
          LUpd1 ctx.κ γt γf ⊤ F_upd
            (iprop(∃ (llbcLoc₂ : LocalId → LLBCVal) (llbcAnon₂ : LLBC.Unnamed → LLBCVal),
              ⌜match h with
               | .localHole _ _ => llbcAnon₂ = llbcAnon
               | .anonHole u _ => ∀ w, w ≠ u → llbcAnon₂ w = llbcAnon w⌝ ∗
              OwnLocalSlots sc.env L Γ' Γ_symB S γt γf fr
                sc.localTy? sc.localPty? sc.argCount
                (match h with
                 | .localHole x C => fun y => if y = x then (F_loc x).plugCtx C F_sub' else F_loc y
                 | .anonHole _ _ => F_loc) sc.dropRoot? llbcLoc₂ Ω₂ ∗
              OwnAnonSlots sc.env L Γ' Γ_symB S γt anonTy?
                (match h with
                 | .localHole _ _ => F_anon
                 | .anonHole u C => fun w => if w = u then (F_anon u).plugCtx C F_sub' else F_anon w)
                llbcAnon₂ Ω₂ ∗
              OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon₂ Ω₂ ∗
              BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc₂ llbcAnon₂ Ω₂))))) := by
  have hisLoc : h.isLocal = true := ResolvePlace.isLocal hres
  cases h with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    iintro ⟨#Hsglob, Hloc, Han, Hpoly, #Hbdp, #Hlb⟩
    ihave Hfoc := ewf.localHole_focus_wf fr Ω₁ L Γ Γ_symB S F_loc llbcLoc llbcAnon loanTy?
      pl sp x C v_hole τ_pl γt γf F_upd hwf₁ hmatch hbnd hres hbox hns hread hty $$ [Hloc]
    · iframe Hsglob Hloc Hbdp Hlb
    iapply (LUpd_mono ctx.κ γt γf) $$ [Han Hpoly] Hfoc
    iintro ⟨%p_mr, %t_sub, %rty_sub, %v_sub, %P_loc, %hpure, #Hinb, #Hpin, HPloc, Hown, Hfrac, Hclose⟩
    iexists p_mr, t_sub, rty_sub, v_sub,
      iprop(P_loc ∗ OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₁ ∗
        OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω₁)
    isplitr; · ipureintro; exact hpure
    isplitr; · iexact Hinb
    isplitr; · iexact Hpin
    isplitl [HPloc Han Hpoly]; · iframe HPloc Han Hpoly
    isplitl [Hown]; · iexact Hown
    isplitl [Hfrac]; · iexact Hfrac
    · iintro %Ω₂ %v_new %v_sub' %Γ' %F_sub' %⟨hw, hbdp_sub, hbx, hb_ext, hall, hsb_ext⟩ ⟨HPloc', Han', Hpoly'⟩ Hown' Hfrac'
      have han_eq : Ω₂.anons = Ω₁.anons := by
        simp only [SymHole.write?] at hw
        cases hgx : Ω₁.getLocal? x <;> simp [hgx] at hw
        rename_i sx; cases sx <;> simp at hw
        rcases hw with ⟨_, rfl⟩; rfl
      have han_tr : OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₁ ⊢@{IProp GF}
          OwnAnonSlots sc.env L Γ' Γ_symB S γt anonTy? F_anon llbcAnon Ω₂ := by
        have h1 : OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₁ ⊢@{IProp GF}
            OwnAnonSlots sc.env L Γ' Γ_symB S γt anonTy? F_anon llbcAnon Ω₁ :=
          (OwnAnonSlots_congr_ctx sc.env γt llbcAnon Ω₁ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
            (fun u v hu σ hs => (hall σ ((mem_allSyms_iff_containsSym Ω₁ σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))).symm)
            (fun _ _ _ _ _ => rfl)
            (fun u v hu σ_b e hs hg => ⟨fun _ _ => rfl,
              fun σ' h' => (hsb_ext σ_b e σ' (Or.inr (Or.inl ⟨u, v, hu, hs⟩)) hg h').symm,
              fun _ _ => rfl⟩)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
        exact h1.trans (by unfold OwnAnonSlots; rw [han_eq])
      have hpoly_tr : OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω₁ ⊢@{IProp GF}
          OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω₂ := by
        unfold OwnAnonPolyVals; rw [han_eq]
      ihave Hcl := Hclose $$ %Ω₂ %v_new %v_sub' %Γ' %F_sub' [] HPloc' Hown' Hfrac'
      · ipureintro; exact ⟨hw, hbdp_sub, hbx, hb_ext, hall, hsb_ext⟩
      iapply (LUpd_mono ctx.κ γt γf) $$ [Han' Hpoly'] Hcl
      iintro ⟨%llbcLoc₂, Hloc₂, #Hbdp₂⟩
      ihave Han₂ := han_tr $$ Han'
      ihave Hpoly₂ := hpoly_tr $$ Hpoly'
      iexists llbcLoc₂, llbcAnon
      isplitr; · ipureintro; rfl
      iframe Hloc₂ Han₂ Hpoly₂ Hbdp₂

end StaticWfContracts

/-! ## Section 2: `findLoanShr?` Snapshot Preservation, Phase-2 `vals_symB` Transport, & Load Laws -/

section LoanShrAndEnvTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- If `v.containsLoanShr ℓ = false`, `findLoanShrInVal? ℓ v = none`. -/
theorem cspi_findLoanShrInVal?_none_of_noLoanShr (ℓ : LLBC.Loan) :
    ∀ {v : SymVal}, v.containsLoanShr ℓ = false → findLoanShrInVal? ℓ v = none := by
  intro v hv
  induction v using SymVal.ind with
  | loanShr ℓ' snap ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
    simp [findLoanShrInVal?, beq_false_of_ne hv.1.symm, ih hv.2]
  | borrowMut _ inner ih | box inner ih =>
    simp [findLoanShrInVal?, ih (by simpa [SymVal.containsLoanShr] using hv)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_false] at hv
    have hlist : ∀ gs : List SymVal,
        (∀ g ∈ gs, findLoanShrInVal? ℓ g = none) → findLoanShrInList? ℓ gs = none := by
      intro gs hgs; induction gs with
      | nil => simp [findLoanShrInList?]
      | cons g gs ihg => simp [findLoanShrInList?, hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz))]
    have hnone := hlist fs fun f hf =>
      ih f hf (Bool.eq_false_iff.mpr fun ht => hv ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
    simp [findLoanShrInVal?, hnone]
  | _ => simp [findLoanShrInVal?]

/-- Overwriting a `containsLoanShr ℓ = false` subvalue outside `.loanShr` (`C.insideLoanShr = false`)
    with another `containsLoanShr ℓ = false` subvalue preserves `findLoanShrInVal? ℓ`:
    both return `none`, or both return `some` extracting the **exact same** `(.loanShr ℓ snap)`. -/
theorem cspi_findLoanShrInVal?_plug_noLoanShr (ℓ : LLBC.Loan)
    {v_old v_new : SymVal}
    (hold : v_old.containsLoanShr ℓ = false) (hnew : v_new.containsLoanShr ℓ = false) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      ((findLoanShrInVal? ℓ (C.plug v_old) = none ∧ findLoanShrInVal? ℓ (C.plug v_new) = none) ∨
       ∃ C₁ C₂ snap,
         findLoanShrInVal? ℓ (C.plug v_old) = some C₁ ∧
         findLoanShrInVal? ℓ (C.plug v_new) = some C₂ ∧
         C₁.extract? (C.plug v_old) = some (.loanShr ℓ snap) ∧
         C₂.extract? (C.plug v_new) = some (.loanShr ℓ snap)) := by
  have hlist_step : ∀ (pre post : List SymVal) (m₁ m₂ : SymVal),
      ((findLoanShrInVal? ℓ m₁ = none ∧ findLoanShrInVal? ℓ m₂ = none) ∨
       ∃ C₁ C₂ snap,
         findLoanShrInVal? ℓ m₁ = some C₁ ∧ findLoanShrInVal? ℓ m₂ = some C₂ ∧
         C₁.extract? m₁ = some (.loanShr ℓ snap) ∧ C₂.extract? m₂ = some (.loanShr ℓ snap)) →
      ((findLoanShrInList? ℓ (pre ++ m₁ :: post) = none ∧
        findLoanShrInList? ℓ (pre ++ m₂ :: post) = none) ∨
       ∃ p₁ p₂ C₁ C₂ q₁ q₂ snap,
         findLoanShrInList? ℓ (pre ++ m₁ :: post) = some (p₁, C₁, q₁) ∧
         findLoanShrInList? ℓ (pre ++ m₂ :: post) = some (p₂, C₂, q₂) ∧
         (∃ mid₁, pre ++ m₁ :: post = p₁ ++ mid₁ :: q₁ ∧ C₁.extract? mid₁ = some (.loanShr ℓ snap)) ∧
         (∃ mid₂, pre ++ m₂ :: post = p₂ ++ mid₂ :: q₂ ∧ C₂.extract? mid₂ = some (.loanShr ℓ snap))) := by
    intro pre post m₁ m₂ hmid
    induction pre with
    | nil =>
      simp only [List.nil_append, findLoanShrInList?]
      rcases hmid with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · simp only [hn1, hn2]
        cases hpost : findLoanShrInList? ℓ post with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some triple =>
          rcases triple with ⟨p₀, C₀, q₀⟩
          obtain ⟨mid₀, snap₀, hsp, hex₀⟩ := findLoanShrInList?_sound ℓ post p₀ C₀ q₀ hpost
          exact Or.inr ⟨m₁ :: p₀, m₂ :: p₀, C₀, C₀, q₀, q₀, snap₀, rfl, rfl,
            ⟨mid₀, by simp [hsp], hex₀⟩, ⟨mid₀, by simp [hsp], hex₀⟩⟩
      · simp only [hs1, hs2]
        exact Or.inr ⟨[], [], C₁, C₂, post, post, snap, rfl, rfl, ⟨m₁, rfl, he1⟩, ⟨m₂, rfl, he2⟩⟩
    | cons x xs ih =>
      simp only [List.cons_append, findLoanShrInList?]
      cases hx : findLoanShrInVal? ℓ x with
      | some Cx =>
        obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ x Cx hx
        exact Or.inr ⟨[], [], Cx, Cx, xs ++ m₁ :: post, xs ++ m₂ :: post, snap,
          rfl, rfl, ⟨x, rfl, hex⟩, ⟨x, rfl, hex⟩⟩
      | none =>
        rcases ih with ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2,
            ⟨mid₁, hsp1, he1⟩, ⟨mid₂, hsp2, he2⟩⟩
        · simp [hn1, hn2]
        · simp only [hs1, hs2, Option.map_some]
          exact Or.inr ⟨x :: p₁, x :: p₂, C₁, C₂, q₁, q₂, snap, rfl, rfl,
            ⟨mid₁, by simp [hsp1], he1⟩, ⟨mid₂, by simp [hsp2], he2⟩⟩
  intro C hns
  induction C with
  | hole =>
    exact Or.inl ⟨cspi_findLoanShrInVal?_none_of_noLoanShr ℓ hold,
      cspi_findLoanShrInVal?_none_of_noLoanShr ℓ hnew⟩
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | box C_i ih =>
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with
      ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
    · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
    · exact Or.inr ⟨.box C₁, .box C₂, snap,
        by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
        by simp [SymValCtx.plug, SymValCtx.extract?, he1],
        by simp [SymValCtx.plug, SymValCtx.extract?, he2]⟩
  | borrowMut ℓ' C_i ih =>
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with
      ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
    · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
    · exact Or.inr ⟨.borrowMut ℓ' C₁, .borrowMut ℓ' C₂, snap,
        by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
        by simp [SymValCtx.plug, SymValCtx.extract?, he1],
        by simp [SymValCtx.plug, SymValCtx.extract?, he2]⟩
  | tuple pre C_i post ih =>
    rcases hlist_step pre post (C_i.plug v_old) (C_i.plug v_new)
        (ih (by simpa [SymValCtx.insideLoanShr] using hns)) with
      ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
    · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
    · exact Or.inr ⟨.tuple p₁ C₁ q₁, .tuple p₂ C₂ q₂, snap,
        by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
        by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
        by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
  | variant tid vid disc pre C_i post ih =>
    rcases hlist_step pre post (C_i.plug v_old) (C_i.plug v_new)
        (ih (by simpa [SymValCtx.insideLoanShr] using hns)) with
      ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
    · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
    · exact Or.inr ⟨.variant tid vid disc p₁ C₁ q₁, .variant tid vid disc p₂ C₂ q₂, snap,
        by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
        by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
        by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
  | array et pre C_i post ih =>
    rcases hlist_step pre post (C_i.plug v_old) (C_i.plug v_new)
        (ih (by simpa [SymValCtx.insideLoanShr] using hns)) with
      ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
    · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
    · exact Or.inr ⟨.array et p₁ C₁ q₁, .array et p₂ C₂ q₂, snap,
        by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
        by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
        by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
  | slice et pre C_i post ih =>
    rcases hlist_step pre post (C_i.plug v_old) (C_i.plug v_new)
        (ih (by simpa [SymValCtx.insideLoanShr] using hns)) with
      ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
    · exact Or.inl ⟨by simp [SymValCtx.plug, findLoanShrInVal?, hn1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hn2]⟩
    · exact Or.inr ⟨.slice et p₁ C₁ q₁, .slice et p₂ C₂ q₂, snap,
        by simp [SymValCtx.plug, findLoanShrInVal?, hs1],
        by simp [SymValCtx.plug, findLoanShrInVal?, hs2],
        by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
        by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩

private theorem cspi_sorted_list_eq_of_mem_iff {α : Type}
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise (fun a b => cmp a b = .lt) →
      l₂.Pairwise (fun a b => cmp a b = .lt) →
      (∀ k : α, k ∈ l₁ ↔ k ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => False.elim (List.not_mem_nil ((hmem y).mpr (.head _)))
  | x :: _, [], _, _, hmem => False.elim (List.not_mem_nil ((hmem x).mp (.head _)))
  | x :: xs, y :: ys, hp₁, hp₂, hmem => by
    have hlt_irrefl : ∀ a, ¬ (cmp a a = .lt) := fun a h => by
      rw [Std.ReflCmp.compare_self (cmp := cmp)] at h; cases h
    have hlt_asymm : ∀ a b, cmp a b = .lt → ¬ (cmp b a = .lt) := fun a b hab hba =>
      hlt_irrefl a (Std.TransCmp.lt_trans hab hba)
    rw [List.pairwise_cons] at hp₁ hp₂
    have hxy : x = y := by
      rcases List.mem_cons.mp ((hmem x).mp (.head _)) with h | hx_ys
      · exact h
      · rcases List.mem_cons.mp ((hmem y).mpr (.head _)) with h | hy_xs
        · exact h.symm
        · exact False.elim (hlt_asymm x y (hp₁.1 y hy_xs) (hp₂.1 x hx_ys))
    subst hxy
    congr 1
    refine cspi_sorted_list_eq_of_mem_iff hp₁.2 hp₂.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.mp ((hmem z).mp (.tail _ hz)) with rfl | h
      · exact False.elim (hlt_irrefl z (hp₁.1 z hz))
      · exact h
    · rcases List.mem_cons.mp ((hmem z).mpr (.tail _ hz)) with rfl | h
      · exact False.elim (hlt_irrefl z (hp₂.1 z hz))
      · exact h

theorem cspi_extTreeMap_keys_eq_of_dom_eq {α β₁ β₂ : Type}
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m₁ : Std.ExtTreeMap α β₁ cmp) (m₂ : Std.ExtTreeMap α β₂ cmp)
    (hdom : ∀ k : α, (∃ v, (k, v) ∈ m₁.toList) ↔ (∃ v, (k, v) ∈ m₂.toList)) :
    m₁.toList.map Prod.fst = m₂.toList.map Prod.fst :=
  cspi_sorted_list_eq_of_mem_iff
    (List.pairwise_map.mpr m₁.ordered_keys_toList)
    (List.pairwise_map.mpr m₂.ordered_keys_toList)
    fun k => ⟨fun hk => by
        rcases List.mem_map.mp hk with ⟨⟨k', v⟩, hm, heq⟩
        dsimp only at heq; subst heq
        rcases (hdom k').mp ⟨v, hm⟩ with ⟨v₂, hm₂⟩
        exact List.mem_map.mpr ⟨(k', v₂), hm₂, rfl⟩,
      fun hk => by
        rcases List.mem_map.mp hk with ⟨⟨k', v⟩, hm, heq⟩
        dsimp only at heq; subst heq
        rcases (hdom k').mpr ⟨v, hm⟩ with ⟨v₁, hm₁⟩
        exact List.mem_map.mpr ⟨(k', v₁), hm₁, rfl⟩⟩

private theorem cspi_findSome?_map_fst {α β γ : Type} (xs : List (α × β)) (g : α → Option γ) :
    xs.findSome? (fun p => g p.1) = (xs.map Prod.fst).findSome? g := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [List.findSome?_cons, ih]

private theorem cspi_findSome?_eq_some_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases hfx : f x with
    | some b' => rw [hfx] at h; injection h with hb; subst hb; exact ⟨x, .head _, hfx⟩
    | none => rw [hfx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

private theorem cspi_findSome?_congr {α β : Type} {xs : List α} {f₁ f₂ : α → Option β}
    (h : ∀ a ∈ xs, f₁ a = f₂ a) : xs.findSome? f₁ = xs.findSome? f₂ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x (.head _), ih (fun a ha => h a (.tail _ ha))]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- General `EvalSymVal` transport whenever `findLoanShr?` snapshot lookup and dynamic static loans
    are preserved between `Ω₁` and `Ω₂`. -/
theorem cspi_evalSymVal_congr_loanShr_pres
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv sc.ctx}
    (hshr : ∀ ℓ t₁ snap,
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω₂ = some (.loanShr ℓ snap))
    (hstat : ∀ ℓ ty_s, (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
    (hvals_stat : ∀ ℓ ty_s a, Γ₁.stat ℓ ty_s = some a → Γ₂.stat ℓ ty_s = some a)
    (hvals_sym : ∀ σ τ' a, Γ₁ σ τ' = some a → Γ₂ σ τ' = some a) :
    ∀ {v τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Γ₂ v τ a := by
  intro v τ a h
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Γ₂ v τ a)
    (motive_2 := fun vs el as' _ => EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Γ₂ vs el as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ Γ₂ vs τs tup)
    (fun b => .bool b) (fun uty n u hu => .uint uty n u hu) (fun ity n i hi => .sint ity n i hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym (hvals_sym _ _ _ hg) hty heq)
    (fun hg hty heq => .symB (hvals_sym _ _ _ hg) hty heq)
    (fun hg hty heq => .symSliceAsArray (hvals_sym _ _ _ hg) hty heq)
    (fun hg hty heq => .symBSliceAsArray (hvals_sym _ _ _ hg) hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr _ ih =>
      let ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr _ _ _ hf ht hr
      .borrowShrLocal hf₂ ht₂ hr₂ ih)
    (fun hf ht hr _ ih =>
      let ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr _ _ _ hf ht hr
      .borrowRes hf₂ ht₂ hr₂ ih)
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq =>
      .borrowShrDynStatic (hstat _ _ hnot hs) hnot (hvals_stat _ _ _ hget) hty heq)
    (fun _ ih => .loanShr ih) (fun hty hlen _ ih => .array hty hlen ih)
    (fun hty _ ih => .slice hty ih) (fun hty _ ih => .arrayAsSlice hty ih)
    (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
mutual
  /-- Transport `SymBInnerCoherent` across any `(Ω₁, vals₁) → (Ω₂, vals₂)` preserving `EvalSymVal`. -/
  theorem cspi_symBInnerCoherent_congr_eval
      {sc : CharonStateCtx T GF Eff pc krate fd}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
      (heval : ∀ {v τ a},
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ vals₁ v τ a →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ vals₂ v τ a) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ vals₁ snap v_sym τ →
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ vals₂ snap v_sym τ
    | .none, _, _, _ => by rw [SymBInnerCoherent.eq_def]; trivial
    | .shr v_in _ sub _ _ _, v_sym, τ, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢
      cases hst : ovsStripPatternsCore τ with
      | ref _ innerTy k =>
        simp only [hst] at h ⊢
        cases k with
        | Mut => trivial
        | Shared =>
          rcases h with ⟨⟨a_in, hev⟩, hsub⟩
          exact ⟨⟨a_in, heval hev⟩, cspi_symBInnerCoherent_congr_eval heval sub v_in innerTy hsub⟩
      | _ => simp only [hst] at h ⊢
    | .fields ss, v_sym, τ, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢
      cases v_sym with
      | box inner =>
        cases hst : ovsStripPatternsCore τ <;> simp only [hst] at h ⊢ <;> try trivial
        cases hss : ss with
        | nil => trivial
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have : sizeOf s < sizeOf ss := by subst hss hss'; simp; omega
            simp only [hss, hss'] at h ⊢
            exact cspi_symBInnerCoherent_congr_eval heval s _ _ h
          | cons _ _ => trivial
      | borrowMut ℓ inner =>
        cases hst : ovsStripPatternsCore τ with
        | ref ρ innerTy k =>
          simp only [hst] at h ⊢
          cases k with
          | Shared => trivial
          | Mut =>
            cases hss : ss with
            | nil => trivial
            | cons s ss' =>
              cases hss' : ss' with
              | nil =>
                have : sizeOf s < sizeOf ss := by subst hss hss'; simp; omega
                simp only [hss, hss'] at h ⊢
                exact cspi_symBInnerCoherent_congr_eval heval s _ _ h
              | cons _ _ => trivial
        | _ => simp only [hst] at h ⊢
      | tuple fs =>
        cases hst : ovsStripPatternsCore τ with
        | tuple τs =>
          simp only [hst] at h ⊢
          by_cases hc : (ss.length == fs.length && fs.length == τs.length) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            exact cspi_symBInnerCoherentList_congr_eval heval _ _ _ h
          · simp only [hc]; trivial
        | adt id rs ts cs trs =>
          simp only [hst] at h ⊢
          cases hsf : structFieldSymTys? krate id rs ts cs trs with
          | none => trivial
          | some fTys =>
            simp only [hsf] at h
            by_cases hc : (ss.length == fs.length && fs.length == fTys.length) = true
            · simp only [hc, ↓reduceIte] at h ⊢
              exact cspi_symBInnerCoherentList_congr_eval heval _ _ _ h
            · simp only [hc]; trivial
        | _ => simp only [hst] at h ⊢
      | variant tyId vid disc fs =>
        cases hst : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          simp only [hst] at h ⊢
          by_cases hid : (tyId == tyId') = true
          · simp only [hid, ↓reduceIte] at h ⊢
            cases hev : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => trivial
            | some vTys =>
              simp only [hev] at h
              by_cases hc : (ss.length == fs.length && fs.length == vTys.length) = true
              · simp only [hc, ↓reduceIte] at h ⊢
                exact cspi_symBInnerCoherentList_congr_eval heval _ _ _ h
              · simp only [hc]; trivial
          · simp only [hid]; trivial
        | _ => simp only [hst] at h ⊢
      | array elemTy es =>
        cases hst : ovsStripPatternsCore τ with
        | array elemTy' len =>
          simp only [hst] at h ⊢
          by_cases hc : (ss.length == es.length) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            exact cspi_symBInnerCoherentList_congr_eval heval _ _ _ h
          · simp only [hc]; trivial
        | _ => simp only [hst] at h ⊢
      | slice elemTy es =>
        cases hst : ovsStripPatternsCore τ with
        | slice elemTy' =>
          simp only [hst] at h ⊢
          by_cases hc : (ss.length == es.length) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            exact cspi_symBInnerCoherentList_congr_eval heval _ _ _ h
          · simp only [hc]; trivial
        | array elemTy' len =>
          simp only [hst] at h ⊢
          by_cases hc : (ss.length == es.length) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            exact cspi_symBInnerCoherentList_congr_eval heval _ _ _ h
          · simp only [hc]; trivial
        | _ => simp only [hst] at h ⊢
      | _ => simp only at h ⊢
  termination_by snap _ _ _ => sizeOf snap
  decreasing_by all_goals simp_wf; all_goals omega

  theorem cspi_symBInnerCoherentList_congr_eval
      {sc : CharonStateCtx T GF Eff pc krate fd}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
      (heval : ∀ {v τ a},
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ vals₁ v τ a →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ vals₂ v τ a) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (ts : List SymTy),
        SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ vals₁ ss fs ts →
        SymBInnerCoherentList sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ vals₂ ss fs ts
    | [], [], [], _ => by rw [SymBInnerCoherentList.eq_def]; trivial
    | s :: ss, f :: fs, t :: ts, h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢
      exact ⟨cspi_symBInnerCoherent_congr_eval heval s f t h.1,
        cspi_symBInnerCoherentList_congr_eval heval ss fs ts h.2⟩
    | [], _ :: _, _, _ | [], [], _ :: _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by
      rw [SymBInnerCoherentList.eq_def]; trivial
  termination_by ss _ _ _ => sizeOf ss
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- `[P1-8]` Writing `v_new` (`hasLoans = false`) over `v_old` (`hasLoans = false`) at `h_dest`
    (`h_dest.insideLoanShr = false`) preserves `findLoanShr?` snapshot lookup in both directions,
    even when `h_dest` modifies a sibling field of a tuple/ADT containing `.loanShr ℓ snap`! -/
theorem cspi_findLoanShr_preserves_snap_of_noLoans_write
    {Ω₁ Ω₂ : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (holdL : v_old.hasLoans = false)
    (hnewL : v_new.hasLoans = false)
    (hwrite : h.write? Ω₁ v_new = some Ω₂) :
    ∀ ℓ t₁ snap,
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω₂ = some (.loanShr ℓ snap) := by
  intro ℓ t₁ snap hf₁ ht₁ hr₁
  have hold_s : v_old.containsLoanShr ℓ = false := os_containsLoanShr_imp_hasLoans_false holdL ℓ
  have hnew_s : v_new.containsLoanShr ℓ = false := os_containsLoanShr_imp_hasLoans_false hnewL ℓ
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
    rename_i s; cases s <;> simp at hread hwrite
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    rcases hwrite with ⟨_, rfl⟩
    have hkeys : (Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.map Prod.fst =
        Ω₁.locals.toList.map Prod.fst :=
      cspi_extTreeMap_keys_eq_of_dom_eq _ _ fun y => by
        simp only [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
        change (∃ v, (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y = some v) ↔
          ∃ v, Ω₁.getLocal? y = some v
        by_cases hy : y = x
        · subst hy; simp [SymState.getLocal?_setLocal_self, hx]
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hy)]
    let g₁ : LocalId → Option SymReadTarget := fun y =>
      match Ω₁.getLocal? y with
      | some (.live v') => (findLoanShrInVal? ℓ v').map fun Cy => .symHole (.localHole y Cy)
      | _ => none
    let g₂ : LocalId → Option SymReadTarget := fun y =>
      match (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y with
      | some (.live v') => (findLoanShrInVal? ℓ v').map fun Cy => .symHole (.localHole y Cy)
      | _ => none
    have hloc_step :
        (Ω₁.locals.toList.findSome? (fun p => g₁ p.1) = none ∧
         (Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.findSome? (fun p => g₂ p.1) = none) ∨
        ∃ b₁ b₂ sn,
          Ω₁.locals.toList.findSome? (fun p => g₁ p.1) = some b₁ ∧
          (Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.findSome? (fun p => g₂ p.1) = some b₂ ∧
          b₁.isHoleTarget = true ∧ b₂.isHoleTarget = true ∧
          b₁.read? Ω₁ = some (.loanShr ℓ sn) ∧
          b₂.read? (Ω₁.setLocal x (.live (C.plug v_new))) = some (.loanShr ℓ sn) := by
      rw [cspi_findSome?_map_fst, cspi_findSome?_map_fst, hkeys]
      generalize Ω₁.locals.toList.map Prod.fst = ks
      induction ks with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons y ys ih =>
        simp only [List.findSome?_cons]
        by_cases hy : y = x
        · subst hy
          rcases cspi_findLoanShrInVal?_plug_noLoanShr ℓ hold_s hnew_s C hns with
            ⟨hn1, hn2⟩ | ⟨C₁, C₂, sn, hs1, hs2, he1, he2⟩
          · have hg1 : g₁ y = none := by simp [g₁, hx, hn1]
            have hg2 : g₂ y = none := by simp [g₂, SymState.getLocal?_setLocal_self, hn2]
            rw [hg1, hg2]; exact ih
          · have hg1 : g₁ y = some (.symHole (.localHole y C₁)) := by simp [g₁, hx, hs1]
            have hg2 : g₂ y = some (.symHole (.localHole y C₂)) := by
              simp [g₂, SymState.getLocal?_setLocal_self, hs2]
            rw [hg1, hg2]
            exact Or.inr ⟨.symHole (.localHole y C₁), .symHole (.localHole y C₂), sn,
              rfl, rfl, rfl, rfl,
              by simp [SymReadTarget.read?, SymHole.read?, hx, he1],
              by simp [SymReadTarget.read?, SymHole.read?, SymState.getLocal?_setLocal_self, he2]⟩
        · have hg21 : g₂ y = g₁ y := by
            dsimp [g₁, g₂]; rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hy)]
          rw [hg21]
          cases hgy : Ω₁.getLocal? y with
          | none =>
            have hg1 : g₁ y = none := by simp [g₁, hgy]
            rw [hg1]; exact ih
          | some sy =>
            cases sy with
            | dead _ =>
              have hg1 : g₁ y = none := by simp [g₁, hgy]
              rw [hg1]; exact ih
            | live vy =>
              cases hfy : findLoanShrInVal? ℓ vy with
              | none =>
                have hg1 : g₁ y = none := by simp [g₁, hgy, hfy]
                rw [hg1]; exact ih
              | some Cy =>
                obtain ⟨sn, hex⟩ := findLoanShrInVal?_sound ℓ vy Cy hfy
                have hg1 : g₁ y = some (.symHole (.localHole y Cy)) := by simp [g₁, hgy, hfy]
                rw [hg1]
                exact Or.inr ⟨.symHole (.localHole y Cy), .symHole (.localHole y Cy), sn,
                  rfl, rfl, rfl, rfl,
                  by simp [SymReadTarget.read?, SymHole.read?, hgy, hex],
                  by simp [SymReadTarget.read?, SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hy), hgy, hex]⟩
    unfold findLoanShr? at hf₁ ⊢
    change (match Ω₁.locals.toList.findSome? (fun p => g₁ p.1) with | some t => some t | none => _) = some t₁ at hf₁
    change ∃ t₂, (match (Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.findSome? (fun p => g₂ p.1) with
      | some t => some t | none => _) = some t₂ ∧ _
    rcases hloc_step with ⟨hn1, hn2⟩ | ⟨b₁, b₂, sn, hs1, hs2, _, hb2, hrb1, hrb2⟩
    · rw [hn1] at hf₁; rw [hn2]
      dsimp only at hf₁
      have hrest : ∀ t : SymReadTarget, t.isHoleTarget = true →
          (∀ y Cy, t ≠ .symHole (.localHole y Cy)) →
          t.read? (Ω₁.setLocal x (.live (C.plug v_new))) = t.read? Ω₁ := fun t ht hnl => by
        cases t with
        | symHole sh =>
          cases sh with
          | localHole y Cy => exact absurd rfl (hnl y Cy)
          | anonHole u Cu => rfl
        | absHole _ _ _ => rfl
        | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      have hnot_loc : ∀ y Cy, t₁ ≠ .symHole (.localHole y Cy) := by
        intro y Cy heq; subst heq
        split at hf₁
        · rename_i han; obtain ⟨⟨u, _⟩, _, hfu⟩ := cspi_findSome?_eq_some_mem han
          dsimp only at hfu
          cases hgu : Ω₁.getAnon? u <;> simp [hgu] at hfu
          rcases hfu with ⟨_, _, hEq⟩; injection hf₁ with ht; rw [← hEq] at ht; cases ht
        · split at hf₁
          · rename_i hab; obtain ⟨A, _, hfA⟩ := cspi_findSome?_eq_some_mem hab
            cases hfa : Ω₁.findAbs? A.id <;> simp [hfa] at hfA
            rcases hfA with ⟨_, _, _, hEq⟩; injection hf₁ with ht; rw [← hEq] at ht; cases ht
          · rw [Option.map_eq_some_iff] at hf₁; rcases hf₁ with ⟨_, _, hEq⟩; cases hEq
      exact ⟨t₁, hf₁, ht₁, (hrest t₁ ht₁ hnot_loc).trans hr₁⟩
    · rw [hs1] at hf₁; rw [hs2]
      injection hf₁ with hb; subst hb
      rw [hr₁] at hrb1; cases hrb1
      exact ⟨b₂, rfl, hb2, hrb2⟩
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    rcases hwrite with ⟨_, rfl⟩
    have hkeys : (Ω₁.setAnon u (C.plug v_new)).anons.toList.map Prod.fst =
        Ω₁.anons.toList.map Prod.fst :=
      cspi_extTreeMap_keys_eq_of_dom_eq _ _ fun w => by
        simp only [← SymState.getAnon?_eq_some_iff_mem_toList]
        by_cases hw : w = u
        · subst hw; simp [SymState.getAnon?_setAnon_self, hu]
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hw)]
    let g₁ : LLBC.Unnamed → Option SymReadTarget := fun w =>
      match Ω₁.getAnon? w with
      | some v' => (findLoanShrInVal? ℓ v').map fun Cw => .symHole (.anonHole w Cw)
      | none => none
    let g₂ : LLBC.Unnamed → Option SymReadTarget := fun w =>
      match (Ω₁.setAnon u (C.plug v_new)).getAnon? w with
      | some v' => (findLoanShrInVal? ℓ v').map fun Cw => .symHole (.anonHole w Cw)
      | none => none
    have han_step :
        (Ω₁.anons.toList.findSome? (fun p => g₁ p.1) = none ∧
         (Ω₁.setAnon u (C.plug v_new)).anons.toList.findSome? (fun p => g₂ p.1) = none) ∨
        ∃ b₁ b₂ sn,
          Ω₁.anons.toList.findSome? (fun p => g₁ p.1) = some b₁ ∧
          (Ω₁.setAnon u (C.plug v_new)).anons.toList.findSome? (fun p => g₂ p.1) = some b₂ ∧
          b₁.isHoleTarget = true ∧ b₂.isHoleTarget = true ∧
          b₁.read? Ω₁ = some (.loanShr ℓ sn) ∧
          b₂.read? (Ω₁.setAnon u (C.plug v_new)) = some (.loanShr ℓ sn) := by
      rw [cspi_findSome?_map_fst, cspi_findSome?_map_fst, hkeys]
      generalize Ω₁.anons.toList.map Prod.fst = ks
      induction ks with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons w ws ih =>
        simp only [List.findSome?_cons]
        by_cases hw : w = u
        · subst hw
          rcases cspi_findLoanShrInVal?_plug_noLoanShr ℓ hold_s hnew_s C hns with
            ⟨hn1, hn2⟩ | ⟨C₁, C₂, sn, hs1, hs2, he1, he2⟩
          · have hg1 : g₁ w = none := by simp [g₁, hu, hn1]
            have hg2 : g₂ w = none := by simp [g₂, SymState.getAnon?_setAnon_self, hn2]
            rw [hg1, hg2]; exact ih
          · have hg1 : g₁ w = some (.symHole (.anonHole w C₁)) := by simp [g₁, hu, hs1]
            have hg2 : g₂ w = some (.symHole (.anonHole w C₂)) := by
              simp [g₂, SymState.getAnon?_setAnon_self, hs2]
            rw [hg1, hg2]
            exact Or.inr ⟨.symHole (.anonHole w C₁), .symHole (.anonHole w C₂), sn,
              rfl, rfl, rfl, rfl,
              by simp [SymReadTarget.read?, SymHole.read?, hu, he1],
              by simp [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_self, he2]⟩
        · have hg21 : g₂ w = g₁ w := by
            dsimp [g₁, g₂]; rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hw)]
          rw [hg21]
          cases hgw : Ω₁.getAnon? w with
          | none =>
            have hg1 : g₁ w = none := by simp [g₁, hgw]
            rw [hg1]; exact ih
          | some vw =>
            cases hfw : findLoanShrInVal? ℓ vw with
            | none =>
              have hg1 : g₁ w = none := by simp [g₁, hgw, hfw]
              rw [hg1]; exact ih
            | some Cw =>
              obtain ⟨sn, hex⟩ := findLoanShrInVal?_sound ℓ vw Cw hfw
              have hg1 : g₁ w = some (.symHole (.anonHole w Cw)) := by simp [g₁, hgw, hfw]
              rw [hg1]
              exact Or.inr ⟨.symHole (.anonHole w Cw), .symHole (.anonHole w Cw), sn,
                rfl, rfl, rfl, rfl,
                by simp [SymReadTarget.read?, SymHole.read?, hgw, hex],
                by simp [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hw), hgw, hex]⟩
    let f_loc : LocalId × LocalSlot → Option SymReadTarget := fun p =>
      match Ω₁.getLocal? p.1 with
      | some (.live v') => (findLoanShrInVal? ℓ v').map fun C => .symHole (.localHole p.1 C)
      | _ => none
    unfold findLoanShr? at hf₁ ⊢
    change (match Ω₁.locals.toList.findSome? f_loc with | some t => some t | none => _) = some t₁ at hf₁
    change ∃ t₂, (match Ω₁.locals.toList.findSome? f_loc with | some t => some t | none => _) = some t₂ ∧ _
    cases hloc : Ω₁.locals.toList.findSome? f_loc with
    | some t_loc =>
      rw [hloc] at hf₁; injection hf₁ with htl; subst htl
      obtain ⟨⟨x, _⟩, _, hfx⟩ := cspi_findSome?_eq_some_mem hloc
      dsimp only [f_loc] at hfx
      cases hgx : Ω₁.getLocal? x <;> simp [hgx] at hfx
      rename_i sx; cases sx <;> simp at hfx
      rcases hfx with ⟨Cx, _, rfl⟩
      exact ⟨.symHole (.localHole x Cx), rfl, rfl, hr₁⟩
    | none =>
      rw [hloc] at hf₁
      dsimp only at hf₁ ⊢
      change (match Ω₁.anons.toList.findSome? (fun p => g₁ p.1) with | some t => some t | none => _) = some t₁ at hf₁
      change ∃ t₂, (match (Ω₁.setAnon u (C.plug v_new)).anons.toList.findSome? (fun p => g₂ p.1) with
        | some t => some t | none => _) = some t₂ ∧ _
      rcases han_step with ⟨hn1, hn2⟩ | ⟨b₁, b₂, sn, hs1, hs2, _, hb2, hrb1, hrb2⟩
      · rw [hn1] at hf₁; rw [hn2]
        dsimp only at hf₁
        have hnot_an : ∀ w Cw, t₁ ≠ .symHole (.anonHole w Cw) := by
          intro w Cw heq; subst heq
          split at hf₁
          · rename_i hab; obtain ⟨A, _, hfA⟩ := cspi_findSome?_eq_some_mem hab
            cases hfa : Ω₁.findAbs? A.id <;> simp [hfa] at hfA
            rcases hfA with ⟨_, _, _, hEq⟩; injection hf₁ with ht; rw [← hEq] at ht; cases ht
          · rw [Option.map_eq_some_iff] at hf₁; rcases hf₁ with ⟨_, _, hEq⟩; cases hEq
        have hr₂ : t₁.read? (Ω₁.setAnon u (C.plug v_new)) = some (.loanShr ℓ snap) := by
          cases t₁ with
          | symHole sh =>
            cases sh with
            | localHole _ _ => exact hr₁
            | anonHole w Cw => exact absurd rfl (hnot_an w Cw)
          | absHole _ _ _ => exact hr₁
          | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
        exact ⟨t₁, hf₁, ht₁, hr₂⟩
      · rw [hs1] at hf₁; rw [hs2]
        injection hf₁ with hb; subst hb
        rw [hr₁] at hrb1; cases hrb1
        exact ⟨b₂, rfl, hb2, hrb2⟩

private theorem cspi_findSome?_filter_none {α β : Type} (xs : List α) (p : α → Bool)
    (g : α → Option β) (hnone : ∀ a ∈ xs, p a = false → g a = none) :
    xs.findSome? g = (xs.filter p).findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons,
        hnone x (.head _) hp, ih (fun a ha => hnone a (.tail _ ha))]
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.findSome?_cons,
        ih (fun a ha => hnone a (.tail _ ha))]

/-- Inserting or erasing a fresh anonymous slot `u_pend` (`Ω.getAnon? u_pend = none`) storing a
    loan-free value `v_pend` (`v_pend.hasLoans = false`) leaves `findLoanShr?` **identically equal**
    and preserves all existing hole reads! -/
theorem cspi_findLoanShr_setAnon_fresh_noLoans
    {Ω : SymState} {u_pend : LLBC.Unnamed} {v_pend : SymVal}
    (hfresh : Ω.getAnon? u_pend = none) (hnoL : v_pend.hasLoans = false) (ℓ : LLBC.Loan) :
    findLoanShr? (Ω.setAnon u_pend v_pend) ℓ = findLoanShr? Ω ℓ := by
  have hv_none : findLoanShrInVal? ℓ v_pend = none :=
    cspi_findLoanShrInVal?_none_of_noLoanShr ℓ (os_containsLoanShr_imp_hasLoans_false hnoL ℓ)
  have hkeys_er : ((Ω.setAnon u_pend v_pend).eraseAnon u_pend).anons.toList.map Prod.fst =
      Ω.anons.toList.map Prod.fst :=
    cspi_extTreeMap_keys_eq_of_dom_eq _ _ fun w => by
      simp only [← SymState.getAnon?_eq_some_iff_mem_toList]
      dsimp only [SymState.getAnon?, SymState.setAnon, SymState.eraseAnon]
      rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
      by_cases hw : w = u_pend
      · subst hw
        have hf : Ω.anons[w]? = none := hfresh
        simp [Std.ReflCmp.compare_self, hf]
      · simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hw]
  have hfilt : ((Ω.setAnon u_pend v_pend).anons.toList.map Prod.fst).filter (· != u_pend) =
      Ω.anons.toList.map Prod.fst := by
    rw [← hkeys_er]
    refine cspi_sorted_list_eq_of_mem_iff
      (List.Pairwise.filter _ (List.pairwise_map.mpr (Ω.setAnon u_pend v_pend).anons.ordered_keys_toList))
      (List.pairwise_map.mpr ((Ω.setAnon u_pend v_pend).eraseAnon u_pend).anons.ordered_keys_toList)
      fun w => ⟨fun h => ?_, fun h => ?_⟩
    · rcases List.mem_filter.mp h with ⟨hm, hne_b⟩
      have hne : w ≠ u_pend := bne_iff_ne.mp hne_b
      rcases List.mem_map.mp hm with ⟨⟨w', vw⟩, hmem_ins, heq⟩
      dsimp only at heq; subst heq
      have hget : (Ω.setAnon u_pend v_pend).anons[w']? = some vw :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem_ins
      refine List.mem_map.mpr ⟨(w', vw), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, rfl⟩
      dsimp only [SymState.eraseAnon]
      rw [Std.ExtTreeMap.getElem?_erase]
      simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hne, hget]
    · rcases List.mem_map.mp h with ⟨⟨w', vw⟩, hmem_er, heq⟩
      dsimp only at heq; subst heq
      have hget : ((Ω.setAnon u_pend v_pend).eraseAnon u_pend).anons[w']? = some vw :=
        Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem_er
      dsimp only [SymState.eraseAnon] at hget
      rw [Std.ExtTreeMap.getElem?_erase] at hget
      by_cases hw : w' = u_pend
      · subst hw; simp [Std.ReflCmp.compare_self] at hget
      · simp only [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hw, ↓reduceIte] at hget
        exact List.mem_filter.mpr ⟨List.mem_map.mpr
          ⟨(w', vw), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩, bne_iff_ne.mpr hw⟩
  let g₁ : LLBC.Unnamed → Option SymReadTarget := fun u =>
    match (Ω.setAnon u_pend v_pend).getAnon? u with
    | some v' => (findLoanShrInVal? ℓ v').map fun C => SymReadTarget.symHole (.anonHole u C)
    | none => none
  let g₂ : LLBC.Unnamed → Option SymReadTarget := fun u =>
    match Ω.getAnon? u with
    | some v' => (findLoanShrInVal? ℓ v').map fun C => SymReadTarget.symHole (.anonHole u C)
    | none => none
  have han_eq :
      (Ω.setAnon u_pend v_pend).anons.toList.findSome? (fun p => g₁ p.1) =
      Ω.anons.toList.findSome? (fun p => g₂ p.1) := by
    rw [cspi_findSome?_map_fst, cspi_findSome?_map_fst,
      cspi_findSome?_filter_none ((Ω.setAnon u_pend v_pend).anons.toList.map Prod.fst) (· != u_pend)]
    · rw [hfilt]
      refine cspi_findSome?_congr fun w hw => ?_
      have hne : w ≠ u_pend := fun heq => by
        subst heq
        rcases List.mem_map.mp hw with ⟨⟨w', vw⟩, hm, heq'⟩
        dsimp only at heq'; subst heq'
        have hg := (Ω.getAnon?_eq_some_iff_mem_toList w' vw).mpr hm
        rw [hfresh] at hg; cases hg
      dsimp only [g₁, g₂]
      rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hne)]
    · intro w _ hbf
      have hweq : w = u_pend := bne_eq_false_iff_eq.mp hbf
      subst hweq
      dsimp only [g₁]
      simp [SymState.getAnon?_setAnon_self, hv_none]
  unfold findLoanShr?
  change (match Ω.locals.toList.findSome? _ with
    | some t => some t
    | none =>
      match (Ω.setAnon u_pend v_pend).anons.toList.findSome? (fun (p : LLBC.Unnamed × SymVal) => g₁ p.1) with
      | some t => some t
      | none => _) =
    (match Ω.locals.toList.findSome? _ with
    | some t => some t
    | none =>
      match Ω.anons.toList.findSome? (fun (p : LLBC.Unnamed × SymVal) => g₂ p.1) with
      | some t => some t
      | none => _)
  rw [han_eq]; rfl

theorem cspi_containsSym_imp_mem_allSyms {Ω : SymState} {σ : SymId}
    (hc : Ω.containsSym σ) : σ ∈ Ω.allSyms :=
  (mem_allSyms_iff_containsSym Ω σ).mpr hc

theorem cspi_symHole_read_containsSym {Ω : SymState} {h : SymHole} {v : SymVal} {σ : SymId}
    (hr : h.read? Ω = some v) (hc : v.containsSym σ = true) : σ ∈ Ω.allSyms := by
  apply cspi_containsSym_imp_mem_allSyms
  have hplug : ∀ (C : SymValCtx) (w : SymVal), w.containsSym σ = true → (C.plug w).containsSym σ = true := by
    intro C w hw; induction C with
    | hole => exact hw
    | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
    | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsSym, ih]
    | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, by simp, ih⟩
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i s; cases s <;> simp at hr
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inl ⟨x, C.plug v, hx, hplug C v hc⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp [hu] at hr
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inr (Or.inl ⟨u, C.plug v, hu, hplug C v hc⟩)

theorem cspi_symReadTarget_read_containsSym {Ω : SymState} {t : SymReadTarget} {v : SymVal} {σ : SymId}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some v) (hc : v.containsSym σ = true) :
    σ ∈ Ω.allSyms := by
  cases t with
  | symHole h => exact cspi_symHole_read_containsSym hr hc
  | absHole aid idx C =>
    apply cspi_containsSym_imp_mem_allSyms
    have hplug : ∀ (C : SymValCtx) (w : SymVal), w.containsSym σ = true → (C.plug w).containsSym σ = true := by
      intro C w hw; induction C with
      | hole => exact hw
      | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
      | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsSym, ih]
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, by simp, ih⟩
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr
    rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr
    rename_i en; cases hv' : en.val? <;> simp [hv'] at hr
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    have hA := List.mem_of_find?_eq_some hfa
    have hen := List.mem_of_getElem? he
    have hea : en.containsSym σ = true := by
      have hcv : (C.plug v).containsSym σ = true := hplug C v hc
      cases en <;> simp [AbsProjEntry.val?] at hv' <;> rw [← hv'] at hcv <;>
        simpa [SymVal.containsSym, AbsProjEntry.containsSym] using hcv
    exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨en, hen, hea⟩⟩)
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

private theorem cspi_symValContainsSymTy_imp_containsSym {σ₀ : SymId} {τ_s : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ₀ τ_s v) : v.containsSym σ₀ = true := by
  induction h with
  | sym => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hf, ih⟩

private theorem cspi_symValContainsSymBTy_imp_containsSym {σ₀ : SymId} {τ_b : SymTy} {v : SymVal}
    (h : symValContainsSymBTy σ₀ τ_b v) : v.containsSym σ₀ = true := by
  induction h with
  | symB => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hf, ih⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Full 3-way `EvalSymVal` congruence whenever `vals₁` and `vals₂` agree on every symbol
    occurring in `v` or in `Ω.allSyms` (covering `.borrowShrLocal` and `.borrowRes` snapshots). -/
theorem cspi_evalSymVal_congr_on_state
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ Ω.allSyms, ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
    (hstat : vals₂.stat = vals₁.stat) :
    ∀ {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      (∀ σ, v.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₁ v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ v τ a := by
  intro v τ a hv hev
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ =>
      (∀ σ, v.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ v τ a)
    (motive_2 := fun vs el as' _ =>
      (∀ f ∈ vs, ∀ σ, f.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
      EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ vs el as')
    (motive_3 := fun vs τs tup _ =>
      (∀ f ∈ vs, ∀ σ, f.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀) →
      EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω vals₂ vs τs tup)
    (fun b _ => .bool b)
    (fun uty n u hu _ => .uint uty n u hu)
    (fun ity n i hi _ => .sint ity n i hi)
    (fun c _ => .char c)
    (fun hfp heq _ => .fnDef hfp heq)
    (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq hv => .sym ((hv _ (by simp [SymVal.containsSym]) _).trans hg) hty heq)
    (fun hg hty heq hv => .symB ((hv _ (by simp [SymVal.containsSym]) _).trans hg) hty heq)
    (fun hg hty heq hv => .symSliceAsArray ((hv _ (by simp [SymVal.containsSym]) _).trans hg) hty heq)
    (fun hg hty heq hv => .symBSliceAsArray ((hv _ (by simp [SymVal.containsSym]) _).trans hg) hty heq)
    (fun _ ih hv => .box (ih fun σ hs => hv σ (by simpa [SymVal.containsSym] using hs)))
    (fun _ ih hv => .borrowMut (ih fun σ hs => hv σ (by simpa [SymVal.containsSym] using hs)))
    (fun hf ht hr _ ih _ =>
      .borrowShrLocal hf ht hr
        (ih fun σ hs => hΩ σ (cspi_symReadTarget_read_containsSym ht hr (by simpa [SymVal.containsSym] using hs))))
    (fun hf ht hr _ ih _ =>
      .borrowRes hf ht hr
        (ih fun σ hs => hΩ σ (cspi_symReadTarget_read_containsSym ht hr (by simpa [SymVal.containsSym] using hs))))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq _ => .borrowShrDynStatic hs hnot (hstat ▸ hget) hty heq)
    (fun _ ih hv => .loanShr (ih fun σ hs => hv σ (by simpa [SymVal.containsSym] using hs)))
    (fun hty hlen _ ih hv =>
      .array hty hlen (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)))
    (fun hty _ ih hv =>
      .slice hty (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)))
    (fun hty _ ih hv =>
      .arrayAsSlice hty (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)))
    (fun hty hlen _ ih hv =>
      .sliceAsArray hty hlen (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)))
    (fun _ heq ha ih hv =>
      .tuple (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)) heq ha)
    (fun _ heq ih hv => .pattern (ih hv) heq)
    (fun hfl _ hpk ih hv =>
      .structAdt hfl (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)) hpk)
    (fun hfl _ hpk ih hv =>
      .enumAdt hfl (ih fun f hf σ hs => hv σ (by
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hfs => .cons (ih1 (hfs _ (.head _))) (ih2 fun f hf => hfs f (.tail _ hf)))
    (fun _ => .nil)
    (fun _ ih hfs => .single (ih (hfs _ (.head _))))
    (fun _ _ ih1 ih2 hfs => .cons (ih1 (hfs _ (.head _))) (ih2 fun f hf => hfs f (.tail _ hf)))
    hev hv

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Transport `AnonMutPayloads` across any transition `(Ω₁, env₁) → (Ω₂, env₂)` that preserves
    `Ω.anons`, preserves `llbcAnon` on Mode-A (`anonApp? u = none`) slots, and preserves
    `EvalSymVal` on values whose symbols lie in `Ω₁.allSyms`. -/
theorem cspi_anonMutPayloads_congr_eval
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy}
    {placePin : BackSlotKey → List MrPlace}
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv sc.ctx}
    {anonApp₁? anonApp₂? : LLBC.Unnamed → Option TyApp}
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal}
    (han_eq : Ω₂.anons = Ω₁.anons)
    (hio : env₂.innerOrigin = env₁.innerOrigin)
    (hslot_ctx : ∀ u v, Ω₁.getAnon? u = some v →
      (∃ t_u, anonApp₂? u = some t_u) ∨
      (anonTy₂? u = anonTy₁? u ∧ anonApp₂? u = none ∧ anonApp₁? u = none ∧
        llbcAnon₂ u = llbcAnon₁ u))
    (heval : ∀ {w τ a},
      (∀ s, w.containsSym s = true → s ∈ Ω₁.allSyms) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals w τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env₂.vals w τ a)
    (hvals : ∀ s ∈ Ω₁.allSyms, ∀ τ₀, env₂.vals s τ₀ = env₁.vals s τ₀) :
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U
      sc.opaqueAdts sc.sglobSig anonTy₁? placePin Ω₁ env₁ anonApp₁? llbcAnon₁ ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U
        sc.opaqueAdts sc.sglobSig anonTy₂? placePin Ω₂ env₂ anonApp₂? llbcAnon₂ := by
  have hsymB_sym : ∀ {σ₀ τ_b v}, symValContainsSymBTy σ₀ τ_b v → v.containsSym σ₀ = true := by
    intro σ₀ τ_b v h; induction h with
    | symB => simp [SymVal.containsSym]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hf, ih⟩
  have hval : ∀ (v : SymVal) (τ : SymTy) (vl : LLBCVal),
      (∀ s, v.containsSym s = true → s ∈ Ω₁.allSyms) →
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin v τ vl ⊢@{IProp GF}
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω₂ env₂ placePin v τ vl := by
    intro v τ vl hsub
    exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U
      sc.opaqueAdts sc.sglobSig τ vl
      (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
      (fun _ _ _ hsw _ _ hev => heval (fun s hs => hsub s (hsw s hs)) hev)
      (fun s τ₀ hs => hvals s (hsub s hs) τ₀)
      (fun σ₀ τ_b a_b hb h2 => (hvals σ₀ (hsub σ₀ (hsymB_sym hb)) τ_b) ▸ h2)
      (fun _ _ _ _ _ => hio ▸ .rfl)
  unfold AnonMutPayloads
  rw [han_eq]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hm
  dsimp only
  have hu := (Ω₁.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
  rcases hslot_ctx u v hu with ⟨t_u, ht₂⟩ | ⟨hτ, hn₂, hn₁, hll⟩
  · rw [AnonMutSlot_eq_emp_of_anonApp_some _ _ _ _ _ _ _ _ _ _ _ _ _ ht₂ v (llbcAnon₂ u)]
    iintro _; itrivial
  · unfold AnonMutSlot; rw [hτ, hn₂, hn₁, hll]
    cases anonTy₁? u with
    | none => exact .rfl
    | some τ_a =>
      exact hval v τ_a (llbcAnon₁ u) fun s hs =>
        cspi_containsSym_imp_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs⟩))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Phase-2 `SymEnvCoherence` preservation across `env_exec.withVals upd` when `upd` agrees with
    `env_exec.vals` on `Ω.allSyms` and `stat` — requires **ZERO** `SymBEntryEvalValsIndep`
    because `e.valSym` evaluates against frozen `vals_symB`! -/
theorem cspi_symEnvCoherence_withVals_on_allSyms
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ Ω.allSyms, ∀ τ₀, (upd env_exec.vals) σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env_exec vals_symB extShrLoans) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L (env_exec.withVals upd) vals_symB extShrLoans where
  staticSigValid := hcoh.staticSigValid
  staticLoansWf := hcoh.staticLoansWf
  symCoherent := fun σ τ' hc => by
    have hmem : σ ∈ Ω.allSyms := by
      apply cspi_containsSym_imp_mem_allSyms
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ, v, hm, hs⟩ | ⟨ℓ, sn, hm, hs⟩⟩
      · exact Or.inl ⟨x, v, hx, cspi_symValContainsSymTy_imp_containsSym hs⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, cspi_symValContainsSymTy_imp_containsSym hs⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.borrowMut ℓ v, hm, by simpa [AbsProjEntry.containsSym] using cspi_symValContainsSymTy_imp_containsSym hs⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.loanShr ℓ sn, hm, by simpa [AbsProjEntry.containsSym] using cspi_symValContainsSymTy_imp_containsSym hs⟩⟩)
    rcases hcoh.symCoherent σ τ' hc with
      ⟨H, hres, a_hi, a_l1, hb, hget, hrel⟩ |
      ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hb, hg_sl, hg_arr, hlen, hcast, hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, (hΩ σ hmem _).trans hget, hrel⟩
    · exact Or.inr ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hb,
        (hΩ σ hmem _).trans hg_sl, (hΩ σ hmem _).trans hg_arr, hlen, hcast, hrel⟩
  symBCoherent := fun σ τ' hc => by
    have hmem : σ ∈ Ω.allSyms := by
      apply cspi_containsSym_imp_mem_allSyms
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ, v, hm, hs⟩ | ⟨ℓ, sn, hm, hs⟩⟩
      · exact Or.inl ⟨x, v, hx, cspi_symValContainsSymBTy_imp_containsSym hs⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, cspi_symValContainsSymBTy_imp_containsSym hs⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.borrowMut ℓ v, hm, by simpa [AbsProjEntry.containsSym] using cspi_symValContainsSymBTy_imp_containsSym hs⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.loanShr ℓ sn, hm, by simpa [AbsProjEntry.containsSym] using cspi_symValContainsSymBTy_imp_containsSym hs⟩⟩)
    rcases hcoh.symBCoherent σ τ' hc with
      ⟨e, a_l1, heq, hget, her, hvis, hev⟩ |
      ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, her, hget, hg_sl, hg_arr, hlen, hcast, hev⟩
    · exact Or.inl ⟨e, a_l1, heq, hget, her, (hΩ σ hmem _).trans hvis, hev⟩
    · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, her, hget,
        (hΩ σ hmem _).trans hg_sl, (hΩ σ hmem _).trans hg_arr, hlen, hcast, hev⟩
  symBPlainSymCoherent := hcoh.symBPlainSymCoherent
  symBInnerCoherent := hcoh.symBInnerCoherent
  pinCoherent := fun ℓ_root snap H a_hi w u hread hpin => by
    obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u hread hpin
    rcases hread with ⟨h_r, hr_r⟩
    refine ⟨τ_s, hres, a_l1, hrel, cspi_evalSymVal_congr_on_state hΩ hstat (fun σ hs => hΩ σ ?_) hev⟩
    exact cspi_symHole_read_containsSym hr_r (by simpa [SymVal.containsSym] using hs)
  sglobCoherent := hcoh.sglobCoherent
  shrLoanSnapEval := fun ℓ ty_b τ hbr heqEr hcar => by
    rcases hcoh.shrLoanSnapEval ℓ ty_b τ hbr heqEr hcar with
      ⟨t_loan, snap, hfind, ht, hread, a_snap, hev⟩ | hsg | ⟨ty_s, a_st, hstL, hng, hgst, heqR, hcarS⟩
    · refine Or.inl ⟨t_loan, snap, hfind, ht, hread, a_snap,
        cspi_evalSymVal_congr_on_state hΩ hstat (fun σ hs => hΩ σ ?_) hev⟩
      exact cspi_symReadTarget_read_containsSym ht hread (by simpa [SymVal.containsSym] using hs)
    · exact Or.inr (Or.inl hsg)
    · exact Or.inr (Or.inr ⟨ty_s, a_st, hstL, hng, by dsimp [SymExecEnv.withVals]; rw [hstat]; exact hgst, heqR, hcarS⟩)
  resLoanSnapEval := fun ℓ ty_b τ hbr heqEr hcar => by
    obtain ⟨t_loan, snap, hfind, ht, hread, a_snap, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hbr heqEr hcar
    refine ⟨t_loan, snap, hfind, ht, hread, a_snap,
      cspi_evalSymVal_congr_on_state hΩ hstat (fun σ hs => hΩ σ ?_) hev⟩
    exact cspi_symReadTarget_read_containsSym ht hread (by simpa [SymVal.containsSym] using hs)

theorem cspi_pushPendingAnons_allSyms_sup :
    ∀ (Ω : SymState) (vs : List SymVal) {σ : SymId},
      σ ∈ Ω.allSyms → σ ∈ (pushPendingAnons Ω vs).allSyms
  | _, [], _, h => h
  | Ω, v :: ws, σ, h => by
    apply cspi_pushPendingAnons_allSyms_sup (pushPendingAnon Ω v) ws
    rw [mem_allSyms_iff_containsSym] at h ⊢
    rcases h with ⟨x, vx, hx, hs⟩ | ⟨u, vu, hu, hs⟩ | habs
    · exact Or.inl ⟨x, vx, hx, hs⟩
    · have hne : u ≠ Ω.freshAnon := fun heq => by
        subst heq; rw [Ω.freshAnon_isFresh] at hu; cases hu
      refine Or.inr (Or.inl ⟨u, vu, ?_, hs⟩)
      simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne Ω v (Ne.symm hne)] using hu
    · exact Or.inr (Or.inr habs)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Transport `CharonStateInterpBodyPending` across `env_exec.withVals upd` whenever `upd`
    preserves `(pushPendingAnons Ω pendingVs).allSyms` and `stat` (`[P1-4]`). -/
theorem CharonStateInterpBodyPending_withVals_on_allSyms
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (pendingVs : List SymVal) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) env_exec)
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ (pushPendingAnons Ω pendingVs).allSyms, ∀ τ₀,
      (upd env_exec.vals) σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) (env_exec.withVals upd),
      wit'.L = wit.L ∧
      wit'.Γ = wit.Γ ∧
      wit'.Γ_symB = wit.Γ_symB ∧
      wit'.S = wit.S ∧
      wit'.anonTy? = wit.anonTy? ∧
      wit'.anonApp? = wit.anonApp? ∧
      wit'.F_anon = wit.F_anon ∧
      wit'.llbcAnon = wit.llbcAnon ∧
      (CharonStateInterpBodyPending sc γt γf fr Ω pendingVs env_exec wit extPin ⊢@{IProp GF}
        CharonStateInterpBodyPending sc γt γf fr Ω pendingVs (env_exec.withVals upd) wit' extPin) := by
  let Ω_p := pushPendingAnons Ω pendingVs
  have hΩ_base : ∀ σ ∈ Ω.allSyms, ∀ τ₀, (upd env_exec.vals) σ τ₀ = env_exec.vals σ τ₀ :=
    fun σ hσ τ₀ => hΩ σ (cspi_pushPendingAnons_allSyms_sup Ω pendingVs hσ) τ₀
  obtain ⟨dynStatRes', hDynTrans⟩ := wit.dynStatRes.transport_congr
    (vals₂ := (env_exec.withVals upd).vals) (Ω₂ := Ω_p)
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin)
    (fun _ e _ => by dsimp [SymExecEnv.withVals]; rw [hstat]; exact e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 =>
      wit.dynStatRes.statUniq ℓ τ₁ τ₂
        (by dsimp [SymExecEnv.withVals] at h1; rw [hstat] at h1; exact h1)
        (by dsimp [SymExecEnv.withVals] at h2; rw [hstat] at h2; exact h2))
  let wit' : CharonStateWit sc γt Ω_p (env_exec.withVals upd) :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := wit.F_loc
      F_anon := wit.F_anon, F_abs := wit.F_abs, complSyms := wit.complSyms
      llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon, slotRes := wit.slotRes
      U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs
      loanTy? := wit.loanTy?, ledger := wit.ledger, absLedger := wit.absLedger
      statRes := wit.statRes, dynStatRes := dynStatRes', extShrRetired := wit.extShrRetired
      localShrSide := wit.localShrSide, absShrSide := wit.absShrSide, placePin := wit.placePin
      slotResWit := wit.slotResWit, Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  refine ⟨wit', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold CharonStateInterpBodyPending
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin, huns, hleaf, hqret, hls, has, hsbf, hfaf, hextP⟩,
    #Hsglob, Hloc, Han, Hpoly, HanMut, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hleaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_p wit.Γ wit.Γ_symB wit.vals_symB (env_exec.withVals upd) :=
    ⟨fun s hs τ => (hleaf.1 s hs τ).trans (hΩ s hs τ).symm,
     fun ℓ ty hst => (hleaf.2.1 ℓ ty hst).trans (congrFun (congrFun hstat.symm ℓ) ty),
     hleaf.2.2⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact cspi_symEnvCoherence_withVals_on_allSyms hΩ hstat hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire, hpin, huns, hleaf', hqret, hls, has, hsbf, hfaf, hextP⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanMut]
  · iapply (cspi_anonMutPayloads_congr_eval (Ω₁ := Ω) (Ω₂ := Ω)
      (env₁ := env_exec) (env₂ := env_exec.withVals upd)
      (anonTy₁? := wit.anonTy?) (anonTy₂? := wit'.anonTy?)
      (anonApp₁? := wit.anonApp?) (anonApp₂? := wit'.anonApp?)
      (llbcAnon₁ := wit.llbcAnon) (llbcAnon₂ := wit'.llbcAnon) rfl rfl
      (fun u _ _ => by
        cases wit.anonApp? u with
        | some t_u => exact Or.inl ⟨t_u, rfl⟩
        | none => exact Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      (fun hw hev => cspi_evalSymVal_congr_on_state hΩ_base hstat (fun σ hs => hΩ_base σ (hw σ hs)) hev)
      hΩ_base)
    iexact HanMut
  isplitr; · iexact Hbdp
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag; iintro ⟨%hdagP, HdagL⟩
    isplitr; · { ipureintro; exact hdagP }
    iapply (BigSepL.bigSepL_mono fun _ => OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env_exec.withVals upd) rfl)
    iexact HdagL
  isplitl [Hshr]; · iexact Hshr
  isplitl [Hbag]; · iexact Hbag
  isplitl [Hled]; · iexact Hled
  isplitl [Habs]; · iexact Habs
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hDynTrans; iexact Hdyn
  iframe Hcomp Hlb Hret

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Transport `CharonStateInterpBody` (preserving `anonTy?`, `anonApp?`, `llbcAnon`, and `extPin`)
    across `env_exec.withVals upd` whenever `upd` preserves `Ω.allSyms` and `stat`. -/
theorem CharonStateInterpBody_withVals_on_allSyms
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ Ω.allSyms, ∀ τ₀, (upd env_exec.vals) σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    ∃ wit' : CharonStateWit sc γt Ω (env_exec.withVals upd),
      wit'.anonTy? = wit.anonTy? ∧
      wit'.anonApp? = wit.anonApp? ∧
      wit'.llbcAnon = wit.llbcAnon ∧
      (CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        CharonStateInterpBody sc γt γf fr Ω (env_exec.withVals upd) wit' extPin) := by
  obtain ⟨wit', _, _, _, _, hτ, ht, _, hl, htr⟩ :=
    CharonStateInterpBodyPending_withVals_on_allSyms sc γt γf fr Ω [] env_exec wit hΩ hstat extPin
  exact ⟨wit', hτ, ht, hl, htr⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Transport `CharonStateInterp` across `env_exec.withVals upd` whenever `upd` preserves `Ω.allSyms` and `stat`. -/
theorem CharonStateInterp_withVals_on_allSyms
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ Ω.allSyms, ∀ τ₀, (upd env_exec.vals) σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω (env_exec.withVals upd) extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  obtain ⟨wit', _, _, _, htr⟩ := CharonStateInterpBody_withVals_on_allSyms sc γt γf fr Ω env_exec wit hΩ hstat extPin
  exact htr.trans (CharonStateInterp_intro wit')

/-- Transport `CharonStateInterpPending` across `env_exec.withVals upd` whenever `upd` preserves
    `(pushPendingAnons Ω (pending.map Prod.fst)).allSyms` and `stat`. -/
theorem CharonStateInterpPending_withVals_on_allSyms
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (pending : List (PendingEntry T))
    (env_exec : SymExecEnv sc.ctx)
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ (pushPendingAnons Ω (pending.map Prod.fst)).allSyms, ∀ τ₀,
      (upd env_exec.vals) σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpPending sc ci TermPost fr Ω pending env_exec extPin ⊢@{IProp GF}
      CharonStateInterpPending sc ci TermPost fr Ω pending (env_exec.withVals upd) extPin := by
  unfold CharonStateInterpPending
  iintro ⟨%wit, Hbody, Hpend⟩
  obtain ⟨wit', hL, hΓ, hΓb, hS, hτ, ht, hFa, hl, htr⟩ :=
    CharonStateInterpBodyPending_withVals_on_allSyms sc ci.γt ci.γf fr
      Ω (pending.map Prod.fst) env_exec wit hΩ hstat extPin
  iexists wit'
  isplitl [Hbody]; · iapply htr; iexact Hbody
  rw [hL, hΓ, hΓb, hS, hτ, ht, hFa, hl]; iexact Hpend

theorem CharonSimInvPending_withVals_on_allSyms
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ (pushPendingAnons Ω (pending.map Prod.fst)).allSyms, ∀ τ₀,
      upd env_exec.vals σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω pending (env_exec.withVals upd) extPinHook := by
  unfold CharonSimInvPending
  iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hst]
  · iapply (CharonStateInterpPending_withVals_on_allSyms ci TermPost fr Ω pending env_exec hΩ hstat extPinHook)
    iexact Hst
  · iframe Hpool Hext

theorem CharonSimInv_withVals_on_allSyms
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (hΩ : ∀ σ ∈ Ω.allSyms, ∀ τ₀, upd env_exec.vals σ τ₀ = env_exec.vals σ τ₀)
    (hstat : (upd env_exec.vals).stat = env_exec.vals.stat)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω (env_exec.withVals upd) extPinHook := by
  unfold CharonSimInv
  iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hst]
  · iapply CharonStateInterp_withVals_on_allSyms sc ci.γt ci.γf fr Ω env_exec hΩ hstat extPinHook
    iexact Hst
  · iframe Hpool Hext

theorem cspi_pushPendingAnons_allSyms_sub :
    ∀ (Ω : SymState) (vs : List SymVal) {σ : SymId},
      σ ∈ (pushPendingAnons Ω vs).allSyms →
      σ ∈ Ω.allSyms ∨ ∃ w ∈ vs, w.containsSym σ = true
  | _, [], _, h => Or.inl h
  | Ω, v :: ws, σ, h => by
    rcases cspi_pushPendingAnons_allSyms_sub (pushPendingAnon Ω v) ws h with h1 | ⟨w, hw, hcw⟩
    · rw [mem_allSyms_iff_containsSym] at h1
      rcases h1 with ⟨x, vx, hx, hs⟩ | ⟨u, vu, hu, hs⟩ | habs
      · exact Or.inl (cspi_containsSym_imp_mem_allSyms (Or.inl ⟨x, vx, hx, hs⟩))
      · by_cases heq : u = Ω.freshAnon
        · subst heq
          simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
          subst hu
          exact Or.inr ⟨v, .head _, hs⟩
        · simp only [pushPendingAnon, SymState.getAnon?_setAnon_ne Ω v (Ne.symm heq)] at hu
          exact Or.inl (cspi_containsSym_imp_mem_allSyms (Or.inr (Or.inl ⟨u, vu, hu, hs⟩)))
      · exact Or.inl (cspi_containsSym_imp_mem_allSyms (Or.inr (Or.inr habs)))
    · exact Or.inr ⟨w, .tail _ hw, hcw⟩

mutual
  /-- Self-contained `RefreshCopyValRange` symbol-set, freshness, and `upd` non-interference laws. -/
  theorem cspi_refreshCopyValRange_laws {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd) :
      symsInVal v' = newSyms ∧
      (∀ σ ∈ newSyms, Ω.SymFresh σ ∧ s₀ ≤ σ ∧ σ < s₁) ∧
      (∀ (vals : SymValEnv ctx) {σ : SymId}, σ ∉ newSyms → ∀ τ₀, upd vals σ τ₀ = vals σ τ₀) ∧
      (∀ (vals : SymValEnv ctx), (upd vals).stat = vals.stat) := by
    match h with
    | .leafPlain _ hl =>
      refine ⟨?_, (fun _ hm => by cases hm), (fun _ _ _ _ => rfl), fun _ => rfl⟩
      cases v <;> simp only at hl <;> try contradiction
      all_goals exact symsInVal_leaf _ trivial
    | .sym (σ_new := σ_new) hfr hb =>
      refine ⟨symsInVal_sym _ _,
        (fun σ' hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨hfr, hb.1, hb.2⟩),
        (fun vals {σ'} hnot τ₀ => ?_), fun _ => rfl⟩
      have hne : (σ' == σ_new) = false := beq_false_of_ne fun heq => hnot (by simp [heq])
      simp [SymValEnv.aliasSymTyped_sym, hne]
    | .tuple hl =>
      obtain ⟨h1, h2, h3, h4⟩ := cspi_refreshCopyValListRange_laws hl
      exact ⟨by simp [symsInVal, collectInVal_tuple, h1], h2, h3, h4⟩
    | .variant hl =>
      obtain ⟨h1, h2, h3, h4⟩ := cspi_refreshCopyValListRange_laws hl
      exact ⟨by simp [symsInVal, collectInVal_variant, h1], h2, h3, h4⟩
    | .array hl =>
      obtain ⟨h1, h2, h3, h4⟩ := cspi_refreshCopyValListRange_laws hl
      exact ⟨by simp [symsInVal, collectInVal_array, h1], h2, h3, h4⟩

  theorem cspi_refreshCopyValListRange_laws {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.flatMap symsInVal = newSyms ∧
      (∀ σ ∈ newSyms, Ω.SymFresh σ ∧ s₀ ≤ σ ∧ σ < s₁) ∧
      (∀ (vals : SymValEnv ctx) {σ : SymId}, σ ∉ newSyms → ∀ τ₀, upd vals σ τ₀ = vals σ τ₀) ∧
      (∀ (vals : SymValEnv ctx), (upd vals).stat = vals.stat) := by
    match h with
    | .nil _ =>
      exact ⟨rfl, (fun _ hm => by cases hm), (fun _ _ _ _ => rfl), fun _ => rfl⟩
    | .cons hhd htl =>
      have hle_hd := hhd.le
      have hle_tl := htl.le
      obtain ⟨a1, a2, a3, a4⟩ := cspi_refreshCopyValRange_laws hhd
      obtain ⟨b1, b2, b3, b4⟩ := cspi_refreshCopyValListRange_laws htl
      refine ⟨by simp [List.flatMap_cons, a1, b1],
        (fun σ hm => (List.mem_append.mp hm).elim
          (fun h1 => let ⟨hf, hl, hr⟩ := a2 σ h1; ⟨hf, hl, Nat.lt_of_lt_of_le hr hle_tl⟩)
          (fun h2 => let ⟨hf, hl, hr⟩ := b2 σ h2; ⟨hf, Nat.le_trans hle_hd hl, hr⟩)),
        (fun vals {σ} hnot τ₀ =>
          (b3 _ (fun hm => hnot (List.mem_append_right _ hm)) τ₀).trans
            (a3 vals (fun hm => hnot (List.mem_append_left _ hm)) τ₀)),
        fun vals => (b4 _).trans (a4 vals)⟩
end

/-- Transport `CharonSimInvPending` across `RefreshCopyValRange` from `Ω.SymFresh` + pending disjointness. -/
theorem CharonSimInvPending_withVals_of_refreshCopyValRange
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx}
    {s₀ s₁ : SymId} {v v_copy : SymVal} {newSyms : List SymId}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (href : RefreshCopyValRange krate sc.ctx Ω s₀ s₁ v v_copy newSyms upd)
    (hfresh_pend : ∀ σ ∈ symsInVal v_copy, ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω pending (env_exec.withVals upd) extPinHook := by
  obtain ⟨hsy, hfr, hne, hst⟩ := cspi_refreshCopyValRange_laws href
  exact CharonSimInvPending_withVals_on_allSyms
    (fun σ hmem τ₀ =>
      hne env_exec.vals
        (fun hns => by
          have hsy_m : σ ∈ symsInVal v_copy := hsy ▸ hns
          rcases cspi_pushPendingAnons_allSyms_sub Ω (pending.map Prod.fst) hmem with hΩ | ⟨w, hw, hcw⟩
          · exact (hfr σ hns).1 ((mem_allSyms_iff_containsSym Ω σ).mp hΩ)
          · rw [hfresh_pend σ hsy_m w hw] at hcw; cases hcw) τ₀)
    (hst env_exec.vals)
    extPinHook

/-- Transport `CharonSimInvPending` across `RefreshCopyVal` from `Ω.SymFresh` + pending disjointness
    (`hfresh_pend`, `[03:56:42Z]` #1). -/
theorem CharonSimInvPending_withVals_of_refreshCopyVal
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx}
    {v v_copy : SymVal} {newSyms : List SymId} {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (href : RefreshCopyVal krate sc.ctx Ω v v_copy newSyms upd)
    (hfresh_pend : ∀ σ ∈ symsInVal v_copy, ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω pending (env_exec.withVals upd) extPinHook :=
  let ⟨_, _, _, hr⟩ := href
  CharonSimInvPending_withVals_of_refreshCopyValRange hr hfresh_pend extPinHook

/-- Transport `CharonSimInv` across `RefreshCopyVal` directly from `Ω.SymFresh` on `newSyms`
    (with ZERO `SymBEntryEvalValsIndep` assumption!). -/
theorem CharonSimInv_withVals_of_refreshCopyVal
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {v v_copy : SymVal} {newSyms : List SymId} {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (href : RefreshCopyVal krate sc.ctx Ω v v_copy newSyms upd)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω (env_exec.withVals upd) extPinHook := by
  let ⟨_, _, _, hr⟩ := href
  obtain ⟨_, hfr, hne, hst⟩ := cspi_refreshCopyValRange_laws hr
  exact CharonSimInv_withVals_on_allSyms
    (fun σ hmem τ₀ =>
      hne env_exec.vals
        (fun hns => (hfr σ hns).1 ((mem_allSyms_iff_containsSym Ω σ).mp hmem)) τ₀)
    (hst env_exec.vals)
    extPinHook

/-- Transport `CharonSimInvPending` across `env_exec.insertVal σ_new τ_new a_new` from
    `(pushPendingAnons Ω (pending.map Prod.fst)).SymFresh σ_new`. -/
theorem CharonSimInvPending_insertVal_of_symFresh
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {pending : List (PendingEntry T)}
    {env_exec : SymExecEnv sc.ctx}
    {σ_new : SymId} {τ_new : SymTy} (a_new : sc.ctx.carrier τ_new)
    (hfresh : (pushPendingAnons Ω (pending.map Prod.fst)).SymFresh σ_new)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extPinHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω pending
        (env_exec.insertVal σ_new τ_new a_new) extPinHook :=
  CharonSimInvPending_withVals_on_allSyms (upd := fun v => v.insert σ_new τ_new a_new)
    (fun σ hmem τ₀ => by
      have hne : σ ≠ σ_new := fun heq =>
        hfresh (heq ▸ (mem_allSyms_iff_containsSym _ σ).mp hmem)
      exact SymValEnv.insert_ne env_exec.vals τ_new τ₀ a_new (Or.inl hne))
    rfl
    extPinHook

/-- Transport `CharonSimInv` across `env_exec.insertVal σ_new τ_new a_new` from `Ω.SymFresh σ_new`
    (with ZERO `SymBEntryEvalValsIndep` assumption!). -/
theorem CharonSimInv_insertVal_of_symFresh
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    {σ_new : SymId} {τ_new : SymTy} (a_new : sc.ctx.carrier τ_new)
    (hfresh : Ω.SymFresh σ_new)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω (env_exec.insertVal σ_new τ_new a_new) extPinHook :=
  CharonSimInv_withVals_on_allSyms (upd := fun v => v.insert σ_new τ_new a_new)
    (fun σ hmem τ₀ => by
      have hne : σ ≠ σ_new := fun heq => hfresh (heq ▸ (mem_allSyms_iff_containsSym Ω σ).mp hmem)
      exact SymValEnv.insert_ne env_exec.vals τ_new τ₀ a_new (Or.inl hne))
    rfl
    extPinHook

/-- General operand value-correlation predicate matching `M58`'s `RvalValRel`. -/
noncomputable def CharonOperandValRel
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) :
    (τ_sym : SymTy) → sc.ctx.carrier τ_sym → MrValue → _root_.MiniRust.Ty → IProp GF
  | .scalar s, a, mv, ty => iprop(⌜CharonScalarStaticRel sc s a mv ty⌝)
  | τ_sym, a, mv, ty =>
    match hres : sc.env.resolve? τ_sym with
    | some H =>
      iprop(∃ a_hi : H.HiTy,
        ⌜ty = H.semInterp.resolvedTy.ty ∧ sc.bridge.rel τ_sym H hres a a_hi⌝ ∗
        H.hiOwnVal γt a_hi mv)
    | none => val_valid T pc.env mv ty

end LoanShrAndEnvTransport

/-! ## Section 2: Direct `ownPlace` Load Rules, Ledger Transport, & Plug Invariance -/

section PlaceCoreHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem cspi_wpWith_bind_prod_inv
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    {A B C : Type} (t : _root_.ITree.ITree (termE ⊕ₑ Eff) (A × B))
    (k : A → B → _root_.ITree.ITree (termE ⊕ₑ Eff) C) (Φ : C → IProp GF) :
    wpWith MSpecs M TermPost (do let p ← t; k p.1 p.2) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost t (fun p => wpWith MSpecs M TermPost (k p.1 p.2) Φ) :=
  wpWith_bind_inv t (fun p => k p.1 p.2) Φ

/-- Lift `|={⊤}=> ⌜False⌝` into any `LPlaceWP`. -/
theorem cspi_lplace_fupd_false_elim
    {ctx : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {th : Thread (BasicMem T)} {mmPl : PlaceExpr} {Φ : MrPlace → _root_.MiniRust.Ty → IProp GF} :
    (|={⊤}=> (⌜False⌝ : IProp GF)) ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPl Φ := by
  iintro Hupd
  iapply (LPlaceWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  imod Hupd with %hf; exact False.elim hf

/-- Lift `|={⊤}=> ⌜False⌝` into any `LValWP`. -/
theorem cspi_lval_fupd_false_elim
    {ctx : AstFunCtx T GF pc SemCtx.empty} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {th : Thread (BasicMem T)} {mmOp : ValueExpr} {Φ : MrValue → _root_.MiniRust.Ty → IProp GF} :
    (|={⊤}=> (⌜False⌝ : IProp GF)) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  iintro Hupd
  iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  imod Hupd with %hf; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem cspi_ownPlace_to_uninit
    {κ : InstCtx T GF pc SemCtx.empty}
    (hFuel : BundleFuelStable T pc.bundle) (hDeinit : InstCtxDeinitOk κ)
    (γt : LLBCThreadId)
    {t : TyApp} {rty : ResolvedTy} {p : MrPlace} {v_old : LLBCVal}
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hnc : TyAppNoCycleStubs t)
    (hres : TyApp.resolve? T pc κ t false 64 = .ok rty)
    (_hsized : rty.pointee.layout.isSized = true)
    (hold : v_old.hasNoLoans = true) :
    (evalTyAppPreds κ t).ownPlace γt p v_old ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
  rw [evalTyAppPreds_ownPlace]
  exact deinit_evalOwnPlace_with hFuel κ hDeinit t rty htr hnc
    (TyApp.resolve?_allowPo_mono pc κ hres) γt p v_old hold 64

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Public transport for `LocalShrLoanLedger` across any `Ω₁ → Ω₂`, `Γ₁ → Γ₂`, `F_loc₁ → F_loc₂`,
    `F_anon₁ → F_anon₂` preserving `ℓ_root`, `ℓ_phys`, `pin`, `q_ret`, and `snap`
    (with entry-correspondence witness for `localShrSide.Covers.transport_ledger`). -/
theorem cspi_localLedger_transport
    {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} {F_loc₁ F_loc₂ : LocalId → BorShrFracMap}
    {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ₁ Γ_symB S γt Ω₁ F_loc₁ F_anon₁ F_abs complSyms)
    (mapEntry :
      (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ₁ Γ_symB S γt Ω₁ F_loc₁ F_anon₁ F_abs complSyms) →
      e ∈ l.entries →
      LocalShrLoanLedgerEntry T GF Eff pc env L Γ₂ Γ_symB S γt Ω₂ F_loc₂ F_anon₂ F_abs complSyms)
    (hroot : ∀ e he, (mapEntry e he).ℓ_root = e.ℓ_root)
    (hsnap : ∀ e he, (mapEntry e he).snap = e.snap)
    (hret  : ∀ e he, (mapEntry e he).retTok = e.retTok)
    (hcov  : ∀ ℓ, SymHoleHostedLoanShr Ω₂ ℓ → SymHoleHostedLoanShr Ω₁ ℓ) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L Γ₂ Γ_symB S γt Ω₂ F_loc₂ F_anon₂ F_abs complSyms,
      (l.inv ⊢@{IProp GF} l'.inv) ∧
      l'.entries.map (·.snap) = l.entries.map (·.snap) ∧
      (∀ e' ∈ l'.entries, ∃ e, ∃ he : e ∈ l.entries, e' = mapEntry e he) :=
  os_localLedger_transport_full l mapEntry hroot hret hcov hsnap

end PlaceCoreHelpers

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section PlaceCoreSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ_new : SymId} {τ_new : SymTy} (a_new : sc.ctx.carrier τ_new)
    (hfresh : Ω.SymFresh σ_new) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω (env_exec.insertVal σ_new τ_new a_new) extPinHook :=
  CharonSimInv_insertVal_of_symFresh a_new hfresh extPinHook

end PlaceCoreSanityCanaries

end Aeneas.IrisWP
