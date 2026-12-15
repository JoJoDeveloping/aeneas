/-
  Wave-3C Phase-2 `M63` Core Companion: Pure `CallLoweringAbiAlign` (`[P0-CALL-RESOLVES-VACUOUS]`),
  4-Way Direct/Trait/Indirect × Unpacked/Packed `.Call` Execution Dispatch, & Concrete
  `CallDagRegionPack` Constructor (`[P2-1]`)
  (`Proofs.Aeneas.IrisWP.StmtSoundCallDagExecCore`).
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallDag

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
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

/-! ## Section 1: `RegularDirectCall`, `CallInPf`, & Pure `CallLoweringAbiAlign` (`[P0-CALL-RESOLVES-VACUOUS]`) -/

section CallLoweringAbiAlignment

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- General `RegularDirectCall` constructor covering both `FunId` callees and trait-clause /
    static-impl method callees (`.Trait tr mid`) whose monomorphized resolution is neither
    `noopDestruct` nor a by-value `dyn Trait` trampoline (`some rawRecvTy`). -/
theorem regularDirectCall_of_not_noop_not_dynByVal
    {sem : SemCtx T GF pc} (ctx : AstFunCtx T GF pc sem) (fp : _root_.MiniRust.LLBC.FnPtr)
    (hnot_noop : ∀ callee,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee ≠ .ok .noopDestruct)
    (hnot_dynByVal : ∀ callee tid dt dc mid mt mc mtr da dad dsp data dnsa,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee =
        .ok (.dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa) →
      ∀ cacheKey rawRecvTy trampFn,
        buildDynTrampolineSpec? T pc.bundle tid dt dc mid mt mc mtr da dad dsp data dnsa ≠
          .ok (cacheKey, some rawRecvTy, trampFn)) :
    RegularDirectCall ctx fp := by
  intro callee rc hfp hres
  refine ⟨fun h => hnot_noop callee hfp (h ▸ hres), ?_⟩
  intro tid dt dc mid mt mc mtr da dad dsp data dnsa hrc
  exact hnot_dynByVal callee tid dt dc mid mt mc mtr da dad dsp data dnsa hfp (hrc ▸ hres)

/-- Concrete `RegularDirectCall` constructor for any `FnPtr` (including trait-clause methods
    `.Trait tr mid g`) whose `resolveCalleeFull?` resolves to a non-`noopDestruct`, non-`dynDispatch`
    callee (such as `.mono`, `.builtinCopyClone`, `.staticGlobalGetter`, or `.staticInitAddr`). -/
theorem regularDirectCall_of_resolved_non_dyn
    {sem : SemCtx T GF pc} (ctx : AstFunCtx T GF pc sem) (fp : _root_.MiniRust.LLBC.FnPtr)
    (hnon_dyn : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      rc ≠ .noopDestruct ∧
      ∀ tid dt dc mid mt mc mtr da dad dsp data dnsa,
        rc ≠ .dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa) :
    RegularDirectCall ctx fp := by
  apply regularDirectCall_of_not_noop_not_dynByVal ctx fp
  · intro callee hfp
    exact fun hres => (hnon_dyn callee .noopDestruct hfp hres).1 rfl
  · intro callee tid dt dc mid mt mc mtr da dad dsp data dnsa hfp hres
    exact False.elim ((hnon_dyn callee _ hfp hres).2 tid dt dc mid mt mc mtr da dad dsp data dnsa rfl)

/-- Pure `ci`-independent CFG-lowering witness that `(.Call c dest _)` appears in `pf`,
    coupling `(c, dest)` to a concrete `.Call` or `.CallIndirect` terminator in `pf.blocks`
    (the `.Call` counterpart of `StmtSoundDrop.DropPreciseInPf`). -/
def CallInPf (krate : _root_.MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (pf : PolyFunction) (argCount : Nat)
    (c : _root_.MiniRust.LLBC.Call) (dest : _root_.MiniRust.LLBC.Place) : Prop :=
  ∃ curBb fullSs expectedKind nextW uwTgt? term mDest callDest,
    lookupBlock? pf.blocks curBb =
      some { statements := fullSs, terminator := term, kind := expectedKind } ∧
    PlaceLowers krate ptrSize bundle dest mDest ∧
    ((∃ callee cc cargs fp,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        c.func = .Regular fp ∧
        FnPtrLowers krate ptrSize bundle fp callee ∧
        checkCallRegularAbi krate fp cc = true ∧
        CallArgsLowers krate ptrSize bundle c.args cargs) ∨
     (∃ fnVal cc cargs,
        term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
        ((∃ p mp, c.func = .Move p ∧ PlaceLowers krate ptrSize bundle p mp ∧ fnVal = .Load mp) ∨
         (∃ co, c.func = .Const co ∧ OperandLowers krate ptrSize bundle (.Const co) fnVal)) ∧
        checkCallIndirectAbi argCount c.func cc = true ∧
        CallArgsLowers krate ptrSize bundle c.args cargs))

/-- Extract `CallInPf` directly from any `.Call` `AstState` witness via `astStmtsLower_call_inv`. -/
theorem astState_call_inPf
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {c : _root_.MiniRust.LLBC.Call} {dest : _root_.MiniRust.LLBC.Place} {onUnwind : _root_.MiniRust.LLBC.Block}
    {rest : List _root_.MiniRust.LLBC.Statement}
    (st : AstState T ctx ci (.Call c dest onUnwind :: rest)) :
    CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c dest := by
  rcases st.pos with ⟨_, ⟨p⟩⟩
  obtain ⟨nextW, _, uwTgt?, _, _, fullSs, _, term, mDest, callDest,
    hblk, _, hpl, _, hterm, _, _, _, _⟩ := astStmtsLower_call_inv p.hlower
  exact ⟨_, fullSs, _, nextW, uwTgt?, term, mDest, callDest, hblk, hpl, hterm⟩

/-- Computable check (`by decide` on `pf`) that `pf.blocks` contains no `.Call` or `.CallIndirect`
    terminators. -/
def checkPfNoCalls (pf : PolyFunction) : Bool :=
  pf.blocks.all fun (_, blk) =>
    match blk.terminator with
    | .Call _ _ _ _ _ _ => false
    | .CallIndirect _ _ _ _ _ _ => false
    | _ => true

theorem callInPf_false_of_checkPfNoCalls
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {pf : PolyFunction} {argCount : Nat}
    {c : _root_.MiniRust.LLBC.Call} {dest : _root_.MiniRust.LLBC.Place}
    (hpf : checkPfNoCalls pf = true)
    (hin : CallInPf krate ptrSize bundle pf argCount c dest) : False := by
  obtain ⟨curBb, fullSs, expectedKind, nextW, uwTgt?, term, _, callDest, hblk, _, hterm⟩ := hin
  unfold lookupBlock? at hblk
  obtain ⟨⟨bid, blk⟩, hfind, hblk_eq⟩ := Option.map_eq_some_iff.mp hblk
  dsimp only at hblk_eq
  have hmem := List.mem_of_find?_eq_some hfind
  have hall := List.all_eq_true.mp hpf (bid, blk) hmem
  dsimp only at hall
  have hterm_blk : blk.terminator = term := by
    have := congrArg PolyBasicBlock.terminator hblk_eq; simpa using this
  rw [hterm_blk] at hall
  rcases hterm with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> simp at hall

/-- Program-level `FnPtrDomValid` table completeness (definitionally equal to
    `BodySoundInputsInst.GlobalFnPtrsDomValid`). -/
def CallGlobalFnPtrsDomValid (env : GlobalEnv (BasicMem T)) : Prop :=
  ∀ fnName fn, env.prog.functions.get fnName = some fn →
    ∃ fnPtrVal, FnPtrDomValid env fnName fnPtrVal

theorem callFnDom_of_globalFnPtrsValid
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat}
    {tbl : MonoTables} {monoEnv : MonoEnv}
    (hdom : CallGlobalFnPtrsDomValid pc.env)
    (fp : _root_.MiniRust.LLBC.FnPtr) (callee : PolyCallee) (fnName : FnName)
    (_hlow : FnPtrLowers krate ptrSize pc.bundle fp callee)
    (hci : CalleeInst T pc.bundle pc.env.prog tbl monoEnv callee (some fnName)) :
    ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal := by
  obtain ⟨fn, hfn⟩ := calleeInst_some_fn hci
  exact hdom fnName fn hfn

/-- Monomorphized MiniRust destination type `ret_ty` corresponding to LLBC `dest` under `ctx`. -/
def CallDestMrTyCompat {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (dest : MiniRust.LLBC.Reg.Place) (ret_ty : _root_.MiniRust.Ty) : Prop :=
  (∃ pty rty, TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase pty ∧
    resolvePoly? T pc.bundle ctx.κ.monoEnv pty false = .ok rty ∧ rty.ty = ret_ty) ∨
  (∃ τ_dest t_sub rty_sub,
    placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest ∧
    SymTyAppCompat sc.env τ_dest t_sub ∧
    TyApp.resolve? T pc ctx.κ t_sub false 64 = .ok rty_sub ∧
    rty_sub.ty = ret_ty)

/-- Pointwise monomorphized MiniRust argument types `argTys` corresponding to `(c.args, inputTys)`. -/
def CallArgOneMrTyCompat {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc sem)
    (τ_in : SymTy) (cty : _root_.MiniRust.Ty) : Prop :=
  ∃ τ_i t_i rty_i,
    τ_i.eqUpToRegions τ_in = true ∧
    SymTyAppCompat sc.env τ_i t_i ∧
    TyApp.resolve? T pc ctx.κ t_i false 64 = .ok rty_i ∧
    rty_i.ty = cty

/-- Syntactic flat-argument type predicate (`StmtSoundCallFlatCore.isFlatArgTy` counterpart). -/
def callIsFlatArgTy : SymTy → Bool
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      callIsFlatArgTy e
  | .box inner | .pattern inner _ => callIsFlatArgTy inner
  | .ref _ inner _ => !inner.hasBorrows
  | t => !t.hasBorrows
termination_by t => sizeOf t

/-- Syntactic flat-return type predicate (`StmtSoundCallFlatCore.isFlatRetTy` counterpart). -/
noncomputable def callIsFlatRetTy (env : HiTypeEnv T GF Eff pc) : SymTy → Bool
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      callIsFlatRetTy env e
  | .box inner =>
    if inner.hasBorrows then
      (match ovsStripPatternsCore inner with
       | .ref _ _ _ => callIsFlatRetTy env inner
       | _ => false)
    else true
  | .pattern inner _ => callIsFlatRetTy env inner
  | .ref _ inner .Mut => !inner.hasBorrows && !isUnsizedTarget env inner &&
      (match ovsStripPatternsCore inner with | .slice _ => false | _ => true)
  | .ref _ inner .Shared => !inner.hasBorrows && !isUnsizedTarget env inner
  | t => !t.hasBorrows
termination_by t => sizeOf t

/-- Syntactic check that a return `SymTy` contains no `'static` (`.erased`) reference output. -/
def callHasNoErasedRefOut : SymTy → Bool
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      callHasNoErasedRefOut e
  | .box inner | .pattern inner _ => callHasNoErasedRefOut inner
  | .ref ρ inner _ => (ρ != .erased) && callHasNoErasedRefOut inner
  | _ => true
termination_by t => sizeOf t

/-- Pure general outlives-DAG signature well-formedness for a `callOracle`-resolved entry
    (Batch 166 `[P1-2]`: without flat-only `nestedInnerRegions = []` / `callIsFlatArgTy`
    restrictions so nested-borrow and outlives-DAG callees satisfy `CallLoweringAbiAlign`). -/
structure CallEntryDagWf {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (entry : CallSpecEntry Eff krate sc.ctx) : Prop where
  hsig_in  : entry.inputTys = entry.info.sig.inputs
  hsig_out : entry.outputTy = entry.info.sig.output
  hdag_sig : isDagSig entry.info.sig = true
  hord_sig : entry.info.outlivesDagOrder = outlivesDagOrder entry.info.sig
  hregs_nd : entry.info.outlivesDagOrder.Nodup

/-- Pure signature well-formedness & flat-DAG compatibility for a flat-only `callOracle` entry. -/
structure CallEntryFlatDagWf {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (entry : CallSpecEntry Eff krate sc.ctx) : Prop extends CallEntryDagWf sc entry where
  hni_nil       : entry.info.sig.nestedInnerRegions = []
  hrem_edge_nil : ∀ r_short r_long, entry.info.remEdgeSlotTysFor r_short r_long = []
  hflat_in      : ∀ τ ∈ entry.info.sig.inputs, callIsFlatArgTy τ = true
  hflat_out     : callIsFlatRetTy sc.env entry.info.sig.output = true
  hout_no_stat  : callHasNoErasedRefOut entry.info.sig.output = true

/-- Body-level pure Iris-free LLBC/MiniRust call-lowering & ABI alignment bundle
    (`[P0-CALL-RESOLVES-VACUOUS]`, the `.Call` counterpart of `StmtSoundDrop.DropLoweringAlignHyp`):
    connects MiniRust `FnPtrLowers` / `CalleeInst` (both `.Fun` and `.Trait` methods) and indirect
    `.Move` / `.Const` function pointers to `hcallees.callResolvesTo`, `FnPtrDomValid`,
    `callee_fn` `Wf` / `localsValidSize` / `calling_convention`, `ret` & `args`
    `checkAbiCompatibility`, and `CallEntryDagWf`. -/
structure CallLoweringAbiAlign
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx) : Prop where
  entry_wf :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      CallEntryDagWf sc entry
  regular_direct :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (fp : MiniRust.LLBC.Reg.FnPtr),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      c.func = .Regular fp →
      RegularDirectCall ctx fp.erase
  regular_fn_dom :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (fp : MiniRust.LLBC.Reg.FnPtr)
      (callee : PolyCallee) (fnName : FnName),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      c.func = .Regular fp →
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal
  regular_resolves :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (fp : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (fnName : FnName),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      c.func = .Regular fp →
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      hcallees.callResolvesTo c.func fnName
  regular_abi :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (fp : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (cc : CallingConvention)
      (fnName : FnName) (callee_fn : Function)
      (ret_ty : _root_.MiniRust.Ty) (argTys : List _root_.MiniRust.Ty),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      c.func = .Regular fp →
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      checkCallRegularAbi ctx.krate fp.erase cc = true →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      pc.env.prog.functions.get fnName = some callee_fn →
      CallDestMrTyCompat sc ctx dest ret_ty →
      List.Forall₂ (CallArgOneMrTyCompat sc ctx) entry.inputTys argTys →
      Function.Wf T callee_fn pc.env.prog ∧
      Function.localsValidSize T callee_fn = true ∧
      cc = callee_fn.calling_convention ∧
      callee_fn.args.length = argTys.length ∧
      (∀ loc cty, (loc, cty) ∈ callee_fn.args.zip argTys →
        ∃ aty, callee_fn.locals.get loc = some aty ∧
          checkAbiCompatibility cty aty = .ret true ∧
          cty.Wf T pc.env.prog) ∧
      ∃ callee_ret_ty,
        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
        ((placePackedMinAlignAny? ctx.krate dest.erase).isSome = true → callee_ret_ty = ret_ty)
  indirect_align :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (Ω_preArgs : SymState),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      ((∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co)) →
      ∃ (fnName : FnName) (callee_fn : Function) (fnPtrVal : MrThinPtr),
        hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some callee_fn ∧
        FnPtrDomValid pc.env fnName fnPtrVal ∧
        (∀ (ci : AstCallerInfo T ctx) (extPin : CharonExtPinHook T GF sc)
           (fr_cur : StackFrame (BasicMem T)) (env₀ : SymExecEnv sc.ctx)
           (fnVal : PolyValueExpr) (mFn : ValueExpr),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) →
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn →
          CharonSimInv sc ci TermPost .empty fr_cur Ω_preArgs env₀ extPin ⊢@{IProp GF}
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci.tid ⊤ ci.entryMask ci.entryMask
              { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_cur],
                state := .Enabled, unwind_payloads := ci.up } mFn
              (fun mv _ => iprop(
                ⌜mv = .Ptr (fnPtrVal.widen none)⌝ ∗
                CharonSimInv sc ci TermPost .empty fr_cur Ω_preArgs env₀ extPin))) ∧
        ∀ (cc : CallingConvention) (ret_ty : _root_.MiniRust.Ty) (argTys : List _root_.MiniRust.Ty),
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true →
          CallDestMrTyCompat sc ctx dest ret_ty →
          List.Forall₂ (CallArgOneMrTyCompat sc ctx) entry.inputTys argTys →
          Function.Wf T callee_fn pc.env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          cc = callee_fn.calling_convention ∧
          callee_fn.args.length = argTys.length ∧
          (∀ loc cty, (loc, cty) ∈ callee_fn.args.zip argTys →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T pc.env.prog) ∧
          ∃ callee_ret_ty,
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            ((placePackedMinAlignAny? ctx.krate dest.erase).isSome = true → callee_ret_ty = ret_ty)

/-- Zero-assumption `CallLoweringAbiAlign` constructor for any function `ctx.pf` with no
    `.Call` / `.CallIndirect` terminators (`checkPfNoCalls ctx.pf = true`, decidable `by decide`). -/
theorem mkCallLoweringAbiAlign_of_pfNoCalls
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hpfNoCalls : checkPfNoCalls ctx.pf = true) :
    CallLoweringAbiAlign sc ctx tbl TermPost hvalid fnEnv callees hcallees hsc_ctx where
  entry_wf _ _ _ hin _ _ := False.elim (callInPf_false_of_checkPfNoCalls hpfNoCalls hin)
  regular_direct _ _ _ _ hin _ _ _ := False.elim (callInPf_false_of_checkPfNoCalls hpfNoCalls hin)
  regular_fn_dom _ _ _ _ _ hin _ _ _ := False.elim (callInPf_false_of_checkPfNoCalls hpfNoCalls hin)
  regular_resolves _ _ _ _ _ _ hin _ _ _ _ _ := False.elim (callInPf_false_of_checkPfNoCalls hpfNoCalls hin)
  regular_abi _ _ _ _ _ _ _ _ _ _ hin _ _ _ _ _ _ _ _ _ :=
    False.elim (callInPf_false_of_checkPfNoCalls hpfNoCalls hin)
  indirect_align _ _ _ _ hin _ _ _ := False.elim (callInPf_false_of_checkPfNoCalls hpfNoCalls hin)

/-- Crate-level call specification alignment bundle (the `.Call` counterpart of
    `BodySoundInputsInst.CrateDropSpecsAlign`), discharging `regular_fn_dom` automatically from
    `CallGlobalFnPtrsDomValid pc.env` and `regular_direct` on `.Fun fid` automatically via
    `regularDirectCall_of_funId`. -/
structure CrateCallSpecsAlign
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx) : Prop where
  fnPtrsDom : CallGlobalFnPtrsDomValid pc.env
  entry_wf :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      CallEntryDagWf sc entry
  trait_or_builtin_direct :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (fp : MiniRust.LLBC.Reg.FnPtr),
      (∀ fid, fp.kind ≠ .Fun fid) →
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      c.func = .Regular fp →
      RegularDirectCall ctx fp.erase
  regular_resolves :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (fp : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (fnName : FnName),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      c.func = .Regular fp →
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      hcallees.callResolvesTo c.func fnName
  regular_abi :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (fp : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (cc : CallingConvention)
      (fnName : FnName) (callee_fn : Function)
      (ret_ty : _root_.MiniRust.Ty) (argTys : List _root_.MiniRust.Ty),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      c.func = .Regular fp →
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      checkCallRegularAbi ctx.krate fp.erase cc = true →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      pc.env.prog.functions.get fnName = some callee_fn →
      CallDestMrTyCompat sc ctx dest ret_ty →
      List.Forall₂ (CallArgOneMrTyCompat sc ctx) entry.inputTys argTys →
      Function.Wf T callee_fn pc.env.prog ∧
      Function.localsValidSize T callee_fn = true ∧
      cc = callee_fn.calling_convention ∧
      callee_fn.args.length = argTys.length ∧
      (∀ loc cty, (loc, cty) ∈ callee_fn.args.zip argTys →
        ∃ aty, callee_fn.locals.get loc = some aty ∧
          checkAbiCompatibility cty aty = .ret true ∧
          cty.Wf T pc.env.prog) ∧
      ∃ callee_ret_ty,
        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
        ((placePackedMinAlignAny? ctx.krate dest.erase).isSome = true → callee_ret_ty = ret_ty)
  indirect_align :
    ∀ (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (entry : CallSpecEntry Eff krate sc.ctx)
      (Ω_preArgs : SymState),
      CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
      ((∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co)) →
      ∃ (fnName : FnName) (callee_fn : Function),
        hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some callee_fn ∧
        (∀ (fnPtrVal : MrThinPtr),
          FnPtrDomValid pc.env fnName fnPtrVal →
          ∀ (ci : AstCallerInfo T ctx) (extPin : CharonExtPinHook T GF sc)
            (fr_cur : StackFrame (BasicMem T)) (env₀ : SymExecEnv sc.ctx)
            (fnVal : PolyValueExpr) (mFn : ValueExpr),
            ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
             (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) →
            ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn →
            CharonSimInv sc ci TermPost .empty fr_cur Ω_preArgs env₀ extPin ⊢@{IProp GF}
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                ci.tid ⊤ ci.entryMask ci.entryMask
                { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_cur],
                  state := .Enabled, unwind_payloads := ci.up } mFn
                (fun mv _ => iprop(
                  ⌜mv = .Ptr (fnPtrVal.widen none)⌝ ∗
                  CharonSimInv sc ci TermPost .empty fr_cur Ω_preArgs env₀ extPin))) ∧
        ∀ (cc : CallingConvention) (ret_ty : _root_.MiniRust.Ty) (argTys : List _root_.MiniRust.Ty),
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true →
          CallDestMrTyCompat sc ctx dest ret_ty →
          List.Forall₂ (CallArgOneMrTyCompat sc ctx) entry.inputTys argTys →
          Function.Wf T callee_fn pc.env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          cc = callee_fn.calling_convention ∧
          callee_fn.args.length = argTys.length ∧
          (∀ loc cty, (loc, cty) ∈ callee_fn.args.zip argTys →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T pc.env.prog) ∧
          ∃ callee_ret_ty,
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            ((placePackedMinAlignAny? ctx.krate dest.erase).isSome = true → callee_ret_ty = ret_ty)

/-- General concrete constructor building `CallLoweringAbiAlign` from `CrateCallSpecsAlign`. -/
theorem mkCallLoweringAbiAlign
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hspecs : CrateCallSpecsAlign sc ctx tbl TermPost hvalid fnEnv callees hcallees hsc_ctx) :
    CallLoweringAbiAlign sc ctx tbl TermPost hvalid fnEnv callees hcallees hsc_ctx where
  entry_wf := hspecs.entry_wf
  regular_direct c dest entry fp hin hcal hnbox hfn := by
    rcases fp with ⟨fk, fg⟩
    cases fk with
    | Fun fid => exact regularDirectCall_of_funId ctx
    | Trait tr mid =>
      exact hspecs.trait_or_builtin_direct c dest entry ⟨.Trait tr mid, fg⟩
        (fun _ h => by cases h) hin hcal hnbox hfn
    | Builtin bf =>
      exact hspecs.trait_or_builtin_direct c dest entry ⟨.Builtin bf, fg⟩
        (fun _ h => by cases h) hin hcal hnbox hfn
  regular_fn_dom _ _ fp callee fnName _ _ hlow hci :=
    callFnDom_of_globalFnPtrsValid hspecs.fnPtrsDom fp.erase callee fnName hlow hci
  regular_resolves := hspecs.regular_resolves
  regular_abi := hspecs.regular_abi
  indirect_align c dest entry Ω_preArgs hin horacle hnbox hind := by
    obtain ⟨fnName, callee_fn, hres, hfn, hlval, habi⟩ :=
      hspecs.indirect_align c dest entry Ω_preArgs hin horacle hnbox hind
    obtain ⟨fnPtrVal, hdom⟩ := hspecs.fnPtrsDom fnName callee_fn hfn
    exact ⟨fnName, callee_fn, fnPtrVal, hres, hfn, hdom, hlval fnPtrVal hdom, habi⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] in
/-- Derive `ExceptT.run (pc.env.fnFromPtr mv) = .ret (.ok callee_fn)` directly from
    `FnPtrDomValid pc.env fnName fnPtrVal` and `mv = .Ptr (fnPtrVal.widen none)` (`[P1-5]`). -/
theorem indirect_fnFromPtr_of_domValid
    {fnName : FnName} {callee_fn : Function} {fnPtrVal : MrThinPtr} {mv : MrValue}
    (hfn : pc.env.prog.functions.get fnName = some callee_fn)
    (hdom : FnPtrDomValid pc.env fnName fnPtrVal)
    (hmv : mv = .Ptr (fnPtrVal.widen none)) :
    ExceptT.run (pc.env.fnFromPtr mv) = .ret (.ok callee_fn) := by
  subst hmv
  exact fnFromPtr_of_fn_ptrs_dom_basicMem pc.env fnName callee_fn fnPtrVal hfn hdom.1 hdom.2

/-- Discharge `indirect_align`'s `LValWP` obligation for any constant function-pointer expression
    `mFn = .Constant (.FnPointer fnName) ty` via `lval_const_fnPointer` (`[P1-5]`). -/
theorem indirect_lvalWP_of_const_fnPointer
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc)
    (fr_cur : StackFrame (BasicMem T)) (Ω_preArgs : SymState) (env₀ : SymExecEnv sc.ctx)
    {fnName : FnName} {fnPtrVal : MrThinPtr} {mFn : ValueExpr} {ty : _root_.MiniRust.Ty}
    (hdom : FnPtrDomValid pc.env fnName fnPtrVal)
    (hmFn : mFn = .Constant (.FnPointer fnName) ty) :
    CharonSimInv sc ci TermPost .empty fr_cur Ω_preArgs env₀ extPin ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
        ci.tid ⊤ ci.entryMask ci.entryMask
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_cur],
          state := .Enabled, unwind_payloads := ci.up } mFn
        (fun mv _ => iprop(
          ⌜mv = .Ptr (fnPtrVal.widen none)⌝ ∗
          CharonSimInv sc ci TermPost .empty fr_cur Ω_preArgs env₀ extPin)) := by
  subst hmFn
  iintro Hsim
  ihave Hc := lval_const_fnPointer ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid (E := ⊤) (F := ci.entryMask)
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_cur],
      state := .Enabled, unwind_payloads := ci.up }
    fnName ty fnPtrVal hdom.1 $$ []
  · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hsim] Hc
  iintro %mv %mty %⟨hmv, _⟩
  isplitr; · ipureintro; exact hmv
  iexact Hsim

end CallLoweringAbiAlignment

/-! ## Section 2: 4-Way Call Execution Lowering Wrappers (`Regular`/`Indirect` × `Unpacked`/`Packed`) -/

section CallExecutionLoweringCells

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def callExec_qpOfLoan (ℓ : LLBC.Loan) : Qp :=
  qpMulNat (ℓ + 1) (Nat.succ_pos ℓ) 1

private theorem callExec_qpOfLoan_inj {ℓ₁ ℓ₂ : LLBC.Loan}
    (h : callExec_qpOfLoan ℓ₁ = callExec_qpOfLoan ℓ₂) : ℓ₁ = ℓ₂ := by
  have hv : (callExec_qpOfLoan ℓ₁).val = (callExec_qpOfLoan ℓ₂).val := congrArg Subtype.val h
  have hone : (1 : Qp).val = 1 := rfl
  simp only [callExec_qpOfLoan, qpMulNat_val, hone, Rat.mul_one] at hv
  have hnat : ℓ₁ + 1 = ℓ₂ + 1 := by exact_mod_cast hv
  exact Nat.succ.inj hnat

private theorem callExec_termInst_goto_eq {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {target : Nat} {mt : _root_.MiniRust.Terminator}
    (ht : TermInst T bundle prog tbl env (.Goto target) mt) :
    mt = .Goto { raw := mkName target } := by
  cases ht; rfl

private theorem callExec_termInst_callIndirect_inv
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {fnVal : PolyValueExpr} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr}
    {nextW : Nat} {uwTgt? : Option Nat} {mTerm : _root_.MiniRust.Terminator}
    (ht : TermInst T bundle prog tbl env
      (.CallIndirect fnVal cc cargs callDest (some nextW) uwTgt?) mTerm) :
    ∃ mFn mArgs mRet,
      ValueInst T bundle prog tbl env fnVal mFn ∧
      ListRel (ArgInst T bundle prog tbl env) cargs mArgs ∧
      PlaceInst T bundle prog tbl env callDest mRet ∧
      mTerm = .Call mFn cc mArgs mRet (some ⟨mkName nextW⟩) (uwTgt?.map (fun b => ⟨mkName b⟩)) := by
  cases ht with
  | callIndirect _ _ _ _ _ _ mFn mArgs mRet hfn hargs hret =>
    exact ⟨mFn, mArgs, mRet, hfn, hargs, hret, rfl⟩

private theorem callExec_checkConstOperandLowers_not_addrOf
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {c : _root_.MiniRust.LLBC.ConstExpr} {p : PolyPlaceExpr} {ptrTy : PolyTyId} {fuel : Nat}
    (h : checkConstOperandLowers krate ptrSize bundle c (.AddrOf p ptrTy) fuel = true) : False := by
  cases fuel with
  | zero => simp [checkConstOperandLowers] at h
  | succ fuel' =>
    cases hc : c.kind with
    | Repeat val cnt =>
      simp only [checkConstOperandLowers, hc] at h
      cases cnt.kind <;> simp at h
    | Adt vid fields =>
      cases vid with
      | some _ => simp [checkConstOperandLowers, hc] at h
      | none =>
        simp only [checkConstOperandLowers, hc] at h
        split at h
        · cases fields <;> simp at h
        · split at h
          · cases fields <;> simp at h
          · simp at h
    | _ => simp [checkConstOperandLowers, hc] at h

private theorem callExec_checkOperandLowersAux_not_addrOf
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {op : _root_.MiniRust.LLBC.Operand} {p : PolyPlaceExpr} {ptrTy : PolyTyId} {fuel : Nat}
    (h : checkOperandLowersAux krate ptrSize bundle op (.AddrOf p ptrTy) fuel = true) : False := by
  cases fuel with
  | zero => simp [checkOperandLowersAux] at h
  | succ _ =>
    cases op with
    | Copy mp | Move mp =>
      simp only [checkOperandLowersAux] at h
      split at h
      · simp at h
      · cases mp.kind <;> simp at h
    | Const c =>
      simp only [checkOperandLowersAux] at h
      exact callExec_checkConstOperandLowers_not_addrOf h

private theorem callExec_callArgsLowers_not_byValue_addrOf
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {args : List _root_.MiniRust.LLBC.Operand} {p : PolyPlaceExpr} {ptrTy : PolyTyId}
    (h : CallArgsLowers krate ptrSize bundle args [.ByValue (.AddrOf p ptrTy)]) : False := by
  cases args with
  | nil => simp [CallArgsLowers, checkCallArgsLowers] at h
  | cons a rest =>
    cases rest with
    | cons _ _ => simp [CallArgsLowers, checkCallArgsLowers] at h
    | nil =>
      simp only [CallArgsLowers, checkCallArgsLowers, Bool.and_true] at h
      cases a with
      | Move mp =>
        simp only [checkCallArgLowers] at h
        split at h
        · exact callExec_checkOperandLowersAux_not_addrOf h
        · simp only [Bool.and_eq_true] at h
          exact callExec_checkOperandLowersAux_not_addrOf h.2
      | Copy _ | Const _ =>
        exact callExec_checkOperandLowersAux_not_addrOf h

private theorem callExec_termInst_call_direct_inv
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    {fp : _root_.MiniRust.LLBC.FnPtr} {callArgs : List _root_.MiniRust.LLBC.Operand}
    {callee : PolyCallee} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr} {nextW : Nat} {uwTgt? : Option Nat}
    {mTerm : _root_.MiniRust.Terminator}
    (hdir : RegularDirectCall ctx fp)
    (hfp : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee)
    (hcargs : CallArgsLowers ctx.krate ctx.ptrSize pc.bundle callArgs cargs)
    (ht : TermInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.Call callee cc cargs callDest (some nextW) uwTgt?) mTerm) :
    ∃ fnName mArgs mRet,
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
      ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callDest mRet ∧
      mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
        (some ⟨mkName nextW⟩) (uwTgt?.map (fun b => ⟨mkName b⟩)) := by
  cases ht with
  | call _ _ _ _ _ _ fnName mArgs mRet hci hargs hret =>
    exact ⟨fnName, mArgs, mRet, hci, hargs, hret, rfl⟩
  | callNoopDestruct _ _ _ _ _ _ _ hci _ =>
    cases hci with
    | noopDestruct hres => exact absurd rfl (hdir callee .noopDestruct hfp hres).1
  | callElidedDestructGoto _ _ _ _ _ _ hex =>
    rcases hex with ⟨p, ptrTy, _, hcargs_eq, _, _⟩
    rw [hcargs_eq] at hcargs
    exact absurd hcargs callExec_callArgsLowers_not_byValue_addrOf
  | callDynByVal _ _ _ _ _ _ tid dt dc mid mt mc mtr da dad dsp data dnsa
      cacheKey _ rawRecvTy trampFn _ _ _ hres htramp _ _ _ _ =>
    exact absurd htramp
      ((hdir callee _ hfp hres).2 tid dt dc mid mt mc mtr da dad dsp data dnsa rfl cacheKey rawRecvTy trampFn)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem callExec_live_place_pts_extract_val_valid (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : _root_.MiniRust.Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      live_place_pts T env p dq v ty ∗ val_valid T env v ty := by
  iintro Hlive
  icases live_place_pts_decode env p dq v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  · iexact Hv

private theorem callExec_lplace_local_raw_of_get
    {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : _root_.MiniRust.Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get loc = some ty)
    (hget : frame.locals.get loc = some ptr) :
    emp ⊢@{IProp GF}
      LPlaceWP κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid E F F self (.Local loc)
        (fun p mty => iprop(⌜p = { ptr := ptr.widen none, aligned := true } ∧ mty = ty⌝)) := by
  unfold LPlaceWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalPlace_local (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    (Ms := E) self pc.env loc frame ty ptr hcur hfty hget
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres; subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

private theorem callExec_lval_load_local_of_get_live
    {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : _root_.MiniRust.Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (v : MrValue) (D : IProp GF)
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get loc = some ty)
    (hget : frame.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}) :
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
    D -∗
    LValWP κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self (.Load (.Local loc))
      (fun mv mty => iprop(⌜mv = v ∧ mty = ty⌝ ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D)) := by
  unfold LValWP
  iintro Hpts HD Hframe Hpool
  ihave Hwp := iwp_evalValue_load_local_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    self pc.env frame loc ty ptr (.own 1) v D hcur hfty hget hwf hDeref $$ [Hpts HD]
  · iframe Hpts HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hpts', HD'⟩
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpts' HD'

private theorem callExec_step_packed_assign_sd
    {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : _root_.MiniRust.LLBC.Statement} {rest tail : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextW nextOut : Nat) (mDest : PolyPlaceExpr) (retTmp : Nat)
    (tmp_ty : _root_.MiniRust.Ty) (sz : Size) (al : Align)
    (id : AllocId) (ba : Address)
    (mbb_w : BasicBlock) (prefW : List _root_.MiniRust.Statement) (mmDestA : PlaceExpr)
    (frA : StackFrame (BasicMem T))
    (ret_val : MrValue) (D : IProp GF)
    (hget_none : pos.fr.locals.get ⟨mkName retTmp⟩ = none)
    (hmbb_w : ctx.mfn.blocks.get ⟨mkName nextW⟩ = some mbb_w)
    (hmbb_eq : mbb_w.statements = prefW ++ [.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩)), .StorageDead ⟨mkName retTmp⟩])
    (hmterm_w : mbb_w.terminator = .Goto ⟨mkName nextOut⟩)
    (_hpiA : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA)
    (hfrA_func : frA.func = pos.fr.func)
    (hfrA_pop : frA.stack_pop_action = pos.fr.stack_pop_action)
    (hfrA_extra : frA.extra = pos.fr.extra)
    (hfrA_bb : frA.next_block = ⟨mkName nextW⟩)
    (hfrA_stmt : frA.next_stmt = (prefW.length : Int))
    (hsortedA : LLBC.IrisExt.specMapSorted frA.locals)
    (hgetA : frA.locals.get ⟨mkName retTmp⟩ = some { addr := ba, provenance := some (id, ()) })
    (hneA : ∀ y, y ≠ ⟨mkName retTmp⟩ → frA.locals.get y = pos.fr.locals.get y)
    (hfty_tmp : ctx.mfn.locals.get ⟨mkName retTmp⟩ = some tmp_ty)
    (hlay_tmp : tmp_ty.layout? T = some (.Sized sz al))
    (hwf_tmp : tmp_ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) true pos.inCleanup pos.canReturn pos.expectedKind
      pos.disabledBrks nextOut 0 pos.exits (rest ++ tail)) :
    let ptr1 : ThinPointer (BasicProvenance Unit) := { addr := ba, provenance := some (id, ()) }
    let thA : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frA], state := .Enabled, unwind_payloads := ci.up }
    let TailCont : IProp GF := iprop(
      ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    Rf -∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits -∗
    TailCont -∗
    stackSlotTok T id .Stack ba sz al -∗
    live_place_pts T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) ret_val tmp_ty -∗
    D -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thA mmDestA
      (fun ret_place ret_ty => iprop(
        ⌜ret_ty = tmp_ty⌝ ∗
        live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
        (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
          D -∗
          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits thA := by
  intro ptr1 thA TailCont
  iintro HRf #HExits Hcont Htok Hpts_tmp HD Hdest
  have hblkA : frA.func.blocks.get frA.next_block = some mbb_w := by
    rw [hfrA_func, hfrA_bb, pos.hfr_func]; exact hmbb_w
  have hne_stmtA : (frA.next_stmt == mbb_w.statements.len) = false := by
    rw [hfrA_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  have hstmtA : mbb_w.statements.indexAtM frA.next_stmt = .ret (.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))) := by
    rw [hfrA_stmt, hmbb_eq]
    exact specList_indexAtM_of_cons prefW (.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))) [.StorageDead ⟨mkName retTmp⟩]
  have hcurA : thA.curFrame = .ret frA := by
    dsimp only [thA]; rw [Thread.curFrame_append_singleton]
  have hftyA : frA.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
    rw [hfrA_func, pos.hfr_func]; exact hfty_tmp
  icases callExec_live_place_pts_extract_val_valid pc.env { ptr := ptr1.widen none, aligned := true } (.own 1)
    ret_val tmp_ty $$ Hpts_tmp with ⟨Hpts_tmp, #Hv_ret⟩
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    frA ci.up mbb_w (.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))) hblkA hne_stmtA hstmtA)
  inext
  have Hstmt_wp :
      iprop(LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thA mmDestA
              (fun ret_place ret_ty => iprop(
                ⌜ret_ty = tmp_ty⌝ ∗
                live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                  D -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
                    LAstWP ctx ci TermPost F rest post st'))) ∗
            live_place_pts T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) ret_val tmp_ty ∗
            D ∗
            val_valid T pc.env ret_val tmp_ty) ⊢@{IProp GF}
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thA
        (.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩)))
        (fun th2 => iprop(⌜th2 = thA⌝ ∗
          live_place_pts T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) ret_val tmp_ty ∗
          (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) := by
    iapply (lstmt_assign_uninit_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₁ := F) (F₂ := F) (F₃ := F) thA mmDestA (.Load (.Local ⟨mkName retTmp⟩)))
    iintro ⟨Hpl, Hpts1, HD1, #Hv_ret1⟩
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hpts1 HD1] Hpl
    iintro %ret_place %ret_ty ⟨%hrty, Huninit_d, Hafter_d⟩
    subst ret_ty
    ihave Hval_load := callExec_lval_load_local_of_get_live ctx.κ ci.γt ci.γf TermPost ci.tid
      thA frA ⟨mkName retTmp⟩ tmp_ty ptr1 ret_val D hcurA hftyA hgetA hwf_tmp hDeref
      $$ Hpts1 HD1
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Huninit_d Hafter_d] Hval_load
    iintro %mv %mty ⟨%⟨hmv, hmty⟩, Hpts2, HD2⟩
    subst hmv hmty
    isplitr; · ipureintro; exact ⟨rfl, ctx.hwide, hwf_tmp⟩
    isplitl [Huninit_d]; · iexact Huninit_d
    isplitl []; · iexact Hv_ret1
    iintro Hpts_d
    isplitr; · ipureintro; rfl
    isplitl [Hpts2]; · iexact Hpts2
    iapply Hafter_d $$ Hpts_d HD2
  ihave Hassign_wp := Hstmt_wp $$ [Hdest Hpts_tmp HD]
  · iframe Hdest Hpts_tmp HD Hv_ret
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ [HRf Hcont Htok] Hassign_wp
  iintro %th2 ⟨%hth2, Hpts_back, Hrest_wp⟩
  subst th2
  let frS : StackFrame (BasicMem T) := { frA with next_stmt := frA.next_stmt + 1 }
  let thS : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [frS], state := .Enabled, unwind_payloads := ci.up }
  have hblkS : frS.func.blocks.get frS.next_block = some mbb_w := by
    dsimp only [frS]; exact hblkA
  have hstmt_rw : frS.next_stmt =
      ((prefW ++ [_root_.MiniRust.Statement.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))]).length : Int) := by
    dsimp only [frS]; rw [hfrA_stmt]; simp
  have hmbb_assoc : mbb_w.statements =
      (prefW ++ [.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))]) ++ [.StorageDead ⟨mkName retTmp⟩] := by
    rw [hmbb_eq]; simp [List.append_assoc]
  have hneS : (frS.next_stmt == mbb_w.statements.len) = false := by
    rw [hstmt_rw, hmbb_assoc]; exact specList_len_eq_false_of_cons rfl
  have hstmtS : mbb_w.statements.indexAtM frS.next_stmt = .ret (.StorageDead ⟨mkName retTmp⟩) := by
    rw [hstmt_rw, hmbb_assoc]; exact specList_indexAtM_of_cons _ _ _
  iexists (ci.callers ++ [ci.caller_fr]), frA
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    frS ci.up mbb_w (.StorageDead ⟨mkName retTmp⟩) hblkS hneS hstmtS)
  inext
  have hsd := lstmt_storageDead_raw_live_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F := F) thS (ci.callers ++ [ci.caller_fr]) frS ⟨mkName retTmp⟩ tmp_ty sz al ptr1 id ret_val
    rfl hsortedA hftyA hlay_tmp hgetA rfl
  ihave Hsd_wp := hsd $$ [Htok Hpts_back]
  · isplitl [Htok]; · iexact Htok
    iexact Hpts_back
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ [HRf Hcont Hrest_wp] Hsd_wp
  iintro %th3 ⟨%locals3, %⟨_, hsorted3, hnone3, hne3, hth3_eq⟩⟩
  have hlocs3_eq : locals3 = pos.fr.locals := by
    apply LLBC.IrisExt.specMap_eq_of_sorted_get hsorted3 pos.hfr_sorted
    intro y
    by_cases hy : y = ⟨mkName retTmp⟩
    · subst hy; rw [hnone3, hget_none]
    · rw [hne3 y hy]; exact hneA y hy
  let fr_fin : StackFrame (BasicMem T) := { frS with locals := locals3, next_stmt := frS.next_stmt + 1 }
  have hblk_fin : fr_fin.func.blocks.get fr_fin.next_block = some mbb_w := by
    dsimp only [fr_fin]; exact hblkS
  have hlen_fin : (fr_fin.next_stmt == mbb_w.statements.len) = true := by
    dsimp only [fr_fin, frS, SpecList.len]
    rw [hfrA_stmt, hmbb_eq]
    simp [List.length_append]
    omega
  rw [hth3_eq]
  iexists (ci.callers ++ [ci.caller_fr]), { frS with locals := locals3 }
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    fr_fin ci.up mbb_w ⟨mkName nextOut⟩ hblk_fin hlen_fin hmterm_w)
  inext
  let th_out : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [fr_fin.jumpToBlock ⟨mkName nextOut⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hsame_fin : Thread.SameRuntime th0 th_out := by
    rw [pos.hth_eq]
    exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr_fin.jumpToBlock ⟨mkName nextOut⟩, ci.up,
      rfl, rfl, hfrA_func, hlocs3_eq, hfrA_pop, hfrA_extra⟩
  have hat_out : AstThreadAtEntry ctx ci th_out := by
    refine ⟨fr_fin.jumpToBlock ⟨mkName nextOut⟩, rfl, hfrA_func.trans pos.hfr_func,
      hfrA_pop.trans pos.hfr_pop, rfl, hfrA_extra.trans pos.hfr_extra, hsorted3, ?_⟩
    intro l p hl
    have hl' : pos.fr.locals.get l = some p := by
      simpa [fr_fin, StackFrame.jumpToBlock, hlocs3_eq] using hl
    exact pos.hlocals_pf l p hl'
  have hcur_out : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
      (fr_fin.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
  obtain ⟨_, hpbb_out⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
    astPos_of_entry hat_out hcur_out hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
  let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
  ihave Hwp_out := Hrest_wp $$ %st_out []
  · ipureintro; exact hsame_fin
  iapply (last_wp_elim (st := st_out)
    (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
    (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
    Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_out HRf
  · imodintro; iexact HExits
  · iexact Hcont

private theorem callExec_step_wrapper_packed
    {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : _root_.MiniRust.LLBC.Statement} {rest tail : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextW nextOut : Nat) (mDest : PolyPlaceExpr) (retTmp : Nat)
    (tmp_ty : _root_.MiniRust.Ty) (sz : Size) (al : Align)
    (id : AllocId) (ba : Address)
    (hget_none : pos.fr.locals.get ⟨mkName retTmp⟩ = none)
    (hsorted1 : LLBC.IrisExt.specMapSorted
      (pos.fr.locals.insertOnly ⟨mkName retTmp⟩ { addr := ba, provenance := some (id, ()) }))
    (hget1 : (pos.fr.locals.insertOnly ⟨mkName retTmp⟩ { addr := ba, provenance := some (id, ()) }).get
      ⟨mkName retTmp⟩ = some { addr := ba, provenance := some (id, ()) })
    (hne1 : ∀ y, y ≠ ⟨mkName retTmp⟩ →
      (pos.fr.locals.insertOnly ⟨mkName retTmp⟩ { addr := ba, provenance := some (id, ()) }).get y =
        pos.fr.locals.get y)
    (hfty_tmp : ctx.mfn.locals.get ⟨mkName retTmp⟩ = some tmp_ty)
    (hlay_tmp : tmp_ty.layout? T = some (.Sized sz al))
    (hwf_tmp : tmp_ty.Wf T pc.env.prog)
    (hnw : lookupBlock? ctx.pf.blocks nextW = some {
      statements := [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp],
      terminator := .Goto nextOut, kind := pos.expectedKind })
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) true pos.inCleanup pos.canReturn pos.expectedKind
      pos.disabledBrks nextOut 0 pos.exits (rest ++ tail))
    {caller_th' : Thread (BasicMem T)}
    (hjmpW :
      ({ stack := ci.callers ++ [ci.caller_fr] ++
           [{ pos.fr with
              locals := pos.fr.locals.insertOnly ⟨mkName retTmp⟩ { addr := ba, provenance := some (id, ()) },
              next_stmt := pos.fr.next_stmt + 1 }],
         state := .Enabled, unwind_payloads := ci.up } : Thread (BasicMem T)).jumpToBlock ⟨mkName nextW⟩ =
        .ret caller_th')
    (ret_val : MrValue) (D : IProp GF)
    (hDeref : D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}) :
    let ptr1 : ThinPointer (BasicProvenance Unit) := { addr := ba, provenance := some (id, ()) }
    let TailCont : IProp GF := iprop(
      ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    Rf -∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits -∗
    TailCont -∗
    stackSlotTok T id .Stack ba sz al -∗
    live_place_pts T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) ret_val tmp_ty -∗
    D -∗
    (∀ (thA : Thread (BasicMem T)) (mmDestA : PlaceExpr),
      ⌜Thread.ExtendsLocals th0 thA ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thA mmDestA
        (fun ret_place ret_ty => iprop(
          ⌜ret_ty = tmp_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
            D -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st')))) -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits caller_th' := by
  intro ptr1 TailCont
  iintro HRf #HExits Hcont Htok Hpts_tmp HD Hassign
  obtain ⟨mbb_w, hmbb_w, hbi_w⟩ := astFunInst_lookupBlock? ctx.hinst hnw
  have hstd_w : BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      { statements := [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp],
        terminator := .Goto nextOut, kind := pos.expectedKind } mbb_w := by
    cases hbi_w with
    | standard _ hs => exact hs
    | dropNoop _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
    | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
  have hmterm_w : mbb_w.terminator = .Goto ⟨mkName nextOut⟩ := callExec_termInst_goto_eq hstd_w.term_ok
  let locs1 := pos.fr.locals.insertOnly ⟨mkName retTmp⟩ ptr1
  let fr1 : StackFrame (BasicMem T) := { pos.fr with locals := locs1, next_stmt := pos.fr.next_stmt + 1 }
  let frW : StackFrame (BasicMem T) := fr1.jumpToBlock ⟨mkName nextW⟩
  have hjmpW_raw :
      ({ stack := ci.callers ++ [ci.caller_fr] ++ [fr1], state := .Enabled, unwind_payloads := ci.up } :
        Thread (BasicMem T)).jumpToBlock ⟨mkName nextW⟩ =
      .ret { stack := ci.callers ++ [ci.caller_fr] ++ [frW], state := .Enabled, unwind_payloads := ci.up } :=
    Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) fr1 .Enabled ci.up ⟨mkName nextW⟩
  have hcaller_eq : caller_th' =
      { stack := ci.callers ++ [ci.caller_fr] ++ [frW], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hjmpW] at hjmpW_raw; exact _root_.Specr.ITree.ret.inj hjmpW_raw
  have hfrW_func : frW.func = pos.fr.func := rfl
  have hfrW_bb : frW.next_block = ⟨mkName nextW⟩ := rfl
  have hfrW_stmt : frW.next_stmt = 0 := rfl
  have hsame_extW : Thread.ExtendsLocals th0 caller_th' := by
    rw [pos.hth_eq, hcaller_eq]
    exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, frW, rfl, rfl, rfl,
      fun l p hl => (hne1 l (fun h_eq => by subst h_eq; rw [hget_none] at hl; cases hl)).trans hl⟩
  have elimTail : ∀ {mTailW : List _root_.MiniRust.Statement},
      StmtListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
        [.Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp] mTailW →
      ∃ mmDestA, PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA ∧
        mTailW = [.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩)), .StorageDead ⟨mkName retTmp⟩] := by
    intro mTailW htailW
    obtain ⟨ms1, mRest1, hmTailW, hinst1, hrest1⟩ := stmtListInst_elim_cons rfl (fun lid h => by cases h) htailW
    cases hinst1 with
    | assign _ _ mmDestA mSrcA hpiA hviA =>
      have hmSrc_eq : mSrcA = .Load (.Local ⟨mkName retTmp⟩) := by
        cases hviA with
        | load _ mP hpiP => cases hpiP; rfl
      subst hmSrc_eq
      obtain ⟨ms2, mRest2, hmRest1, hinst2, hrest2⟩ := stmtListInst_elim_cons rfl (fun lid h => by cases h) hrest1
      cases hinst2 with
      | storageDead _ =>
        have hmRest2 : mRest2 = [] := stmtListInst_elim_nil rfl hrest2
        subst hmRest2 hmRest1 hmTailW
        exact ⟨mmDestA, hpiA, rfl⟩
  have hbw := stmtListInst_elim_validate rfl hstd_w.stmts_ok
  rcases hbw with ⟨_, _, _, _, _, hassign_inst⟩ | ⟨mmVal, mRest0, hpiVal, hmbb_val, hassign_inst⟩
  · obtain ⟨mmDestA, hpiA, hmbb_eq⟩ := elimTail hassign_inst
    let thW_canon : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frW], state := .Enabled, unwind_payloads := ci.up }
    have hsame_extW_canon : Thread.ExtendsLocals th0 thW_canon := by
      dsimp only [thW_canon]; rw [← hcaller_eq]; exact hsame_extW
    ihave Hdest := Hassign $$ %thW_canon %mmDestA []
    · ipureintro; exact ⟨hsame_extW_canon, hpiA⟩
    rw [hcaller_eq]
    iapply (callExec_step_packed_assign_sd pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
      id ba mbb_w [] mmDestA frW ret_val D hget_none hmbb_w hmbb_eq hmterm_w hpiA
      hfrW_func rfl rfl hfrW_bb hfrW_stmt hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hDeref hrest)
      $$ HRf [] Hcont Htok Hpts_tmp HD Hdest
    · imodintro; iexact HExits
  · have hmVal_eq : mmVal = .Local ⟨mkName retTmp⟩ := placeInst_local_eq hpiVal
    subst hmVal_eq
    obtain ⟨mmDestA, hpiA, hmRest0_eq⟩ := elimTail hassign_inst
    have hmbb_eq : mbb_w.statements =
        [.Validate (.Local ⟨mkName retTmp⟩) false] ++
          [.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩)), .StorageDead ⟨mkName retTmp⟩] := by
      rw [hmbb_val, hmRest0_eq]; rfl
    have hblkW : frW.func.blocks.get frW.next_block = some mbb_w := by
      rw [hfrW_func, hfrW_bb, pos.hfr_func]; exact hmbb_w
    have hneW : (frW.next_stmt == mbb_w.statements.len) = false := by
      rw [hfrW_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons (pref := []) rfl
    have hstmtW : mbb_w.statements.indexAtM frW.next_stmt =
        .ret (_root_.MiniRust.Statement.Validate (.Local ⟨mkName retTmp⟩) false) := by
      rw [hfrW_stmt, hmbb_eq]
      exact specList_indexAtM_of_cons [] (_root_.MiniRust.Statement.Validate (.Local ⟨mkName retTmp⟩) false) _
    have hcurW : caller_th'.curFrame = .ret frW := by
      rw [hcaller_eq, Thread.curFrame_append_singleton]
    have hftyW : frW.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
      rw [hfrW_func, pos.hfr_func]; exact hfty_tmp
    rw [hcaller_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW ci.up mbb_w (.Validate (.Local ⟨mkName retTmp⟩) false) hblkW hneW hstmtW)
    inext
    rw [← hcaller_eq]
    iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₁ := F) (F₂ := F) caller_th' (.Local ⟨mkName retTmp⟩) false _ _ BI.entails_refl)
    ihave HlocW := callExec_lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid
      caller_th' frW ⟨mkName retTmp⟩ tmp_ty ptr1 hcurW hftyW hget1 $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Htok Hpts_tmp HD HRf Hcont Hassign] HlocW
    iintro %pV %tyV ⟨%hpV, %htyV⟩
    subst pV tyV
    iexists ret_val, D
    isplitr
    · ipureintro
      refine ⟨hwf_tmp, ctx.hwide, ⟨ci.callers ++ [ci.caller_fr], frW, by rw [hcaller_eq]⟩, hDeref⟩
    isplitl [Hpts_tmp]; · iexact Hpts_tmp
    isplitl [HD]; · iexact HD
    iintro ⟨Hpts_tmp', HD'⟩
    let frA : StackFrame (BasicMem T) := { frW with next_stmt := frW.next_stmt + 1 }
    let thA : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frA], state := .Enabled, unwind_payloads := ci.up }
    have hsame_extA : Thread.ExtendsLocals th0 thA := by
      rw [pos.hth_eq]
      exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, frA, rfl, rfl, rfl,
        fun l p hl => (hne1 l (fun h_eq => by subst h_eq; rw [hget_none] at hl; cases hl)).trans hl⟩
    ihave Hdest := Hassign $$ %thA %mmDestA []
    · ipureintro; exact ⟨hsame_extA, hpiA⟩
    rw [hcaller_eq]
    iexists (ci.callers ++ [ci.caller_fr]), frW
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    iapply (callExec_step_packed_assign_sd pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
      id ba mbb_w [.Validate (.Local ⟨mkName retTmp⟩) false] mmDestA frA ret_val D
      hget_none hmbb_w hmbb_eq hmterm_w hpiA
      hfrW_func rfl rfl hfrW_bb (by simp [frA, hfrW_stmt]) hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp
      hDeref hrest) $$ HRf [] Hcont Htok Hpts_tmp' HD' Hdest
    · imodintro; iexact HExits

/-- Cell 2 (`Regular fp` × `packed dest`): unwraps `▷ LUpd1` via `LCfgWP_stmt (.StorageLive)` +
    `LStmtWP_lupd_l` BEFORE `lstmt_storageLive_raw_fresh_sorted` (so `fr.locals.get ⟨mkName retTmp⟩ = none`,
    `tmp_ty.layout?`, and `tmp_ty.Wf` are derived directly from `CharonSimInvCall`), executes
    `lcfg_call_fnName_uninit` with `aeneasCallContFnSpec`, and steps through `nextW` via
    `callExec_step_wrapper_packed`. -/
theorem mkExecCallCore_regular_packed
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {argVals : List SymVal} {v_ret : SymVal}
    {Ω_args Ω_mid : SymState}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hpacked : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true)
    (fp : MiniRust.LLBC.Reg.FnPtr) (hfunc_eq : c.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp.erase)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hlower_res : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      hcallees.callResolvesTo c.func fnName)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hPreAndPost :
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (retTmp : Nat) (ptyId : PolyTyId) (rty_tmp : ResolvedTy)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
          resolvePoly? T pc.bundle ctx.κ.monoEnv ptyId false = .ok rty_tmp ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some rty_tmp.ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (iprop(∃ (sz : Size) (al : Align),
            ⌜(∀ fr0 : StackFrame (BasicMem T),
                st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                          state := .Enabled, unwind_payloads := ci.up } →
                fr0.locals.get ⟨mkName retTmp⟩ = none) ∧
              rty_tmp.ty.layout? T = some (.Sized sz al) ∧
              rty_tmp.ty.Wf T pc.env.prog⌝ ∗
            (∀ th1 : Thread (BasicMem T),
              ⌜Thread.ExtendsLocals st.th th1⌝ -∗
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1 mArgs
                (fun evalArgs => iprop(
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some rty_tmp.ty ∧
                    checkAbiCompatibility rty_tmp.ty rty_tmp.ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                    (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                      (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                        sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                      ⌜mDest' = mDest ∧ tmp_ty' = rty_tmp.ty⌝ -∗
                      ∃ D : IProp GF,
                        ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                        D ∗
                        (∀ thA mmDestA,
                          ⌜Thread.ExtendsLocals st.th thA ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                            ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                            (fun ret_place ret_ty => iprop(
                              ⌜ret_ty = tmp_ty'⌝ ∗
                              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                              (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                                D -∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))))) :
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
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  intro hc e_std f_std
  have hfunc_er : c.erase.func = .Regular fp.erase := by
    simp [MiniRust.LLBC.Reg.Call.erase, hfunc_eq, MiniRust.LLBC.Reg.FnOperand.erase]
  iintro #Hspec_fam Hlu
  iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  imod (pcell_alloc (GF := GF) ([] : List _root_.LLBC.ByteVal)) with ⟨%cid, _, _, Hpark0⟩
  imodintro
  conv => rhs; unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_t : isPackedDest = true := by rw [hpk, hpacked]
  obtain ⟨_, retTmp, ptyId, _, hnot_user, hret_pf, hty_low, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = true ∧ ∃ retTmp ptyId, retTmp? = some retTmp ∧
        retTmp ∉ ctx.sb.locals.map (·.index) ∧ lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
        fullSs.drop pos.stmtIdx = [.StorageLive retTmp] ∧ callDest = .Local retTmp ∧
        nextStmts = [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp] := by
    rcases hdest_disj with ⟨hpk_f, _⟩ | h
    · rw [hpk_t] at hpk_f; cases hpk_f
    · exact h
  subst hcd_eq hns_eq
  obtain ⟨rty_tmp, hres_tmp, hfty_tmp⟩ := astFunInst_lookupLocal? ctx.hinst hret_pf
  let tmp_ty := rty_tmp.ty
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs (.Local retTmp) (some nextW) uwTgt? ∧
        c.erase.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_er] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc_eq, _⟩ | ⟨_, hc_eq, _⟩ <;> cases hc_eq
  rw [hfunc_er] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs (.Local retTmp) (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  obtain ⟨hstd, _, hmbb_eq0⟩ := astPos_standard_block pos hisDrop
  have hmSuff_eq : pos.mSuff = [.StorageLive ⟨mkName retTmp⟩] := by
    have hs1 : pos.pbb.statements.drop pos.stmtIdx = [.StorageLive retTmp] := by
      rw [hpbb_eq]; exact hdrop
    obtain ⟨ms, mRest, hmSuff, hinst, hrest_sl⟩ :=
      stmtListInst_elim_cons hs1 (fun lid h => by cases h) pos.hsuff_inst
    cases hinst with
    | storageLive _ =>
      have hmRest : mRest = [] := stmtListInst_elim_nil rfl hrest_sl
      subst hmRest; exact hmSuff
  have hmbb_eq : pos.mbb.statements = pos.mPref ++ [.StorageLive ⟨mkName retTmp⟩] := by
    rw [hmbb_eq0, hmSuff_eq]
  have hblk_fr : pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb := by
    rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  have hne : (pos.fr.next_stmt == pos.mbb.statements.len) = false := by
    rw [pos.hfr_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  have hstmt_at : pos.mbb.statements.indexAtM pos.fr.next_stmt = .ret (.StorageLive ⟨mkName retTmp⟩) := by
    rw [pos.hfr_stmt, hmbb_eq]
    exact specList_indexAtM_of_cons pos.mPref (.StorageLive ⟨mkName retTmp⟩) []
  have hti : TermInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.Call callee cc cargs (.Local retTmp) (some nextW) uwTgt?) pos.mbb.terminator := by
    rw [hpbb_eq] at hstd; exact hstd.term_ok
  obtain ⟨fnName, mArgs, mmRet, hci, hargs_inst, hret_inst, hmterm_eq⟩ :=
    callExec_termInst_call_direct_inv hdir hfp hcargs hti
  have hmmRet_eq : mmRet = .Local ⟨mkName retTmp⟩ := placeInst_local_eq hret_inst
  subst hmmRet_eq
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom callee fnName hfp hci
  have hres_fn : hcallees.callResolvesTo c.func fnName := hlower_res callee fnName hfp hci
  let Q_post : LLBCThreadId → MrValue → IProp GF := fun _ ret_val =>
    iprop(pcellPark cid (1 : Qp).half 1 ∗
      ∃ D : IProp GF,
        ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
        D ∗
        (∀ thA mmDestA,
          ⌜Thread.ExtendsLocals st.th thA ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
            ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
            (fun ret_place ret_ty => iprop(
              ⌜ret_ty = tmp_ty⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
              (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                D -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st')))))
  let contSpec : LFnSpec GF :=
    aeneasCallContFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName retTmp⟩) hblk_fr hne hstmt_at)
  inext
  rw [← hth_eq]
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
  iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
  ihave Hupd2 := hPreAndPost callee cc cargs mDest retTmp ptyId rty_tmp fnName callee_fn mArgs env_exec
    ⟨hfp, habi, hcargs, hpl, hnot_user, hret_pf, hty_low, hres_tmp, hfty_tmp, hci, hfn_prog, hargs_inst⟩
    $$ Hsim Hwp Hk
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd2
  iintro ⟨%sz, %al, %⟨hnone_fn, hlay_tmp, hwf_tmp⟩, Hcall⟩
  have hget_none : pos.fr.locals.get ⟨mkName retTmp⟩ = none := hnone_fn pos.fr hth_eq
  have hfty_fr : pos.fr.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
    rw [pos.hfr_func]; exact hfty_tmp
  ihave #Hspec_c : lfn_spec pc TermPost callee_fn contSpec $$ []
  · iapply (aeneasCallContFnSpec_lfn_spec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post callee_fn)
    iintro %binds
    iapply Hspec_fam $$ %fnName %callee_fn %binds []
    ipureintro; exact ⟨hres_fn, hfn_prog⟩
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F := ci.entryMask) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName retTmp⟩ tmp_ty sz al
    (congrArg Thread.stack hth_eq) pos.hfr_sorted hfty_fr hlay_tmp hwf_tmp hget_none $$ []
  · itrivial
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ [HRf Hcont Hpark0 Hcall] Hsl
  iintro %th1 ⟨%id, %ba, %⟨_, _, _, hsorted1, hget1, hne1, hth1_eq⟩, Htok, Huninit_tmp⟩
  let ptr1 : ThinPointer (BasicProvenance Unit) := { addr := ba, provenance := some (id, ()) }
  let locs1 := pos.fr.locals.insertOnly ⟨mkName retTmp⟩ ptr1
  let fr1_pre : StackFrame (BasicMem T) := { pos.fr with locals := locs1 }
  let fr1 : StackFrame (BasicMem T) := { fr1_pre with next_stmt := pos.fr.next_stmt + 1 }
  have hth1_stack : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1_pre], state := .Enabled, unwind_payloads := ci.up } := by
    have hst_state : st.th.state = .Enabled := congrArg Thread.state hth_eq
    have hst_up : st.th.unwind_payloads = ci.up := congrArg Thread.unwind_payloads hth_eq
    rw [hth1_eq, hst_state, hst_up]
  let th1_call : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
  have hext1 : Thread.ExtendsLocals st.th th1_call := by
    refine ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, congrArg Thread.stack hth_eq, rfl, rfl, ?_⟩
    intro l p hl
    have hl_ne : l ≠ ⟨mkName retTmp⟩ := by
      intro h_eq; subst h_eq; rw [hget_none] at hl; cases hl
    exact (hne1 l hl_ne).trans hl
  have hblk1 : fr1.func.blocks.get fr1.next_block = some pos.mbb := by
    dsimp only [fr1, fr1_pre]; exact hblk_fr
  have hlen1 : (fr1.next_stmt == pos.mbb.statements.len) = true := by
    rw [hmbb_eq]; dsimp only [fr1, fr1_pre, SpecList.len]; rw [pos.hfr_stmt]; simp
  have hfty1 : fr1.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := hfty_fr
  have hget1' : fr1.locals.get ⟨mkName retTmp⟩ = some ptr1 := hget1
  ihave Hcall_th1 := Hcall $$ %th1_call []
  · ipureintro; exact hext1
  rw [hth1_stack]
  iexists (ci.callers ++ [ci.caller_fr]), fr1_pre
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  iapply (lcfg_call_fnName_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) fr1 ci.up pos.mbb fnName (.Ptr .FnPtr) cc
    mArgs (.Local ⟨mkName retTmp⟩) ⟨mkName nextW⟩ (uwTgt?.map (fun b => ⟨mkName b⟩))
    callee_fn contSpec fnPtr
    iprop(Rf ∗
      (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask outerExits th') ∗
      pcellPark cid 1 1 ∗
      stackSlotTok T id .Stack ba sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) tmp_ty ∗
      LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1_call mArgs
        (fun evalArgs => iprop(
          ⌜Function.Wf T callee_fn pc.env.prog ∧
            Function.localsValidSize T callee_fn = true ∧
            cc = callee_fn.calling_convention ∧
            callee_fn.locals.get callee_fn.ret = some tmp_ty ∧
            checkAbiCompatibility tmp_ty tmp_ty = .ret true ∧
            callee_fn.args.length = evalArgs.length ∧
            (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
              ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧
                cty.Wf T pc.env.prog)⌝ ∗
          listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
          ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
              sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
            (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
              (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
              ⌜mDest' = mDest ∧ tmp_ty' = tmp_ty⌝ -∗
              ∃ D : IProp GF,
                ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                  langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                D ∗
                (∀ thA mmDestA,
                  ⌜Thread.ExtendsLocals st.th thA ∧
                    PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                  LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                    ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                    (fun ret_place ret_ty => iprop(
                      ⌜ret_ty = tmp_ty'⌝ ∗
                      live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                      (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                        D -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost ci.entryMask rest post st'))))))) ∗
      □ lfn_spec pc TermPost callee_fn contSpec ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk1 hlen1 hmterm_eq hfn_prog hfn_ptr)
  · iintro ⟨HRf', Hcont', Hpark_init, Htok', Huninit', Hargs', #Hspec', #HExits'⟩
    isplitl []; · iexact Hspec'
    ihave Hloc_ret := callExec_lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid (E := ⊤) (F := ci.entryMask)
      th1_call fr1 ⟨mkName retTmp⟩ tmp_ty ptr1
      (by dsimp only [th1_call]; rw [Thread.curFrame_append_singleton]) hfty1 hget1' $$ []
    · itrivial
    iapply (LPlaceWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf' Hcont' Hpark_init Htok' Huninit' Hargs'] Hloc_ret
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrt_eq⟩
    subst ret_place ret_ty
    imod (pcellPark_update (GF := GF) (cid := cid) (q_old := 1) (q_new := 1))
      $$ Hpark_init with ⟨Hpark1, _⟩
    imodintro
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Huninit']; · iexact Huninit'
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
      $$ [HRf' Hcont' Hpark1 Htok'] Hargs'
    iintro %evalArgs ⟨%hpure, Hvals, %binds, Hpre_b, Hpost_w⟩
    iexists tmp_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpark1 Hpre_b Hpost_w]
    · dsimp only [contSpec, aeneasCallContFnSpec]
      iexists binds
      isplitl [Hpre_b]; · iexact Hpre_b
      iintro %rv Hpost_b
      dsimp only [Q_post]
      isplitl [Hpark1]; · iexact Hpark1
      iapply Hpost_w $$ %rv %mDest %tmp_ty Hpost_b []
      ipureintro; exact ⟨rfl, rfl⟩
    · dsimp only [contSpec, aeneasCallContFnSpec, Q_post]
      iintro %ret_val %caller_th' %hjmpW ⟨_, %D, %hDeref, HD, Hpl_fn⟩ Hpts_ret
      iapply (callExec_step_wrapper_packed pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
        id ba hget_none hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hnw hrest hjmpW
        ret_val D hDeref)
        $$ HRf' [] Hcont' Htok' Hpts_ret HD Hpl_fn
      · imodintro; iexact HExits'
  · inext
    iframe HRf Hcont Hpark0 Htok Huninit_tmp Hcall_th1
    isplitr
    · imodintro; iexact Hspec_c
    · imodintro; iexact HExits

/-- Cell 3 (`Indirect (.Move | .Const)` × `unpacked dest`) via `AstWP.last_call_indirect_uninit` +
    `aeneasCallContFnSpec_lfn_spec` + `LPlaceWP_lupd_l` + `pcellPark` / `loanAddrTok`. -/
theorem mkExecCallCore_indirect_unpacked
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {argVals : List SymVal} {v_ret : SymVal}
    {Ω_args Ω_mid : SymState}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest.erase = none)
    (hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co))
    (fnName : FnName) (callee_fn : Function)
    (hres_fn : hcallees.callResolvesTo c.func fnName)
    (hfn_get : pc.env.prog.functions.get fnName = some callee_fn)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hPreAndPost :
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
        (env_exec : SymExecEnv sc.ctx),
        ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
          ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci.tid ⊤ ci.entryMask ci.entryMask st.th mFn
              (fun callee_val _ => iprop(
                ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
                  (fun evalArgs => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      cc = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = evalArgs.length ∧
                      (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                      (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                        sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                      (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                          Function.Wf T callee_fn pc.env.prog ∧
                          callee_fn.locals.get callee_fn.ret = some callee_ret_ty'⌝ -∗
                        live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                            ⌜Thread.SameRuntime st.th thV ∧
                              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                              ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                          (∀ lid lty,
                            ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                              (!tyHasSafePtr lty) = true⌝ -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost ci.entryMask rest post st')))))))))) :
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
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  intro hc e_std f_std
  have hind_er : (∃ p, c.erase.func = .Move p) ∨ (∃ co, c.erase.func = .Const co) := by
    rcases hind with ⟨p, hp⟩ | ⟨co, hco⟩
    · exact Or.inl ⟨p.erase, by simp [MiniRust.LLBC.Reg.Call.erase, hp, MiniRust.LLBC.Reg.FnOperand.erase]⟩
    · exact Or.inr ⟨co.erase, by simp [MiniRust.LLBC.Reg.Call.erase, hco, MiniRust.LLBC.Reg.FnOperand.erase]⟩
  iintro #Hspec_fam Hlu
  iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  imod (pcell_alloc (GF := GF) ([] : List _root_.LLBC.ByteVal)) with ⟨%cid, _, _, Hpark0⟩
  imodintro
  let Q_post : LLBCThreadId → MrValue → IProp GF := fun _ ret_val =>
    iprop(∃ ℓ_tag : LLBC.Loan,
      pcellPark cid (1 : Qp).half (callExec_qpOfLoan ℓ_tag) ∗
      (∀ (mDest' : PolyPlaceExpr) (ret_place' : MrPlace) (callee_ret_ty' : _root_.MiniRust.Ty),
        (ℓ_tag ↦addr ret_place') -∗
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
          Function.Wf T callee_fn pc.env.prog ∧
          callee_fn.locals.get callee_fn.ret = some callee_ret_ty'⌝ -∗
        live_place_pts T pc.env ret_place' (.own 1) ret_val callee_ret_ty' -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
          (∀ lid lty,
            ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  let contSpec : LFnSpec GF :=
    aeneasCallContFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post
  iapply (last_call_indirect_uninit (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
    hnot_packed hind_er callee_fn contSpec
    iprop((∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) ∗
      pcellPark cid 1 1 ∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  · iintro ⟨#Hspec_now, Hpark_init, Hupd⟩
    iintro %fnVal %cc %cargs %mDest %mFn %mArgs %mmDest
      %⟨hfn_cases, habi, hargs_low, hdest_low, hfn_inst, hargs_inst, hdest_inst⟩
    ihave #Hspec_c : lfn_spec pc TermPost callee_fn contSpec $$ []
    · iapply (aeneasCallContFnSpec_lfn_spec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
        sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post callee_fn)
      iintro %binds
      iapply Hspec_now $$ %fnName %callee_fn %binds []
      ipureintro; exact ⟨hres_fn, hfn_get⟩
    iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hpl := hPreAndPost fnVal cc cargs mDest mFn mArgs mmDest env_exec
      ⟨hfn_cases, habi, hargs_low, hdest_low, hfn_inst, hargs_inst, hdest_inst⟩
      $$ Hsim Hwp Hk
    iapply (LPlaceWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hpark_init] Hpl
    iintro %ret_place %ret_ty ⟨%hal, Hpts_u, Hfn_wp⟩
    imod (loanAddrTok_alloc (GF := GF) ret_place) with ⟨%ℓ_tag, #Htag⟩
    imod (pcellPark_update (GF := GF) (cid := cid) (q_old := 1) (q_new := callExec_qpOfLoan ℓ_tag))
      $$ Hpark_init with ⟨Hpark1, Hpark2⟩
    imodintro
    isplitr; · ipureintro; exact hal
    isplitl [Hpts_u]; · iexact Hpts_u
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hpark1 Hpark2] Hfn_wp
    iintro %callee_val %_ ⟨%hfrom, Harg_wp⟩
    isplitr; · ipureintro; exact hfrom
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
      $$ [Hpark1 Hpark2] Harg_wp
    iintro %evalArgs ⟨%callee_ret_ty, %hfn_wf, Hvals, %binds, Hpre_b, Hpost_w⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hfn_wf
    isplitl [Hvals]; · iexact Hvals
    isplitr [Hpark1 Hpark2 Hpre_b Hpost_w]; · iexact Hspec_c
    isplitl [Hpark1 Hpre_b Hpost_w]
    · dsimp only [contSpec, aeneasCallContFnSpec]
      iexists binds
      isplitl [Hpre_b]; · iexact Hpre_b
      iintro %rv Hpost_b
      dsimp only [Q_post]
      iexists ℓ_tag
      isplitl [Hpark1]; · iexact Hpark1
      iintro %mDest' %ret_place' %callee_ret_ty' #Htag' %hpure' Hpts'
      ihave %hpl_eq := loanAddrTok_agree_wand $$ Htag' Htag
      subst hpl_eq
      iapply Hpost_w $$ %rv %mDest' %callee_ret_ty' Hpost_b [] Hpts'
      ipureintro; exact hpure'
    · dsimp only [contSpec, aeneasCallContFnSpec, Q_post]
      iintro %ret_val ⟨%ℓ_tag', Hpark1', HQw⟩ Hpts
      icases pcellPark_agree $$ Hpark1' Hpark2 with %hqp_eq
      have htag_eq : ℓ_tag' = ℓ_tag := callExec_qpOfLoan_inj hqp_eq
      subst htag_eq
      iapply HQw $$ %mDest %ret_place %callee_ret_ty Htag [] Hpts
      ipureintro; exact ⟨hdest_low, hfn_wf.1, hfn_wf.2.2.2.1⟩
  · inext
    isplitr [Hpark0 Hlu]; · iexact Hspec_fam
    isplitl [Hpark0]; · iexact Hpark0
    iexact Hlu

/-- Cell 4 (`Indirect (.Move | .Const)` × `packed dest`): stages `StorageLive retTmp`, unwraps
    `▷ LUpd1` via `LStmtWP_lupd_l`, invokes `lcfg_termInst_call_indirect_uninit` into `.Local retTmp`,
    and steps through `nextW` via `callExec_step_wrapper_packed`. -/
theorem mkExecCallCore_indirect_packed
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {argVals : List SymVal} {v_ret : SymVal}
    {Ω_args Ω_mid : SymState}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hpacked : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true)
    (hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co))
    (fnName : FnName) (callee_fn : Function)
    (hres_fn : hcallees.callResolvesTo c.func fnName)
    (hfn_get : pc.env.prog.functions.get fnName = some callee_fn)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hPreAndPost :
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (retTmp : Nat) (ptyId : PolyTyId) (rty_tmp : ResolvedTy)
        (mFn : ValueExpr) (mArgs : List ArgumentExpr) (env_exec : SymExecEnv sc.ctx),
        ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
          resolvePoly? T pc.bundle ctx.κ.monoEnv ptyId false = .ok rty_tmp ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some rty_tmp.ty ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (iprop(∃ (sz : Size) (al : Align),
            ⌜(∀ fr0 : StackFrame (BasicMem T),
                st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                          state := .Enabled, unwind_payloads := ci.up } →
                fr0.locals.get ⟨mkName retTmp⟩ = none) ∧
              rty_tmp.ty.layout? T = some (.Sized sz al) ∧
              rty_tmp.ty.Wf T pc.env.prog⌝ ∗
            (∀ th1 : Thread (BasicMem T),
              ⌜Thread.ExtendsLocals st.th th1⌝ -∗
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                ci.tid ⊤ ci.entryMask ci.entryMask th1 mFn
                (fun callee_val _ => iprop(
                  ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                  LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1 mArgs
                    (fun evalArgs => iprop(
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        cc = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some rty_tmp.ty ∧
                        checkAbiCompatibility rty_tmp.ty rty_tmp.ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                        (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                          ⌜mDest' = mDest ∧ tmp_ty' = rty_tmp.ty⌝ -∗
                          ∃ D : IProp GF,
                            ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                            D ∗
                            (∀ thA mmDestA,
                              ⌜Thread.ExtendsLocals st.th thA ∧
                                PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                              LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                                ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                                (fun ret_place ret_ty => iprop(
                                  ⌜ret_ty = tmp_ty'⌝ ∗
                                  live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                                  (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                                    D -∗
                                    ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                      LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))))))) :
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
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  intro hc e_std f_std
  have hind_er : (∃ p, c.erase.func = .Move p) ∨ (∃ co, c.erase.func = .Const co) := by
    rcases hind with ⟨p, hp⟩ | ⟨co, hco⟩
    · exact Or.inl ⟨p.erase, by simp [MiniRust.LLBC.Reg.Call.erase, hp, MiniRust.LLBC.Reg.FnOperand.erase]⟩
    · exact Or.inr ⟨co.erase, by simp [MiniRust.LLBC.Reg.Call.erase, hco, MiniRust.LLBC.Reg.FnOperand.erase]⟩
  iintro #Hspec_fam Hlu
  iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  imod (pcell_alloc (GF := GF) ([] : List _root_.LLBC.ByteVal)) with ⟨%cid, _, _, Hpark0⟩
  imodintro
  conv => rhs; unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_t : isPackedDest = true := by rw [hpk, hpacked]
  obtain ⟨_, retTmp, ptyId, _, hnot_user, hret_pf, hty_low, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = true ∧ ∃ retTmp ptyId, retTmp? = some retTmp ∧
        retTmp ∉ ctx.sb.locals.map (·.index) ∧ lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
        fullSs.drop pos.stmtIdx = [.StorageLive retTmp] ∧ callDest = .Local retTmp ∧
        nextStmts = [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp] := by
    rcases hdest_disj with ⟨hpk_f, _⟩ | h
    · rw [hpk_t] at hpk_f; cases hpk_f
    · exact h
  subst hcd_eq hns_eq
  obtain ⟨rty_tmp, hres_tmp, hfty_tmp⟩ := astFunInst_lookupLocal? ctx.hinst hret_pf
  let tmp_ty := rty_tmp.ty
  obtain ⟨fnVal, cc, cargs, hterm_eq, hfunc_cases, habi, hcargs⟩ :
      ∃ fnVal cc cargs,
        term = .CallIndirect fnVal cc cargs (.Local retTmp) (some nextW) uwTgt? ∧
        ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
        checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs := by
    rcases hterm_disj with ⟨_, _, _, _, _, hreg_eq, _⟩ | h
    · rcases hind_er with ⟨_, hm⟩ | ⟨_, hco⟩
      · rw [hreg_eq] at hm; cases hm
      · rw [hreg_eq] at hco; cases hco
    · exact h
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.CallIndirect fnVal cc cargs (.Local retTmp) (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  obtain ⟨hstd, _, hmbb_eq0⟩ := astPos_standard_block pos hisDrop
  have hmSuff_eq : pos.mSuff = [.StorageLive ⟨mkName retTmp⟩] := by
    have hs1 : pos.pbb.statements.drop pos.stmtIdx = [.StorageLive retTmp] := by
      rw [hpbb_eq]; exact hdrop
    obtain ⟨ms, mRest, hmSuff, hinst, hrest_sl⟩ :=
      stmtListInst_elim_cons hs1 (fun lid h => by cases h) pos.hsuff_inst
    cases hinst with
    | storageLive _ =>
      have hmRest : mRest = [] := stmtListInst_elim_nil rfl hrest_sl
      subst hmRest; exact hmSuff
  have hmbb_eq : pos.mbb.statements = pos.mPref ++ [.StorageLive ⟨mkName retTmp⟩] := by
    rw [hmbb_eq0, hmSuff_eq]
  have hblk_fr : pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb := by
    rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  have hne : (pos.fr.next_stmt == pos.mbb.statements.len) = false := by
    rw [pos.hfr_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  have hstmt_at : pos.mbb.statements.indexAtM pos.fr.next_stmt = .ret (.StorageLive ⟨mkName retTmp⟩) := by
    rw [pos.hfr_stmt, hmbb_eq]
    exact specList_indexAtM_of_cons pos.mPref (.StorageLive ⟨mkName retTmp⟩) []
  have hti : TermInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.CallIndirect fnVal cc cargs (.Local retTmp) (some nextW) uwTgt?) pos.mbb.terminator := by
    rw [hpbb_eq] at hstd; exact hstd.term_ok
  obtain ⟨mFn, mArgs, mmRet, hfn_inst, hargs_inst, hret_inst, hmterm_eq⟩ :=
    callExec_termInst_callIndirect_inv hti
  have hmmRet_eq : mmRet = .Local ⟨mkName retTmp⟩ := placeInst_local_eq hret_inst
  subst hmmRet_eq
  let Q_post : LLBCThreadId → MrValue → IProp GF := fun _ ret_val =>
    iprop(pcellPark cid (1 : Qp).half 1 ∗
      ∃ D : IProp GF,
        ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
        D ∗
        (∀ thA mmDestA,
          ⌜Thread.ExtendsLocals st.th thA ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
            ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
            (fun ret_place ret_ty => iprop(
              ⌜ret_ty = tmp_ty⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
              (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                D -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st')))))
  let contSpec : LFnSpec GF :=
    aeneasCallContFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName retTmp⟩) hblk_fr hne hstmt_at)
  inext
  rw [← hth_eq]
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
  iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
  ihave Hupd2 := hPreAndPost fnVal cc cargs mDest retTmp ptyId rty_tmp mFn mArgs env_exec
    ⟨hfunc_cases, habi, hcargs, hpl, hnot_user, hret_pf, hty_low, hres_tmp, hfty_tmp, hfn_inst, hargs_inst⟩
    $$ Hsim Hwp Hk
  iapply (LStmtWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd2
  iintro ⟨%sz, %al, %⟨hnone_fn, hlay_tmp, hwf_tmp⟩, Hcall⟩
  have hget_none : pos.fr.locals.get ⟨mkName retTmp⟩ = none := hnone_fn pos.fr hth_eq
  have hfty_fr : pos.fr.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
    rw [pos.hfr_func]; exact hfty_tmp
  ihave #Hspec_c : lfn_spec pc TermPost callee_fn contSpec $$ []
  · iapply (aeneasCallContFnSpec_lfn_spec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post callee_fn)
    iintro %binds
    iapply Hspec_fam $$ %fnName %callee_fn %binds []
    ipureintro; exact ⟨hres_fn, hfn_get⟩
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F := ci.entryMask) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName retTmp⟩ tmp_ty sz al
    (congrArg Thread.stack hth_eq) pos.hfr_sorted hfty_fr hlay_tmp hwf_tmp hget_none $$ []
  · itrivial
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    $$ [HRf Hcont Hpark0 Hcall] Hsl
  iintro %th1 ⟨%id, %ba, %⟨_, _, _, hsorted1, hget1, hne1, hth1_eq⟩, Htok, Huninit_tmp⟩
  let ptr1 : ThinPointer (BasicProvenance Unit) := { addr := ba, provenance := some (id, ()) }
  let locs1 := pos.fr.locals.insertOnly ⟨mkName retTmp⟩ ptr1
  let fr1_pre : StackFrame (BasicMem T) := { pos.fr with locals := locs1 }
  let fr1 : StackFrame (BasicMem T) := { fr1_pre with next_stmt := pos.fr.next_stmt + 1 }
  have hth1_stack : th1 =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1_pre], state := .Enabled, unwind_payloads := ci.up } := by
    have hst_state : st.th.state = .Enabled := congrArg Thread.state hth_eq
    have hst_up : st.th.unwind_payloads = ci.up := congrArg Thread.unwind_payloads hth_eq
    rw [hth1_eq, hst_state, hst_up]
  let th1_call : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
  have hext1 : Thread.ExtendsLocals st.th th1_call := by
    refine ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, congrArg Thread.stack hth_eq, rfl, rfl, ?_⟩
    intro l p hl
    have hl_ne : l ≠ ⟨mkName retTmp⟩ := by
      intro h_eq; subst h_eq; rw [hget_none] at hl; cases hl
    exact (hne1 l hl_ne).trans hl
  have hblk1 : fr1.func.blocks.get fr1.next_block = some pos.mbb := by
    dsimp only [fr1, fr1_pre]; exact hblk_fr
  have hlen1 : (fr1.next_stmt == pos.mbb.statements.len) = true := by
    rw [hmbb_eq]; dsimp only [fr1, fr1_pre, SpecList.len]; rw [pos.hfr_stmt]; simp
  have hfty1 : fr1.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := hfty_fr
  have hget1' : fr1.locals.get ⟨mkName retTmp⟩ = some ptr1 := hget1
  ihave Hcall_th1 := Hcall $$ %th1_call []
  · ipureintro; exact hext1
  rw [hth1_stack]
  iexists (ci.callers ++ [ci.caller_fr]), fr1_pre
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  iapply (lcfg_termInst_call_indirect_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) fr1 ci.up pos.mbb ctx.tbl fnVal cc cargs (.Local retTmp)
    nextW uwTgt? mFn mArgs (.Local ⟨mkName retTmp⟩) pos.mbb.terminator callee_fn contSpec
    iprop(Rf ∗
      (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid ci.entryMask outerExits th') ∗
      pcellPark cid 1 1 ∗
      stackSlotTok T id .Stack ba sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) tmp_ty ∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
        ci.tid ⊤ ci.entryMask ci.entryMask th1_call mFn
        (fun callee_val _ => iprop(
          ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
          LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1_call mArgs
            (fun evalArgs => iprop(
              ⌜Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                cc = callee_fn.calling_convention ∧
                callee_fn.locals.get callee_fn.ret = some tmp_ty ∧
                checkAbiCompatibility tmp_ty tmp_ty = .ret true ∧
                callee_fn.args.length = evalArgs.length ∧
                (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility cty aty = .ret true ∧
                    cty.Wf T pc.env.prog)⌝ ∗
              listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
              ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                  sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                  (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                    sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                  ⌜mDest' = mDest ∧ tmp_ty' = tmp_ty⌝ -∗
                  ∃ D : IProp GF,
                    ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                    D ∗
                    (∀ thA mmDestA,
                      ⌜Thread.ExtendsLocals st.th thA ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                        ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                        (fun ret_place ret_ty => iprop(
                          ⌜ret_ty = tmp_ty'⌝ ∗
                          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                          (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                            D -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))) ∗
      □ lfn_spec pc TermPost callee_fn contSpec ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk1 hlen1 hti hmterm_eq rfl)
  · iintro ⟨HRf', Hcont', Hpark_init, Htok', Huninit', Hfn', #Hspec', #HExits'⟩
    ihave Hloc_ret := callExec_lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid (E := ⊤) (F := ci.entryMask)
      th1_call fr1 ⟨mkName retTmp⟩ tmp_ty ptr1
      (by dsimp only [th1_call]; rw [Thread.curFrame_append_singleton]) hfty1 hget1' $$ []
    · itrivial
    iapply (LPlaceWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf' Hcont' Hpark_init Htok' Huninit' Hfn'] Hloc_ret
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrt_eq⟩
    subst ret_place ret_ty
    imod (pcellPark_update (GF := GF) (cid := cid) (q_old := 1) (q_new := 1))
      $$ Hpark_init with ⟨Hpark1, _⟩
    imodintro
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Huninit']; · iexact Huninit'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf' Hcont' Hpark1 Htok'] Hfn'
    iintro %callee_val %_ ⟨%hfrom, Hargs'⟩
    isplitr; · ipureintro; exact hfrom
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
      $$ [HRf' Hcont' Hpark1 Htok'] Hargs'
    iintro %evalArgs ⟨%hpure, Hvals, %binds, Hpre_b, Hpost_w⟩
    iexists tmp_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitr [HRf' Hcont' Hpark1 Htok' Hpre_b Hpost_w]; · iexact Hspec'
    isplitl [Hpark1 Hpre_b Hpost_w]
    · dsimp only [contSpec, aeneasCallContFnSpec]
      iexists binds
      isplitl [Hpre_b]; · iexact Hpre_b
      iintro %rv Hpost_b
      dsimp only [Q_post]
      isplitl [Hpark1]; · iexact Hpark1
      iapply Hpost_w $$ %rv %mDest %tmp_ty Hpost_b []
      ipureintro; exact ⟨rfl, rfl⟩
    · dsimp only [contSpec, aeneasCallContFnSpec, Q_post]
      iintro %ret_val %caller_th' %hjmpW ⟨_, %D, %hDeref, HD, Hpl_fn⟩ Hpts_ret
      iapply (callExec_step_wrapper_packed pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
        id ba hget_none hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hnw hrest hjmpW
        ret_val D hDeref)
        $$ HRf' [] Hcont' Htok' Hpts_ret HD Hpl_fn
      · imodintro; iexact HExits'
  · inext
    iframe HRf Hcont Hpark0 Htok Huninit_tmp Hcall_th1
    isplitr
    · imodintro; iexact Hspec_c
    · imodintro; iexact HExits

/-- Unified 4-cell `.Call` execution dispatcher covering every `(c.func, placePackedMinAlignAny? dest)`
    combination (`Regular` × `unpacked`, `Regular` × `packed`, `Indirect` × `unpacked`,
    `Indirect` × `packed`) under `CallLoweringAbiAlign`. -/
theorem mkExecCallCore_4way
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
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
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (halign : CallLoweringAbiAlign sc ctx tbl TermPost hvalid fnEnv callees hcallees hsc_ctx)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (horacle :
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry)
    (hnbox : isShallowBoxDropCall krate c.func = false)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest)
    (hbounds : PlaceBoundsOk Ω_destPre sp_dest) (hresPre : ResolvePlace Ω_destPre sp_dest h_destPre)
    (hbox : noAliasedBoxDerefPtr Ω_destPre sp_dest = true) (hnotInShrPre : h_destPre.insideLoanShr = false)
    (hread : h_destPre.read? Ω_destPre = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs)
    (hargs : EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args)
    (hresPost : ResolvePlace Ω_mid sp_dest h_destPost) (hnotInShrPost : h_destPost.insideLoanShr = false)
    (htyEq : entry.outputTy.eqUpToRegions τ_dest = true)
    (hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hRegUnpacked : ∀ fp, c.func = .Regular fp → placePackedMinAlignAny? ctx.krate dest.erase = none →
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
        (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
          ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
              (fun evalArgs => iprop(∃ callee_ret_ty,
                ⌜Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  cc = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                  (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                    sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                  (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                    ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                      ∃ callee' fnName' callee_fn',
                        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee' ∧
                        CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee' (some fnName') ∧
                        pc.env.prog.functions.get fnName' = some callee_fn' ∧
                        Function.Wf T callee_fn' pc.env.prog ∧
                        callee_fn'.locals.get callee_fn'.ret = some callee_ret_ty'⌝ -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                    ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                        ⌜Thread.SameRuntime st.th thV ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                          ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                          (fun th2 => iprop(⌜th2 = thV⌝ ∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                      (∀ lid lty,
                        ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                          (!tyHasSafePtr lty) = true⌝ -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))
    (hRegPacked : ∀ fp, c.func = .Regular fp → (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true →
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (retTmp : Nat) (ptyId : PolyTyId) (rty_tmp : ResolvedTy)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
          resolvePoly? T pc.bundle ctx.κ.monoEnv ptyId false = .ok rty_tmp ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some rty_tmp.ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (iprop(∃ (sz : Size) (al : Align),
            ⌜(∀ fr0 : StackFrame (BasicMem T),
                st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                          state := .Enabled, unwind_payloads := ci.up } →
                fr0.locals.get ⟨mkName retTmp⟩ = none) ∧
              rty_tmp.ty.layout? T = some (.Sized sz al) ∧
              rty_tmp.ty.Wf T pc.env.prog⌝ ∗
            (∀ th1 : Thread (BasicMem T),
              ⌜Thread.ExtendsLocals st.th th1⌝ -∗
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1 mArgs
                (fun evalArgs => iprop(
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some rty_tmp.ty ∧
                    checkAbiCompatibility rty_tmp.ty rty_tmp.ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                    (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                      (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                        sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                      ⌜mDest' = mDest ∧ tmp_ty' = rty_tmp.ty⌝ -∗
                      ∃ D : IProp GF,
                        ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                        D ∗
                        (∀ thA mmDestA,
                          ⌜Thread.ExtendsLocals st.th thA ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                            ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                            (fun ret_place ret_ty => iprop(
                              ⌜ret_ty = tmp_ty'⌝ ∗
                              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                              (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                                D -∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost ci.entryMask rest post st')))))))))))
    (hIndUnpacked : ((∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co)) →
      placePackedMinAlignAny? ctx.krate dest.erase = none →
      ∀ (fnName : FnName) (callee_fn : Function),
        hcallees.callResolvesTo c.func fnName →
        pc.env.prog.functions.get fnName = some callee_fn →
        let hc := hsc_ctx.trans hcallees.hstd
        let e_std := callSpecEntryToStd hc entry
        let f_std := fun a_args =>
          cast (by simp only [CallSpecResult, e_std.hsigOut])
            (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
        ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
          (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
          (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
          (env_exec : SymExecEnv sc.ctx),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
            (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
            checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
            CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
            PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
            ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
            ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
            ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
            (fun ret_place ret_ty => iprop(
              ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                ci.tid ⊤ ci.entryMask ci.entryMask st.th mFn
                (fun callee_val _ => iprop(
                  ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                  LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        cc = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                        (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                          ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                            Function.Wf T callee_fn pc.env.prog ∧
                            callee_fn.locals.get callee_fn.ret = some callee_ret_ty'⌝ -∗
                          live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                          ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                              ⌜Thread.SameRuntime st.th thV ∧
                                PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                              LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                                ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                                (fun th2 => iprop(⌜th2 = thV⌝ ∗
                                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                    LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                            (∀ lid lty,
                              ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                                (!tyHasSafePtr lty) = true⌝ -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))))
    (hIndPacked : ((∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co)) →
      (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true →
      ∀ (fnName : FnName) (callee_fn : Function),
        hcallees.callResolvesTo c.func fnName →
        pc.env.prog.functions.get fnName = some callee_fn →
        let hc := hsc_ctx.trans hcallees.hstd
        let e_std := callSpecEntryToStd hc entry
        let f_std := fun a_args =>
          cast (by simp only [CallSpecResult, e_std.hsigOut])
            (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
        ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
          (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
          (retTmp : Nat) (ptyId : PolyTyId) (rty_tmp : ResolvedTy)
          (mFn : ValueExpr) (mArgs : List ArgumentExpr) (env_exec : SymExecEnv sc.ctx),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
            (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
            checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
            CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
            PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
            retTmp ∉ ctx.sb.locals.map (·.index) ∧
            lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
            TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
            resolvePoly? T pc.bundle ctx.κ.monoEnv ptyId false = .ok rty_tmp ∧
            ctx.mfn.locals.get ⟨mkName retTmp⟩ = some rty_tmp.ty ∧
            ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
            ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs →
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ (sz : Size) (al : Align),
              ⌜(∀ fr0 : StackFrame (BasicMem T),
                  st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                            state := .Enabled, unwind_payloads := ci.up } →
                  fr0.locals.get ⟨mkName retTmp⟩ = none) ∧
                rty_tmp.ty.layout? T = some (.Sized sz al) ∧
                rty_tmp.ty.Wf T pc.env.prog⌝ ∗
              (∀ th1 : Thread (BasicMem T),
                ⌜Thread.ExtendsLocals st.th th1⌝ -∗
                LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                  ci.tid ⊤ ci.entryMask ci.entryMask th1 mFn
                  (fun callee_val _ => iprop(
                    ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                    LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1 mArgs
                      (fun evalArgs => iprop(
                        ⌜Function.Wf T callee_fn pc.env.prog ∧
                          Function.localsValidSize T callee_fn = true ∧
                          cc = callee_fn.calling_convention ∧
                          callee_fn.locals.get callee_fn.ret = some rty_tmp.ty ∧
                          checkAbiCompatibility rty_tmp.ty rty_tmp.ty = .ret true ∧
                          callee_fn.args.length = evalArgs.length ∧
                          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                            ∃ aty, callee_fn.locals.get loc = some aty ∧
                              checkAbiCompatibility cty aty = .ret true ∧
                              cty.Wf T pc.env.prog)⌝ ∗
                        listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                        ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                          (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                              sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                            ⌜mDest' = mDest ∧ tmp_ty' = rty_tmp.ty⌝ -∗
                            ∃ D : IProp GF,
                              ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                              D ∗
                              (∀ thA mmDestA,
                                ⌜Thread.ExtendsLocals st.th thA ∧
                                  PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                                LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                                  ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                                  (fun ret_place ret_ty => iprop(
                                    ⌜ret_ty = tmp_ty'⌝ ∗
                                    live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                                    (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                                      D -∗
                                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                        LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))))))) :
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
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  have hinPf : CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase :=
    astState_call_inPf st
  have ⟨fop, hfunc⟩ : ∃ fop, c.func = fop := ⟨c.func, rfl⟩
  cases fop with
  | Regular fp =>
    have hdir := halign.regular_direct c dest entry fp hinPf horacle hnbox hfunc
    have hdom := fun callee fnName hlow hci =>
      halign.regular_fn_dom c dest fp callee fnName hinPf hfunc hlow hci
    have hres := fun callee fnName hlow hci =>
      halign.regular_resolves c dest entry fp callee fnName hinPf horacle hnbox hfunc hlow hci
    cases hpk : placePackedMinAlignAny? ctx.krate dest.erase with
    | none =>
      exact mkExecCallCore_regular_unpacked sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hth hpk fp hfunc hdir hdom hres hexpr hbounds hresPre hbox
        hnotInShrPre hread hnoLB htyDest hdeinit hargs hresPost hnotInShrPost htyEq hwrite Ψ_call
        (hRegUnpacked fp hfunc hpk)
    | some _ =>
      have hpk_t : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true := by simp [hpk]
      exact mkExecCallCore_regular_packed sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk_t fp hfunc hdir hdom hres Ψ_call
        (hRegPacked fp hfunc hpk_t)
  | Move p =>
    have hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co) := Or.inl ⟨p, hfunc⟩
    obtain ⟨fnName, callee_fn, _, hres_fn, hfn_get, _, _, _⟩ :=
      halign.indirect_align c dest entry Ω_preArgs hinPf horacle hnbox hind
    cases hpk : placePackedMinAlignAny? ctx.krate dest.erase with
    | none =>
      exact mkExecCallCore_indirect_unpacked sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndUnpacked hind hpk fnName callee_fn hres_fn hfn_get)
    | some _ =>
      have hpk_t : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true := by simp [hpk]
      exact mkExecCallCore_indirect_packed sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk_t hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndPacked hind hpk_t fnName callee_fn hres_fn hfn_get)
  | Const co =>
    have hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co) := Or.inr ⟨co, hfunc⟩
    obtain ⟨fnName, callee_fn, _, hres_fn, hfn_get, _, _, _⟩ :=
      halign.indirect_align c dest entry Ω_preArgs hinPf horacle hnbox hind
    cases hpk : placePackedMinAlignAny? ctx.krate dest.erase with
    | none =>
      exact mkExecCallCore_indirect_unpacked sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndUnpacked hind hpk fnName callee_fn hres_fn hfn_get)
    | some _ =>
      have hpk_t : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true := by simp [hpk]
      exact mkExecCallCore_indirect_packed sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk_t hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndPacked hind hpk_t fnName callee_fn hres_fn hfn_get)

end CallExecutionLoweringCells

/-! ## Section 3: Concrete `CallDagRegionPack` Constructor & `registerCallBacks` Lifting (`[P2-1]`) -/

section ConcreteCallDagRegionPack

variable {T : Type} [iT : Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [iInv : InvGS_gen hlc GF] [iMem : BasicMemGS T GF] [iBase : LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem callDag_lookupDagAbsId?_some_of_mem_fst
    {pairs : List (RegionVar × AbsId)} {ρ : RegionVar}
    (hmem : ρ ∈ pairs.map Prod.fst) :
    ∃ aid, lookupDagAbsId? pairs ρ = some aid ∧ aid ∈ pairs.map Prod.snd := by
  induction pairs with
  | nil => cases hmem
  | cons p ps ih =>
    rcases p with ⟨r, id⟩
    simp only [lookupDagAbsId?, List.findSome?_cons]
    by_cases heq : (r == ρ) = true
    · simp only [heq]
      exact ⟨id, rfl, List.mem_cons_self ..⟩
    · have hne_b : (r == ρ) = false := Bool.eq_false_iff.mpr heq
      simp only [hne_b]
      have hne : ρ ≠ r := fun h => heq (by subst h; exact beq_self_eq_true _)
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with h1 | h2
      · exact False.elim (hne h1)
      · obtain ⟨aid, hl, hm⟩ := ih h2
        exact ⟨aid, hl, List.mem_cons_of_mem _ hm⟩

theorem callDag_lookupDagAbsId?_mem_snd
    {pairs : List (RegionVar × AbsId)} {ρ : RegionVar} {aid : AbsId}
    (hl : lookupDagAbsId? pairs ρ = some aid) :
    (ρ, aid) ∈ pairs ∧ aid ∈ pairs.map Prod.snd := by
  induction pairs with
  | nil => simp [lookupDagAbsId?] at hl
  | cons p ps ih =>
    rcases p with ⟨r, id⟩
    simp only [lookupDagAbsId?, List.findSome?_cons] at hl
    by_cases heq : (r == ρ) = true
    · simp only [heq] at hl
      injection hl with hid; subst hid
      have hr : r = ρ := eq_of_beq heq; subst hr
      exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
    · have hne_b : (r == ρ) = false := Bool.eq_false_iff.mpr heq
      simp only [hne_b] at hl
      obtain ⟨hm1, hm2⟩ := ih hl
      exact ⟨List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩

theorem callDag_lookupDagAbsId?_ne_of_nodup_snd
    {pairs : List (RegionVar × AbsId)} {ρ₁ ρ₂ : RegionVar} {a₁ a₂ : AbsId}
    (hnd : (pairs.map Prod.snd).Nodup)
    (h₁ : lookupDagAbsId? pairs ρ₁ = some a₁)
    (h₂ : lookupDagAbsId? pairs ρ₂ = some a₂)
    (hne : ρ₁ ≠ ρ₂) : a₁ ≠ a₂ := by
  have hm₁ := (callDag_lookupDagAbsId?_mem_snd h₁).1
  have hm₂ := (callDag_lookupDagAbsId?_mem_snd h₂).1
  clear h₁ h₂
  induction pairs with
  | nil => cases hm₁
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm₁ with h1_hd | h1_tl <;>
      rcases List.mem_cons.mp hm₂ with h2_hd | h2_tl
    · rw [← h2_hd] at h1_hd; injection h1_hd with hr _; exact False.elim (hne hr)
    · subst h1_hd; intro ha; subst ha
      exact hnd.1 (List.mem_map.mpr ⟨(ρ₂, a₁), h2_tl, rfl⟩)
    · subst h2_hd; intro ha; subst ha
      exact hnd.1 (List.mem_map.mpr ⟨(ρ₁, a₁), h1_tl, rfl⟩)
    · exact ih hnd.2 h1_tl h2_tl

theorem callDag_lookupDagAbsId?_disj_of_append_nodup
    {mainPairs pipePairs : List (RegionVar × AbsId)}
    (hall_nd : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup)
    {ρ₁ ρ₂ : RegionVar} {id_m id_p : AbsId}
    (hm : lookupDagAbsId? mainPairs ρ₁ = some id_m)
    (hp : lookupDagAbsId? pipePairs ρ₂ = some id_p) :
    id_m ≠ id_p := by
  intro heq; subst heq
  have hm_s := (callDag_lookupDagAbsId?_mem_snd hm).2
  have hp_s := (callDag_lookupDagAbsId?_mem_snd hp).2
  exact (List.nodup_append.mp hall_nd).2.2 id_m hm_s id_m hp_s rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem callBacksInstalledOn_congr_env
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (env₁ env₂ : SymExecEnv ctx)
    (hio : env₂.innerOrigin = env₁.innerOrigin) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
      (∀ ρ ∈ regs,
        env₂.backs ((lookupDagAbsId? mainPairs ρ).getD 0) =
          env₁.backs ((lookupDagAbsId? mainPairs ρ).getD 0) ∧
        (info.sig.nestedInnerRegions.contains ρ = true →
          env₂.backs ((lookupDagAbsId? pipePairs ρ).getD 0) =
            env₁.backs ((lookupDagAbsId? pipePairs ρ).getD 0))) →
      CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal? env₁ regs backs →
      CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal? env₂ regs backs
  | [], _, _, hinst => by rw [CallBacksInstalledOn.eq_def] at hinst ⊢; exact hinst
  | [ρ], br, heq, hinst => by
    rw [CallBacksInstalledOn.eq_def] at hinst ⊢
    have ⟨hm, hp⟩ := heq ρ (.head _)
    by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
    · simp only [hni, ↓reduceDIte] at hinst ⊢
      rw [hm, hp hni, hio]; exact hinst
    · simp only [hni] at hinst ⊢
      rw [hm, hio]; exact hinst
  | r1 :: r2 :: rs, (br₁, tl), heq, hinst => by
    rw [CallBacksInstalledOn.eq_def] at hinst ⊢
    refine ⟨callBacksInstalledOn_congr_env ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal?
        env₁ env₂ hio [r1] br₁ (fun r hr => by rw [List.mem_singleton] at hr; rw [hr]; exact heq r1 (.head _)) hinst.1,
      callBacksInstalledOn_congr_env ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal?
        env₁ env₂ hio (r2 :: rs) tl (fun r hr => heq r (.tail _ hr)) hinst.2⟩
termination_by regs _ => regs.length

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- General multi-region proof of `CallBacksInstalledOn` for `registerCallBacksAux` along any
    `Nodup` suffix `regs` of `info.outlivesDagOrder`. -/
theorem registerCallBacksAux_callbacksInstalledOn
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (hmain_keys : mainPairs.map Prod.fst = info.outlivesDagOrder)
    (hpipe_keys : pipePairs.map Prod.fst = info.sig.nestedInnerRegions)
    (hall_nd : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup) :
    ∀ (regs : List RegionVar),
      (∀ ρ ∈ regs, ρ ∈ info.outlivesDagOrder) →
      regs.Nodup →
      ∀ (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
        (env : SymExecEnv ctx),
        CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal?
          (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env)
          regs backs
  | [], _, _, _, _ => by rw [CallBacksInstalledOn.eq_def]; trivial
  | [ρ], hsub, _, br, env => by
    rw [CallBacksInstalledOn.eq_def]
    have hρ : ρ ∈ mainPairs.map Prod.fst := by rw [hmain_keys]; exact hsub ρ (.head _)
    obtain ⟨id_m, hdm, _⟩ := callDag_lookupDagAbsId?_some_of_mem_fst hρ
    have hsingle := registerCallBacksAux_single_backs_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? ρ br env id_m hdm
    have hio := registerCallBacksAux_innerOrigin_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? [ρ] br env
    by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
    · simp only [hni, ↓reduceDIte, hdm, Option.getD_some, hio]
      have hρ_p : ρ ∈ pipePairs.map Prod.fst := by
        rw [hpipe_keys]; exact List.contains_iff_mem.mp hni
      obtain ⟨id_p, hdp, _⟩ := callDag_lookupDagAbsId?_some_of_mem_fst hρ_p
      simp only [hdp, Option.getD_some]
      have hne_pm : id_p ≠ id_m :=
        (callDag_lookupDagAbsId?_disj_of_append_nodup hall_nd hdm hdp).symm
      exact hsingle.2 hni id_p hdp hne_pm
    · simp only [hni, hdm, Option.getD_some, hio]
      exact hsingle.1 (Bool.eq_false_iff.mpr hni)
  | r1 :: r2 :: rs, hsub, hnd, (br₁, tl), env => by
    rw [registerCallBacksAux.eq_def, CallBacksInstalledOn.eq_def]
    dsimp only
    let env₁ := registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [r1] br₁ env
    let env₂ := registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? (r2 :: rs) tl env₁
    have ⟨hr1_not_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hmain_nd : (mainPairs.map Prod.snd).Nodup := (List.nodup_append.mp hall_nd).1
    have hpipe_nd : (pipePairs.map Prod.snd).Nodup := (List.nodup_append.mp hall_nd).2.1
    have hih1 := registerCallBacksAux_callbacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? hmain_keys hpipe_keys hall_nd [r1]
      (fun r hr => by rw [List.mem_singleton] at hr; rw [hr]; exact hsub r1 (.head _))
      (by simp) br₁ env
    have hih2 := registerCallBacksAux_callbacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? hmain_keys hpipe_keys hall_nd (r2 :: rs)
      (fun r hr => hsub r (.tail _ hr)) hnd_tl tl env₁
    have hio12 : env₂.innerOrigin = env₁.innerOrigin :=
      registerCallBacksAux_innerOrigin_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
        argVals? retVal? (r2 :: rs) tl env₁
    refine ⟨callBacksInstalledOn_congr_env ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal?
      env₁ env₂ hio12 [r1] br₁ ?_ hih1, hih2⟩
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    have hr1_m : r ∈ mainPairs.map Prod.fst := by rw [hmain_keys]; exact hsub r (.head _)
    obtain ⟨id_m, hdm, _⟩ := callDag_lookupDagAbsId?_some_of_mem_fst hr1_m
    simp only [hdm, Option.getD_some]
    refine ⟨registerCallBacksAux_backs_eq_of_not_mem ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? (r2 :: rs) tl env₁ id_m (fun r' hr' => ?_), fun hni => ?_⟩
    · have hne_r : r ≠ r' := fun he => hr1_not_mem (he ▸ hr')
      refine ⟨fun hdm' => callDag_lookupDagAbsId?_ne_of_nodup_snd hmain_nd hdm hdm' hne_r rfl,
        fun hdp' => callDag_lookupDagAbsId?_disj_of_append_nodup hall_nd hdm hdp' rfl⟩
    · have hr1_p : r ∈ pipePairs.map Prod.fst := by
        rw [hpipe_keys]; exact List.contains_iff_mem.mp hni
      obtain ⟨id_p, hdp, _⟩ := callDag_lookupDagAbsId?_some_of_mem_fst hr1_p
      simp only [hdp, Option.getD_some]
      exact registerCallBacksAux_backs_eq_of_not_mem ctx info mainPairs pipePairs A_in P_in A_out P_out
        argVals? retVal? (r2 :: rs) tl env₁ id_p (fun r' hr' => by
          have hne_r : r ≠ r' := fun he => hr1_not_mem (he ▸ hr')
          exact ⟨fun hdm' => (callDag_lookupDagAbsId?_disj_of_append_nodup hall_nd hdm' hdp).symm rfl,
            fun hdp' => callDag_lookupDagAbsId?_ne_of_nodup_snd hpipe_nd hdp hdp' hne_r rfl⟩)
termination_by regs _ _ _ _ => regs.length

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Top-level `CallBacksInstalledOn` discharge for `registerCallBacks` from `CallSiteAbsMatch`. -/
theorem registerCallBacks_callbacksInstalledOn
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) {Ω_args Ω_mid : SymState} {info : InferredSigSlots}
    {argVals : List SymVal} {v_ret : SymVal}
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals v_ret)
    (hord_nd : info.outlivesDagOrder.Nodup)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (env_mint : SymExecEnv ctx) :
    CallBacksInstalledOn ctx info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.A_in matchAbs.P_in matchAbs.A_out (some argVals) (some v_ret)
      (registerCallBacks ctx info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out backs env_mint
        (some argVals) (some v_ret))
      info.outlivesDagOrder backs :=
  registerCallBacksAux_callbacksInstalledOn ctx info matchAbs.mainPairs matchAbs.pipePairs
    matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out (some argVals) (some v_ret)
    matchAbs.hmain_keys matchAbs.hpipe_keys matchAbs.hall_nd
    info.outlivesDagOrder (fun _ h => h) hord_nd backs env_mint

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every abstraction ID freshly unused after pushing `buildDagAbsList` keeps its pre-call
    `env_mint.backs` entry across `registerCallBacks`. -/
theorem registerCallBacks_backs_fresh_eq
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) {Ω_args Ω_mid : SymState} {info : InferredSigSlots}
    {argVals : List SymVal} {v_ret : SymVal}
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals v_ret)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (env_mint : SymExecEnv ctx)
    (hbacks_old : ∀ aid, Ω_args.AbsIdFresh aid → env_mint.backs aid = fun _ => pure (SlotValMap.empty ctx))
    (aid : AbsId)
    (hfresh : (Ω_args.pushAbsList (buildDagAbsList info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.pipeEntries matchAbs.mainEntries true)).AbsIdFresh aid) :
    (registerCallBacks ctx info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out backs env_mint
      (some argVals) (some v_ret)).backs aid = fun _ => pure (SlotValMap.empty ctx) := by
  have hfresh_old : Ω_args.AbsIdFresh aid := fun ⟨B, hB, hid⟩ =>
    hfresh ⟨B, by simp [SymState.pushAbsList, hB], hid⟩
  have hnot_new : ∀ ρ ∈ info.outlivesDagOrder,
      lookupDagAbsId? matchAbs.mainPairs ρ ≠ some aid ∧ lookupDagAbsId? matchAbs.pipePairs ρ ≠ some aid := by
    intro ρ hρ
    refine ⟨fun hdm => ?_, fun hdp => ?_⟩
    · let A_m : RegionAbs :=
        { id := (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0
          regions := [ρ]
          parents := if info.sig.nestedInnerRegions.contains ρ
            then (lookupDagAbsId? matchAbs.pipePairs ρ).getD 0 ::
              (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? matchAbs.mainPairs)
            else (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? matchAbs.mainPairs)
          entries := matchAbs.mainEntries ρ
          canEnd := true }
      have hA_mem : A_m ∈ buildDagAbsList info matchAbs.mainPairs matchAbs.pipePairs
          matchAbs.pipeEntries matchAbs.mainEntries true := by
        rw [← buildDagAbsListAux_eq_buildDagAbsList]
        unfold buildDagAbsListAux
        refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
        by_cases hni_m : ρ ∈ info.sig.nestedInnerRegions <;> simp [A_m, hni_m]
      have hAid : A_m.id = aid := by dsimp [A_m]; simp [hdm]
      exact hfresh ⟨A_m, by simp [SymState.pushAbsList, hA_mem], hAid⟩
    · obtain ⟨hmem_p, _⟩ := callDag_lookupDagAbsId?_mem_snd hdp
      have hρ_p : ρ ∈ matchAbs.pipePairs.map Prod.fst := List.mem_map_of_mem hmem_p
      rw [matchAbs.hpipe_keys] at hρ_p
      let A_p : RegionAbs :=
        { id := (lookupDagAbsId? matchAbs.pipePairs ρ).getD 0
          regions := [ρ]
          parents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
            (lookupDagAbsId? matchAbs.mainPairs)
          entries := matchAbs.pipeEntries ρ
          canEnd := true }
      have hA_mem : A_p ∈ buildDagAbsList info matchAbs.mainPairs matchAbs.pipePairs
          matchAbs.pipeEntries matchAbs.mainEntries true := by
        rw [← buildDagAbsListAux_eq_buildDagAbsList]
        unfold buildDagAbsListAux
        refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
        simp [A_p, hρ_p]
      have hAid : A_p.id = aid := by dsimp [A_p]; simp [hdp]
      exact hfresh ⟨A_p, by simp [SymState.pushAbsList, hA_mem], hAid⟩
  unfold registerCallBacks
  rw [registerCallBacksAux_backs_eq_of_not_mem ctx info matchAbs.mainPairs matchAbs.pipePairs
    matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out (some argVals) (some v_ret)
    info.outlivesDagOrder backs env_mint aid hnot_new]
  exact hbacks_old aid hfresh_old

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem edgesExtraIn_append_right_of_fresh {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {edges newEdges : List (HandoffEdge ctx GF)} {aid : AbsId}
    (hwf : HandoffEdgesWF Ω edges) (hfresh : Ω.AbsIdFresh aid) :
    edgesExtraIn (edges ++ newEdges) aid = edgesExtraIn newEdges aid := by
  unfold edgesExtraIn
  rw [List.filter_append, List.map_append]
  suffices h0 : edges.filter (fun e => e.consId == aid) = [] by rw [h0]; rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have ⟨he_m, hbeq⟩ := List.mem_filter.mp he
  have hcid : e.consId = aid := eq_of_beq hbeq
  obtain ⟨_, _, C, hC, hCid, _⟩ := hwf e he_m
  exact hfresh ⟨C, hC, hCid.trans hcid⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem edgesExtraOut_append_right_of_fresh {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {edges newEdges : List (HandoffEdge ctx GF)} {aid : AbsId}
    (hwf : HandoffEdgesWF Ω edges) (hfresh : Ω.AbsIdFresh aid) :
    edgesExtraOut (edges ++ newEdges) aid = edgesExtraOut newEdges aid := by
  unfold edgesExtraOut
  rw [List.filter_append, List.map_append]
  suffices h0 : edges.filter (fun e => e.prodId == aid) = [] by rw [h0]; rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have ⟨he_m, hbeq⟩ := List.mem_filter.mp he
  have hpid : e.prodId = aid := eq_of_beq hbeq
  obtain ⟨_, ⟨P, hP, hPid⟩, _⟩ := hwf e he_m
  exact hfresh ⟨P, hP, hPid.trans hpid⟩

/-- Per-region slot packing/unpacking bridge for `mkCallDagRegionPack` (`[P2-1]`), scoping edges
    cleanly to `callNewEdges ctx info matchAbs.mainPairs matchAbs.pipePairs wirePreds`. -/
structure CallDagRegionSlotBridge
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx' : EdgeResCtx ctx GF)
    (innerOrigin : LLBC.Loan → LLBC.Loan)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {Ω_args Ω_mid : SymState} {info : InferredSigSlots}
    {argVals : List SymVal} {v_ret : SymVal}
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals v_ret)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs' : AbsId → List AbsEntryFrac) (ρ : RegionVar) : Type 2 where
  mainRes : IProp GF := iprop(emp)
  pipeRes : IProp GF := iprop(emp)
  main_bridge :
    ρ ∈ info.outlivesDagOrder →
      let ni := info.sig.nestedInnerRegions
      let id_main := (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0
      let id_pipe := (lookupDagAbsId? matchAbs.pipePairs ρ).getD 0
      let mainOutlParents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? matchAbs.mainPairs)
      let A_m : RegionAbs :=
        { id := id_main, regions := [ρ]
          parents := if ni.contains ρ then id_pipe :: mainOutlParents else mainOutlParents
          entries := matchAbs.mainEntries ρ, canEnd := true }
      let inKeys := callMainInSlotKeys info matchAbs.mainPairs matchAbs.pipePairs matchAbs.A_out (some v_ret) ρ id_main
      let outKeys := callMainOutSlotKeys info matchAbs.mainPairs matchAbs.pipePairs matchAbs.A_in innerOrigin (some argVals) (some v_ret) ρ id_main
      let newEdges := callNewEdges ctx info matchAbs.mainPairs matchAbs.pipePairs wirePreds
      A_m.entries.length = (F_abs' id_main).length ∧
      outKeys.length = (mainOutSlotTysAt info ρ).length ∧
      (∀ k, (∀ p c i, k ≠ .edge p c i) → k ∈ outKeys →
        k ∈ (absOutKeys A_m ++ ectx'.outWiresOf id_main).map Prod.fst) ∧
      (∀ p c i, .edge p c i ∈ outKeys → p = id_main) ∧
      (∀ m_in,
        InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_m.entries -∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx'.inWiresOf id_main) m_in -∗
        ([∗list] pid ∈ A_m.parents, ectx'.edgeRes pid id_main m_in) -∗
        ([∗list] p ∈ edgesExtraIn newEdges id_main, p.2 m_in) -∗
        ∃ a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier),
          ⌜readSlotKeysRightProd? ctx m_in inKeys (mainInSlotTysAt info ρ) = some a_in⌝ ∗
          OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
            (info.sig.output.directMutSlotTysAt ρ).length
            (info.sig.output.projMutSlotTysAt ρ).length
            (if ni.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
            (info.sig.output.projMutOrigAdtTysAt ρ)
            (if ni.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else [])
            (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
            (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
            (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in)) ∧
      (∀ a_out m_out,
        ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys (mainOutSlotTysAt info ρ) a_out = some m_out⌝ -∗
        mainRes -∗
        NaPool γt (↑unsyncN) -∗
        OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
          (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
          (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
          (if ni.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
          (info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
          (if ni.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
          (binds.mutBinds ρ) (binds.projMutBinds ρ)
          (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
          (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
          (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket -∗
        |={⊤}=>
          NaPool γt (↑unsyncN) ∗
          InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A_m.entries (F_abs' id_main) ∗
          WireSlotBag env ctx bridge L γt slotRes U (ectx'.outWiresOf id_main) m_out ∗
          ([∗list] cid ∈ ectx'.consumers id_main, ectx'.edgeRes id_main cid m_out) ∗
          ([∗list] p ∈ edgesExtraOut newEdges id_main, p.2 m_out))
  pipe_bridge :
    ρ ∈ info.outlivesDagOrder →
      info.sig.nestedInnerRegions.contains ρ = true →
        let id_main := (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0
        let id_pipe := (lookupDagAbsId? matchAbs.pipePairs ρ).getD 0
        let pipeParents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
          (lookupDagAbsId? matchAbs.mainPairs)
        let A_p : RegionAbs :=
          { id := id_pipe, regions := [ρ], parents := pipeParents, entries := matchAbs.pipeEntries ρ, canEnd := true }
        let inKeys := callPipeInSlotKeys info matchAbs.mainPairs matchAbs.P_in innerOrigin (some argVals) (some v_ret) ρ id_pipe
        let outKeys := callPipeOutSlotKeys info innerOrigin (some v_ret) ρ id_pipe id_main
        let newEdges := callNewEdges ctx info matchAbs.mainPairs matchAbs.pipePairs wirePreds
        A_p.entries.length = (F_abs' id_pipe).length ∧
        outKeys.length = (pipeOutSlotTysAt info ρ).length ∧
        (∀ k, (∀ p c i, k ≠ .edge p c i) → k ∈ outKeys →
          k ∈ (absOutKeys A_p ++ ectx'.outWiresOf id_pipe).map Prod.fst) ∧
        (∀ p c i, .edge p c i ∈ outKeys → p = id_pipe) ∧
        (∀ m_in,
          InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_p.entries -∗
          WireSlotBag env ctx bridge L γt slotRes U (ectx'.inWiresOf id_pipe) m_in -∗
          ([∗list] pid ∈ A_p.parents, ectx'.edgeRes pid id_pipe m_in) -∗
          ([∗list] p ∈ edgesExtraIn newEdges id_pipe, p.2 m_in) -∗
          ∃ a_in : rightProdType ((pipeInSlotTysAt info ρ).map ctx.carrier),
            ⌜readSlotKeysRightProd? ctx m_in inKeys (pipeInSlotTysAt info ρ) = some a_in⌝ ∗
            OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ
              (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ false info.sig.inputs
                (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor).1
              (binds.nestedProjMutBinds ρ)
              ((unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).take
                (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length)
              (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
            ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).drop
                (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length,
              wirePreds.pipeInWire ρ k p.1 p.2)) ∧
        (∀ a_out m_out,
          ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys (pipeOutSlotTysAt info ρ) a_out = some m_out⌝ -∗
          pipeRes -∗
          NaPool γt (↑unsyncN) -∗
          OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ 0
            (info.sig.output.nestedMutOrigInnerTysAt ρ) (retCur.nestedProjMutBinds ρ)
            ((unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).take
              (info.sig.output.nestedMutInnerSlotsAt ρ).length)
            (fun r => binds.shrBinds r ++ retCur.shrBinds r) -∗
          ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).drop
              (info.sig.output.nestedMutInnerSlotsAt ρ).length,
            wirePreds.pipeOutWire ρ k p.1 p.2) -∗
          |={⊤}=>
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A_p.entries (F_abs' id_pipe) ∗
            WireSlotBag env ctx bridge L γt slotRes U (ectx'.outWiresOf id_pipe) m_out ∗
            ([∗list] cid ∈ ectx'.consumers id_pipe, ectx'.edgeRes id_pipe cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut newEdges id_pipe, p.2 m_out))

/-- Concrete `CallDagRegionPack` constructor (`[P2-1]`) from `SemanticsITreeStmts.registerCallBacks`,
    `CallSiteAbsMatch`, `edges ++ callNewEdges`, and `CallDagRegionSlotBridge`. -/
noncomputable def mkCallDagRegionPack
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx' : EdgeResCtx ctx GF)
    (env_mint : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    {Ω_args Ω_mid : SymState} {info : InferredSigSlots}
    {argVals : List SymVal} {v_ret : SymVal}
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid info argVals v_ret)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs' : AbsId → List AbsEntryFrac)
    (hwf_edges : HandoffEdgesWF Ω_args edges)
    (bridges : ∀ ρ, CallDagRegionSlotBridge env ctx bridge L Γ Γ_symB S γt slotRes U ectx'
      env_mint.innerOrigin opaqueSpec matchAbs binds retCur wirePreds F_abs' ρ)
    (ρ : RegionVar) :
    CallDagRegionPack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      (registerCallBacks ctx info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out backs env_mint
        (some argVals) (some v_ret))
      (edges ++ callNewEdges ctx info matchAbs.mainPairs matchAbs.pipePairs wirePreds)
      opaqueSpec TermPost info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.pipeEntries matchAbs.mainEntries
      (some argVals) (some v_ret) binds retCur wirePreds F_abs' ρ where
  mainRes := (bridges ρ).mainRes
  pipeRes := (bridges ρ).pipeRes
  buildMain hρ cl hback := by
    let env_call := registerCallBacks ctx info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out backs env_mint
      (some argVals) (some v_ret)
    have hio_eq : env_call.innerOrigin = env_mint.innerOrigin :=
      registerCallBacksAux_innerOrigin_eq ctx info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out (some argVals) (some v_ret)
        info.outlivesDagOrder backs env_mint
    let ni := info.sig.nestedInnerRegions
    let id_main := (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0
    let id_pipe := (lookupDagAbsId? matchAbs.pipePairs ρ).getD 0
    let mainOutlParents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? matchAbs.mainPairs)
    let A_m : RegionAbs :=
      { id := id_main, regions := [ρ]
        parents := if ni.contains ρ then id_pipe :: mainOutlParents else mainOutlParents
        entries := matchAbs.mainEntries ρ, canEnd := true }
    have hAm_mem : A_m ∈ buildDagAbsList info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.pipeEntries matchAbs.mainEntries true := by
      rw [← buildDagAbsListAux_eq_buildDagAbsList]
      unfold buildDagAbsListAux
      refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
      by_cases hni : ρ ∈ info.sig.nestedInnerRegions <;> simp [A_m, id_main, id_pipe, mainOutlParents, ni, hni]
    have hfresh_m : Ω_args.AbsIdFresh id_main := matchAbs.habs_fresh A_m hAm_mem
    let newEdges := callNewEdges ctx info matchAbs.mainPairs matchAbs.pipePairs wirePreds
    have hex_in : edgesExtraIn (edges ++ newEdges) id_main = edgesExtraIn newEdges id_main :=
      edgesExtraIn_append_right_of_fresh hwf_edges hfresh_m
    have hex_out : edgesExtraOut (edges ++ newEdges) id_main = edgesExtraOut newEdges id_main :=
      edgesExtraOut_append_right_of_fresh hwf_edges hfresh_m
    obtain ⟨hlen, hlen_out, hsub_out, hedge_out, hin_pack, hout_unpack⟩ :=
      (bridges ρ).main_bridge hρ
    let inKeys := callMainInSlotKeys info matchAbs.mainPairs matchAbs.pipePairs matchAbs.A_out (some v_ret) ρ id_main
    let outKeys := callMainOutSlotKeys info matchAbs.mainPairs matchAbs.pipePairs matchAbs.A_in env_mint.innerOrigin (some argVals) (some v_ret) ρ id_main
    have hback' : env_call.backs A_m.id =
        makeCallBack ctx inKeys outKeys (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl := by
      dsimp only [A_m, inKeys, outKeys]; rw [← hio_eq]; exact hback
    iintro Hmr Hspec
    iapply (OwnAbsDagEntry_of_makeCallBack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes (U := U)
      ectx' env_call (edges ++ newEdges) A_m (F_abs' id_main) inKeys outKeys
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl
      (fun a_in =>
        OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
          (info.sig.output.directMutSlotTysAt ρ).length
          (info.sig.output.projMutSlotTysAt ρ).length
          (if ni.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
          (info.sig.output.projMutOrigAdtTysAt ρ)
          (if ni.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else [])
          (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
          (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
          (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in))
      (fun a_out =>
        OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
          (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
          (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
          (if ni.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
          (info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
          (if ni.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
          (binds.mutBinds ρ) (binds.projMutBinds ρ)
          (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
          (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
          (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket)
      iprop((bridges ρ).mainRes ∗ MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl)
      (bridges ρ).mainRes hlen hlen_out hsub_out hedge_out hback'
      (fun m_in => by
        rw [hex_in]; exact hin_pack m_in)
      (fun a_out m_out => by
        rw [hex_out]; exact hout_unpack a_out m_out)
      (fun TermPost' a_in Ψ_cl => by
        unfold MainBackClosureSpec
        iintro ⟨Hpost', Hspec'⟩ Hpool Hin Hwp
        ihave Hgo := Hspec' $$ %TermPost' %a_in %Ψ_cl Hpool Hin Hwp
        imod Hgo with ⟨%a_out, Hpool', Hout, Hψ⟩
        imodintro; iexists a_out
        iframe Hpool' Hpost' Hout Hψ))
    iframe Hmr Hspec
  buildPipe hρ hni cl hback := by
    let env_call := registerCallBacks ctx info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out backs env_mint
      (some argVals) (some v_ret)
    have hio_eq : env_call.innerOrigin = env_mint.innerOrigin :=
      registerCallBacksAux_innerOrigin_eq ctx info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out (some argVals) (some v_ret)
        info.outlivesDagOrder backs env_mint
    let id_main := (lookupDagAbsId? matchAbs.mainPairs ρ).getD 0
    let id_pipe := (lookupDagAbsId? matchAbs.pipePairs ρ).getD 0
    let pipeParents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
      (lookupDagAbsId? matchAbs.mainPairs)
    let A_p : RegionAbs :=
      { id := id_pipe, regions := [ρ], parents := pipeParents, entries := matchAbs.pipeEntries ρ, canEnd := true }
    have hni_mem : ρ ∈ info.sig.nestedInnerRegions := List.contains_iff_mem.mp hni
    have hAp_mem : A_p ∈ buildDagAbsList info matchAbs.mainPairs matchAbs.pipePairs
        matchAbs.pipeEntries matchAbs.mainEntries true := by
      rw [← buildDagAbsListAux_eq_buildDagAbsList]
      unfold buildDagAbsListAux
      refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
      simp [A_p, id_pipe, pipeParents, hni_mem]
    have hfresh_p : Ω_args.AbsIdFresh id_pipe := matchAbs.habs_fresh A_p hAp_mem
    let newEdges := callNewEdges ctx info matchAbs.mainPairs matchAbs.pipePairs wirePreds
    have hex_in : edgesExtraIn (edges ++ newEdges) id_pipe = edgesExtraIn newEdges id_pipe :=
      edgesExtraIn_append_right_of_fresh hwf_edges hfresh_p
    have hex_out : edgesExtraOut (edges ++ newEdges) id_pipe = edgesExtraOut newEdges id_pipe :=
      edgesExtraOut_append_right_of_fresh hwf_edges hfresh_p
    obtain ⟨hlen, hlen_out, hsub_out, hedge_out, hin_pack, hout_unpack⟩ :=
      (bridges ρ).pipe_bridge hρ hni
    let inKeys := callPipeInSlotKeys info matchAbs.mainPairs matchAbs.P_in env_mint.innerOrigin (some argVals) (some v_ret) ρ id_pipe
    let outKeys := callPipeOutSlotKeys info env_mint.innerOrigin (some v_ret) ρ id_pipe id_main
    have hback' : env_call.backs A_p.id =
        makeCallBack ctx inKeys outKeys (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) cl := by
      dsimp only [A_p, inKeys, outKeys]; rw [← hio_eq]; exact hback
    iintro Hpr Hspec
    iapply (OwnAbsDagEntry_of_makeCallBack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes (U := U)
      ectx' env_call (edges ++ newEdges) A_p (F_abs' id_pipe) inKeys outKeys
      (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) cl
      (fun a_in =>
        iprop(OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ
            (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ false info.sig.inputs
              (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor).1
            (binds.nestedProjMutBinds ρ)
            ((unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).take
              (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length)
            (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
          ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).drop
              (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length,
            wirePreds.pipeInWire ρ k p.1 p.2)))
      (fun a_out =>
        iprop(OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ 0
            (info.sig.output.nestedMutOrigInnerTysAt ρ) (retCur.nestedProjMutBinds ρ)
            ((unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).take
              (info.sig.output.nestedMutInnerSlotsAt ρ).length)
            (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
          ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).drop
              (info.sig.output.nestedMutInnerSlotsAt ρ).length,
            wirePreds.pipeOutWire ρ k p.1 p.2)))
      iprop((bridges ρ).pipeRes ∗ PipeBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl)
      (bridges ρ).pipeRes hlen hlen_out hsub_out hedge_out hback'
      (fun m_in => by
        rw [hex_in]; exact hin_pack m_in)
      (fun a_out m_out => by
        rw [hex_out]
        iintro %hw Hpost' Hpool ⟨Hn, Hw⟩
        iapply (hout_unpack a_out m_out) $$ [] Hpost' Hpool Hn Hw
        ipureintro; exact hw)
      (fun TermPost' a_in Ψ_cl => by
        unfold PipeBackClosureSpec
        iintro ⟨Hpost', Hspec'⟩ Hpool ⟨Hn, Hw⟩ Hwp
        ihave Hgo := Hspec' $$ %TermPost' %a_in %Ψ_cl Hpool Hn Hw Hwp
        imod Hgo with ⟨%a_out, Hpool', Hn', Hw', Hψ⟩
        imodintro; iexists a_out
        iframe Hpool' Hpost' Hn' Hw' Hψ))
    iframe Hpr Hspec

end ConcreteCallDagRegionPack

/-! ## Section 4: Silent Kernel Sanity Canaries (`private noncomputable example`) -/

section CallDagExecCoreCanaries

private noncomputable example := @regularDirectCall_of_not_noop_not_dynByVal
private noncomputable example := @regularDirectCall_of_resolved_non_dyn
private noncomputable example := @CallInPf
private noncomputable example := @astState_call_inPf
private noncomputable example := @checkPfNoCalls
private noncomputable example := @callInPf_false_of_checkPfNoCalls
private noncomputable example := @CallLoweringAbiAlign
private noncomputable example := @mkCallLoweringAbiAlign_of_pfNoCalls
private noncomputable example := @CrateCallSpecsAlign
private noncomputable example := @mkCallLoweringAbiAlign
private noncomputable example := @indirect_fnFromPtr_of_domValid
private noncomputable example := @indirect_lvalWP_of_const_fnPointer
private noncomputable example := @mkExecCallCore_regular_packed
private noncomputable example := @mkExecCallCore_indirect_unpacked
private noncomputable example := @mkExecCallCore_indirect_packed
private noncomputable example := @mkExecCallCore_4way
private noncomputable example := @registerCallBacks_callbacksInstalledOn
private noncomputable example := @registerCallBacks_backs_fresh_eq
private noncomputable example := @CallDagRegionSlotBridge
private noncomputable example := @mkCallDagRegionPack

end CallDagExecCoreCanaries

end Aeneas.IrisWP
