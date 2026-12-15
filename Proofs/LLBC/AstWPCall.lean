/-
  Structured LLBC AST Program Logic — Function Calls & Drops (`LLBC/AstWPCall.lean`).

  Section 4 of `AstWP`: builds on `AstWPCore`, `AstWPBasic`, and `AstWPControl` to provide
  zero-CFG-ID `LAstWP` rules for:
  - Section 4.0: Internal `Call` wrapper-block (`nextW`), `TermInst`, & local-place helpers.
  - Section 4.1: Structured `Call` rules:
      * `last_call_lfn_uninit`, `last_call_lfn_live` (polymorphic `lfn_spec`, general unpacked `dest`)
      * `last_call_lfn_local_uninit`, `last_call_lfn_local_live` (bare local `dest` with `hasNoSafePtrs`)
      * `last_call_lfn_packed_uninit`, `last_call_lfn_packed_live` (packed destination `retTmp` staging)
      * `last_call_live_uninit`, `last_call_live_live` (`live_fn_spec` stdlib/intrinsics)
      * `last_call_live_local_uninit`, `last_call_live_local_live` (bare local `live_fn_spec`)
      * `last_call_live_packed_uninit`, `last_call_live_packed_live` (packed destination `live_fn_spec`)
      * `last_call_dyn_byval_uninit`, `last_call_dyn_byval_live` (`dyn Trait` method calls)
      * `last_call_indirect_uninit`, `last_call_indirect_live` (indirect / `fn` pointer calls)
      * `last_call_noop_destruct` (elided / noop destructors)
  - Section 4.2: Structured `Drop` rules (supporting full `AstFunInst`, not just `StandardFunInst`):
      * `last_drop_conditional` (`.Conditional` via `.PlaceMention`)
      * `last_drop_precise_noop` (`AstBlockInst.dropNoop` via `.PlaceMention`)
      * `last_drop_precise_call`, `last_drop_precise_call_live` (`AstBlockInst.dropCall` raw-pointer
          `*mut T` drop glue + `mkDropCleanupBlock`)
      * `last_drop_precise` (unified rule handling both `dropNoop` and `dropCall`).
-/
import Proofs.LLBC.AstWPControl

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open LLBC.IrisExt

section AstCallDropWP

variable {T : Type} [Target T]
variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
variable [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
variable {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ## Section 4.0: Internal `Call` Wrapper, `TermInst`, & Local Helpers -/

theorem placeLowers_local_eq {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {p : MiniRust.LLBC.Place} {lid : Nat} {mp : PolyPlaceExpr}
    (hk : p.kind = .Local lid) (h : PlaceLowers krate ptrSize bundle p mp) :
    mp = .Local lid := by
  unfold PlaceLowers checkPlaceLowers checkPlaceLowersAux at h
  rw [hk] at h
  cases mp <;> simp at h
  subst h; rfl

theorem placeInst_local_eq {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {lid : Nat} {mp : PlaceExpr}
    (h : PlaceInst T bundle prog tbl env (.Local lid) mp) :
    mp = .Local ⟨mkName lid⟩ := by
  cases h; rfl

/-- Regular call-target guard satisfied by every non-`noopDestruct`, non-`callDynByVal` `FnPtr`. -/
def RegularDirectCall (ctx : AstFunCtx T GF pc sem) (fp : MiniRust.LLBC.FnPtr) : Prop :=
  ∀ callee rc,
    FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
    resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
    rc ≠ .noopDestruct ∧
    (∀ tid dt dc mid mt mc mtr da dad dsp data dnsa,
      rc = .dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa →
      ∀ cacheKey rawRecvTy trampFn,
        buildDynTrampolineSpec? T pc.bundle tid dt dc mid mt mc mtr da dad dsp data dnsa ≠
          .ok (cacheKey, some rawRecvTy, trampFn))

theorem regularDirectCall_of_funId (ctx : AstFunCtx T GF pc sem)
    {fid : MiniRust.LLBC.FunDeclId} {g : MiniRust.LLBC.GenericArgs} :
    RegularDirectCall ctx ⟨.Fun fid, g⟩ := by
  intro callee rc hfp hres
  have hcal : ∃ fref, callee = .Fun fref := by
    unfold FnPtrLowers checkFnPtrLowers at hfp
    cases callee with
    | Fun fr => exact ⟨fr, rfl⟩
    | _ => simp at hfp
  rcases hcal with ⟨fref, rfl⟩
  have hmono : ∃ key, rc = .mono key := by
    simp only [resolveCalleeFull?, Bind.bind, Except.bind, Pure.pure, Except.pure] at hres
    cases h1 : fref.typeArgs.mapM (resolvePoly? T pc.bundle ctx.κ.monoEnv · true) <;>
      simp [h1] at hres
    cases h2 : fref.constArgs.mapM (resolveConstInt? T pc.bundle ctx.κ.monoEnv) <;>
      simp [h2] at hres
    cases h3 : fref.traitRefs.mapM (resolveTraitRef? T pc.bundle ctx.κ.monoEnv) <;>
      simp [h3] at hres
    cases hres; exact ⟨_, rfl⟩
  rcases hmono with ⟨key, rfl⟩
  constructor
  · intro h; cases h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h

/-- `Thread.ExtendsLocals th0 th1` expresses that `th1` preserves every existing local
    binding of `th0`'s top stack frame (used inside `last_drop_precise_call` and packed
    `Call` rules after synthesizing the temporary return slot). -/
def Thread.ExtendsLocals (th0 th1 : Thread (BasicMem T)) : Prop :=
  ∃ callers fr0 fr1,
    th0.stack = callers ++ [fr0] ∧
    th1.stack = callers ++ [fr1] ∧
    fr1.func = fr0.func ∧
    (∀ l p, fr0.locals.get l = some p → fr1.locals.get l = some p)

theorem localPlace_of_ExtendsLocals {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
    {callers : SpecList (StackFrame (BasicMem T))} {fr₁ fr₂ : StackFrame (BasicMem T)}
    {up : SpecList (ThinPointer (BasicProvenance Unit))}
    (hext : Thread.ExtendsLocals
      { stack := callers ++ [fr₁], state := .Enabled, unwind_payloads := up }
      { stack := callers ++ [fr₂], state := .Enabled, unwind_payloads := up })
    (x : Nat) (id : AllocId) (ba : Address) (ty : Ty) (sz : Size) (al : Align) :
    localPlace T fr₁ x id ba ty sz al ⊢@{IProp GF} localPlace T fr₂ x id ba ty sz al := by
  rcases hext with ⟨c', f1, f2, h1, h2, hfn, hloc⟩
  have hf1 : fr₁ = f1 := by
    have := congrArg List.reverse h1
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  have hf2 : fr₂ = f2 := by
    have := congrArg List.reverse h2
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  subst hf1 hf2
  unfold localPlace
  iintro ⟨%⟨hfty, hget⟩, Hinfo⟩
  isplitr
  · ipureintro; exact ⟨by rw [hfn]; exact hfty, hloc _ _ hget⟩
  · iexact Hinfo

private theorem termInst_goto_eq_here {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {target : Nat} {mt : Terminator}
    (ht : TermInst T bundle prog tbl env (.Goto target) mt) :
    mt = .Goto { raw := mkName target } := by
  cases ht; rfl

private theorem checkConstOperandLowers_not_addrOf
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {c : MiniRust.LLBC.ConstExpr} {p : PolyPlaceExpr} {ptrTy : PolyTyId} {fuel : Nat}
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
      | some v => simp [checkConstOperandLowers, hc] at h
      | none =>
        simp only [checkConstOperandLowers, hc] at h
        split at h
        · cases fields <;> simp at h
        · split at h
          · cases fields <;> simp at h
          · simp at h
    | _ => simp [checkConstOperandLowers, hc] at h

private theorem checkOperandLowersAux_not_addrOf
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {op : MiniRust.LLBC.Operand} {p : PolyPlaceExpr} {ptrTy : PolyTyId} {fuel : Nat}
    (h : checkOperandLowersAux krate ptrSize bundle op (.AddrOf p ptrTy) fuel = true) : False := by
  cases fuel with
  | zero => simp [checkOperandLowersAux] at h
  | succ fuel' =>
    cases op with
    | Copy mp | Move mp =>
      simp only [checkOperandLowersAux] at h
      split at h
      · simp at h
      · cases mp.kind <;> simp at h
    | Const c =>
      simp only [checkOperandLowersAux] at h
      exact checkConstOperandLowers_not_addrOf h

private theorem callArgsLowers_not_byValue_addrOf
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {args : List MiniRust.LLBC.Operand} {p : PolyPlaceExpr} {ptrTy : PolyTyId}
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
        · exact checkOperandLowersAux_not_addrOf h
        · simp only [Bool.and_eq_true] at h
          exact checkOperandLowersAux_not_addrOf h.2
      | Copy mp =>
        exact checkOperandLowersAux_not_addrOf h
      | Const c =>
        exact checkOperandLowersAux_not_addrOf h

private theorem termInst_call_direct_inv {ctx : AstFunCtx T GF pc sem}
    {fp : MiniRust.LLBC.FnPtr} {callArgs : List MiniRust.LLBC.Operand}
    {callee : PolyCallee} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr} {nextW : Nat} {uwTgt? : Option Nat}
    {mTerm : Terminator}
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
    exact absurd hcargs callArgsLowers_not_byValue_addrOf
  | callDynByVal _ _ _ _ _ _ tid dt dc mid mt mc mtr da dad dsp data dnsa
      cacheKey _ rawRecvTy trampFn _ _ _ hres htramp _ _ _ _ =>
    exact absurd htramp ((hdir callee _ hfp hres).2 tid dt dc mid mt mc mtr da dad dsp data dnsa rfl cacheKey rawRecvTy trampFn)

private theorem termInst_callDynByVal_inv {ctx : AstFunCtx T GF pc sem}
    {fp : MiniRust.LLBC.FnPtr} {callArgs : List MiniRust.LLBC.Operand}
    {callee : PolyCallee} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr} {nextW : Nat} {uwTgt? : Option Nat}
    {mTerm : Terminator}
    (hfp : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee)
    (hcargs : CallArgsLowers ctx.krate ctx.ptrSize pc.bundle callArgs cargs)
    (hdyn : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      ∃ tid dt dc mid mt mc mtr da dad dsp data dnsa,
        rc = .dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa ∧
        ∀ cacheKey trampFn,
          buildDynTrampolineSpec? T pc.bundle tid dt dc mid mt mc mtr da dad dsp data dnsa ≠
            .ok (cacheKey, none, trampFn))
    (ht : TermInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.Call callee cc cargs callDest (some nextW) uwTgt?) mTerm) :
    ∃ (polyRecv : PolyPlaceExpr) (polyRest : List PolyArgumentExpr)
      (fnName : FnName) (tn : TraitName) (callee_fn : Function)
      (recvPlace : PlaceExpr) (restArgs : List ArgumentExpr) (mmDest : PlaceExpr),
      cargs = .InPlace polyRecv :: polyRest ∧
      pc.env.prog.functions.get fnName = some callee_fn ∧
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callDest mmDest ∧
      mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc
        (.ByValue (.AddrOf recvPlace (.Raw (.VTablePointer tn))) :: restArgs) mmDest
        (some ⟨mkName nextW⟩) (uwTgt?.map (fun b => ⟨mkName b⟩)) := by
  cases ht with
  | call _ _ _ _ _ _ fnName mArgs mRet hci _ _ =>
    cases hci with
    | mono key _ _ hres _ _ =>
      rcases hdyn callee (.mono key) hfp hres with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩
      cases hEq
    | dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa cacheKey fnName fn hres htr _ _ =>
      rcases hdyn callee _ hfp hres with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq, hno⟩
      cases hEq
      exact absurd htr (hno cacheKey fn)
    | builtinCopyClone isCloneFrom rSelf _ _ hres _ _ _ =>
      rcases hdyn callee (.builtinCopyClone isCloneFrom rSelf) hfp hres with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩
      cases hEq
    | staticGlobalGetter gid gTy _ _ _ hres _ _ _ _ =>
      rcases hdyn callee (.staticGlobalGetter gid gTy) hfp hres with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩
      cases hEq
    | staticInitAddr gid _ _ hres _ _ _ =>
      rcases hdyn callee (.staticInitAddr gid) hfp hres with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩
      cases hEq
  | callNoopDestruct _ _ _ _ _ _ _ hci _ =>
    cases hci with
    | noopDestruct hres =>
      rcases hdyn callee .noopDestruct hfp hres with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩
      cases hEq
  | callElidedDestructGoto _ _ _ _ _ _ hex =>
    rcases hex with ⟨p, ptrTy, _, hcargs_eq, _, _⟩
    rw [hcargs_eq] at hcargs
    exact absurd hcargs callArgsLowers_not_byValue_addrOf
  | callDynByVal _ _ _ _ _ _ tid dt dc mid mt mc mtr da dad dsp data dnsa
      cacheKey fnName rawRecvTy callee_fn recvPlace restArgs mmDest hres htramp _ hfn_prog hargs_ip hdest_inst =>
    obtain ⟨tn, htn⟩ := buildDynTrampolineSpec?_some_rawRecvTy pc.bundle
      tid dt dc mid mt mc mtr da dad dsp data dnsa cacheKey rawRecvTy callee_fn htramp
    subst htn
    have hcargs_ip : ∃ polyRecv polyRest, cargs = .InPlace polyRecv :: polyRest := by
      cases hargs_ip with
      | cons harg0 _ =>
        cases harg0 with
        | inPlace pr _ _ => exact ⟨pr, _, rfl⟩
    rcases hcargs_ip with ⟨polyRecv, polyRest, hcargs_eq⟩
    exact ⟨polyRecv, polyRest, fnName, tn, callee_fn, recvPlace, restArgs, mmDest,
      hcargs_eq, hfn_prog, hdest_inst, rfl⟩

private theorem termInst_callIndirect_inv {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnVal : PolyValueExpr} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr} {nextW : Nat} {uwTgt? : Option Nat}
    {mTerm : Terminator}
    (ht : TermInst T bundle prog tbl env (.CallIndirect fnVal cc cargs callDest (some nextW) uwTgt?) mTerm) :
    ∃ mFn mArgs mRet,
      ValueInst T bundle prog tbl env fnVal mFn ∧
      ListRel (ArgInst T bundle prog tbl env) cargs mArgs ∧
      PlaceInst T bundle prog tbl env callDest mRet ∧
      mTerm = .Call mFn cc mArgs mRet (some ⟨mkName nextW⟩) (uwTgt?.map (fun b => ⟨mkName b⟩)) := by
  cases ht with
  | callIndirect _ _ _ _ _ _ mFn mArgs mRet hfn hargs hret =>
    exact ⟨mFn, mArgs, mRet, hfn, hargs, hret, rfl⟩

private theorem lplace_local_raw_of_get
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get loc = some ty)
    (hget : frame.locals.get loc = some ptr) :
    (emp : IProp GF) ⊢@{IProp GF}
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid E F F self (.Local loc)
        (fun p mty => iprop(⌜p = { ptr := ptr.widen none, aligned := true } ∧ mty = ty⌝)) := by
  unfold LPlaceWP
  iintro _ Hframe Hpool
  ihave Hwp := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := E) self pc.env
    loc frame ty ptr hcur hfty hget
  iapply wpi_wand $$ [Hwp]
  · iapply Hwp; itrivial
  · iintro %res %hres; subst hres
    isplitr; · ipureintro; rfl
    iframe Hframe Hpool
    ipureintro; exact ⟨rfl, rfl⟩

/-- Step through the unpacked `Call` post-return wrapper block `nextW` (`[.Validate mDest false]`
    or skipped validate, followed by `.Goto nextOut`) into `(nextOut, 0)` with
    `Thread.SameRuntime th0 st'.th`. -/
private theorem astPos_step_call_wrapper_unpacked
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : MiniRust.LLBC.Statement} {rest tail : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextW nextOut : Nat) (mDest : PolyPlaceExpr) (P_pts : IProp GF)
    (hnw : lookupBlock? ctx.pf.blocks nextW =
      some { statements := [.Validate mDest false], terminator := .Goto nextOut, kind := pos.expectedKind })
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) true pos.inCleanup pos.canReturn pos.expectedKind
      pos.disabledBrks nextOut 0 pos.exits (rest ++ tail))
    {caller_th' : Thread (BasicMem T)}
    (hjmpW : th0.jumpToBlock ⟨mkName nextW⟩ = .ret caller_th') :
    let TailCont : IProp GF := iprop(
      ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    Rf -∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits -∗
    TailCont -∗
    P_pts -∗
    (P_pts -∗
      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
          ⌜Thread.SameRuntime th0 thV ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
            (.Validate mmDestV false)
            (fun th2 => iprop(⌜th2 = thV⌝ ∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st'))) ∧
        (∀ lid lty,
          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
            (!tyHasSafePtr lty) = true⌝ -∗
          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits caller_th' := by
  intro TailCont
  iintro HRf #HExits Hcont Hpts Hbranch
  obtain ⟨mbb_w, hmbb_w, hbi_w⟩ := astFunInst_lookupBlock? ctx.hinst hnw
  have hstd_w : BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      { statements := [.Validate mDest false], terminator := .Goto nextOut, kind := pos.expectedKind } mbb_w := by
    cases hbi_w with
    | standard _ hs => exact hs
    | dropNoop _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
    | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
  have hmterm_w : mbb_w.terminator = .Goto ⟨mkName nextOut⟩ := termInst_goto_eq_here hstd_w.term_ok
  have hjmpW_raw :
      ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
        Thread (BasicMem T)).jumpToBlock ⟨mkName nextW⟩ =
      .ret { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextW⟩],
             state := .Enabled, unwind_payloads := ci.up } :=
    Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextW⟩
  have hcaller_eq : caller_th' =
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextW⟩],
        state := .Enabled, unwind_payloads := ci.up } := by
    rw [pos.hth_eq] at hjmpW; rw [hjmpW] at hjmpW_raw; exact ITree.ret.inj hjmpW_raw
  let frW := pos.fr.jumpToBlock ⟨mkName nextW⟩
  have hblk_w : frW.func.blocks.get frW.next_block = some mbb_w := by
    dsimp only [frW, StackFrame.jumpToBlock]; rw [pos.hfr_func]; exact hmbb_w
  have hsameW : Thread.SameRuntime th0 caller_th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName nextW⟩ hjmpW
  obtain ⟨pbb_out, hpbb_out⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  have hbw := stmtListInst_elim_validate rfl hstd_w.stmts_ok
  rcases hbw with ⟨lid, lty, hloc_eq, hmfn_lid, hno_lid, hnil_inst⟩ |
    ⟨mmDestV, mRestV, hpiV, hmbb_s, hnil_inst⟩
  · have hmbb_nil : mbb_w.statements = [] := stmtListInst_elim_nil rfl hnil_inst
    have hlen_w : (frW.next_stmt == mbb_w.statements.len) = true := by
      simp [frW, StackFrame.jumpToBlock, hmbb_nil, SpecList.len]
    let th_out : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frW.jumpToBlock ⟨mkName nextOut⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmpOut : caller_th'.jumpToBlock ⟨mkName nextOut⟩ = .ret th_out := by
      rw [hcaller_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) frW .Enabled ci.up ⟨mkName nextOut⟩
    have hsameOut : Thread.SameRuntime caller_th' th_out := by
      rw [hcaller_eq] at hjmpOut ⊢
      exact Thread.SameRuntime_of_jumpToBlock (bb := ⟨mkName nextOut⟩) hjmpOut
    have hsame0 : Thread.SameRuntime th0 th_out := hsameW.trans hsameOut
    have hatW : AstThreadAtEntry ctx ci caller_th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName nextW⟩ hjmpW
    have hatOut : AstThreadAtEntry ctx ci th_out := AstThreadAtEntry.of_jumpToBlock hatW ⟨mkName nextOut⟩ hjmpOut
    have hcurOut : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (frW.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
    let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
      astPos_of_entry hatOut hcurOut hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
    let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
    rw [hcaller_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW ci.up mbb_w ⟨mkName nextOut⟩ hblk_w hlen_w hmterm_w)
    inext
    ihave Hskip_all := Hbranch $$ Hpts
    ihave Hskip := BI.and_elim_r $$ Hskip_all
    ihave Hwp_out := Hskip $$ %lid %lty [] %st_out []
    · ipureintro; exact ⟨hloc_eq, hmfn_lid, hno_lid⟩
    · ipureintro; exact hsame0
    iapply (last_wp_elim (st := st_out)
      (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
      (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
      Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_out HRf
    · imodintro; iexact HExits
    · iexact Hcont
  · have hmRest_nil : mRestV = [] := stmtListInst_elim_nil rfl hnil_inst
    subst hmRest_nil
    have hmbb_eq : mbb_w.statements = [.Validate mmDestV false] := hmbb_s
    have hne_w : (frW.next_stmt == mbb_w.statements.len) = false := by
      simp [frW, StackFrame.jumpToBlock, hmbb_eq, SpecList.len]
    have hstmt_w : mbb_w.statements.indexAtM frW.next_stmt = .ret (.Validate mmDestV false) := by
      simpa [frW, StackFrame.jumpToBlock, hmbb_eq] using
        specList_indexAtM_of_cons ([] : List Statement) (.Validate mmDestV false) []
    rw [hcaller_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW ci.up mbb_w (.Validate mmDestV false) hblk_w hne_w hstmt_w)
    inext
    ihave Hval_all := Hbranch $$ Hpts
    ihave Hval_fn := BI.and_elim_l $$ Hval_all
    ihave Hval_stmt := Hval_fn $$ %caller_th' %mmDestV []
    · ipureintro; exact ⟨hsameW, hpiV⟩
    rw [← hcaller_eq]
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf Hcont] Hval_stmt
    iintro %th1 ⟨%hth1, Hrest_wp⟩
    subst th1
    rw [hcaller_eq]
    let frW1 : StackFrame (BasicMem T) := { frW with next_stmt := frW.next_stmt + 1 }
    have hblk_w1 : frW1.func.blocks.get frW1.next_block = some mbb_w := by
      dsimp only [frW1]; exact hblk_w
    have hlen_w1 : (frW1.next_stmt == mbb_w.statements.len) = true := by
      simp [frW1, frW, StackFrame.jumpToBlock, hmbb_eq, SpecList.len]
    iexists (ci.callers ++ [ci.caller_fr]), frW
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW1 ci.up mbb_w ⟨mkName nextOut⟩ hblk_w1 hlen_w1 hmterm_w)
    inext
    let th_out : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frW1.jumpToBlock ⟨mkName nextOut⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmpOut : ({ stack := ci.callers ++ [ci.caller_fr] ++ [frW1], state := .Enabled, unwind_payloads := ci.up } :
        Thread (BasicMem T)).jumpToBlock ⟨mkName nextOut⟩ = .ret th_out :=
      Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) frW1 .Enabled ci.up ⟨mkName nextOut⟩
    have hsameW1 : Thread.SameRuntime th0
        { stack := ci.callers ++ [ci.caller_fr] ++ [frW1], state := .Enabled, unwind_payloads := ci.up } := by
      rw [pos.hth_eq]
      exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, frW1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsameOut : Thread.SameRuntime
        { stack := ci.callers ++ [ci.caller_fr] ++ [frW1], state := .Enabled, unwind_payloads := ci.up } th_out :=
      Thread.SameRuntime_of_jumpToBlock (bb := ⟨mkName nextOut⟩) hjmpOut
    have hsame0 : Thread.SameRuntime th0 th_out := hsameW1.trans hsameOut
    have hatW1 : AstThreadAtEntry ctx ci th_out := by
      refine ⟨frW1.jumpToBlock ⟨mkName nextOut⟩, rfl, pos.hfr_func, pos.hfr_pop, rfl,
        pos.hfr_extra, pos.hfr_sorted, pos.hlocals_pf⟩
    have hcurOut : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (frW1.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
    let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
      astPos_of_entry hatW1 hcurOut hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
    let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
    ihave Hwp_out := Hrest_wp $$ %st_out []
    · ipureintro; exact hsame0
    iapply (last_wp_elim (st := st_out)
      (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
      (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
      Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_out HRf
    · imodintro; iexact HExits
    · iexact Hcont

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem call_live_place_pts_extract_val_valid (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      live_place_pts T env p dq v ty ∗ val_valid T env v ty := by
  iintro Hlive
  icases live_place_pts_decode env p dq v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  · iexact Hv

private theorem bi_ite_true {GF : BundledGFunctors} (b : Bool) (P Q : IProp GF) (hb : b = true) :
    (if b then P else Q) ⊢@{IProp GF} P := by
  rw [hb]; exact .rfl

private theorem bi_ite_false {GF : BundledGFunctors} (b : Bool) (P Q : IProp GF) (hb : b = false) :
    (if b then P else Q) ⊢@{IProp GF} Q := by
  rw [hb]; exact .rfl

private theorem lval_load_local_of_get_live
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (v : MrValue) (D : IProp GF)
    (hcur : self.curFrame = .ret frame)
    (hfty : frame.func.locals.get loc = some ty)
    (hget : frame.locals.get loc = some ptr)
    (hwf : ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
    D -∗
    LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self (.Load (.Local loc))
      (fun mv mty => iprop(⌜mv = v ∧ mty = ty⌝ ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D)) := by
  unfold LValWP
  iintro Hpts HD Hframe Hpool
  ihave Hwp := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid self pc.env
    frame loc ty ptr (.own 1) v D hcur hfty hget hwf hDeref $$ [Hpts HD]
  · iframe Hpts HD
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, Hpts', HD'⟩
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hpts' HD'

private theorem astPos_step_call_packed_assign_sd
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : MiniRust.LLBC.Statement} {rest tail : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextW nextOut : Nat) (mDest : PolyPlaceExpr) (retTmp : Nat) (tmp_ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (ba : Address)
    (mbb_w : BasicBlock) (prefW : List Statement) (mmDestA : PlaceExpr)
    (frA : StackFrame (BasicMem T)) (isUninit : Bool)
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
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }})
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
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
      (fun ret_place ret_ty => iprop(
        ⌜ret_ty = tmp_ty⌝ ∗
        (if isUninit then live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty
         else ∃ v_old : MrValue, live_place_pts T pc.env ret_place (.own 1) v_old ret_ty) ∗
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
  icases call_live_place_pts_extract_val_valid pc.env { ptr := ptr1.widen none, aligned := true } (.own 1)
    ret_val tmp_ty $$ Hpts_tmp with ⟨Hpts_tmp, #Hv_ret⟩
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    frA ci.up mbb_w (.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))) hblkA hne_stmtA hstmtA)
  inext
  have Hstmt_wp :
      iprop(LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
              (fun ret_place ret_ty => iprop(
                ⌜ret_ty = tmp_ty⌝ ∗
                (if isUninit then live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty
                 else ∃ v_old : MrValue, live_place_pts T pc.env ret_place (.own 1) v_old ret_ty) ∗
                (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                  D -∗
                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
                    LAstWP ctx ci TermPost F rest post st'))) ∗
            live_place_pts T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) ret_val tmp_ty ∗
            D ∗
            val_valid T pc.env ret_val tmp_ty) ⊢@{IProp GF}
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA
        (.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩)))
        (fun th2 => iprop(⌜th2 = thA⌝ ∗
          live_place_pts T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) ret_val tmp_ty ∗
          (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) := by
    cases isUninit with
    | true =>
      iapply (lstmt_assign_uninit_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (F₁ := F) (F₂ := F) (F₃ := F) thA mmDestA (.Load (.Local ⟨mkName retTmp⟩)))
      iintro ⟨Hpl, Hpts1, HD1, #Hv_ret1⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
        $$ [Hpts1 HD1] Hpl
      iintro %ret_place %ret_ty ⟨%hrty, Huninit_d, Hafter_d⟩
      subst ret_ty
      ihave Huninit_d' := bi_ite_true true _ _ rfl $$ Huninit_d
      ihave Hval_load := lval_load_local_of_get_live ctx.κ ci.γt ci.γf TermPost ci.tid
        thA frA ⟨mkName retTmp⟩ tmp_ty ptr1 ret_val D hcurA hftyA hgetA hwf_tmp hDeref
        $$ Hpts1 HD1
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
        $$ [Huninit_d' Hafter_d] Hval_load
      iintro %mv %mty ⟨%⟨hmv, hmty⟩, Hpts2, HD2⟩
      subst hmv hmty
      isplitr; · ipureintro; exact ⟨rfl, ctx.hwide, hwf_tmp⟩
      isplitl [Huninit_d']; · iexact Huninit_d'
      isplitl []; · iexact Hv_ret1
      iintro Hpts_d
      isplitr; · ipureintro; rfl
      isplitl [Hpts2]; · iexact Hpts2
      iapply Hafter_d $$ Hpts_d HD2
    | false =>
      iapply (lstmt_assign_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (F₁ := F) (F₂ := F) (F₃ := F) thA mmDestA (.Load (.Local ⟨mkName retTmp⟩)))
      iintro ⟨Hpl, Hpts1, HD1, #Hv_ret1⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
        $$ [Hpts1 HD1] Hpl
      iintro %ret_place %ret_ty ⟨%hrty, Hlive_d, Hafter_d⟩
      subst ret_ty
      ihave Hlive_d_ex := bi_ite_false false _ _ rfl $$ Hlive_d
      icases Hlive_d_ex with ⟨%v_old, Hlive_d'⟩
      ihave Hval_load := lval_load_local_of_get_live ctx.κ ci.γt ci.γf TermPost ci.tid
        thA frA ⟨mkName retTmp⟩ tmp_ty ptr1 ret_val D hcurA hftyA hgetA hwf_tmp hDeref
        $$ Hpts1 HD1
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
        $$ [Hlive_d' Hafter_d] Hval_load
      iintro %mv %mty ⟨%⟨hmv, hmty⟩, Hpts2, HD2⟩
      subst hmv hmty
      iexists v_old
      isplitr; · ipureintro; exact ⟨rfl, ctx.hwide, hwf_tmp⟩
      isplitl [Hlive_d']; · iexact Hlive_d'
      isplitl []; · iexact Hv_ret1
      iintro Hpts_d
      isplitr; · ipureintro; rfl
      isplitl [Hpts2]; · iexact Hpts2
      iapply Hafter_d $$ Hpts_d HD2
  ihave Hassign_wp := Hstmt_wp $$ [Hdest Hpts_tmp HD]
  · iframe Hdest Hpts_tmp HD Hv_ret
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Hcont Htok] Hassign_wp
  iintro %th2 ⟨%hth2, Hpts_back, Hrest_wp⟩
  subst th2
  let frS : StackFrame (BasicMem T) := { frA with next_stmt := frA.next_stmt + 1 }
  let thS : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [frS], state := .Enabled, unwind_payloads := ci.up }
  have hblkS : frS.func.blocks.get frS.next_block = some mbb_w := by
    dsimp only [frS]; exact hblkA
  have hstmt_rw : frS.next_stmt =
      ((prefW ++ [Statement.Assign mmDestA (.Load (.Local ⟨mkName retTmp⟩))]).length : Int) := by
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
  have hsd := lstmt_storageDead_raw_live_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) thS (ci.callers ++ [ci.caller_fr]) frS ⟨mkName retTmp⟩ tmp_ty sz al ptr1 id ret_val
    rfl hsortedA hftyA hlay_tmp hgetA rfl
  ihave Hsd_wp := hsd $$ [Htok Hpts_back]
  · isplitl [Htok]; · iexact Htok
    iexact Hpts_back
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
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

/-- Step through the packed `Call` post-return wrapper block `nextW` (`[.Validate (.Local retTmp) false,
    .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp]`, `.Goto nextOut`) into `(nextOut, 0)`
    preserving `Thread.SameRuntime th0 st'.th`. -/
private theorem astPos_step_call_wrapper_packed
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : MiniRust.LLBC.Statement} {rest tail : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextW nextOut : Nat) (mDest : PolyPlaceExpr) (retTmp : Nat) (tmp_ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (ba : Address) (isUninit : Bool)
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
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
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
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
        (fun ret_place ret_ty => iprop(
          ⌜ret_ty = tmp_ty⌝ ∗
          (if isUninit then live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty
           else ∃ v_old : MrValue, live_place_pts T pc.env ret_place (.own 1) v_old ret_ty) ∗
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
  have hmterm_w : mbb_w.terminator = .Goto ⟨mkName nextOut⟩ := termInst_goto_eq_here hstd_w.term_ok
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
    rw [hjmpW] at hjmpW_raw; exact ITree.ret.inj hjmpW_raw
  have hfrW_func : frW.func = pos.fr.func := rfl
  have hfrW_bb : frW.next_block = ⟨mkName nextW⟩ := rfl
  have hfrW_stmt : frW.next_stmt = 0 := rfl
  have hsame_extW : Thread.ExtendsLocals th0 caller_th' := by
    rw [pos.hth_eq, hcaller_eq]
    exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, frW, rfl, rfl, rfl,
      fun l p hl => (hne1 l (fun h_eq => by subst h_eq; rw [hget_none] at hl; cases hl)).trans hl⟩
  have elimTail : ∀ {mTailW : List Statement},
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
        | load _ mP hpiP =>
          cases hpiP; rfl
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
    iapply (astPos_step_call_packed_assign_sd pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
      id ba mbb_w [] mmDestA frW isUninit ret_val D hget_none hmbb_w hmbb_eq hmterm_w hpiA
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
    have hstmtW : mbb_w.statements.indexAtM frW.next_stmt = .ret (Statement.Validate (.Local ⟨mkName retTmp⟩) false) := by
      rw [hfrW_stmt, hmbb_eq]
      exact specList_indexAtM_of_cons [] (Statement.Validate (.Local ⟨mkName retTmp⟩) false) _
    have hcurW : caller_th'.curFrame = .ret frW := by
      rw [hcaller_eq, Thread.curFrame_append_singleton]
    have hftyW : frW.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
      rw [hfrW_func, pos.hfr_func]; exact hfty_tmp
    rw [hcaller_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW ci.up mbb_w (.Validate (.Local ⟨mkName retTmp⟩) false) hblkW hneW hstmtW)
    inext
    rw [← hcaller_eq]
    iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F₁ := F) (F₂ := F) caller_th' (.Local ⟨mkName retTmp⟩) false _ _ BI.entails_refl)
    ihave HlocW := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid
      caller_th' frW ⟨mkName retTmp⟩ tmp_ty ptr1 hcurW hftyW hget1 $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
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
    iapply (astPos_step_call_packed_assign_sd pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
      id ba mbb_w [.Validate (.Local ⟨mkName retTmp⟩) false] mmDestA frA isUninit ret_val D
      hget_none hmbb_w hmbb_eq hmterm_w hpiA
      hfrW_func rfl rfl hfrW_bb (by simp [frA, hfrW_stmt]) hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp
      hDeref hrest) $$ HRf [] Hcont Htok Hpts_tmp' HD' Hdest
    · imodintro; iexact HExits

/-! ## Section 4.1: Structured `Call` Rules -/

/-- General unpacked `Call` rule with polymorphic `lfn_spec` and uninitialized destination.
    Handles both kept `.Validate mDest false` and `StmtListInst.skipNoSafePtrValidate`. -/
theorem last_call_lfn_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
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
                spec.Pre ci.γt evalArgs ∗
                (∀ ret_val : MrValue,
                  spec.Post ci.γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                      ⌜Thread.SameRuntime st.th thV ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                        (.Validate mmDestV false)
                        (fun th2 => iprop(⌜th2 = thV⌝ ∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st'))) ∧
                    (∀ lid lty,
                      ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨fnName, mArgs, mmDest, hci, hargs_inst, hdest_inst, hmterm_eq⟩ :=
    termInst_call_direct_inv hdir hfp hcargs hti
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom callee fnName hfp hci
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_call_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl callee cc cargs callDest
    nextW uwTgt? fnName cc mArgs mmDest pos.mbb.terminator callee_fn spec fnPtr
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hti hmterm_eq rfl hfn_prog hfn_ptr)
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpre := hstep $$ HP' %callee %cc %cargs %callDest %fnName %callee_fn %mArgs %mmDest []
    · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hci, hfn_prog, hargs_inst, hdest_inst⟩
    icases Hpre with ⟨#Hspec, Hpl'⟩
    isplitr [HRf' Hcont' Hpl']; · iexact Hspec
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%halm, Hun, Hargs⟩
    isplitr; · ipureintro; exact halm
    isplitl [Hun]; · iexact Hun
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hvals, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- General unpacked `Call` rule with polymorphic `lfn_spec` and initialized destination
    (deinitialized before call). -/
theorem last_call_lfn_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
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
                spec.Pre ci.γt evalArgs ∗
                (∀ ret_val : MrValue,
                  spec.Post ci.γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                      ⌜Thread.SameRuntime st.th thV ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                        (.Validate mmDestV false)
                        (fun th2 => iprop(⌜th2 = thV⌝ ∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st'))) ∧
                    (∀ lid lty,
                      ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨fnName, mArgs, mmDest, hci, hargs_inst, hdest_inst, hmterm_eq⟩ :=
    termInst_call_direct_inv hdir hfp hcargs hti
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom callee fnName hfp hci
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_call_live ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl callee cc cargs callDest
    nextW uwTgt? fnName cc mArgs mmDest pos.mbb.terminator callee_fn spec fnPtr
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hti hmterm_eq rfl hfn_prog hfn_ptr)
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpre := hstep $$ HP' %callee %cc %cargs %callDest %fnName %callee_fn %mArgs %mmDest []
    · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hci, hfn_prog, hargs_inst, hdest_inst⟩
    icases Hpre with ⟨#Hspec, Hpl'⟩
    isplitr [HRf' Hcont' Hpl']; · iexact Hspec
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hargs⟩
    iexists v_old
    isplitr; · ipureintro; exact halm
    isplitl [Hlive]; · iexact Hlive
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hvals, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- Ergonomic bare-local unpacked `Call` rule (`dest.kind = .Local lid`, `ret_ty.hasNoSafePtrs = true`)
    with uninitialized destination and `lfn_spec`: resolves `.Local lid` and post-call `.Validate`
    automatically with zero `validate ∧ skip` boilerplate. -/
theorem last_call_lfn_local_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    {lid : Nat} (hk_loc : dest.kind = .Local lid)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (ret_ty : Ty) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (hret_ty : ctx.mfn.locals.get ⟨mkName lid⟩ = some ret_ty)
    (hwf : ret_ty.Wf T pc.env.prog) (hno : ret_ty.hasNoSafePtrs = true)
    (hcur_loc : ∃ fr : StackFrame (BasicMem T), st.th.stack.getLast? = some fr ∧ fr.locals.get ⟨mkName lid⟩ = some ret_ptr)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
          (fun evalArgs => iprop(
            ⌜Function.Wf T callee_fn pc.env.prog ∧
              Function.localsValidSize T callee_fn = true ∧
              cc = callee_fn.calling_convention ∧
              callee_fn.locals.get callee_fn.ret = some ret_ty ∧
              checkAbiCompatibility ret_ty ret_ty = .ret true ∧
              callee_fn.args.length = evalArgs.length ∧
              (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                ∃ aty, callee_fn.locals.get loc = some aty ∧
                  checkAbiCompatibility cty aty = .ret true ∧
                  cty.Wf T pc.env.prog)⌝ ∗
            listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
            spec.Pre ci.γt evalArgs ∗
            (∀ ret_val : MrValue,
              spec.Post ci.γt ret_val -∗
              live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  refine (last_call_lfn_uninit hnot_packed fp hfunc_eq hdir hfn_dom spec P ?_)
  iintro HP %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest
    %⟨hfp, habi, hcargs, hpl, hci, hfn_prog, hargs_inst, hdest_inst⟩
  have hmDest_eq : mDest = .Local lid := placeLowers_local_eq hk_loc hpl
  subst hmDest_eq
  have hmmDest_eq : mmDest = .Local ⟨mkName lid⟩ := placeInst_local_eq hdest_inst
  subst hmmDest_eq
  ihave Huser := hstep $$ HP %callee %cc %cargs %fnName %callee_fn %mArgs []
  · ipureintro; exact ⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  icases Huser with ⟨#Hspec, Hun, Hargs⟩
  isplitr [Hun Hargs]; · iexact Hspec
  rcases st.exists_frame with ⟨fr_st, hth_st, hfunc_st, _⟩
  rcases hcur_loc with ⟨fr0, hlast0, hget0⟩
  have hfr_eq : fr0 = fr_st := by
    have hlast_st : st.th.stack.getLast? = some fr_st := by rw [hth_st]; simp
    rw [hlast0] at hlast_st; exact Option.some.inj hlast_st
  subst hfr_eq
  have hcur_st : st.th.curFrame = .ret fr0 := by
    rw [hth_st, Thread.curFrame_append_singleton]
  have hfty0 : fr0.func.locals.get ⟨mkName lid⟩ = some ret_ty := by rw [hfunc_st]; exact hret_ty
  ihave Hloc := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid st.th fr0
    ⟨mkName lid⟩ ret_ty ret_ptr hcur_st hfty0 hget0 $$ []
  · itrivial
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun Hargs] Hloc
  iintro %ret_place %ret_ty0 ⟨%hp_eq, %hty_eq⟩
  subst ret_place ret_ty0
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hun]; · iexact Hun
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [] Hargs
  iintro %evalArgs ⟨%hpure, Hvals, Hpre_c, Hcont⟩
  iexists ret_ty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitl [Hpre_c]; · iexact Hpre_c
  iintro %ret_val Hpost_c Hpts_c
  isplit
  · iintro %thV %mmDestV %⟨hsameV, hpiV⟩
    have hmmV : mmDestV = .Local ⟨mkName lid⟩ := placeInst_local_eq hpiV
    subst hmmV
    rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrestV⟩
    have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
    have hfr_s : fr_s = fr0 := by
      have h1 := hth_st; rw [hst_eq] at h1
      have h2 : (cV ++ [fr_s]).getLast? = ((ci.callers ++ [ci.caller_fr]) ++ [fr0]).getLast? :=
        congrArg List.getLast? (congrArg Thread.stack h1)
      simp at h2; exact h2
    subst hfr_s
    have hcurV : thV.curFrame = .ret frV := by
      rw [hthV_eq, Thread.curFrame_append_singleton]
    have hftyV : frV.func.locals.get ⟨mkName lid⟩ = some ret_ty := by rw [hrestV.1]; exact hfty0
    have hgetV : frV.locals.get ⟨mkName lid⟩ = some ret_ptr := by rw [hrestV.2.1]; exact hget0
    iapply (lstmt_validate_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F₁ := F) (F₂ := F) thV (.Local ⟨mkName lid⟩) false _ _ BI.entails_refl)
    ihave HlocV := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid thV frV
      ⟨mkName lid⟩ ret_ty ret_ptr hcurV hftyV hgetV $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hpts_c Hpost_c Hcont] HlocV
    iintro %pV %tyV ⟨%hpV, %htyV⟩
    subst pV tyV
    iexists ret_val
    isplitr; · ipureintro; exact ⟨hwf, ctx.hwide, hno, ⟨cV, frV, hstkV⟩⟩
    isplitl [Hpts_c]; · iexact Hpts_c
    iintro Hpts_back; isplitr; · ipureintro; rfl
    iapply Hcont $$ %ret_val Hpost_c Hpts_back
  · iintro %_ %_ _; iapply Hcont $$ %ret_val Hpost_c Hpts_c

/-- Ergonomic bare-local unpacked `Call` rule (`dest.kind = .Local lid`, `ret_ty.hasNoSafePtrs = true`)
    with initialized destination and `lfn_spec`. -/
theorem last_call_lfn_local_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    {lid : Nat} (hk_loc : dest.kind = .Local lid)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (ret_ty : Ty) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (hret_ty : ctx.mfn.locals.get ⟨mkName lid⟩ = some ret_ty)
    (hwf : ret_ty.Wf T pc.env.prog) (hno : ret_ty.hasNoSafePtrs = true)
    (hcur_loc : ∃ fr : StackFrame (BasicMem T), st.th.stack.getLast? = some fr ∧ fr.locals.get ⟨mkName lid⟩ = some ret_ptr)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        ∃ v_old : MrValue,
          lfn_spec pc TermPost callee_fn spec ∗
          live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) v_old ret_ty ∗
          LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
            (fun evalArgs => iprop(
              ⌜Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                cc = callee_fn.calling_convention ∧
                callee_fn.locals.get callee_fn.ret = some ret_ty ∧
                checkAbiCompatibility ret_ty ret_ty = .ret true ∧
                callee_fn.args.length = evalArgs.length ∧
                (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility cty aty = .ret true ∧
                    cty.Wf T pc.env.prog)⌝ ∗
              listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
              spec.Pre ci.γt evalArgs ∗
              (∀ ret_val : MrValue,
                spec.Post ci.γt ret_val -∗
                live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  refine (last_call_lfn_live hnot_packed fp hfunc_eq hdir hfn_dom spec P ?_)
  iintro HP %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest
    %⟨hfp, habi, hcargs, hpl, hci, hfn_prog, hargs_inst, hdest_inst⟩
  have hmDest_eq : mDest = .Local lid := placeLowers_local_eq hk_loc hpl
  subst hmDest_eq
  have hmmDest_eq : mmDest = .Local ⟨mkName lid⟩ := placeInst_local_eq hdest_inst
  subst hmmDest_eq
  ihave Huser := hstep $$ HP %callee %cc %cargs %fnName %callee_fn %mArgs []
  · ipureintro; exact ⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  icases Huser with ⟨%v_old, #Hspec, Hlive, Hargs⟩
  isplitr [Hlive Hargs]; · iexact Hspec
  rcases st.exists_frame with ⟨fr_st, hth_st, hfunc_st, _⟩
  rcases hcur_loc with ⟨fr0, hlast0, hget0⟩
  have hfr_eq : fr0 = fr_st := by
    have hlast_st : st.th.stack.getLast? = some fr_st := by rw [hth_st]; simp
    rw [hlast0] at hlast_st; exact Option.some.inj hlast_st
  subst hfr_eq
  have hcur_st : st.th.curFrame = .ret fr0 := by
    rw [hth_st, Thread.curFrame_append_singleton]
  have hfty0 : fr0.func.locals.get ⟨mkName lid⟩ = some ret_ty := by rw [hfunc_st]; exact hret_ty
  ihave Hloc := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid st.th fr0
    ⟨mkName lid⟩ ret_ty ret_ptr hcur_st hfty0 hget0 $$ []
  · itrivial
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hlive Hargs] Hloc
  iintro %ret_place %ret_ty0 ⟨%hp_eq, %hty_eq⟩
  subst ret_place ret_ty0
  iexists v_old
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hlive]; · iexact Hlive
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [] Hargs
  iintro %evalArgs ⟨%hpure, Hvals, Hpre_c, Hcont⟩
  iexists ret_ty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitl [Hpre_c]; · iexact Hpre_c
  iintro %ret_val Hpost_c Hpts_c
  isplit
  · iintro %thV %mmDestV %⟨hsameV, hpiV⟩
    have hmmV : mmDestV = .Local ⟨mkName lid⟩ := placeInst_local_eq hpiV
    subst hmmV
    rcases hsameV with ⟨cV, fr_s, frV, uV, hst_eq, hthV_eq, hrestV⟩
    have hstkV : thV.stack = cV ++ [frV] := by rw [hthV_eq]
    have hfr_s : fr_s = fr0 := by
      have h1 := hth_st; rw [hst_eq] at h1
      have h2 : (cV ++ [fr_s]).getLast? = ((ci.callers ++ [ci.caller_fr]) ++ [fr0]).getLast? :=
        congrArg List.getLast? (congrArg Thread.stack h1)
      simp at h2; exact h2
    subst hfr_s
    have hcurV : thV.curFrame = .ret frV := by
      rw [hthV_eq, Thread.curFrame_append_singleton]
    have hftyV : frV.func.locals.get ⟨mkName lid⟩ = some ret_ty := by rw [hrestV.1]; exact hfty0
    have hgetV : frV.locals.get ⟨mkName lid⟩ = some ret_ptr := by rw [hrestV.2.1]; exact hget0
    iapply (lstmt_validate_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F₁ := F) (F₂ := F) thV (.Local ⟨mkName lid⟩) false _ _ BI.entails_refl)
    ihave HlocV := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid thV frV
      ⟨mkName lid⟩ ret_ty ret_ptr hcurV hftyV hgetV $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hpts_c Hpost_c Hcont] HlocV
    iintro %pV %tyV ⟨%hpV, %htyV⟩
    subst pV tyV
    iexists ret_val
    isplitr; · ipureintro; exact ⟨hwf, ctx.hwide, hno, ⟨cV, frV, hstkV⟩⟩
    isplitl [Hpts_c]; · iexact Hpts_c
    iintro Hpts_back; isplitr; · ipureintro; rfl
    iapply Hcont $$ %ret_val Hpost_c Hpts_back
  · iintro %_ %_ _; iapply Hcont $$ %ret_val Hpost_c Hpts_c

/-- General unpacked `Call` rule consuming a stdlib/intrinsic `live_fn_spec` directly
    (uninitialized destination), automatically lifting via `live_fn_spec_to_lfn_spec`. -/
theorem last_call_live_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        live_fn_spec pc.env TermPost callee_fn Pre Post ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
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
                Pre evalArgs ∗
                (∀ ret_val : MrValue,
                  Post ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                      ⌜Thread.SameRuntime st.th thV ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                        (.Validate mmDestV false)
                        (fun th2 => iprop(⌜th2 = thV⌝ ∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st'))) ∧
                    (∀ lid lty,
                      ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_call_lfn_uninit hnot_packed fp hfunc_eq hdir hfn_dom spec P ?_
  iintro HP %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest %hp
  ihave H1 := hstep $$ HP %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest []
  · ipureintro; exact hp
  icases H1 with ⟨#Hlive, Hrest⟩
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- General unpacked `Call` rule consuming a stdlib/intrinsic `live_fn_spec` directly
    (initialized destination, deinitialized before call). -/
theorem last_call_live_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        live_fn_spec pc.env TermPost callee_fn Pre Post ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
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
                Pre evalArgs ∗
                (∀ ret_val : MrValue,
                  Post ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                      ⌜Thread.SameRuntime st.th thV ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                        (.Validate mmDestV false)
                        (fun th2 => iprop(⌜th2 = thV⌝ ∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st'))) ∧
                    (∀ lid lty,
                      ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_call_lfn_live hnot_packed fp hfunc_eq hdir hfn_dom spec P ?_
  iintro HP %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest %hp
  ihave H1 := hstep $$ HP %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest []
  · ipureintro; exact hp
  icases H1 with ⟨#Hlive, Hrest⟩
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- Ergonomic bare-local unpacked `Call` rule (`dest.kind = .Local lid`, `ret_ty.hasNoSafePtrs = true`)
    consuming a `live_fn_spec` directly (uninitialized destination). -/
theorem last_call_live_local_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    {lid : Nat} (hk_loc : dest.kind = .Local lid)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (ret_ty : Ty) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (hret_ty : ctx.mfn.locals.get ⟨mkName lid⟩ = some ret_ty)
    (hwf : ret_ty.Wf T pc.env.prog) (hno : ret_ty.hasNoSafePtrs = true)
    (hcur_loc : ∃ fr : StackFrame (BasicMem T), st.th.stack.getLast? = some fr ∧ fr.locals.get ⟨mkName lid⟩ = some ret_ptr)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        live_fn_spec pc.env TermPost callee_fn Pre Post ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
          (fun evalArgs => iprop(
            ⌜Function.Wf T callee_fn pc.env.prog ∧
              Function.localsValidSize T callee_fn = true ∧
              cc = callee_fn.calling_convention ∧
              callee_fn.locals.get callee_fn.ret = some ret_ty ∧
              checkAbiCompatibility ret_ty ret_ty = .ret true ∧
              callee_fn.args.length = evalArgs.length ∧
              (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                ∃ aty, callee_fn.locals.get loc = some aty ∧
                  checkAbiCompatibility cty aty = .ret true ∧
                  cty.Wf T pc.env.prog)⌝ ∗
            listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
            Pre evalArgs ∗
            (∀ ret_val : MrValue,
              Post ret_val -∗
              live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_call_lfn_local_uninit hk_loc hnot_packed ret_ty ret_ptr hret_ty hwf hno hcur_loc
    fp hfunc_eq hdir hfn_dom spec P ?_
  iintro HP %callee %cc %cargs %fnName %callee_fn %mArgs %hp
  ihave H1 := hstep $$ HP %callee %cc %cargs %fnName %callee_fn %mArgs []
  · ipureintro; exact hp
  icases H1 with ⟨#Hlive, Hrest⟩
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- Ergonomic bare-local unpacked `Call` rule (`dest.kind = .Local lid`, `ret_ty.hasNoSafePtrs = true`)
    consuming a `live_fn_spec` directly (initialized destination). -/
theorem last_call_live_local_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    {lid : Nat} (hk_loc : dest.kind = .Local lid)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (ret_ty : Ty) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (hret_ty : ctx.mfn.locals.get ⟨mkName lid⟩ = some ret_ty)
    (hwf : ret_ty.Wf T pc.env.prog) (hno : ret_ty.hasNoSafePtrs = true)
    (hcur_loc : ∃ fr : StackFrame (BasicMem T), st.th.stack.getLast? = some fr ∧ fr.locals.get ⟨mkName lid⟩ = some ret_ptr)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        ∃ v_old : MrValue,
          live_fn_spec pc.env TermPost callee_fn Pre Post ∗
          live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) v_old ret_ty ∗
          LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
            (fun evalArgs => iprop(
              ⌜Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                cc = callee_fn.calling_convention ∧
                callee_fn.locals.get callee_fn.ret = some ret_ty ∧
                checkAbiCompatibility ret_ty ret_ty = .ret true ∧
                callee_fn.args.length = evalArgs.length ∧
                (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility cty aty = .ret true ∧
                    cty.Wf T pc.env.prog)⌝ ∗
              listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
              Pre evalArgs ∗
              (∀ ret_val : MrValue,
                Post ret_val -∗
                live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_call_lfn_local_live hk_loc hnot_packed ret_ty ret_ptr hret_ty hwf hno hcur_loc
    fp hfunc_eq hdir hfn_dom spec P ?_
  iintro HP %callee %cc %cargs %fnName %callee_fn %mArgs %hp
  ihave H1 := hstep $$ HP %callee %cc %cargs %fnName %callee_fn %mArgs []
  · ipureintro; exact hp
  icases H1 with ⟨%v_old, #Hlive, Hrest⟩
  iexists v_old
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- Packed-destination `Call` rule (`isPackedDest = true`) via `lfn_spec` (uninitialized destination):
    stages a fresh temporary `retTmp` (`StorageLive retTmp`), runs the `Call` into `.Local retTmp`,
    executes the `nextW` wrapper (`.Validate (.Local retTmp) false` if needed,
    `.Assign mmDest (.Load (.Local retTmp))`, `.StorageDead retTmp`), and lands on `rest`
    preserving `Thread.SameRuntime st.th st'.th`. -/
theorem last_call_lfn_packed_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hpacked : (placePackedMinAlignAny? ctx.krate dest).isSome = true)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr) (retTmp : Nat) (tmp_ty : Ty)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some tmp_ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        ∃ (sz : Size) (al : Align),
          ⌜(∀ fr : StackFrame (BasicMem T),
              st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                        state := .Enabled, unwind_payloads := ci.up } →
              fr.locals.get ⟨mkName retTmp⟩ = none) ∧
            tmp_ty.layout? T = some (.Sized sz al) ∧
            tmp_ty.Wf T pc.env.prog⌝ ∗
          lfn_spec pc TermPost callee_fn spec ∗
          (∀ th1 : Thread (BasicMem T),
            ⌜Thread.ExtendsLocals st.th th1⌝ -∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F th1 mArgs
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
                spec.Pre ci.γt evalArgs ∗
                (∀ ret_val : MrValue,
                  spec.Post ci.γt ret_val -∗
                  (if tmp_ty.hasNoSafePtrs then
                    ∀ thA mmDestA,
                      ⌜Thread.ExtendsLocals st.th thA ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                        (fun ret_place ret_ty => iprop(
                          ⌜ret_ty = tmp_ty⌝ ∗
                          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                          (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st')))
                  else
                    ∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
                        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (∀ thA mmDestA,
                        ⌜Thread.ExtendsLocals st.th thA ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                          (fun ret_place ret_ty => iprop(
                            ⌜ret_ty = tmp_ty⌝ ∗
                            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                            (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                              D -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_t : isPackedDest = true := by rw [hpk, hpacked]
  obtain ⟨_, retTmp, ptyId, _, hnot_user, hret_pf, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = true ∧ ∃ retTmp ptyId, retTmp? = some retTmp ∧
        retTmp ∉ ctx.sb.locals.map (·.index) ∧ lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty ptyId ∧
        fullSs.drop pos.stmtIdx = [.StorageLive retTmp] ∧ callDest = .Local retTmp ∧
        nextStmts = [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp] := by
    rcases hdest_disj with ⟨hpk_f, _⟩ | h
    · rw [hpk_t] at hpk_f; cases hpk_f
    · exact h
  subst hcd_eq hns_eq
  obtain ⟨rty_tmp, _, hfty_tmp⟩ := astFunInst_lookupLocal? ctx.hinst hret_pf
  let tmp_ty := rty_tmp.ty
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs (.Local retTmp) (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs (.Local retTmp) (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  obtain ⟨hstd, hmTail, hmbb_eq0⟩ := astPos_standard_block pos hisDrop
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
    termInst_call_direct_inv hdir hfp hcargs hti
  have hmmRet_eq : mmRet = .Local ⟨mkName retTmp⟩ := placeInst_local_eq hret_inst
  subst hmmRet_eq
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom callee fnName hfp hci
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName retTmp⟩) hblk_fr hne hstmt_at)
  inext
  ihave Huser := hstep $$ HP %callee %cc %cargs %mDest %retTmp %tmp_ty %fnName %callee_fn %mArgs []
  · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hnot_user, hfty_tmp, hci, hfn_prog, hargs_inst⟩
  icases Huser with ⟨%sz, %al, %⟨hnone_fn, hlay_tmp, hwf_tmp⟩, #Hspec, Hcall⟩
  have hget_none : pos.fr.locals.get ⟨mkName retTmp⟩ = none := hnone_fn pos.fr hth_eq
  have hfty_fr : pos.fr.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
    rw [pos.hfr_func]; exact hfty_tmp
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName retTmp⟩ tmp_ty sz al
    (congrArg Thread.stack hth_eq) pos.hfr_sorted hfty_fr hlay_tmp hwf_tmp hget_none $$ []
  · itrivial
  rw [← hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Hcont Hcall] Hsl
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
    callee_fn spec fnPtr
    iprop(Rf ∗
      (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      stackSlotTok T id .Stack ba sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) tmp_ty ∗
      LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F th1_call mArgs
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
          spec.Pre ci.γt evalArgs ∗
          (∀ ret_val : MrValue,
            spec.Post ci.γt ret_val -∗
            (if tmp_ty.hasNoSafePtrs then
              ∀ thA mmDestA,
                ⌜Thread.ExtendsLocals st.th thA ∧
                  PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                  (fun ret_place ret_ty => iprop(
                    ⌜ret_ty = tmp_ty⌝ ∗
                    live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                    (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))
            else
              ∃ D : IProp GF,
                ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
                  langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                D ∗
                (∀ thA mmDestA,
                  ⌜Thread.ExtendsLocals st.th thA ∧
                    PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                  LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                    (fun ret_place ret_ty => iprop(
                      ⌜ret_ty = tmp_ty⌝ ∗
                      live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                      (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                        D -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost F rest post st')))))))) ∗
      □ lfn_spec pc TermPost callee_fn spec ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk1 hlen1 hmterm_eq hfn_prog hfn_ptr)
  · iintro ⟨HRf', Hcont', Htok', Huninit', Hargs', #Hspec', #HExits'⟩
    isplitl []; · iexact Hspec'
    ihave Hloc_ret := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid (E := ⊤) (F := F)
      th1_call fr1 ⟨mkName retTmp⟩ tmp_ty ptr1
      (by dsimp only [th1_call]; rw [Thread.curFrame_append_singleton]) hfty1 hget1' $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf' Hcont' Htok' Huninit' Hargs'] Hloc_ret
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrt_eq⟩
    subst ret_place ret_ty
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Huninit']; · iexact Huninit'
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
      $$ [HRf' Hcont' Htok'] Hargs'
    iintro %evalArgs ⟨%hpure, Hvals, Hpre_c, Hbranch⟩
    iexists tmp_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_ret
    ihave Hbr0 := Hbranch $$ %ret_val Hpost_c
    cases hno_p : tmp_ty.hasNoSafePtrs with
    | true =>
      ihave Hbr := bi_ite_true true _ _ rfl $$ Hbr0
      icases call_live_place_pts_extract_val_valid pc.env { ptr := ptr1.widen none, aligned := true }
        (.own 1) ret_val tmp_ty $$ Hpts_ret with ⟨Hpts_ret, #Hv_ret⟩
      have hDeref_no :
          iprop(val_valid T pc.env ret_val tmp_ty) ⊢
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env ret_val tmp_ty }} := by
        iintro #Hv'
        ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
          pc.env ret_val tmp_ty hno_p $$ Hv'
        iapply wpi_wand $$ Hdf
        iintro %u _; cases u; iexact Hv'
      iapply (astPos_step_call_wrapper_packed pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
        id ba true hget_none hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hnw hrest hjmpW
        ret_val (val_valid T pc.env ret_val tmp_ty) hDeref_no)
        $$ HRf' [] Hcont' Htok' Hpts_ret Hv_ret [Hbr]
      · imodintro; iexact HExits'
      · iintro %thA %mmDestA %hpA
        ihave Hpl := Hbr $$ %thA %mmDestA []
        · ipureintro; exact hpA
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
        iintro %rp %rt ⟨%hrt, Hun, Hfin⟩
        isplitr; · ipureintro; exact hrt
        isplitl [Hun]; · simp only [↓reduceIte]; iexact Hun
        iintro Hpts_fin _
        iapply Hfin $$ Hpts_fin
    | false =>
      ihave Hbr := bi_ite_false false _ _ rfl $$ Hbr0
      icases Hbr with ⟨%D, %hDeref, HD, Hpl_fn⟩
      iapply (astPos_step_call_wrapper_packed pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
        id ba true hget_none hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hnw hrest hjmpW
        ret_val D hDeref)
        $$ HRf' [] Hcont' Htok' Hpts_ret HD [Hpl_fn]
      · imodintro; iexact HExits'
      · iintro %thA %mmDestA %hpA
        ihave Hpl := Hpl_fn $$ %thA %mmDestA []
        · ipureintro; exact hpA
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
        iintro %rp %rt ⟨%hrt, Hun, Hfin⟩
        isplitr; · ipureintro; exact hrt
        isplitl [Hun]; · simp only [↓reduceIte]; iexact Hun
        iexact Hfin
  · inext
    iframe HRf Hcont Htok Huninit_tmp Hcall_th1
    isplitr
    · imodintro; iexact Hspec
    · imodintro; iexact HExits

/-- Packed-destination `Call` rule (`isPackedDest = true`) via `lfn_spec` (initialized destination):
    stages a fresh temporary `retTmp` (`StorageLive retTmp`), runs the `Call` into `.Local retTmp`,
    executes the `nextW` wrapper (`.Validate (.Local retTmp) false` if needed,
    `.Assign mmDest (.Load (.Local retTmp))`, `.StorageDead retTmp`), and lands on `rest`
    preserving `Thread.SameRuntime st.th st'.th`. -/
theorem last_call_lfn_packed_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hpacked : (placePackedMinAlignAny? ctx.krate dest).isSome = true)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr) (retTmp : Nat) (tmp_ty : Ty)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some tmp_ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        ∃ (sz : Size) (al : Align),
          ⌜(∀ fr : StackFrame (BasicMem T),
              st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                        state := .Enabled, unwind_payloads := ci.up } →
              fr.locals.get ⟨mkName retTmp⟩ = none) ∧
            tmp_ty.layout? T = some (.Sized sz al) ∧
            tmp_ty.Wf T pc.env.prog⌝ ∗
          lfn_spec pc TermPost callee_fn spec ∗
          (∀ th1 : Thread (BasicMem T),
            ⌜Thread.ExtendsLocals st.th th1⌝ -∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F th1 mArgs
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
                spec.Pre ci.γt evalArgs ∗
                (∀ ret_val : MrValue,
                  spec.Post ci.γt ret_val -∗
                  (if tmp_ty.hasNoSafePtrs then
                    ∀ thA mmDestA,
                      ⌜Thread.ExtendsLocals st.th thA ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
                          ⌜ret_ty = tmp_ty⌝ ∗
                          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
                          (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st')))
                  else
                    ∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
                        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (∀ thA mmDestA,
                        ⌜Thread.ExtendsLocals st.th thA ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
                            ⌜ret_ty = tmp_ty⌝ ∗
                            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
                            (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                              D -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_t : isPackedDest = true := by rw [hpk, hpacked]
  obtain ⟨_, retTmp, ptyId, _, hnot_user, hret_pf, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = true ∧ ∃ retTmp ptyId, retTmp? = some retTmp ∧
        retTmp ∉ ctx.sb.locals.map (·.index) ∧ lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty ptyId ∧
        fullSs.drop pos.stmtIdx = [.StorageLive retTmp] ∧ callDest = .Local retTmp ∧
        nextStmts = [.Validate (.Local retTmp) false, .Assign mDest (.Load (.Local retTmp)), .StorageDead retTmp] := by
    rcases hdest_disj with ⟨hpk_f, _⟩ | h
    · rw [hpk_t] at hpk_f; cases hpk_f
    · exact h
  subst hcd_eq hns_eq
  obtain ⟨rty_tmp, _, hfty_tmp⟩ := astFunInst_lookupLocal? ctx.hinst hret_pf
  let tmp_ty := rty_tmp.ty
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs (.Local retTmp) (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs (.Local retTmp) (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  obtain ⟨hstd, hmTail, hmbb_eq0⟩ := astPos_standard_block pos hisDrop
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
    termInst_call_direct_inv hdir hfp hcargs hti
  have hmmRet_eq : mmRet = .Local ⟨mkName retTmp⟩ := placeInst_local_eq hret_inst
  subst hmmRet_eq
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom callee fnName hfp hci
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive ⟨mkName retTmp⟩) hblk_fr hne hstmt_at)
  inext
  ihave Huser := hstep $$ HP %callee %cc %cargs %mDest %retTmp %tmp_ty %fnName %callee_fn %mArgs []
  · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hnot_user, hfty_tmp, hci, hfn_prog, hargs_inst⟩
  icases Huser with ⟨%sz, %al, %⟨hnone_fn, hlay_tmp, hwf_tmp⟩, #Hspec, Hcall⟩
  have hget_none : pos.fr.locals.get ⟨mkName retTmp⟩ = none := hnone_fn pos.fr hth_eq
  have hfty_fr : pos.fr.func.locals.get ⟨mkName retTmp⟩ = some tmp_ty := by
    rw [pos.hfr_func]; exact hfty_tmp
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) st.th (ci.callers ++ [ci.caller_fr]) pos.fr ⟨mkName retTmp⟩ tmp_ty sz al
    (congrArg Thread.stack hth_eq) pos.hfr_sorted hfty_fr hlay_tmp hwf_tmp hget_none $$ []
  · itrivial
  rw [← hth_eq]
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Hcont Hcall] Hsl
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
    callee_fn spec fnPtr
    iprop(Rf ∗
      (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      stackSlotTok T id .Stack ba sz al ∗
      live_place_pts_uninit T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) tmp_ty ∗
      LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F th1_call mArgs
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
          spec.Pre ci.γt evalArgs ∗
          (∀ ret_val : MrValue,
            spec.Post ci.γt ret_val -∗
            (if tmp_ty.hasNoSafePtrs then
              ∀ thA mmDestA,
                ⌜Thread.ExtendsLocals st.th thA ∧
                  PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                  (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
                    ⌜ret_ty = tmp_ty⌝ ∗
                    live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
                    (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                        LAstWP ctx ci TermPost F rest post st')))
            else
              ∃ D : IProp GF,
                ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
                  langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                D ∗
                (∀ thA mmDestA,
                  ⌜Thread.ExtendsLocals st.th thA ∧
                    PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                  LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                    (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
                      ⌜ret_ty = tmp_ty⌝ ∗
                      live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
                      (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                        D -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost F rest post st')))))))) ∗
      □ lfn_spec pc TermPost callee_fn spec ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk1 hlen1 hmterm_eq hfn_prog hfn_ptr)
  · iintro ⟨HRf', Hcont', Htok', Huninit', Hargs', #Hspec', #HExits'⟩
    isplitl []; · iexact Hspec'
    ihave Hloc_ret := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid (E := ⊤) (F := F)
      th1_call fr1 ⟨mkName retTmp⟩ tmp_ty ptr1
      (by dsimp only [th1_call]; rw [Thread.curFrame_append_singleton]) hfty1 hget1' $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf' Hcont' Htok' Huninit' Hargs'] Hloc_ret
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrt_eq⟩
    subst ret_place ret_ty
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Huninit']; · iexact Huninit'
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
      $$ [HRf' Hcont' Htok'] Hargs'
    iintro %evalArgs ⟨%hpure, Hvals, Hpre_c, Hbranch⟩
    iexists tmp_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_ret
    ihave Hbr0 := Hbranch $$ %ret_val Hpost_c
    cases hno_p : tmp_ty.hasNoSafePtrs with
    | true =>
      ihave Hbr := bi_ite_true true _ _ rfl $$ Hbr0
      icases call_live_place_pts_extract_val_valid pc.env { ptr := ptr1.widen none, aligned := true }
        (.own 1) ret_val tmp_ty $$ Hpts_ret with ⟨Hpts_ret, #Hv_ret⟩
      have hDeref_no :
          iprop(val_valid T pc.env ret_val tmp_ty) ⊢
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env ret_val tmp_ty }} := by
        iintro #Hv'
        ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
          pc.env ret_val tmp_ty hno_p $$ Hv'
        iapply wpi_wand $$ Hdf
        iintro %u _; cases u; iexact Hv'
      iapply (astPos_step_call_wrapper_packed pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
        id ba false hget_none hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hnw hrest hjmpW
        ret_val (val_valid T pc.env ret_val tmp_ty) hDeref_no)
        $$ HRf' [] Hcont' Htok' Hpts_ret Hv_ret [Hbr]
      · imodintro; iexact HExits'
      · iintro %thA %mmDestA %hpA
        ihave Hpl := Hbr $$ %thA %mmDestA []
        · ipureintro; exact hpA
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
        iintro %rp %rt ⟨%v_old, %hrt, Hlive_d, Hfin⟩
        isplitr; · ipureintro; exact hrt
        isplitl [Hlive_d]; · simp only [Bool.false_eq_true, ↓reduceIte]; iexists v_old; iexact Hlive_d
        iintro Hpts_fin _
        iapply Hfin $$ Hpts_fin
    | false =>
      ihave Hbr := bi_ite_false false _ _ rfl $$ Hbr0
      icases Hbr with ⟨%D, %hDeref, HD, Hpl_fn⟩
      iapply (astPos_step_call_wrapper_packed pos Rf outerExits nextW nextOut mDest retTmp tmp_ty sz al
        id ba false hget_none hsorted1 hget1 hne1 hfty_tmp hlay_tmp hwf_tmp hnw hrest hjmpW
        ret_val D hDeref)
        $$ HRf' [] Hcont' Htok' Hpts_ret HD [Hpl_fn]
      · imodintro; iexact HExits'
      · iintro %thA %mmDestA %hpA
        ihave Hpl := Hpl_fn $$ %thA %mmDestA []
        · ipureintro; exact hpA
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
        iintro %rp %rt ⟨%v_old, %hrt, Hlive_d, Hfin⟩
        isplitr; · ipureintro; exact hrt
        isplitl [Hlive_d]; · simp only [Bool.false_eq_true, ↓reduceIte]; iexists v_old; iexact Hlive_d
        iexact Hfin
  · inext
    iframe HRf Hcont Htok Huninit_tmp Hcall_th1
    isplitr
    · imodintro; iexact Hspec
    · imodintro; iexact HExits

/-- Packed-destination `Call` rule (`isPackedDest = true`) consuming `live_fn_spec` directly
    (uninitialized destination). -/
theorem last_call_live_packed_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hpacked : (placePackedMinAlignAny? ctx.krate dest).isSome = true)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr) (retTmp : Nat) (tmp_ty : Ty)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some tmp_ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        ∃ (sz : Size) (al : Align),
          ⌜(∀ fr : StackFrame (BasicMem T),
              st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                        state := .Enabled, unwind_payloads := ci.up } →
              fr.locals.get ⟨mkName retTmp⟩ = none) ∧
            tmp_ty.layout? T = some (.Sized sz al) ∧
            tmp_ty.Wf T pc.env.prog⌝ ∗
          live_fn_spec pc.env TermPost callee_fn Pre Post ∗
          (∀ th1 : Thread (BasicMem T),
            ⌜Thread.ExtendsLocals st.th th1⌝ -∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F th1 mArgs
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
                Pre evalArgs ∗
                (∀ ret_val : MrValue,
                  Post ret_val -∗
                  (if tmp_ty.hasNoSafePtrs then
                    ∀ thA mmDestA,
                      ⌜Thread.ExtendsLocals st.th thA ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                        (fun ret_place ret_ty => iprop(
                          ⌜ret_ty = tmp_ty⌝ ∗
                          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                          (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st')))
                  else
                    ∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
                        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (∀ thA mmDestA,
                        ⌜Thread.ExtendsLocals st.th thA ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                          (fun ret_place ret_ty => iprop(
                            ⌜ret_ty = tmp_ty⌝ ∗
                            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                            (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                              D -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_call_lfn_packed_uninit hpacked fp hfunc_eq hdir hfn_dom spec P ?_
  iintro HP %callee %cc %cargs %mDest %retTmp %tmp_ty %fnName %callee_fn %mArgs %hp
  ihave H1 := hstep $$ HP %callee %cc %cargs %mDest %retTmp %tmp_ty %fnName %callee_fn %mArgs []
  · ipureintro; exact hp
  icases H1 with ⟨%sz, %al, %hpure, #Hlive, Hrest⟩
  iexists sz, al
  isplitr; · ipureintro; exact hpure
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- Packed-destination `Call` rule (`isPackedDest = true`) consuming `live_fn_spec` directly
    (initialized destination). -/
theorem last_call_live_packed_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hpacked : (placePackedMinAlignAny? ctx.krate dest).isSome = true)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr) (retTmp : Nat) (tmp_ty : Ty)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some tmp_ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs⌝ -∗
        ∃ (sz : Size) (al : Align),
          ⌜(∀ fr : StackFrame (BasicMem T),
              st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                        state := .Enabled, unwind_payloads := ci.up } →
              fr.locals.get ⟨mkName retTmp⟩ = none) ∧
            tmp_ty.layout? T = some (.Sized sz al) ∧
            tmp_ty.Wf T pc.env.prog⌝ ∗
          live_fn_spec pc.env TermPost callee_fn Pre Post ∗
          (∀ th1 : Thread (BasicMem T),
            ⌜Thread.ExtendsLocals st.th th1⌝ -∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F th1 mArgs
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
                Pre evalArgs ∗
                (∀ ret_val : MrValue,
                  Post ret_val -∗
                  (if tmp_ty.hasNoSafePtrs then
                    ∀ thA mmDestA,
                      ⌜Thread.ExtendsLocals st.th thA ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
                          ⌜ret_ty = tmp_ty⌝ ∗
                          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
                          (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st')))
                  else
                    ∃ D : IProp GF,
                      ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty).run) @>
                        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                      D ∗
                      (∀ thA mmDestA,
                        ⌜Thread.ExtendsLocals st.th thA ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestA⌝ -∗
                        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thA mmDestA
                          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
                            ⌜ret_ty = tmp_ty⌝ ∗
                            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
                            (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                              D -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_call_lfn_packed_live hpacked fp hfunc_eq hdir hfn_dom spec P ?_
  iintro HP %callee %cc %cargs %mDest %retTmp %tmp_ty %fnName %callee_fn %mArgs %hp
  ihave H1 := hstep $$ HP %callee %cc %cargs %mDest %retTmp %tmp_ty %fnName %callee_fn %mArgs []
  · ipureintro; exact hp
  icases H1 with ⟨%sz, %al, %hpure, #Hlive, Hrest⟩
  iexists sz, al
  isplitr; · ipureintro; exact hpure
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- `dyn Trait` dynamic-dispatch `Call` rule (`TermInst.callDynByVal`, uninitialized destination). -/
theorem last_call_dyn_byval_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdyn : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      ∃ tid dt dc mid mt mc mtr da dad dsp data dnsa,
        rc = .dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa ∧
        ∀ cacheKey trampFn,
          buildDynTrampolineSpec? T pc.bundle tid dt dc mid mt mc mtr da dad dsp data dnsa ≠
            .ok (cacheKey, none, trampFn))
    (hfn_dom : ∀ fnName,
      (∃ f, pc.env.prog.functions.get fnName = some f) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (polyRecv : PolyPlaceExpr) (polyRest : List PolyArgumentExpr)
        (mDest : PolyPlaceExpr) (fnName : FnName) (callee_fn : Function)
        (recvPlace : PlaceExpr) (tn : TraitName) (mRest : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args (.InPlace polyRecv :: polyRest) ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th recvPlace
              (fun p _ => iprop(
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  validRawPtrMeta pc.env (.VTablePointer tn) p.ptr.metadata⌝ ∗
                LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mRest
                  (fun evalRest => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      cc = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = 1 + evalRest.length ∧
                      (∀ loc cval cty,
                        (loc, cval, cty) ∈ callee_fn.args.zip ((.Ptr p.ptr, .Ptr (.Raw (.VTablePointer tn))) :: evalRest) →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog) ∧
                      (.Ptr (.Raw (.VTablePointer tn)) : Ty).Wf T pc.env.prog⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalRest ∗
                    spec.Pre ci.γt ((.Ptr p.ptr, .Ptr (.Raw (.VTablePointer tn))) :: evalRest) ∗
                    (∀ ret_val : MrValue,
                      spec.Post ci.γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                            (.Validate mmDestV false)
                            (fun th2 => iprop(⌜th2 = thV⌝ ∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st'))) ∧
                        (∀ lid lty,
                          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨polyRecv, polyRest, fnName, tn, callee_fn, recvPlace, restArgs, mmDest,
      hcargs_eq, hfn_prog, hdest_inst, hmterm_eq⟩ :=
    termInst_callDynByVal_inv hfp hcargs hdyn hti
  subst hcargs_eq
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom fnName ⟨callee_fn, hfn_prog⟩
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_call_dyn_byval_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl callee cc polyRecv polyRest callDest
    nextW uwTgt? fnName cc recvPlace (.Raw (.VTablePointer tn)) restArgs mmDest pos.mbb.terminator
    callee_fn spec fnPtr
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hti hmterm_eq rfl hfn_prog hfn_ptr)
  · intro tn' htn'
    injection htn' with hraw_eq
    have htn_eq : tn' = tn := by cases hraw_eq; rfl
    subst tn'
    iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpre := hstep $$ HP' %callee %cc %polyRecv %polyRest %callDest %fnName %callee_fn %recvPlace %tn %restArgs %mmDest []
    · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hfn_prog, hdest_inst⟩
    icases Hpre with ⟨#Hspec, Hpl'⟩
    isplitr [HRf' Hcont' Hpl']; · iexact Hspec
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%halm, Hun, Hrecv⟩
    isplitr; · ipureintro; exact halm
    isplitl [Hun]; · iexact Hun
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hrecv
    iintro %p %ty_r ⟨%hinb_m, Hargs⟩
    isplitr; · ipureintro; exact hinb_m
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalRest ⟨%callee_ret_ty, %hpure, Hvals, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- `dyn Trait` dynamic-dispatch `Call` rule (`TermInst.callDynByVal`, initialized destination). -/
theorem last_call_dyn_byval_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdyn : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      ∃ tid dt dc mid mt mc mtr da dad dsp data dnsa,
        rc = .dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa ∧
        ∀ cacheKey trampFn,
          buildDynTrampolineSpec? T pc.bundle tid dt dc mid mt mc mtr da dad dsp data dnsa ≠
            .ok (cacheKey, none, trampFn))
    (hfn_dom : ∀ fnName,
      (∃ f, pc.env.prog.functions.get fnName = some f) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (polyRecv : PolyPlaceExpr) (polyRest : List PolyArgumentExpr)
        (mDest : PolyPlaceExpr) (fnName : FnName) (callee_fn : Function)
        (recvPlace : PlaceExpr) (tn : TraitName) (mRest : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args (.InPlace polyRecv :: polyRest) ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th recvPlace
              (fun p _ => iprop(
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  validRawPtrMeta pc.env (.VTablePointer tn) p.ptr.metadata⌝ ∗
                LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mRest
                  (fun evalRest => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      cc = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = 1 + evalRest.length ∧
                      (∀ loc cval cty,
                        (loc, cval, cty) ∈ callee_fn.args.zip ((.Ptr p.ptr, .Ptr (.Raw (.VTablePointer tn))) :: evalRest) →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog) ∧
                      (.Ptr (.Raw (.VTablePointer tn)) : Ty).Wf T pc.env.prog⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalRest ∗
                    spec.Pre ci.γt ((.Ptr p.ptr, .Ptr (.Raw (.VTablePointer tn))) :: evalRest) ∗
                    (∀ ret_val : MrValue,
                      spec.Post ci.γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                            (.Validate mmDestV false)
                            (fun th2 => iprop(⌜th2 = thV⌝ ∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st'))) ∧
                        (∀ lid lty,
                          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨polyRecv, polyRest, fnName, tn, callee_fn, recvPlace, restArgs, mmDest,
      hcargs_eq, hfn_prog, hdest_inst, hmterm_eq⟩ :=
    termInst_callDynByVal_inv hfp hcargs hdyn hti
  subst hcargs_eq
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom fnName ⟨callee_fn, hfn_prog⟩
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_call_dyn_byval_live ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl callee cc polyRecv polyRest callDest
    nextW uwTgt? fnName cc recvPlace (.Raw (.VTablePointer tn)) restArgs mmDest pos.mbb.terminator
    callee_fn spec fnPtr
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hti hmterm_eq rfl hfn_prog hfn_ptr)
  · intro tn' htn'
    injection htn' with hraw_eq
    have htn_eq : tn' = tn := by cases hraw_eq; rfl
    subst tn'
    iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpre := hstep $$ HP' %callee %cc %polyRecv %polyRest %callDest %fnName %callee_fn %recvPlace %tn %restArgs %mmDest []
    · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hfn_prog, hdest_inst⟩
    icases Hpre with ⟨#Hspec, Hpl'⟩
    isplitr [HRf' Hcont' Hpl']; · iexact Hspec
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hrecv⟩
    iexists v_old
    isplitr; · ipureintro; exact halm
    isplitl [Hlive]; · iexact Hlive
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hrecv
    iintro %p %ty_r ⟨%hinb_m, Hargs⟩
    isplitr; · ipureintro; exact hinb_m
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalRest ⟨%callee_ret_ty, %hpure, Hvals, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- Indirect `Call` rule (`call.func = .Move _ | .Const _`, uninitialized destination) via `lfn_spec`. -/
theorem last_call_indirect_uninit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (hind : (∃ p, call.func = .Move p) ∨ (∃ c, call.func = .Const c))
    (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜((∃ p mp, call.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ c, call.func = .Const c ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c) fnVal)) ∧
          checkCallIndirectAbi ctx.sb.argCount call.func cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mFn
              (fun callee_val _ => iprop(
                ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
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
                    lfn_spec pc TermPost callee_fn spec ∗
                    spec.Pre ci.γt evalArgs ∗
                    (∀ ret_val : MrValue,
                      spec.Post ci.γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                            (.Validate mmDestV false)
                            (fun th2 => iprop(⌜th2 = thV⌝ ∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st'))) ∧
                        (∀ lid lty,
                          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨fnVal, cc, cargs, hterm_eq, hfunc_cases, habi, hcargs⟩ :
      ∃ fnVal cc cargs,
        term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
        ((∃ p mp, call.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ c, call.func = .Const c ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c) fnVal)) ∧
        checkCallIndirectAbi ctx.sb.argCount call.func cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with ⟨_, _, _, _, _, hreg_eq, _⟩ | h
    · rcases hind with ⟨_, hm⟩ | ⟨_, hc⟩
      · rw [hreg_eq] at hm; cases hm
      · rw [hreg_eq] at hc; cases hc
    · exact h
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.CallIndirect fnVal cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨mFn, mArgs, mmDest, hfn_inst, hargs_inst, hdest_inst, hmterm_eq⟩ :=
    termInst_callIndirect_inv hti
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_call_indirect_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl fnVal cc cargs callDest
    nextW uwTgt? mFn mArgs mmDest pos.mbb.terminator callee_fn spec
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hti hmterm_eq rfl)
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpl' := hstep $$ HP' %fnVal %cc %cargs %callDest %mFn %mArgs %mmDest []
    · ipureintro; exact ⟨hfunc_cases, habi, hcargs, hpl, hfn_inst, hargs_inst, hdest_inst⟩
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%halm, Hun, Hfn⟩
    isplitr; · ipureintro; exact halm
    isplitl [Hun]; · iexact Hun
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hfn
    iintro %callee_val %_ ⟨%hfrom, Hargs⟩
    isplitr; · ipureintro; exact hfrom
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hvals, #Hspec_c, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitr [Hpre_c Hbranch HRf' Hcont']; · iexact Hspec_c
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- Indirect `Call` rule (`call.func = .Move _ | .Const _`, initialized destination) via `lfn_spec`. -/
theorem last_call_indirect_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (hind : (∃ p, call.func = .Move p) ∨ (∃ c, call.func = .Const c))
    (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜((∃ p mp, call.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ c, call.func = .Const c ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c) fnVal)) ∧
          checkCallIndirectAbi ctx.sb.argCount call.func cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mFn
              (fun callee_val _ => iprop(
                ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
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
                    lfn_spec pc TermPost callee_fn spec ∗
                    spec.Pre ci.γt evalArgs ∗
                    (∀ ret_val : MrValue,
                      spec.Post ci.γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                            (.Validate mmDestV false)
                            (fun th2 => iprop(⌜th2 = thV⌝ ∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost F rest post st'))) ∧
                        (∀ lid lty,
                          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨fnVal, cc, cargs, hterm_eq, hfunc_cases, habi, hcargs⟩ :
      ∃ fnVal cc cargs,
        term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
        ((∃ p mp, call.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ c, call.func = .Const c ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c) fnVal)) ∧
        checkCallIndirectAbi ctx.sb.argCount call.func cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with ⟨_, _, _, _, _, hreg_eq, _⟩ | h
    · rcases hind with ⟨_, hm⟩ | ⟨_, hc⟩
      · rw [hreg_eq] at hm; cases hm
      · rw [hreg_eq] at hc; cases hc
    · exact h
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.CallIndirect fnVal cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨mFn, mArgs, mmDest, hfn_inst, hargs_inst, hdest_inst, hmterm_eq⟩ :=
    termInst_callIndirect_inv hti
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_call_indirect_live ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl fnVal cc cargs callDest
    nextW uwTgt? mFn mArgs mmDest pos.mbb.terminator callee_fn spec
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hti hmterm_eq rfl)
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpl' := hstep $$ HP' %fnVal %cc %cargs %callDest %mFn %mArgs %mmDest []
    · ipureintro; exact ⟨hfunc_cases, habi, hcargs, hpl, hfn_inst, hargs_inst, hdest_inst⟩
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hfn⟩
    iexists v_old
    isplitr; · ipureintro; exact halm
    isplitl [Hlive]; · iexact Hlive
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hfn
    iintro %callee_val %_ ⟨%hfrom, Hargs⟩
    isplitr; · ipureintro; exact hfrom
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hvals, #Hspec_c, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hvals]; · iexact Hvals
    isplitr [Hpre_c Hbranch HRf' Hcont']; · iexact Hspec_c
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- No-op / elided destructor `Call` rule (`TermInst.callNoopDestruct` or
    `TermInst.callElidedDestructGoto`): steps directly to `rest` (via `nextW` wrapper). -/
theorem last_call_noop_destruct {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hnoop : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      match rc with
      | .noopDestruct => True
      | _ => False)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mDest : PolyPlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest⌝ -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
              (.Validate mmDestV false)
              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st'))) ∧
          (∀ lid lty,
            ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st'))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm_goto : pos.mbb.terminator = .Goto ⟨mkName nextW⟩ := by
    revert hti
    generalize pos.mbb.terminator = mTerm
    intro hti
    cases hti with
    | callNoopDestruct _ _ _ _ _ _ _ _ hm => exact hm
    | callElidedDestructGoto => rfl
    | call _ _ _ _ _ _ _ _ _ hci _ _ =>
      cases hci with
      | mono _ _ _ hres _ _ => exact absurd (hnoop callee _ hfp hres) False.elim
      | dynDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres _ _ _ =>
        exact absurd (hnoop callee _ hfp hres) False.elim
      | builtinCopyClone _ _ _ _ hres _ _ _ =>
        exact absurd (hnoop callee _ hfp hres) False.elim
      | staticGlobalGetter _ _ _ _ _ hres _ _ _ _ =>
        exact absurd (hnoop callee _ hfp hres) False.elim
      | staticInitAddr _ _ _ hres _ _ _ =>
        exact absurd (hnoop callee _ hfp hres) False.elim
    | callDynByVal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres _ _ _ _ _ =>
      exact absurd (hnoop callee _ hfp hres) False.elim
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    pos.fr ci.up pos.mbb ⟨mkName nextW⟩ hblk hlen hmterm_goto)
  inext
  let caller_th' : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextW⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmpW : st.th.jumpToBlock ⟨mkName nextW⟩ = .ret caller_th' := by
    rw [hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextW⟩
  ihave Hbranch := hstep $$ HP %callDest []
  · ipureintro; exact hpl
  iapply (astPos_step_call_wrapper_unpacked pos Rf outerExits nextW nextOut callDest emp hnw hrest hjmpW)
    $$ HRf [] Hcont [] [Hbranch]
  · imodintro; iexact HExits
  · itrivial
  · iintro _; iexact Hbranch

/-! ## Section 4.2: Structured `Drop` Rules (`AstBlockInst.dropNoop` & `AstBlockInst.dropCall`) -/

/-- Structured `.Conditional` `Drop` rule (lowers to `.PlaceMention`). -/
theorem last_drop_conditional {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Conditional onUnwind :: rest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Conditional onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_dropConditional_inv pos.hlower with
    ⟨nextOut, fullSs, mPlace, _, hpl, hpbb2, _, hdrop, hrest⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto nextOut) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  obtain ⟨hstd, htail_nil, _⟩ := astPos_standard_block pos hisDrop
  have hsuff : pos.pbb.statements.drop pos.stmtIdx = [.PlaceMention mPlace] := by
    rw [hpbb_eq]; exact hdrop
  obtain ⟨mStmt, mRest, hmsuff, hinst, hrest_inst⟩ :=
    stmtListInst_elim_cons hsuff (fun lid h => by cases h) pos.hsuff_inst
  have hmbb_eq : pos.mbb.statements = pos.mPref ++ mStmt :: (mRest ++ pos.mTail) := by
    rw [pos.hprefix_eq, pos.hsplit, hmsuff]; simp [List.append_assoc]
  have hbb_fr : pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb := by
    rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  have hne : (pos.fr.next_stmt == pos.mbb.statements.len) = false := by
    rw [pos.hfr_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  have hstmt_at : pos.mbb.statements.indexAtM pos.fr.next_stmt = .ret mStmt := by
    rw [pos.hfr_stmt, hmbb_eq]; exact specList_indexAtM_of_cons pos.mPref mStmt _
  cases hinst with
  | placeMention _ mmPlace hpi =>
    have hth_eq := pos.hth_eq
    conv => rhs; rw [hth_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
      (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.PlaceMention mmPlace) hbb_fr hne hstmt_at)
    inext
    ihave Hpl := hstep $$ HP %mPlace %mmPlace []
    · ipureintro; exact ⟨hpl, hpi⟩
    rw [← hth_eq]
    iapply (lstmt_placeMention ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F₁ := F) (F₂ := F) st.th mmPlace _ _ BI.entails_refl)
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf Hcont] Hpl
    iintro %_ %_ Hrest_wp
    let fr1 : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
    let th1 : Thread (BasicMem T) :=
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
    have hdrop1 : pos.pbb.statements.drop (pos.stmtIdx + 1) = [] := by
      rw [hpbb_eq]; simp [List.drop_add_one_eq_tail_drop, hdrop]
    have hmRest_nil : mRest = [] := stmtListInst_elim_nil rfl hrest_inst
    subst hmRest_nil
    have hmbb_end : (fr1.next_stmt == pos.mbb.statements.len) = true := by
      rw [hmbb_eq, htail_nil]; dsimp only [fr1]; simp [SpecList.len, pos.hfr_stmt]
    have hblk1 : fr1.func.blocks.get fr1.next_block = some pos.mbb := by
      dsimp only [fr1]; rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName nextOut⟩ := by
      have ht_ok := hstd.term_ok
      rw [hpbb_eq] at ht_ok
      exact termInst_goto_eq_here ht_ok
    conv => rhs; rw [hth_eq]
    iexists (ci.callers ++ [ci.caller_fr]), pos.fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      fr1 ci.up pos.mbb ⟨mkName nextOut⟩ hblk1 hmbb_end hmterm)
    inext
    let th_out : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [fr1.jumpToBlock ⟨mkName nextOut⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmpOut : th1.jumpToBlock ⟨mkName nextOut⟩ = .ret th_out :=
      Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) fr1 .Enabled ci.up ⟨mkName nextOut⟩
    have hsame1 : Thread.SameRuntime st.th th1 := by
      rw [hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsameOut : Thread.SameRuntime th1 th_out := Thread.SameRuntime_of_jumpToBlock (bb := ⟨mkName nextOut⟩) hjmpOut
    have hsame_fin : Thread.SameRuntime st.th th_out := hsame1.trans hsameOut
    have hat_out : AstThreadAtEntry ctx ci th_out := by
      refine ⟨fr1.jumpToBlock ⟨mkName nextOut⟩, rfl, pos.hfr_func, pos.hfr_pop, rfl,
        pos.hfr_extra, pos.hfr_sorted, pos.hlocals_pf⟩
    have hcur_out : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (fr1.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
    obtain ⟨_, hpbb_out⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
    let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
      astPos_of_entry hat_out hcur_out hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
    let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
    ihave Hwp := Hrest_wp $$ %st_out []
    · ipureintro; exact hsame_fin
    iapply (last_wp_elim (st := st_out)
      (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
      (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
      Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf
    · imodintro; iexact HExits
    · iexact Hcont

private theorem astPos_drop_precise_noop_step {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : MiniRust.LLBC.Statement} {rest tail : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} {pos : AstPos T ctx ci th0 (s0 :: rest ++ tail)}
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextOut : Nat) (uwOpt : Option Nat) (fullSs : List PolyStatement)
    (mPlace : PolyPlaceExpr) (pt : PolyTyId) (callee : PolyCallee)
    (packAlign? : Option Nat) (packedSub? : Option (PolyPlaceExpr × Nat × Nat))
    (mmPlace : PlaceExpr)
    (hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? []) pos.expectedKind)
    (hdrop : fullSs.drop pos.stmtIdx = [])
    (_hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace)
    (hmTail : pos.mTail = .PlaceMention mmPlace :: ([] : List Nat).map (fun l => .StorageDead ⟨mkName l⟩))
    (hmterm : pos.mbb.terminator = .Goto ⟨mkName nextOut⟩)
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) true pos.inCleanup pos.canReturn pos.expectedKind
      pos.disabledBrks nextOut 0 pos.exits (rest ++ tail)) :
    let TailCont : IProp GF := iprop(
      ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    Rf -∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits -∗
    TailCont -∗
    ▷ LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th0 mmPlace
        (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
          LAstWP ctx ci TermPost F rest post st')) -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th0 := by
  intro TailCont
  iintro HRf #HExits Hcont Hpl
  have hmSuff_nil : pos.mSuff = [] := stmtListInst_elim_nil (by rw [hpbb_eq]; exact hdrop) pos.hsuff_inst
  have hmbb_eq : pos.mbb.statements = pos.mPref ++ [.PlaceMention mmPlace] := by
    rw [pos.hprefix_eq, pos.hsplit, hmSuff_nil, List.append_nil, hmTail]; rfl
  have hblk_fr : pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb := by
    rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  have hne : (pos.fr.next_stmt == pos.mbb.statements.len) = false := by
    rw [pos.hfr_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  have hstmt_at : pos.mbb.statements.indexAtM pos.fr.next_stmt = .ret (.PlaceMention mmPlace) := by
    rw [pos.hfr_stmt, hmbb_eq]
    exact specList_indexAtM_of_cons pos.mPref (.PlaceMention mmPlace) []
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.PlaceMention mmPlace) hblk_fr hne hstmt_at)
  inext
  rw [← hth_eq]
  iapply (lstmt_placeMention ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F₁ := F) (F₂ := F) th0 mmPlace _ _ BI.entails_refl)
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [HRf Hcont] Hpl
  iintro %_ %_ Hrest_wp
  let fr1 : StackFrame (BasicMem T) := { pos.fr with next_stmt := pos.fr.next_stmt + 1 }
  let th1 : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
  have hblk1 : fr1.func.blocks.get fr1.next_block = some pos.mbb := by
    dsimp only [fr1]; exact hblk_fr
  have hlen1 : (fr1.next_stmt == pos.mbb.statements.len) = true := by
    rw [hmbb_eq]; dsimp only [fr1, SpecList.len]; rw [pos.hfr_stmt]; simp
  conv => rhs; rw [hth_eq]
  iexists (ci.callers ++ [ci.caller_fr]), pos.fr
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
    fr1 ci.up pos.mbb ⟨mkName nextOut⟩ hblk1 hlen1 hmterm)
  inext
  let th_out : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [fr1.jumpToBlock ⟨mkName nextOut⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmpOut : th1.jumpToBlock ⟨mkName nextOut⟩ = .ret th_out :=
    Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) fr1 .Enabled ci.up ⟨mkName nextOut⟩
  have hsame1 : Thread.SameRuntime th0 th1 := by
    rw [hth_eq]; exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsameOut : Thread.SameRuntime th1 th_out := Thread.SameRuntime_of_jumpToBlock (bb := ⟨mkName nextOut⟩) hjmpOut
  have hsame_fin : Thread.SameRuntime th0 th_out := hsame1.trans hsameOut
  have hat_out : AstThreadAtEntry ctx ci th_out := by
    refine ⟨fr1.jumpToBlock ⟨mkName nextOut⟩, rfl, pos.hfr_func, pos.hfr_pop, rfl,
      pos.hfr_extra, pos.hfr_sorted, pos.hlocals_pf⟩
  have hcur_out : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
      (fr1.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
  obtain ⟨_, hpbb_out⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
    astPos_of_entry hat_out hcur_out hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
  let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
  ihave Hwp := Hrest_wp $$ %st_out []
  · ipureintro; exact hsame_fin
  iapply (last_wp_elim (st := st_out)
    (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
    (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
    Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf
  · imodintro; iexact HExits
  · iexact Hcont

/-- Structured `.Precise` `Drop` rule when `dropCalleeNeedsDropTotal? = .ok false`
    (`AstBlockInst.dropNoop`): steps `.PlaceMention` on the dropped place and `.Goto nextOut`. -/
theorem last_drop_precise_noop {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Precise onUnwind :: rest)}
    (hnoop : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee rc = .ok false)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (callee : PolyCallee) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Precise onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_dropPrecise_inv pos.hlower with
    ⟨nextOut, uwOpt, fullSs, mPlace, pt, callee, packAlign?, packedSub?,
      hpbb2, _, hdrop, hpl, _, hfn, hrest⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? []) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  cases hsplit : pos.hbi_split with
  | standard hno _ _ _ _ =>
    rw [hpbb_eq] at hno; simp [isPolyDropTerm] at hno
  | dropNoop _ _ _ _ _ _ _ _ mmPlace ht_eq _ hpi _ hmTail _ hmterm _ =>
    rw [hpbb_eq] at ht_eq
    injection ht_eq with hmp_eq hpt_eq hcal_eq hnx_eq _ hpa_eq hps_eq hpd_eq
    subst hmp_eq hpt_eq hcal_eq hnx_eq hpa_eq hps_eq hpd_eq
    iapply (astPos_drop_precise_noop_step Rf outerExits nextOut uwOpt fullSs
      mPlace pt callee packAlign? packedSub? mmPlace hpbb_eq hdrop hpi hmTail hmterm hrest)
      $$ HRf [] Hcont [HP]
    · imodintro; iexact HExits
    · inext
      ihave Hpl := hstep $$ HP %mPlace %callee %mmPlace []
      · ipureintro; exact ⟨hpl, hfn, hpi⟩
      iexact Hpl
  | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht_eq hneed _ _ _ _ _ _ _ _ _ _ _ =>
    rw [hpbb_eq] at ht_eq
    injection ht_eq with _ _ hcal_eq _ _ _ _ _
    subst hcal_eq
    rcases hneed with ⟨rc, hres, ht_t⟩
    have ht_f := hnoop callee rc hfn hres
    rw [ht_t] at ht_f
    cases ht_f

private theorem larglist_singleton_byValue_addrOf_raw
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) (argPlace : PlaceExpr) (mk : PointerMetaKind)
    (P : MrPlace → Ty → IProp GF) (Q : IProp GF) {Φ : SpecList (MrValue × Ty) → IProp GF} :
    (∀ p ty, P p ty ∗ Q -∗
      ⌜self.stack ≠ [] ∧ SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
        validRawPtrMeta pc.env mk p.ptr.metadata⌝ ∗
      LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self []
        (fun mvs => Φ ((.Ptr p.ptr, .Ptr (.Raw mk)) :: mvs))) -∗
    Q -∗
    LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self argPlace P -∗
    LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self
      [.ByValue (.AddrOf argPlace (.Raw mk))] Φ := by
  iintro Hstep HQ Hp
  have hval := lval_addrOf_raw κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) self argPlace mk
    (fun mv mty => LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self []
      (fun mvs => Φ ((mv, mty) :: mvs)))
    _ BI.entails_refl
  have harg := larg_byValue κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) self (.AddrOf argPlace (.Raw mk))
    (fun mv mty => LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self []
      (fun mvs => Φ ((mv, mty) :: mvs)))
  have hcons := LArgListWP_cons κ γt γf (threadWP pc.env TermPost) tid
    (F₁ := F) (F₂ := F) (F₃ := F) self (.ByValue (.AddrOf argPlace (.Raw mk))) [] Φ
    _ (BI.entails_trans hval harg)
  iapply hcons
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [HQ Hstep] Hp
  iintro %p %ty Hp'
  ihave Hfin := Hstep $$ %p %ty [Hp' HQ]
  · isplitl [Hp']; · iexact Hp'
    iexact HQ
  icases Hfin with ⟨%⟨hs, hi, hm⟩, Hrest⟩
  isplitr; · ipureintro; exact ⟨hs, hi, hm⟩
  iexact Hrest

private theorem astPos_drop_precise_call_step {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : MiniRust.LLBC.Statement} {rest tail : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextOut : Nat) (uwOpt : Option Nat) (fullSs : List PolyStatement)
    (mPlace : PolyPlaceExpr) (pt : PolyTyId) (callee : PolyCallee)
    (packAlign? : Option Nat) (packedSub? : Option (PolyPlaceExpr × Nat × Nat))
    (fnName : FnName) (argPlace : PlaceExpr) (mk : PointerMetaKind)
    (retLoc : LocalName) (afterBb : BbName) (uwBb? : Option BbName)
    (callee_fn : Function) (fnPtrVal : MrThinPtr) (spec : LFnSpec GF)
    (hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? []) pos.expectedKind)
    (hdrop : fullSs.drop pos.stmtIdx = [])
    (hmTail : pos.mTail = [.StorageLive retLoc])
    (hret_unit : ctx.mfn.locals.get retLoc = some MiniRust.Poly.unitTy)
    (hfresh_ret : ∀ lid pty, (lid, pty) ∈ ctx.pf.locals → (⟨mkName lid⟩ : LocalName) ≠ retLoc)
    (hmterm : pos.mbb.terminator =
      .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
        [.ByValue (.AddrOf argPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb?)
    (_hkind : pos.mbb.kind = pos.pbb.kind)
    (hafter : ctx.mfn.blocks.get afterBb = some (mkDropCleanupBlock retLoc [] nextOut pos.pbb.kind))
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) true pos.inCleanup pos.canReturn pos.expectedKind
      pos.disabledBrks nextOut 0 pos.exits (rest ++ tail))
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtrVal) :
    let TailCont : IProp GF := iprop(
      ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    Rf -∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits -∗
    TailCont -∗
    ▷ (lfn_spec pc TermPost callee_fn spec ∗
        (∀ th1 : Thread (BasicMem T),
          ⌜Thread.ExtendsLocals th0 th1⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th1 argPlace
            (fun p _ => iprop(
              ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                validRawPtrMeta pc.env mk p.ptr.metadata ∧
                Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                callee_fn.calling_convention = .Rust ∧
                callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
                (∃ loc, callee_fn.args = [loc] ∧
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true ∧
                    (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog)⌝ ∗
              spec.Pre ci.γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
              (∀ ret_val : MrValue,
                spec.Post ci.γt ret_val -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st'))))) -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th0 := by
  intro TailCont
  iintro HRf #HExits Hcont Hdrop_later
  have hmSuff_nil : pos.mSuff = [] := stmtListInst_elim_nil (by rw [hpbb_eq]; exact hdrop) pos.hsuff_inst
  have hmbb_eq : pos.mbb.statements = pos.mPref ++ [.StorageLive retLoc] := by
    rw [pos.hprefix_eq, pos.hsplit, hmSuff_nil, List.append_nil, hmTail]
  have hblk_fr : pos.fr.func.blocks.get pos.fr.next_block = some pos.mbb := by
    rw [pos.hfr_func, pos.hfr_bb]; exact pos.hmbb
  have hne : (pos.fr.next_stmt == pos.mbb.statements.len) = false := by
    rw [pos.hfr_stmt, hmbb_eq]; exact specList_len_eq_false_of_cons rfl
  have hstmt_at : pos.mbb.statements.indexAtM pos.fr.next_stmt = .ret (.StorageLive retLoc) := by
    rw [pos.hfr_stmt, hmbb_eq]
    exact specList_indexAtM_of_cons pos.mPref (.StorageLive retLoc) []
  have hfty_ret : pos.fr.func.locals.get retLoc = some MiniRust.unitTy := by
    rw [pos.hfr_func]; exact hret_unit
  have hget_none : pos.fr.locals.get retLoc = none := by
    cases hg : pos.fr.locals.get retLoc with
    | none => rfl
    | some p =>
      obtain ⟨lid, pty, hmem, hl_eq⟩ := pos.hlocals_pf retLoc p hg
      exact absurd hl_eq.symm (hfresh_ret lid pty hmem)
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb (.StorageLive retLoc) hblk_fr hne hstmt_at)
  inext
  icases Hdrop_later with ⟨#Hspec, Harg⟩
  let self0 : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up }
  have hlay_unit : (MiniRust.unitTy : Ty).layout? T = some (.Sized Size.ZERO Align.ONE) := by
    unfold MiniRust.unitTy Ty.layout?; rfl
  have hwf_unit : (MiniRust.unitTy : Ty).Wf T pc.env.prog := (unitResolvedTy_wf pc).ty_wf
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F) self0 (ci.callers ++ [ci.caller_fr]) pos.fr retLoc MiniRust.unitTy
    Size.ZERO Align.ONE rfl pos.hfr_sorted hfty_ret hlay_unit hwf_unit hget_none $$ []
  · itrivial
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
    $$ [HRf Hcont Harg] Hsl
  iintro %th1 ⟨%id, %addr, %⟨_, _, _, hsorted1, hget1, hne1, hth1_eq⟩, Htok, Huninit⟩
  let ptr1 : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
  let locs1 := pos.fr.locals.insertOnly retLoc ptr1
  let fr1_pre : StackFrame (BasicMem T) := { pos.fr with locals := locs1 }
  let fr1 : StackFrame (BasicMem T) := { fr1_pre with next_stmt := pos.fr.next_stmt + 1 }
  have hth1_stack : th1 = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1_pre], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hth1_eq]
  let th1_call : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up }
  have hext1 : Thread.ExtendsLocals th0 th1_call := by
    refine ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr1, congrArg Thread.stack hth_eq, rfl, rfl, ?_⟩
    intro l p hl
    have hl_ne : l ≠ retLoc := by
      intro h_eq; subst h_eq; rw [hget_none] at hl; cases hl
    exact (hne1 l hl_ne).trans hl
  have hblk1 : fr1.func.blocks.get fr1.next_block = some pos.mbb := by
    dsimp only [fr1, fr1_pre]; exact hblk_fr
  have hlen1 : (fr1.next_stmt == pos.mbb.statements.len) = true := by
    rw [hmbb_eq]; dsimp only [fr1, fr1_pre, SpecList.len]; rw [pos.hfr_stmt]; simp
  have hfty1 : fr1.func.locals.get retLoc = some MiniRust.unitTy := hfty_ret
  have hget1' : fr1.locals.get retLoc = some ptr1 := hget1
  ihave Harg_th1 := Harg $$ %th1_call []
  · ipureintro; exact hext1
  rw [hth1_stack]
  iexists (ci.callers ++ [ci.caller_fr]), fr1_pre
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  let argPost : MrPlace → Ty → IProp GF := fun p _ => iprop(
    ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
      validRawPtrMeta pc.env mk p.ptr.metadata ∧
      Function.Wf T callee_fn pc.env.prog ∧
      Function.localsValidSize T callee_fn = true ∧
      callee_fn.calling_convention = .Rust ∧
      callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
      (∃ loc, callee_fn.args = [loc] ∧
        ∃ aty, callee_fn.locals.get loc = some aty ∧
          checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true ∧
          (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog)⌝ ∗
    spec.Pre ci.γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
    (∀ ret_val : MrValue,
      spec.Post ci.γt ret_val -∗
      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
        LAstWP ctx ci TermPost F rest post st'))
  iapply (lcfg_call_fnName_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) fr1 ci.up pos.mbb fnName (.Ptr .FnPtr) .Rust
    [.ByValue (.AddrOf argPlace (.Raw mk))] (.Local retLoc) afterBb uwBb?
    callee_fn spec fnPtrVal
    iprop(Rf ∗ TailCont ∗
      stackSlotTok T id .Stack addr Size.ZERO Align.ONE ∗
      live_place_pts_uninit T pc.env { ptr := ptr1.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th1_call argPlace argPost ∗
      □ lfn_spec pc TermPost callee_fn spec ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk1 hlen1 hmterm hfn_prog hfn_ptr)
  · iintro ⟨HRf'', Hcont'', Htok', Huninit', Harg'', #Hspec', #HExits'⟩
    isplitl []; · iexact Hspec'
    have hloc_ret := lplace_local_raw_of_get ctx.κ ci.γt ci.γf TermPost ci.tid (E := ⊤) (F := F)
      th1_call fr1 retLoc MiniRust.unitTy ptr1
      (by dsimp only [th1_call]; rw [Thread.curFrame_append_singleton]) hfty1 hget1'
    ihave Hloc_ret := hloc_ret $$ []
    · itrivial
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
      $$ [HRf'' Hcont'' Htok' Huninit' Harg''] Hloc_ret
    iintro %ret_place %ret_ty ⟨%hrp_eq, %hrt_eq⟩
    subst ret_place ret_ty
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Huninit']; · iexact Huninit'
    iapply (larglist_singleton_byValue_addrOf_raw ctx.κ ci.γt ci.γf TermPost ci.tid
      th1_call argPlace mk argPost
      iprop(Rf ∗ TailCont ∗ stackSlotTok T id .Stack addr Size.ZERO Align.ONE))
      $$ [] [HRf'' Hcont'' Htok'] Harg''
    · iintro %p %_ ⟨⟨%⟨hinb_p, hmeta_p, hwf_fn, hlvs, hcc_fn, hret_fn, loc_arg, hargs_fn, aty, hloc_aty, hcomp_arg, hwf_raw⟩, Hpre_c, Hpost_cont⟩, ⟨HRf'', Hcont'', Htok'⟩⟩
      isplitr
      · ipureintro; exact ⟨by simp [th1_call], hinb_p, hmeta_p⟩
      ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid th1_call $$ []
      · itrivial
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
        $$ [HRf'' Hcont'' Htok' Hpre_c Hpost_cont] Hnil
      iintro %evalRest %hev_nil
      subst evalRest
      iexists MiniRust.unitTy
      have hcomp_unit : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true := by
        rw [checkAbiCompatibility.eq_def]
        simp only [MiniRust.unitTy, assertM, checkFieldsAbi, List.length_nil,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Size.ZERO, Align.ONE,
          beq_self_eq_true]
        rfl
      isplitr
      · ipureintro
        refine ⟨hwf_fn, hlvs, hcc_fn.symm, hret_fn, hcomp_unit, ?_, ?_⟩
        · rw [hargs_fn]; rfl
        · intro loc cval cty hmem
          rw [hargs_fn] at hmem
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _, rfl⟩
          exact ⟨aty, hloc_aty, hcomp_arg, hwf_raw⟩
      isplitl []
      · unfold listSep
        isplitr
        · unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
          isplitr; · ipureintro; exact hinb_p
          isplitr; · ipureintro; exact hmeta_p
          itrivial
        · unfold listSep; itrivial
      isplitl [Hpre_c]; · iexact Hpre_c
      iintro %ret_val %caller_th' %hjmp_after Hpost_c Hpts_ret
      let fr2 : StackFrame (BasicMem T) := fr1.jumpToBlock afterBb
      have hjmp_raw :
          th1_call.jumpToBlock afterBb =
          .ret { stack := ci.callers ++ [ci.caller_fr] ++ [fr2], state := .Enabled, unwind_payloads := ci.up } :=
        Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) fr1 .Enabled ci.up afterBb
      have hcaller_eq : caller_th' =
          { stack := ci.callers ++ [ci.caller_fr] ++ [fr2], state := .Enabled, unwind_payloads := ci.up } := by
        rw [hjmp_after] at hjmp_raw; exact ITree.ret.inj hjmp_raw
      let cleanupBlk := mkDropCleanupBlock retLoc [] nextOut pos.pbb.kind
      have hblk2 : fr2.func.blocks.get fr2.next_block = some cleanupBlk := by
        dsimp only [fr2, StackFrame.jumpToBlock, cleanupBlk]
        rw [pos.hfr_func]; exact hafter
      have hne2 : (fr2.next_stmt == cleanupBlk.statements.len) = false := by
        simp [fr2, StackFrame.jumpToBlock, cleanupBlk, mkDropCleanupBlock, SpecList.len]
      have hstmt2 : cleanupBlk.statements.indexAtM fr2.next_stmt = .ret (.StorageDead retLoc) := by
        simpa [fr2, StackFrame.jumpToBlock, cleanupBlk, mkDropCleanupBlock] using
          specList_indexAtM_of_cons ([] : List Statement) (.StorageDead retLoc) []
      rw [hcaller_eq]
      iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
        (ci.callers ++ [ci.caller_fr]) fr2 ci.up cleanupBlk (.StorageDead retLoc) hblk2 hne2 hstmt2)
      inext
      have hfty2 : fr2.func.locals.get retLoc = some MiniRust.unitTy := hfty_ret
      have hget2 : fr2.locals.get retLoc = some ptr1 := hget1
      have hsorted2 : LLBC.IrisExt.specMapSorted fr2.locals := hsorted1
      have hsd_unit := lstmt_storageDead_raw_live_sorted ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := F)
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := ci.up }
        (ci.callers ++ [ci.caller_fr]) fr2 retLoc MiniRust.unitTy Size.ZERO Align.ONE ptr1 id ret_val
        rfl hsorted2 hfty2 hlay_unit hget2 rfl
      ihave Hsd_fin := hsd_unit $$ [Htok' Hpts_ret]
      · isplitl [Htok']; · iexact Htok'
        iexact Hpts_ret
      iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid)
        $$ [HRf'' Hcont'' Hpost_c Hpost_cont] Hsd_fin
      iintro %th3 ⟨%locals3, %⟨_, hsorted3, hnone3, hne3, hth3_eq⟩⟩
      have hlocs3_eq : locals3 = pos.fr.locals := by
        apply LLBC.IrisExt.specMap_eq_of_sorted_get hsorted3 pos.hfr_sorted
        intro y
        by_cases hy : y = retLoc
        · subst hy; rw [hnone3, hget_none]
        · rw [hne3 y hy]; exact hne1 y hy
      let fr3 : StackFrame (BasicMem T) := { fr2 with locals := locals3, next_stmt := fr2.next_stmt + 1 }
      have hblk3 : fr3.func.blocks.get fr3.next_block = some cleanupBlk := by
        dsimp only [fr3]; exact hblk2
      have hlen3 : (fr3.next_stmt == cleanupBlk.statements.len) = true := by
        simp [fr3, fr2, StackFrame.jumpToBlock, cleanupBlk, mkDropCleanupBlock, SpecList.len]
      have hmterm3 : cleanupBlk.terminator = .Goto ⟨mkName nextOut⟩ := rfl
      rw [hth3_eq]
      iexists (ci.callers ++ [ci.caller_fr]), { fr2 with locals := locals3 }
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only
      iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
        (ci.callers ++ [ci.caller_fr]) fr3 ci.up cleanupBlk ⟨mkName nextOut⟩ hblk3 hlen3 hmterm3)
      inext
      let th_out : Thread (BasicMem T) :=
        { stack := ci.callers ++ [ci.caller_fr] ++ [fr3.jumpToBlock ⟨mkName nextOut⟩],
          state := .Enabled, unwind_payloads := ci.up }
      have hfr3_loc_eq : fr3.locals = pos.fr.locals := hlocs3_eq
      have hsame_fin : Thread.SameRuntime th0 th_out := by
        rw [hth_eq]
        exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, fr3.jumpToBlock ⟨mkName nextOut⟩, ci.up,
          rfl, rfl, rfl, hfr3_loc_eq, rfl, rfl⟩
      have hat_out : AstThreadAtEntry ctx ci th_out := by
        refine ⟨fr3.jumpToBlock ⟨mkName nextOut⟩, rfl, pos.hfr_func, pos.hfr_pop, rfl,
          pos.hfr_extra, by dsimp [fr3, StackFrame.jumpToBlock]; exact hsorted3, ?_⟩
        intro l p hl
        have hl' : pos.fr.locals.get l = some p := by
          simpa [fr3, StackFrame.jumpToBlock, hfr3_loc_eq] using hl
        exact pos.hlocals_pf l p hl'
      have hcur_out : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
        Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
          (fr3.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
      obtain ⟨_, hpbb_out⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
      let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
        astPos_of_entry hat_out hcur_out hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
      let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
      ihave Hwp := Hpost_cont $$ %ret_val Hpost_c %st_out []
      · ipureintro; exact hsame_fin
      iapply (last_wp_elim (st := st_out)
        (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
        (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
        Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp HRf''
      · imodintro; iexact HExits'
      · iexact Hcont''
    · isplitl [HRf'']; · iexact HRf''
      isplitl [Hcont'']; · iexact Hcont''
      iexact Htok'
  · inext
    iframe HRf Hcont Htok Huninit Harg_th1
    isplitr
    · imodintro; iexact Hspec
    · imodintro; iexact HExits

/-- Structured `.Precise` `Drop` rule when `dropCalleeNeedsDropTotal? = .ok true`
    (`AstBlockInst.dropCall`): executes synthetic `.StorageLive retLoc`,
    `drop_in_place` call, `.StorageDead retLoc`, and `.Goto nextOut`. -/
theorem last_drop_precise_call {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Precise onUnwind :: rest)}
    (hneeds : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee rc = .ok true)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (callee : PolyCallee) (pt : PolyTyId)
        (fnName : FnName) (callee_fn : Function) (argPlace : PlaceExpr) (mk : PointerMetaKind),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle place.ty pt ∧
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace ∧
          resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        (∀ th1 : Thread (BasicMem T),
          ⌜Thread.ExtendsLocals st.th th1⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th1 argPlace
            (fun p _ => iprop(
              ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                validRawPtrMeta pc.env mk p.ptr.metadata ∧
                Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                callee_fn.calling_convention = .Rust ∧
                callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
                (∃ loc, callee_fn.args = [loc] ∧
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true ∧
                    (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog)⌝ ∗
              spec.Pre ci.γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
              (∀ ret_val : MrValue,
                spec.Post ci.γt ret_val -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st'))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Precise onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_dropPrecise_inv pos.hlower with
    ⟨nextOut, uwOpt, fullSs, mPlace, pt, callee, packAlign?, packedSub?,
      hpbb2, _, hdrop, hpl, hty, hfn, hrest⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? []) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  cases hsplit : pos.hbi_split with
  | standard hno _ _ _ _ =>
    rw [hpbb_eq] at hno; simp [isPolyDropTerm] at hno
  | dropNoop _ _ _ _ _ _ _ _ _ ht_eq hneed =>
    rw [hpbb_eq] at ht_eq
    injection ht_eq with _ _ hcal_eq _ _ _ _ _
    subst hcal_eq
    rcases hneed with ⟨rc, hres, hfalse⟩
    have htrue := hneeds callee rc hfn hres
    rw [htrue] at hfalse
    cases hfalse
  | dropCall _ _ _ _ _ _ _ _ fnName argPlace mk retLoc afterBb uwBb?
      ht_eq _ _ hci hpi hmk _ hmTail hmbb hret_unit hfresh_ret hmterm hkind hafter _ =>
    rw [hpbb_eq] at ht_eq
    injection ht_eq with hmp_eq hpt_eq hcal_eq hnx_eq _ hpa_eq hps_eq hpd_eq
    subst hmp_eq hpt_eq hcal_eq hnx_eq hpa_eq hps_eq hpd_eq
    obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
    obtain ⟨fnPtrVal, hfn_ptr⟩ := hfn_dom callee fnName hfn hci
    iapply (astPos_drop_precise_call_step pos Rf outerExits nextOut uwOpt fullSs
      mPlace pt callee packAlign? packedSub? fnName argPlace mk retLoc afterBb uwBb?
      callee_fn fnPtrVal spec hpbb_eq hdrop hmTail hret_unit hfresh_ret hmterm hkind hafter
      hrest hfn_prog hfn_ptr) $$ HRf [] Hcont [HP]
    · imodintro; iexact HExits
    · inext
      ihave Hpre := hstep $$ HP %mPlace %callee %pt %fnName %callee_fn %argPlace %mk []
      · ipureintro; exact ⟨hpl, hty, hfn, hci, hfn_prog, hpi, hmk⟩
      iexact Hpre

/-- Structured `.Precise` `Drop` rule when `dropCalleeNeedsDropTotal? = .ok true`
    (`AstBlockInst.dropCall`), consuming a `live_fn_spec` directly (e.g. stdlib `drop_in_place`). -/
theorem last_drop_precise_call_live {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Precise onUnwind :: rest)}
    (hneeds : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee rc = .ok true)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (callee : PolyCallee) (pt : PolyTyId)
        (fnName : FnName) (callee_fn : Function) (argPlace : PlaceExpr) (mk : PointerMetaKind),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle place.ty pt ∧
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace ∧
          resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk⌝ -∗
        live_fn_spec pc.env TermPost callee_fn Pre Post ∗
        (∀ th1 : Thread (BasicMem T),
          ⌜Thread.ExtendsLocals st.th th1⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th1 argPlace
            (fun p _ => iprop(
              ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                validRawPtrMeta pc.env mk p.ptr.metadata ∧
                Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                callee_fn.calling_convention = .Rust ∧
                callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
                (∃ loc, callee_fn.args = [loc] ∧
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true ∧
                    (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog)⌝ ∗
              Pre [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
              (∀ ret_val : MrValue,
                Post ret_val -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st'))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Precise onUnwind :: rest) post st := by
  let spec : LFnSpec GF := { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv }
  refine last_drop_precise_call hneeds hfn_dom spec P ?_
  iintro HP %mPlace %callee %pt %fnName %callee_fn %argPlace %mk %hp
  ihave H1 := hstep $$ HP %mPlace %callee %pt %fnName %callee_fn %argPlace %mk []
  · ipureintro; exact hp
  icases H1 with ⟨#Hlive, Hrest⟩
  isplitr [Hrest]
  · iapply (live_fn_spec_to_lfn_spec TermPost callee_fn Pre Post)
    iexact Hlive
  · iexact Hrest

/-- Unified structured `.Precise` `Drop` rule (handling both `dropNoop` and `dropCall` via additive `∧`,
    without requiring a static `hnoop`/`hneeds` assumption). -/
theorem last_drop_precise {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Precise onUnwind :: rest)}
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      (∀ (mPlace : PolyPlaceExpr) (callee : PolyCallee) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee ∧
          (∃ resolvedCallee, resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee ∧
            dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false) ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) ∧
      (∀ (mPlace : PolyPlaceExpr) (callee : PolyCallee) (pt : PolyTyId)
        (fnName : FnName) (callee_fn : Function) (argPlace : PlaceExpr) (mk : PointerMetaKind),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle place.ty pt ∧
          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee ∧
          (∃ resolvedCallee, resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee ∧
            dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true) ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace ∧
          resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        (∀ th1 : Thread (BasicMem T),
          ⌜Thread.ExtendsLocals st.th th1⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th1 argPlace
            (fun p _ => iprop(
              ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                validRawPtrMeta pc.env mk p.ptr.metadata ∧
                Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                callee_fn.calling_convention = .Rust ∧
                callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
                (∃ loc, callee_fn.args = [loc] ∧
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true ∧
                    (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog)⌝ ∗
              spec.Pre ci.γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
              (∀ ret_val : MrValue,
                spec.Post ci.γt ret_val -∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost F rest post st')))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Precise onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_dropPrecise_inv pos.hlower with
    ⟨nextOut, uwOpt, fullSs, mPlace, pt, callee, packAlign?, packedSub?,
      hpbb2, _, hdrop, hpl, hty, hfn, hrest⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Drop mPlace pt callee nextOut uwOpt packAlign? packedSub? []) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  cases hsplit : pos.hbi_split with
  | standard hno _ _ _ _ =>
    rw [hpbb_eq] at hno; simp [isPolyDropTerm] at hno
  | dropNoop _ _ _ _ _ _ _ _ mmPlace ht_eq hneed hpi _ hmTail _ hmterm _ =>
    rw [hpbb_eq] at ht_eq
    injection ht_eq with hmp_eq hpt_eq hcal_eq hnx_eq _ hpa_eq hps_eq hpd_eq
    subst hmp_eq hpt_eq hcal_eq hnx_eq hpa_eq hps_eq hpd_eq
    iapply (astPos_drop_precise_noop_step Rf outerExits nextOut uwOpt fullSs
      mPlace pt callee packAlign? packedSub? mmPlace hpbb_eq hdrop hpi hmTail hmterm hrest)
      $$ HRf [] Hcont [HP]
    · imodintro; iexact HExits
    · inext
      ihave Hboth := hstep $$ HP
      ihave Hnoop_fn := BI.and_elim_l $$ Hboth
      ihave Hpl := Hnoop_fn $$ %mPlace %callee %mmPlace []
      · ipureintro; exact ⟨hpl, hfn, hneed, hpi⟩
      iexact Hpl
  | dropCall _ _ _ _ _ _ _ _ fnName argPlace mk retLoc afterBb uwBb?
      ht_eq hneed _ hci hpi hmk _ hmTail _ hret_unit hfresh_ret hmterm hkind hafter _ =>
    rw [hpbb_eq] at ht_eq
    injection ht_eq with hmp_eq hpt_eq hcal_eq hnx_eq _ hpa_eq hps_eq hpd_eq
    subst hmp_eq hpt_eq hcal_eq hnx_eq hpa_eq hps_eq hpd_eq
    obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
    obtain ⟨fnPtrVal, hfn_ptr⟩ := hfn_dom callee fnName hfn hci
    iapply (astPos_drop_precise_call_step pos Rf outerExits nextOut uwOpt fullSs
      mPlace pt callee packAlign? packedSub? fnName argPlace mk retLoc afterBb uwBb?
      callee_fn fnPtrVal spec hpbb_eq hdrop hmTail hret_unit hfresh_ret hmterm hkind hafter
      hrest hfn_prog hfn_ptr) $$ HRf [] Hcont [HP]
    · imodintro; iexact HExits
    · inext
      ihave Hboth := hstep $$ HP
      ihave Hcall_fn := BI.and_elim_r $$ Hboth
      ihave Hpre := Hcall_fn $$ %mPlace %callee %pt %fnName %callee_fn %argPlace %mk []
      · ipureintro; exact ⟨hpl, hty, hfn, hneed, hci, hfn_prog, hpi, hmk⟩
      iexact Hpre

end AstCallDropWP
end LLBC
