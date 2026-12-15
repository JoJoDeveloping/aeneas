/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedArc

/-!
# Showcase #4 (`UnsafeCellAndArcImported`): Fast CFG Tactics, 4-Cache `PromotedCache`, & `Layout` Shims

Companion module to `UnsafeCellAndArcImportedArc.lean` and `UnsafeCellAndArcImportedShims.lean`:
1. Provides kernel-fast normalized CFG extraction (`arc_norm_mfn`, `arc_def_shim_fn`, `arc_fast_rfl`,
   `shim_cbv`) and reusable `live_fn_spec` / `lfn_spec` combinators on `arcMonoProg`.
2. Verifies the 4-entry `PromotedCache` shims (`arc_zstConstOuter_live_fn_spec`,
   `arc_usizeMaxInner_live_fn_spec`, `arc_isizeMaxInner_live_fn_spec`,
   `arc_isizeMaxOuter_live_fn_spec`, `arc_boxNewLayoutOuter_live_fn_spec`) and the `ub_checks = true`
   `Layout::from_size_align{,ment}_unchecked` precondition chain on `arcMonoProg`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

noncomputable section ArcCacheAndLayoutShims

/-! ### Deterministic CFG & Type Accessors on `arcMonoProg` -/

def dfltLoc : LocalName := ⟨mkName 0⟩
def dfltBb : BbName := ⟨mkName 0⟩
def dfltFn : FnName := ⟨mkName 0⟩
def dfltBlk : BasicBlock := { statements := [], terminator := .Unreachable, kind := .Regular }
def bbAt (f : Function) (b : BbName) : BasicBlock := (f.blocks.get b).getD dfltBlk
def fnAt (nm : FnName) : Function := (arcMonoProg.functions.get nm).getD mainMfn
def slLocs (ss : List MiniRust.Statement) : List LocalName := ss.filterMap fun | .StorageLive l => some l | _ => none
def callCallee (bb : BasicBlock) : FnName :=
  match bb.terminator with | .Call (.Constant (.FnPointer nm) _) _ _ _ _ _ => nm | _ => dfltFn
def callNextBb (bb : BasicBlock) : BbName :=
  match bb.terminator with
  | .Call _ _ _ _ (some nb) _ | .Intrinsic _ _ _ (some nb) | .Goto nb => nb
  | _ => dfltBb
def callUwBb (bb : BasicBlock) : Option BbName := match bb.terminator with | .Call _ _ _ _ _ ub => ub | _ => none
def gotoBb (bb : BasicBlock) : BbName := match bb.terminator with | .Goto nb => nb | _ => dfltBb
def switchInfo (bb : BasicBlock) : SpecMap Int BbName × BbName :=
  match bb.terminator with | .Switch _ cases fb => (cases, fb) | _ => (SpecMap.empty, dfltBb)
def arcFnLocTy (f : Function) (l : LocalName) : MiniRust.Ty := (f.locals.get l).getD MiniRust.unitTy
def ptrTyOf (t : MiniRust.Ty) : PtrType := match t with | .Ptr pt => pt | _ => .Raw .None
def pointeeOf (t : MiniRust.Ty) : PointeeInfo :=
  match t with | .Ptr (.Box pi) | .Ptr (.Ref _ pi) => pi | _ => unitPointee
def hasValidateLocal (ss : List MiniRust.Statement) (l : LocalName) : Bool :=
  ss.any fun | .Validate (.Local l') false => l' == l | _ => false
def hasValidateDeref (ss : List MiniRust.Statement) : Bool :=
  ss.any fun | .Validate (.Deref _ _) false => true | _ => false

section ArcFastShimTactics
open Lean Meta Elab Tactic Command

elab "arc_fast_rfl" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !goal.isAppOfArity ``Eq 3 then
    throwError "arc_fast_rfl: expected Eq"
  let args := goal.getAppArgs
  if Bool.or args[1]!.hasMVar args[2]!.hasMVar then
    evalTactic (← `(tactic| rfl))
  else
    match Lean.Kernel.isDefEq (← getEnv) (← getLCtx) args[1]! args[2]! with
    | .ok true =>
      let u := goal.getAppFn.constLevels![0]!
      closeMainGoal `arc_fast_rfl (mkApp2 (mkConst ``Eq.refl [u]) args[0]! args[1]!)
    | _ => throwError "arc_fast_rfl: not kernel defEq"

private def arcShouldRecurseCtor (n : Lean.Name) : Bool :=
  Bool.or (n == ``Option.some)
    (Bool.or (n == ``List.cons)
      (Bool.or (n == ``Prod.mk)
        (Bool.or ((`MiniRust).isPrefixOf n)
          (Bool.or (n == ``Specr.SpecMap.mk)
            (Bool.or (n == ``Specr.Size.mk)
              (n == ``Specr.Align.mk))))))

private partial def arcNormKernelData (env : Environment) (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 then return e
  if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
  let w ← match Lean.Kernel.whnf env {} e with
    | .ok w => pure w
    | .error err => throwError "arcNormKernelData: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
  if Bool.or w.isLit w.isSort then return w
  if w.isAppOfArity ``Specr.Name.mk 1 then
    let natE := mkApp (mkConst ``UInt32.toNat) w.appArg!
    if let .ok (.lit (.natVal n)) := Lean.Kernel.whnf env {} natE then
      return mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n)
    return w
  if w.isAppOfArity ``Nat.succ 1 then
    if let .lit (.natVal k) := w.appArg! then return mkNatLit (k + 1)
    let inner ← arcNormKernelData env (fuel - 1) w.appArg!
    if let .lit (.natVal k) := inner then return mkNatLit (k + 1)
    return mkApp (mkConst ``Nat.succ) inner
  if w.isAppOfArity ``Int.ofNat 1 then
    return mkApp (mkConst ``Int.ofNat) (← arcNormKernelData env (fuel - 1) w.appArg!)
  if w.isAppOfArity ``Int.negSucc 1 then
    return mkApp (mkConst ``Int.negSucc) (← arcNormKernelData env (fuel - 1) w.appArg!)
  let fn := w.getAppFn
  if fn.isConst then
    let cname := fn.constName!
    if arcShouldRecurseCtor cname then
      if let some (.ctorInfo cv) := env.find? cname then
        let mut a := w.getAppArgs
        for i in [cv.numParams : a.size] do
          a := a.set! i (← arcNormKernelData env (fuel - 1) a[i]!)
        return mkAppN fn a
  return w

elab "arc_norm_mfn " fastId:ident heqId:ident " := " origMfn:term : command =>
  Command.liftTermElabM do
    let origE ← Term.elabTerm origMfn (some (mkConst ``MiniRust.Function))
    Term.synthesizeSyntheticMVarsNoPostponing
    let origE ← instantiateMVars origE
    let env ← getEnv
    let normFn ← arcNormKernelData env 2048 origE
    let currNs ← getCurrNamespace
    let fastName := currNs ++ fastId.getId
    let heqName := currNs ++ heqId.getId
    addDecl (.defnDecl
      { name := fastName, levelParams := [], type := mkConst ``MiniRust.Function,
        value := normFn, hints := .regular 0, safety := .safe })
    modifyEnv (Lean.addNoncomputable · fastName)
    let fnTy := mkConst ``MiniRust.Function
    let fastConst := mkConst fastName
    addDecl (.thmDecl
      { name := heqName, levelParams := [],
        type := mkApp3 (mkConst ``Eq [Level.one]) fnTy origE fastConst,
        value := mkApp2 (mkConst ``Eq.refl [Level.one]) fnTy fastConst })

elab "arc_def_shim_fn " nmId:ident mfnId:ident " := " rhs:term : command =>
  Command.liftTermElabM do
    let nmRaw ← Term.elabTerm rhs (some (mkConst ``MiniRust.FnName))
    Term.synthesizeSyntheticMVarsNoPostponing
    let nmRaw ← instantiateMVars nmRaw
    let env ← getEnv
    let normNm ← arcNormKernelData env 256 nmRaw
    let currNs ← getCurrNamespace
    let nmFull := currNs ++ nmId.getId
    let mfnFull := currNs ++ mfnId.getId
    addDecl (.defnDecl
      { name := nmFull, levelParams := [], type := mkConst ``MiniRust.FnName,
        value := normNm, hints := .regular 0, safety := .safe })
    modifyEnv (Lean.addNoncomputable · nmFull)
    let env' ← getEnv
    let fnLookup := mkApp (mkConst (currNs ++ `fnAt)) (mkConst nmFull)
    let normFn ← arcNormKernelData env' 2048 fnLookup
    addDecl (.defnDecl
      { name := mfnFull, levelParams := [], type := mkConst ``MiniRust.Function,
        value := normFn, hints := .regular 0, safety := .safe })
    modifyEnv (Lean.addNoncomputable · mfnFull)

elab "arc_norm_ty " tyId:ident " := " rhs:term : command =>
  Command.liftTermElabM do
    let raw ← instantiateMVars (← Term.elabTermAndSynthesize rhs (some (mkConst ``MiniRust.Ty)))
    let norm ← arcNormKernelData (← getEnv) 256 raw; let full := (← getCurrNamespace) ++ tyId.getId
    addDecl (.defnDecl { name := full, levelParams := [], type := mkConst ``MiniRust.Ty, value := norm, hints := .regular 0, safety := .safe })
    modifyEnv (Lean.addNoncomputable · full)
elab "arc_norm_bb " bbId:ident " := " rhs:term : command =>
  Command.liftTermElabM do
    let raw ← instantiateMVars (← Term.elabTermAndSynthesize rhs (some (mkConst ``MiniRust.BbName)))
    let norm ← arcNormKernelData (← getEnv) 64 raw; let full := (← getCurrNamespace) ++ bbId.getId
    addDecl (.defnDecl { name := full, levelParams := [], type := mkConst ``MiniRust.BbName, value := norm, hints := .regular 0, safety := .safe })
    modifyEnv (Lean.addNoncomputable · full)
elab "arc_norm_loc " locId:ident " := " rhs:term : command =>
  Command.liftTermElabM do
    let raw ← instantiateMVars (← Term.elabTermAndSynthesize rhs (some (mkConst ``MiniRust.LocalName)))
    let norm ← arcNormKernelData (← getEnv) 64 raw; let full := (← getCurrNamespace) ++ locId.getId
    addDecl (.defnDecl { name := full, levelParams := [], type := mkConst ``MiniRust.LocalName, value := norm, hints := .regular 0, safety := .safe })
    modifyEnv (Lean.addNoncomputable · full)
elab "arc_norm_bbs " pfx:ident fnId:ident " [" nums:num,* "]" : command =>
  Command.liftTermElabM do
    let currNs ← getCurrNamespace
    for nStx in nums.getElems do
      let n := nStx.getNat
      let bbCall ← Term.elabTermAndSynthesize (← `(bbAt $(mkIdent fnId.getId) (cacheBb $(quote n)))) (some (mkConst ``MiniRust.BasicBlock))
      let norm ← arcNormKernelData (← getEnv) 512 (← instantiateMVars bbCall)
      let full := currNs ++ Name.mkSimple s!"{pfx.getId}{n}"
      addDecl (.defnDecl { name := full, levelParams := [], type := mkConst ``MiniRust.BasicBlock, value := norm, hints := .regular 0, safety := .safe })
      modifyEnv (Lean.addNoncomputable · full)

elab "shim_cbv" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if goal.isAppOfArity ``Eq 3 then
    let args := goal.getAppArgs
    if Bool.or args[1]!.hasMVar args[2]!.hasMVar then evalTactic (← `(tactic| rfl))
    else match Lean.Kernel.isDefEq (← getEnv) (← getLCtx) args[1]! args[2]! with
      | .ok true => closeMainGoal `shim_cbv (mkApp2 (mkConst ``Eq.refl [goal.getAppFn.constLevels![0]!]) args[0]! args[1]!)
      | _ => throwError m!"shim_cbv: Eq not kernel defEq:\nLHS: {← arcNormKernelData (← getEnv) 32 args[1]!}\nRHS: {args[2]!}"
  else if goal.isAppOfArity ``Or 2 then
    evalTactic (← `(tactic| first | exact Or.inl (by arc_fast_rfl) | exact Or.inr (by arc_fast_rfl)))
  else evalTactic (← `(tactic| first | decide +kernel | arc_kernel_cbv | decide))
end ArcFastShimTactics

arc_norm_mfn boxNewLayoutOuterMfnFast boxNewLayoutOuterMfn_fast_eq := boxNewLayoutOuterMfn
arc_norm_mfn boxNewLayoutInnerMfnFast boxNewLayoutInnerMfn_fast_eq := boxNewLayoutInnerMfn
arc_norm_mfn zstConstOuterMfnFast zstConstOuterMfn_fast_eq := zstConstOuterMfn
arc_norm_mfn zstConstInnerMfnFast zstConstInnerMfn_fast_eq := zstConstInnerMfn
arc_norm_mfn isizeMaxCacheMfnFast isizeMaxCacheMfn_fast_eq := isizeMaxCacheMfn
local macro "sc" : tactic => `(tactic| shim_cbv)
local macro "dc" : tactic => `(tactic| first | decide +kernel | decide)
theorem arc_iprop_eq_entails {GF : BundledGFunctors} {P Q : IProp GF} (h : P = Q) : P ⊢ Q := h ▸ .rfl

macro "arc_sl_hl" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hsz:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { first | with_reducible assumption | assumption | rfl }
  { exact ($hlive).get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)) }
  { exact $hsz }
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by first | assumption | decide)
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide))).2
  try dsimp only [StackFrame.jumpToBlock]))

macro "arc_sd_hb" hlive:ident Htok:ident Hpts:ident "at" loc:term "with" hb:term "," hl:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by first | assumption | decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { first | with_reducible assumption | assumption | rfl }; { exact hrem_sd }; { first | with_reducible assumption | assumption | rfl }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hpts]; { iexact $Hpts }; try dsimp only [StackFrame.jumpToBlock]))

macro "arc_sd_un_hb" hlive:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by first | assumption | decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_uninit (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { first | with_reducible assumption | assumption | rfl }; { exact hrem_sd }; { first | with_reducible assumption | assumption | rfl }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hun]; { iexact $Hun }; try dsimp only [StackFrame.jumpToBlock]))

theorem val_valid_tuple1 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (v : MrValue) (off : Offset) (fty : MiniRust.Ty)
    (hd : TupleHeadLayout) (hv : ⊢@{IProp GF} val_valid X86_64 env v fty) :
    ⊢@{IProp GF} val_valid X86_64 env (.Tuple [v]) (.Tuple [(off, fty)] hd none) := by
  unfold val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; unfold tuple_fields_valid; isplitr; { iapply hv }; itrivial

theorem arc_dom_resolve (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (nm : FnName) (fn : Function) (hget : arcMonoProg.functions.get nm = some fn) :
    ∃ fnPtr : MrThinPtr, env.fn_ptrs.get nm = some fnPtr ∧ (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok fn) ∧
      Function.Wf X86_64 fn env.prog ∧ fn.localsValidSize X86_64 = true := by
  have hget' : env.prog.functions.get nm = some fn := hpc ▸ hget
  obtain ⟨fnPtr, hp⟩ := hdom nm fn hget'; have hwf := function_wf_of_initOk arcMonoProg_initOk hget
  exact ⟨fnPtr, hp.1, fnFromPtr_of_fn_ptrs_dom_basicMem env nm fn fnPtr hget' hp.1 hp.2, hpc ▸ hwf.1, hwf.2⟩

theorem lfn_spec_of_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (P : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hpre : ∀ γt args, spec.Pre γt args = P args := by intros; rfl)
    (hpost : ∀ γt rv, spec.Post γt rv = Q rv := by intros; rfl) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp; iintro #Hspec; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre] Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · rw [← hpre γt args]; iexact Hpre
  · iintro %rv %cth %hjmp Hpost Hpts; iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; { rw [hpost γt rv]; iexact Hpost }; iexact Hpool

theorem lfn_spec_of_live_fn_spec_entails {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF)
    (P : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hpre : ∀ γt args, spec.Pre γt args ⊢@{IProp GF} P args := by intros; exact .rfl)
    (hpost : ∀ γt rv, Q rv ⊢@{IProp GF} spec.Post γt rv := by intros; exact .rfl) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF}
      lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hpre' := hpre γt args $$ Hpre
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre' Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost Hpts
    ihave Hpost' := hpost γt rv $$ Hpost
    iapply Hcont $$ %rv %cth [] [Hpost' Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost']; { iexact Hpost' }; iexact Hpool

theorem live_fn_spec_absorb_pers_pre {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Δ : IProp GF) [Persistent Δ]
    (Pre : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Post : MrValue → IProp GF)
    (h : Δ ⊢@{IProp GF} live_fn_spec env TermPost func Pre Post) :
    ⊢@{IProp GF} live_fn_spec env TermPost func (fun args => iprop(Pre args ∗ Δ)) Post := by
  unfold live_fn_spec live_fn_wp
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro %hside ⟨Hpre, #HΔ⟩ Hret Hargs Hdst Hcont
  ihave #Hspec := h $$ HΔ
  iunfold live_fn_spec at Hspec
  iunfold live_fn_wp at Hspec
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst Hcont
  ipureintro; exact hside

theorem arc_stdLayoutTy_wf : stdLayoutTy.Wf X86_64 arcMonoProg :=
  (Function.wf_locals_get
    (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get boxNewLayoutOuterName = some boxNewLayoutOuterMfnFast)).1
    (rfl : boxNewLayoutOuterMfnFast.locals.get (ln 0) = some stdLayoutTy)).1

theorem arc_stdGlobalRefTy_wf : stdGlobalRefTy.Wf X86_64 arcMonoProg :=
  (Function.wf_locals_get
    (function_wf_of_initOk arcMonoProg_initOk (by shim_cbv : arcMonoProg.functions.get zstConstOuterName = some zstConstOuterMfnFast)).1
    (rfl : zstConstOuterMfnFast.locals.get (ln 0) = some stdGlobalRefTy)).1

/-! ### Shared Pure/Local CFG Steppers & `PromotedCache` Combinators -/

private theorem wpi_evalPlace_local_pure {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : MiniRust.Ty) (ptr : MrThinPtr)
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).evalPlaceLang env (.Local loc))) @>
      langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ res, iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} := by
  iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc)
  itrivial

private theorem arcBox_mapStateM_cons {m : Type → Type} [Monad m] {S A B : Type}
    (a : A) (rest : SpecList A) (s : S) (f : A → S → m (B × S)) :
    SpecList.mapStateM (a :: rest) s f = (do
      let (b, s1) ← f a s
      let (bs, s2) ← SpecList.mapStateM rest s1 f
      pure (b :: bs, s2)) := rfl

theorem arcBox_live_fn_spec_wand {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre1 Pre2 : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Post1 Post2 : MrValue → IProp GF)
    (hpre : ∀ args, Pre2 args ⊢@{IProp GF} Pre1 args) (hpost : ∀ rv, Post1 rv ⊢@{IProp GF} Post2 rv) :
    live_fn_spec env TermPost func Pre1 Post1 ⊢@{IProp GF} live_fn_spec env TermPost func Pre2 Post2 := by
  unfold live_fn_spec live_fn_wp; iintro #Hspec; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp Hpre2 Hret Hargs Hdst Hcont
  ihave Hpre1 := hpre args $$ Hpre2
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre1 Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost1 Hpts; ihave Hpost2 := hpost rv $$ Hpost1
    iapply Hcont $$ %rv %cth [] Hpost2 Hpts; ipureintro; exact hjmp

private theorem arcBox_assign_pure_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (ve : ValueExpr) (dstTy : MiniRust.Ty) (outVal : MrValue) (dst_ptr : MrThinPtr)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) ve))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog)
    (heval : ∀ th : Thread (BasicMem X86_64), (th.evalValueLang env ve).run = .ret (.ok ((outVal, dstTy), th)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) ve _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hpure : embedLangStep tid (th.evalValueLang env ve).run = embedLangStep tid (ExceptT.run (Pure.pure ((outVal, dstTy), th))) := by rw [heval th]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst'

private theorem arcBox_assign_unOp_local_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (op : MiniRust.UnOp) (srcTy dstTy : MiniRust.Ty)
    (srcVal outVal : MrValue) (dst_ptr src_ptr : MrThinPtr) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp op (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf_src : srcTy.Wf X86_64 env.prog) (hno_src : srcTy.hasNoSafePtrs = true)
    (heval : (env.evalUnOpLang op (srcVal, srcTy)).run = .ret (.ok (outVal, dstTy)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp op (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src))))
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src srcTy src_ptr dq srcVal
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hsrc'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalUnOpLang op (srcVal, srcTy)))
  have hpure : embedLangStep tid (env.evalUnOpLang op (srcVal, srcTy)).run = embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure; rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'

private theorem arcBox_assign_binOp_local_const_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (op : MiniRust.BinOp) (c : Int) (cTy srcTy dstTy : MiniRust.Ty)
    (srcVal outVal : MrValue) (dst_ptr src_ptr : MrThinPtr) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp op (.Load (.Local src)) (.Constant (.Int c) cTy))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf_src : srcTy.Wf X86_64 env.prog) (hno_src : srcTy.hasNoSafePtrs = true)
    (heval : (env.evalBinOpLang op (srcVal, srcTy) (.Int c, cTy)).run = .ret (.ok (outVal, dstTy)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.BinOp op (.Load (.Local src)) (.Constant (.Int c) cTy)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src))))
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src srcTy src_ptr dq srcVal
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hsrc'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Constant (.Int c) cTy)))
  have hci := iwp_evalValue_constant_int (GF := GF) (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env c cTy
  iapply IrisITree.wpi_wand; · (iapply hci; itrivial)
  iintro %res2 %hres2; subst hres2; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalBinOpLang op (srcVal, srcTy) (.Int c, cTy)))
  have hpure : embedLangStep tid (env.evalBinOpLang op (srcVal, srcTy) (.Int c, cTy)).run = embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure; rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'

private theorem arcBox_assign_binOp_locals_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src1 src2 : LocalName) (op : MiniRust.BinOp) (ty1 ty2 dstTy : MiniRust.Ty)
    (v1 v2 outVal : MrValue) (dst_ptr p1 p2 : MrThinPtr) (dq1 dq2 : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp op (.Load (.Local src1)) (.Load (.Local src2)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hf1 : fr.func.locals.get src1 = some ty1) (hs1 : fr.locals.get src1 = some p1)
    (hf2 : fr.func.locals.get src2 = some ty2) (hs2 : fr.locals.get src2 = some p2)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf1 : ty1.Wf X86_64 env.prog) (hwf2 : ty2.Wf X86_64 env.prog)
    (hno1 : ty1.hasNoSafePtrs = true) (hno2 : ty2.hasNoSafePtrs = true)
    (heval : (env.evalBinOpLang op (v1, ty1) (v2, ty2)).run = .ret (.ok (outVal, dstTy)))
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 ∗
      live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗
        live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 -∗
        live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.BinOp op (.Load (.Local src1)) (.Load (.Local src2))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, H1, H2, Hk⟩
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  rw [Thread.evalValueLang.eq_def]; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src1))))
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src1 ty1 p1 dq1 v1
    (Thread.curFrame_append_singleton callers fr .Enabled up) hf1 hs1 hwf1 hno1 $$ H1
  iapply IrisITree.wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, H1'⟩; subst hres1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th.evalValueLang env (.Load (.Local src2))))
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src2 ty2 p2 dq2 v2
    (Thread.curFrame_append_singleton callers fr .Enabled up) hf2 hs2 hwf2 hno2 $$ H2
  iapply IrisITree.wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, H2'⟩; subst hres2; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (env.evalBinOpLang op (v1, ty1) (v2, ty2)))
  have hpure : embedLangStep tid (env.evalBinOpLang op (v1, ty1) (v2, ty2)).run = embedLangStep tid (ExceptT.run (Pure.pure (outVal, dstTy))) := by rw [heval]; rfl
  rw [hpure, embedLangStep_pure]; iapply wpi_pure; rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_dst⟩)
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hvalid
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' H1' H2'

private theorem arcBox_promotedCacheOuter_withOthers {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches otherCaches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy
      retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hperm : caches.Perm ([entry] ++ otherCaches))
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf X86_64 env.prog) (hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog)
    (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog) (hLocalsValid : func.localsValidSize X86_64 = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64)) (hNoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : MrThinPtr) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf X86_64 innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize X86_64 = true)
    (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    let OtherToks : IProp GF :=
      iprop([∗list] e ∈ otherCaches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f);
    staticInitLockInv X86_64 N env lockName caches ∗
      live_fn_spec env TermPost innerFn
        (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks))
        (fun ret_val => iprop(entry.P ret_val ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ OtherToks)) ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  intro OtherToks
  have hmem : entry ∈ caches := hperm.mem_iff.mpr (List.mem_cons_self ..)
  iintro ⟨#Hinv, #HinnerSpec⟩
  iapply (live_fn_spec_promotedCacheOuter_noSafePtrs arc_widePtrWf env TermPost N func lockName
    caches [entry] otherCaches entry retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb
    hwf (List.mem_cons_self ..) hperm hret_wf hu8_wf hunit_wf hLocalsValid hmax1 hNoSafe)
  isplitr; · iexact Hinv
  unfold livePromotedCacheOuterPrePost; imodintro
  iintro %tid %exits %callers %caller_fr %fr %nb %ub %caller_ret_ptr %ret_ptr %flagTmpPtr %up
    %⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs⟩ #Hinv' HL_tok Hbundle Hfuninit Hret_pts Hpost
  ihave Hinv_u := Hinv'; ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtr, hgetF, hinbF⟩, _⟩ := hentriesPtr entry hmem
  have hperm_cons : caches.Perm (entry :: otherCaches) := hperm
  ihave Hbun_perm := (cacheBundle_perm (fun e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f)) hperm_cons).1 $$ Hbundle
  icases (BigSepL.bigSepL_cons (Φ := fun _ e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hbun_perm with
    ⟨⟨%fInit, %hfInit, Htok⟩, Hother⟩
  let bb6Blk : BasicBlock := ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩
  let bb7Blk : BasicBlock := ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩
  let bb8Blk : BasicBlock := ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩
  have hblk6 : fr.func.blocks.get fr.next_block = some bb6Blk := by rw [hff, hfbb]; exact hbb6
  have heq6 : (fr.next_stmt == bb6Blk.statements.len) = true := by rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr] by simp]
  let th6 : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }
  have hfty6 : fr.func.locals.get flagTmpLoc = some (.Int cacheU8IntTy) := by rw [hff]; exact hwf.hloc_flag
  have hloc6 : fr.locals.get flagTmpLoc = some flagTmpPtr := by rw [hflocs]; exact IrisExt.specMap_get_insertOnly_self _ _ _
  have hinb0 : SpecInt.inBounds (flagPtr.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by simpa [Size.bytes, Size.ZERO] using hinbF
  have hptr0 : ({ addr := flagPtr.addr + Size.ZERO.bytes, provenance := flagPtr.provenance } : MrThinPtr) = flagPtr := by rcases flagPtr with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  let InnerSpec : IProp GF :=
    live_fn_spec env TermPost innerFn
      (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks))
      (fun ret_val => iprop(entry.P ret_val ∗ (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ OtherToks))
  let P6 : IProp GF := iprop(
    staticInitLockInv X86_64 N env lockName caches ∗ InnerSpec ∗ staticInitLockTok X86_64 env lockName ∗
    cacheEntryLockTok X86_64 env entry fInit ∗ OtherToks ∗
    place_pts_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
    live_frame_ret_pts X86_64 env fr ret_ptr entry.retTy ∗
    (∀ fr',
      ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = postStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
        fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
      staticInitLockTok X86_64 env lockName ∗ ([∗list] e ∈ [entry], cacheEntryReadyToPublish X86_64 env e) ∗
      OtherToks ∗ place_pts_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
      live_frame_ret_pts X86_64 env fr' ret_ptr entry.retTy -∗
      exits postStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }))
  iapply (cfg_region_wp_intrinsic env TermPost tid exits (callers ++ [caller_fr]) fr up bb6Blk
    .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (cacheBb 7) hblk6 heq6 rfl P6)
  · iintro HP6
    iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (threadWP env TermPost) TermPost tid th6 env
      .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (cacheBb 7) _ P6) $$ HP6
    iintro ⟨#Hinv6, #Hinner6, HL_tok6, Htok6, Hother6, Hfuninit6, Hret_pts6, Hpost6⟩
    ihave Hpl6 := wpi_evalPlace_local_pure env TermPost tid (callers ++ [caller_fr]) fr up flagTmpLoc (.Int cacheU8IntTy) flagTmpPtr hfty6 hloc6
    iapply IrisITree.wpi_wand $$ Hpl6; iintro %res_p %hres_p; subst hres_p; dsimp only
    rw [arcBox_mapStateM_cons]
    iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (th6.evalValueLang env (cachePtrExpr entry.flagName)))
    have hgp := iwp_evalValue_constant_globalPointer (GF := GF) (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th6 env
      { name := entry.flagName, offset := Size.ZERO } cacheRawPtrTy flagPtr hgetF hinb0
    rw [hptr0] at hgp; iapply IrisITree.wpi_wand; · (iapply hgp; itrivial)
    iintro %r1 %hr1; subst hr1; dsimp only
    simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; dsimp only
    ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid th6 env
      N lockName caches entry flagPtr fInit hmem hmax1 hgetF $$ [Htok6]; · iframe Hinv6 Htok6
    iapply IrisITree.wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Htok6'⟩; subst hr2; dsimp only
    iexists { th6 with stack := (callers ++ [caller_fr]) ++ [fr.jumpToBlock (cacheBb 7)] }
    isplitr; · (ipureintro; exact ⟨hu8_wf, Thread.jumpToBlock_append_singleton _ _ _ _ _⟩)
    isplitr; · (unfold val_valid; ipureintro; rcases hfInit with rfl | rfl | rfl <;> decide)
    isplitl [Hfuninit6]; · iexact Hfuninit6
    iintro Hfpts7; isplitr; · (ipureintro; rfl)
    let fr7 : StackFrame (BasicMem X86_64) := fr.jumpToBlock (cacheBb 7)
    have hblk7 : fr7.func.blocks.get fr7.next_block = some bb7Blk := by change fr.func.blocks.get (cacheBb 7) = _; rw [hff]; exact hbb7
    let P7 : IProp GF := iprop(
      InnerSpec ∗ place_pts X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int fInit) (.Int cacheU8IntTy) ∗
      staticInitLockTok X86_64 env lockName ∗ cacheEntryLockTok X86_64 env entry fInit ∗ OtherToks ∗
      live_frame_ret_pts X86_64 env fr ret_ptr entry.retTy ∗
      (∀ fr',
        ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
          fr'.next_block = postStartBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧
          fr'.locals = (SpecMap.mk [(retLocal, ret_ptr)]).insertOnly flagTmpLoc flagTmpPtr⌝ ∗
        staticInitLockTok X86_64 env lockName ∗ ([∗list] e ∈ [entry], cacheEntryReadyToPublish X86_64 env e) ∗
        OtherToks ∗ place_pts_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int cacheU8IntTy) ∗
        live_frame_ret_pts X86_64 env fr' ret_ptr entry.retTy -∗
        exits postStartBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }))
    iapply (cfg_region_wp_switch env TermPost tid exits (callers ++ [caller_fr]) fr7 up bb7Blk
      (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb hblk7 rfl rfl P7)
    · iintro ⟨#Hinner7, Hfpts7, HL_tok7, Htok7, Hother7, Hret_pts7, Hpost7⟩
      ihave Hldf := iwp_evalValue_load_local_noSafePtrs (threadWP env TermPost) NoErrPost tid
        { stack := (callers ++ [caller_fr]) ++ [fr7], state := .Enabled, unwind_payloads := up } env
        fr7 flagTmpLoc (.Int cacheU8IntTy) flagTmpPtr (.own 1) (.Int fInit)
        (Thread.curFrame_append_singleton _ _ _ _) hfty6 hloc6 hu8_wf (by cbv) $$ Hfpts7
      iapply IrisITree.wpi_wand $$ Hldf; iintro %res_f ⟨%hres_f, Hfpts7'⟩; subst hres_f
      iexists fInit, { stack := (callers ++ [caller_fr]) ++ [fr7.jumpToBlock (((SpecMap.empty.insert 0 (cacheBb 8)).2.get fInit).getD postStartBb)], state := .Enabled, unwind_payloads := up }
      isplitr; · (ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton _ _ _ _ _, rfl⟩)
      ihave Hfuninit7 := place_pts_to_uninit X86_64 env (cachePlace flagTmpPtr) (.own 1) (.Int fInit) (.Int cacheU8IntTy) $$ Hfpts7'
      rcases hfInit with rfl | hf12
      · rw [show ((SpecMap.empty.insert (0 : Int) (cacheBb 8)).2.get 0).getD postStartBb = cacheBb 8 by cbv]
        let fr8 : StackFrame (BasicMem X86_64) := fr7.jumpToBlock (cacheBb 8)
        have hblk8 : fr8.func.blocks.get fr8.next_block = some bb8Blk := by change fr.func.blocks.get (cacheBb 8) = _; rw [hff]; exact hbb8
        have hfty_ret8 : fr8.func.locals.get retLocal = some entry.retTy := by change fr.func.locals.get retLocal = _; rw [hff]; exact hwf.hloc_ret
        have hloc_ret8 : fr8.locals.get retLocal = some ret_ptr := by
          change fr.locals.get retLocal = _; rw [hflocs, IrisExt.specMap_get_insertOnly_ne _ hwf.hdist_rf.symm]
          simp [SpecMap.get, Std.ReflOrd.compare_self]
        iunfold live_frame_ret_pts at Hret_pts7
        icases Hret_pts7 with ⟨%rid, %rsz, %ral, %⟨_, hrprov, hrpos, hral, hrlay, hrinb⟩, Hrtok, Hrlive_uninit⟩
        iapply (live_wp_call_frame arc_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr8 up bb8Blk
          innerFnName (.Ptr .FnPtr) func.calling_convention [] retLocal postStartBb none innerFn innerFnPtr ret_ptr
          entry.retTy entry.retTy
          (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks))
          (fun ret_val => iprop(entry.P ret_val ∗ (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ OtherToks))
          hblk8 rfl rfl hfty_ret8 hloc_ret8 hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet rfl hAbi
          iprop(cacheEntryLockTok X86_64 env entry 0 ∗ OtherToks) iprop(emp) []
          (by iintro ⟨Ht, Ho⟩; iapply evalArgsWP_nil; dsimp only [listSep]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { itrivial }; isplitl [Ht Ho]; { isplitr; { ipureintro; rfl }; iframe Ht Ho }; itrivial)
          (by rw [hInnerArgs]; rfl) (by intro loc _ _ hm; rw [hInnerArgs] at hm; simp at hm))
        inext; isplitl [Hrlive_uninit]; · iexact Hrlive_uninit
        isplitl [Htok7 Hother7]; · iframe Htok7 Hother7
        isplitr; · iexact Hinner7
        iintro %ret_val _ ⟨#_, ⟨%fPub, %hfPub, Htok_after⟩, Hother_after⟩ Hret_val_live
        ihave Hrlive_uninit_after := live_place_pts_to_uninit env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val entry.retTy $$ Hret_val_live
        let fr_post : StackFrame (BasicMem X86_64) := fr8.jumpToBlock postStartBb
        iapply (cfg_region_wp_exit env TermPost tid exits postStartBb { stack := (callers ++ [caller_fr]) ++ [fr_post], state := .Enabled, unwind_payloads := up })
        isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_post .Enabled up)
        rw [show ((callers ++ [caller_fr]) ++ [fr_post] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_post] by simp]
        iapply Hpost7 $$ %fr_post; isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
        isplitl [HL_tok7]; · iexact HL_tok7
        isplitl [Htok_after]
        · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish X86_64 env e)).2
          unfold cacheEntryReadyToPublish; ileft; iexists fPub; isplitr; { ipureintro; exact hfPub }; iexact Htok_after
        isplitl [Hother_after]; · iexact Hother_after
        isplitl [Hfuninit7]; · iexact Hfuninit7
        unfold live_frame_ret_pts; iexists rid, rsz, ral
        have hloc_in_ret : fr_post.locals.get fr_post.func.ret = some ret_ptr := by
          change fr.locals.get fr.func.ret = some ret_ptr; rw [hff, hwf.hret]; exact hloc_ret8
        isplitr; · (ipureintro; exact ⟨hloc_in_ret, hrprov, hrpos, hral, hrlay, hrinb⟩)
        iframe Hrtok Hrlive_uninit_after
      · have hsw712 : ((SpecMap.empty.insert (0 : Int) (cacheBb 8)).2.get fInit).getD postStartBb = postStartBb := by rcases hf12 with rfl | rfl <;> cbv
        rw [hsw712]; let fr_post : StackFrame (BasicMem X86_64) := fr7.jumpToBlock postStartBb
        iapply (cfg_region_wp_exit env TermPost tid exits postStartBb { stack := (callers ++ [caller_fr]) ++ [fr_post], state := .Enabled, unwind_payloads := up })
        isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_post .Enabled up)
        rw [show ((callers ++ [caller_fr]) ++ [fr_post] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_post] by simp]
        iapply Hpost7 $$ %fr_post; isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
        isplitl [HL_tok7]; · iexact HL_tok7
        isplitl [Htok7]
        · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryReadyToPublish X86_64 env e)).2
          unfold cacheEntryReadyToPublish; ileft; iexists fInit; isplitr; { ipureintro; exact hf12 }; iexact Htok7
        isplitl [Hother7]; · iexact Hother7
        isplitl [Hfuninit7]; · iexact Hfuninit7
        iunfold live_frame_ret_pts at Hret_pts7; unfold live_frame_ret_pts
        dsimp only [fr_post, fr7, StackFrame.jumpToBlock]; iexact Hret_pts7
    · inext; dsimp only [P7]; iframe Hinner6 Hfpts7 HL_tok6 Htok6' Hother6 Hret_pts6 Hpost6
  · inext; dsimp only [P6]; iframe Hinv' HinnerSpec HL_tok Htok Hother Hfuninit Hret_pts Hpost

private theorem arcBox_cfg_region_wp_intrinsic_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr)
    (tmpLoc : LocalName) (tmpPtr : MrThinPtr) (tmpTy : MiniRust.Ty) (nb : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments (.Local tmpLoc) (some nb))
    (hfty : fr.func.locals.get tmpLoc = some tmpTy) (hloc : fr.locals.get tmpLoc = some tmpPtr)
    (htmp_wf : tmpTy.Wf X86_64 env.prog) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      WPi (embedLangStep tid
        (SpecList.mapStateM arguments ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64))
          fun arg th => th.evalValueLang env arg).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun (evalArgs, th2) =>
          WPi (embedLangStep tid (th2.evalIntrinsicLang env intrinsic evalArgs tmpTy).run) @>
            langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
            {{ fun (v, th3) =>
              iprop(⌜th3 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
                val_valid X86_64 env v tmpTy ∗ place_pts_uninit X86_64 env (cachePlace tmpPtr) (.own 1) tmpTy ∗
                (place_pts X86_64 env (cachePlace tmpPtr) (.own 1) v tmpTy -∗
                  cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) }} }}) :
    ▷ P ⊢@{IProp GF} cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iapply (cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk intrinsic arguments (.Local tmpLoc) nb hblk heq hterm P)
  iintro HP
  iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (threadWP env TermPost) TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env intrinsic arguments (.Local tmpLoc) nb _ P) $$ HP
  iintro HP
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up tmpLoc tmpTy tmpPtr hfty hloc
  iapply IrisITree.wpi_wand $$ Hpl; iintro %rp %hrp; subst hrp; dsimp only
  ihave Hargs := hstep $$ HP; iapply IrisITree.wpi_wand $$ Hargs
  iintro %ea; rcases ea with ⟨evalArgs, th2⟩; iintro Hintr; iapply IrisITree.wpi_wand $$ Hintr
  iintro %res; rcases res with ⟨v, th3⟩; iintro ⟨%hth3, Hvv, Hun, Hk⟩; subst hth3
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; · (ipureintro; exact ⟨htmp_wf, Thread.jumpToBlock_append_singleton _ _ _ _ _⟩)
  isplitl [Hvv]; { iexact Hvv }; isplitl [Hun]; { iexact Hun }
  iintro Hpts; isplitr; { ipureintro; rfl }; iapply Hk $$ Hpts

private theorem arc_sizedTypePropertiesLayout_inner_withExtra
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (Extra : IProp GF)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb : BbName)
    (uwBb : Option BbName) (fromSizeAlignFnName : FnName) (fromSizeAlignFn : Function) (szVal alVal : Int)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf X86_64 env.prog)
    (hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog) (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog)
    (hLocalsValid : func.localsValidSize X86_64 = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64))
    (hnoSafe : entry.retTy.hasNoSafePtrs = true) (hInitDiscard : entry.InitRes ⊢@{IProp GF} emp)
    (hbb_inner : func.blocks.get innerStartBb = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int szVal) u64Ty), .ByValue (.Constant (.Int alVal) u64Ty)] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩)
    (hbb_after : func.blocks.get afterCallBb = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩)
    (hbb_post : func.blocks.get postCallBb = some ⟨[], .Goto storeRetBb, .Regular⟩)
    (hsz_rep : u64IntTy.canRepresent szVal = true) (hal_rep : u64IntTy.canRepresent alVal = true)
    (hwf_usize : u64Ty.Wf X86_64 env.prog)
    (fsaPtr : MrThinPtr) (hFsaPtr : env.fn_ptrs.get fromSizeAlignFnName = some fsaPtr)
    (hFsaFrom : (env.fnFromPtr (.Ptr (fsaPtr.widen none))).run = .ret (.ok fromSizeAlignFn))
    (hFsaWf : Function.Wf X86_64 fromSizeAlignFn env.prog) (hFsaLocalsValid : fromSizeAlignFn.localsValidSize X86_64 = true)
    (hFsaConv : func.calling_convention = fromSizeAlignFn.calling_convention)
    (hFsaRet : fromSizeAlignFn.locals.get fromSizeAlignFn.ret = some entry.retTy)
    (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true)
    (a0 a1 : LocalName) (hFsaArgs : fromSizeAlignFn.args = [a0, a1])
    (hFsaA0 : fromSizeAlignFn.locals.get a0 = some u64Ty) (hFsaA1 : fromSizeAlignFn.locals.get a1 = some u64Ty) :
    staticInitLockInv X86_64 N env lockName caches ∗
      live_fn_spec env TermPost fromSizeAlignFn
        (fun args => iprop(⌜args = [(.Int szVal, u64Ty), (.Int alVal, u64Ty)]⌝ ∗ Extra))
        (fun rv => iprop(entry.P rv ∗ Extra)) ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0 ∗ Extra))
        (fun ret_val => iprop(entry.P ret_val ∗ (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub) ∗ Extra)) := by
  iintro ⟨#Hinv, #Hfsa⟩
  iapply (live_fn_spec_promotedCacheInner_fresh arc_widePtrWf env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1 Extra)
  isplitr; { iexact Hinv }
  isplitr; { iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost entry.retTy entry.P hnoSafe) }
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
    ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %_, %_, %hrlay⟩ #_ HinitRes Hextra Hret_pts Hk
  ihave _ := hInitDiscard $$ HinitRes
  ieval (unfold live_frame_ret_pts) at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  have hblk_in : fr_in.func.blocks.get fr_in.next_block = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int szVal) u64Ty), .ByValue (.Constant (.Int alVal) u64Ty)] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩ := by rw [hff, hfbb]; exact hbb_inner
  have heq_in : (fr_in.next_stmt == ([] : List MiniRust.Statement).length) = true := by rw [hfstmt]; rfl
  let th_in : Thread (BasicMem X86_64) := { stack := (callers ++ [caller_fr]) ++ [fr_in], state := .Enabled, unwind_payloads := up }
  have hcur_in : th_in.curFrame = .ret fr_in := Thread.curFrame_append_singleton _ _ _ _
  have hfty_ret : fr_in.func.locals.get retLocal = some entry.retTy := by rw [hff]; exact hwf.hloc_ret
  have hloc_ret : fr_in.locals.get retLocal = some ret_ptr := by rw [hflocs]; simp [SpecMap.get, Std.ReflOrd.compare_self]
  let Pre_fsa : SpecList (MrValue × MiniRust.Ty) → IProp GF := fun args => iprop(⌜args = [(.Int szVal, u64Ty), (.Int alVal, u64Ty)]⌝ ∗ Extra)
  let Post_fsa : MrValue → IProp GF := fun rv => iprop(entry.P rv ∗ Extra)
  have hplace_eq0 : ({ ptr := ret_ptr.widen none, aligned := true } : MrPlace) = cachePlace ret_ptr := rfl
  let P_in : IProp GF := iprop(live_fn_spec env TermPost fromSizeAlignFn Pre_fsa Post_fsa ∗
    stackSlotTok X86_64 rid' .Stack ret_ptr.addr rsz' ral' ∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) entry.retTy ∗
    Extra ∗
    (∀ fr' retVal, ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧ fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
      stackSlotTok X86_64 rid .Stack ret_ptr.addr rsz ral ∗ live_place_pts X86_64 env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗ entry.P retVal ∗ Extra -∗
      exits storeRetBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }))
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (cfg_region_wp_call_live arc_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr_in up _
    (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
    [.ByValue (.Constant (.Int szVal) u64Ty), .ByValue (.Constant (.Int alVal) u64Ty)] (.Local retLocal) afterCallBb uwBb
    fromSizeAlignFn Pre_fsa Post_fsa P_in hblk_in heq_in rfl)
  · iintro HP_in
    iapply (wpi_apply_frame_emp P_in (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_in env retLocal fr_in entry.retTy ret_ptr hcur_in hfty_ret hloc_ret)) $$ HP_in
    intro ((rp, rt), th_a); iintro ⟨%hp_a, #Hfsa_a, Hrtok_a, Hrlive_a, Hextra_a, Hk_a⟩
    rcases Prod.mk.inj hp_a with ⟨hpt_a, rfl⟩; rcases Prod.mk.inj hpt_a with ⟨rfl, rfl⟩
    isplitl [Hrlive_a]; { iexact Hrlive_a }; iintro Hrlive_b
    iapply (wpi_apply_frame_emp P_in (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_in env fromSizeAlignFnName (.Ptr .FnPtr) fsaPtr hFsaPtr)) $$ [Hrtok_a Hrlive_b Hextra_a Hk_a]
    · intro ((fv, ft), th_b); iintro ⟨%hp_b, #Hfsa_b, Hrtok_b, Hrlive_b, Hextra_b, Hk_b⟩
      rcases Prod.mk.inj hp_b with ⟨hvt_b, rfl⟩; rcases Prod.mk.inj hvt_b with ⟨rfl, _⟩
      isplitr; { ipureintro; exact hFsaFrom }; iapply evalArgsWP_byValue_const_int
      · iapply evalArgsWP_byValue_const_int; iapply evalArgsWP_nil
        iexists entry.retTy, ret_ptr, (callers ++ [caller_fr]), fr_in, up
        isplitr
        · ipureintro; refine ⟨hFsaWf, hFsaLocalsValid, hFsaConv, hFsaRet, hAbi, by simp [hFsaArgs], ?_, rfl, rfl⟩
          intro loc cval cty hmem_a; simp only [hFsaArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hmem_a
          rcases hmem_a with heq | heq
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨_, hFsaA0, std_abi_self_u64, hwf_usize⟩
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨_, hFsaA1, std_abi_self_u64, hwf_usize⟩
        isplitr; { simp only [listSep]; isplitr; { unfold val_valid; ipureintro; exact hsz_rep }; isplitr; { unfold val_valid; ipureintro; exact hal_rep }; itrivial }
        isplitr; { iexact Hfsa_b }
        isplitl [Hextra_b]; { dsimp only [Pre_fsa]; isplitr; { ipureintro; rfl }; iexact Hextra_b }
        isplitl [Hrlive_b]; { iexact Hrlive_b }
        iintro %retVal %th_after %hjmp_after ⟨#HP_val, Hextra_out⟩ Hret_live
        have hth_after_eq : th_after = { stack := callers ++ [caller_fr, fr_in.jumpToBlock afterCallBb], state := .Enabled, unwind_payloads := up } := by
          have hj := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_in .Enabled up afterCallBb; rw [hj] at hjmp_after; cases hjmp_after; simp
        rw [hth_after_eq, show (callers ++ [caller_fr, fr_in.jumpToBlock afterCallBb] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in.jumpToBlock afterCallBb] by simp]
        let fr_ac : StackFrame (BasicMem X86_64) := fr_in.jumpToBlock afterCallBb
        have hblk_ac : fr_ac.func.blocks.get fr_ac.next_block = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ := by change fr_in.func.blocks.get afterCallBb = _; rw [hff]; exact hbb_after
        have hloc_ac : fr_ac.locals.get retLocal = some ret_ptr := by change fr_in.locals.get retLocal = _; exact hloc_ret
        iapply (live_wp_validate_local_noSafePtrs arc_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr_ac up
          ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ retLocal false entry.retTy ret_ptr retVal hblk_ac rfl rfl hfty_ret hloc_ac hret_wf hnoSafe)
        inext; isplitl [Hret_live]; { iexact Hret_live }; iintro Hret_live'
        let fr_ac1 : StackFrame (BasicMem X86_64) := { fr_ac with next_stmt := fr_ac.next_stmt + 1 }
        iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_ac1 up ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ postCallBb hblk_ac rfl rfl)
        inext; let fr_p : StackFrame (BasicMem X86_64) := fr_ac1.jumpToBlock postCallBb
        have hblk_p : fr_p.func.blocks.get fr_p.next_block = some ⟨[], .Goto storeRetBb, .Regular⟩ := by change fr_in.func.blocks.get postCallBb = _; rw [hff]; exact hbb_post
        iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_p up ⟨[], .Goto storeRetBb, .Regular⟩ storeRetBb hblk_p rfl rfl)
        inext; let fr_sr : StackFrame (BasicMem X86_64) := fr_p.jumpToBlock storeRetBb
        have hrid_eq : rid' = rid := by rw [hrprov] at hrprov'; cases hrprov'; rfl
        have hsz_eq : rsz' = rsz := by rw [hrlay] at hrlay'; cases hrlay'; rfl
        have hal_eq : ral' = ral := by rw [hrlay] at hrlay'; cases hrlay'; rfl
        subst hrid_eq hsz_eq hal_eq
        ihave Hret_live'' := (show live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retVal entry.retTy ⊢@{IProp GF}
            live_place_pts X86_64 env (cachePlace ret_ptr) (.own 1) retVal entry.retTy from by rw [hplace_eq0]) $$ Hret_live'
        iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
        isplitr; { ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up }
        rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_sr] by simp]
        iapply Hk_b $$ %fr_sr %retVal
        isplitr; { ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩ }
        isplitl [Hrtok_b]; { iexact Hrtok_b }; isplitl [Hret_live'']; { iexact Hret_live'' }
        isplitr [Hextra_out]; { iexact HP_val }; iexact Hextra_out
    · dsimp only [P_in]; iframe Hfsa_a Hrtok_a Hrlive_b Hextra_a Hk_a
  · inext; dsimp only [P_in]; iframe Hfsa Hrtok Hrlive_uninit Hextra Hk

/-! ### 4-Cache `ZstConst` Shim -/

private theorem arc_zstConstInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (func : Function) (lockName zstGlobName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF)
    (pointee : PointeeInfo) (rawTy : MiniRust.Ty)
    (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hinh_pt : pointee.inhabited = true)
    (hraw : rawTy = cacheRawPtrTy) (hretTy : entry.retTy = .Ptr (.Ref .Immutable pointee))
    (hInitRes_ent : entry.InitRes ⊢@{IProp GF} promotedZstConstInitRes env zstGlobName)
    (hP : entry.P = promotedZstConstPred env zstGlobName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc
      entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf X86_64 env.prog)
    (hu8_wf : (Ty.Int cacheU8IntTy).Wf X86_64 env.prog) (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog)
    (hLocalsValid : func.localsValidSize X86_64 = true)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨
      [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Tuple [] MiniRust.unitTy),
       .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Ref .Immutable pointee))],
      .Goto storeRetBb, .Regular⟩) :
    staticInitLockInv X86_64 N env lockName caches ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env entry fPub)) := by
  iintro #Hinv
  iapply (live_fn_spec_promotedCacheInner_fresh_noExtra arc_widePtrWf env TermPost N func lockName caches entry
    retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; { iexact Hinv }; isplitr; { rw [hretTy, hP]; iapply (promotedZstConst_cacheCheckDerefProp env TermPost zstGlobName pointee hlay_pt) }
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
    ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %_, %_, %hrlay⟩ #_ HinitRes _ Hret_pts Hk
  ihave HinitRes' := hInitRes_ent $$ HinitRes; ieval (unfold promotedZstConstInitRes) at HinitRes'
  icases HinitRes' with ⟨%_, %zstPtr, %⟨hgetZ, _, hinbZ, hnzZ⟩, Hzuninit, #Hzinb⟩
  ieval (unfold live_frame_ret_pts) at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  let blk0 : BasicBlock := ⟨
    [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Tuple [] MiniRust.unitTy),
     .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Ref .Immutable pointee))],
    .Goto storeRetBb, .Regular⟩
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; exact hbb_inner
  have hne0 : (fr_in.next_stmt == blk0.statements.len) = false := by rw [hfstmt]; rfl
  have hst0 : blk0.statements.indexAtM fr_in.next_stmt =
      .ret (.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Tuple [] MiniRust.unitTy)) := by rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (live_wp_assign_zst_global_unit arc_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr_in up blk0
    zstGlobName rawTy zstPtr hblk0 hne0 hst0 hraw hgetZ hinbZ hunit_wf)
  inext; isplitl [Hzuninit]; { iexact Hzuninit }; iintro Hzpts
  ihave #Hzpts_disc := (live_place_pts_zst_change_dfrac env (cachePlace zstPtr) (.own 1) .discard unitValue MiniRust.unitTy Align.ONE arc_unit_layout).mp $$ Hzpts
  let fr1 : StackFrame (BasicMem X86_64) := { fr_in with next_stmt := fr_in.next_stmt + 1 }
  have hne1 : (fr1.next_stmt == blk0.statements.len) = false := by change (fr_in.next_stmt + 1 == 2) = false; rw [hfstmt]; rfl
  have hst1 : blk0.statements.indexAtM fr1.next_stmt =
      .ret (.Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) MiniRust.unitTy) (.Ref .Immutable pointee))) := by
    change blk0.statements.indexAtM (fr_in.next_stmt + 1) = _; rw [hfstmt]; rfl
  have hfty_ret : fr1.func.locals.get retLocal = some (.Ptr (.Ref .Immutable pointee)) := by change fr_in.func.locals.get retLocal = _; rw [hff, ← hretTy]; exact hwf.hloc_ret
  have hloc_ret : fr1.locals.get retLocal = some ret_ptr := by change fr_in.locals.get retLocal = _; rw [hflocs]; simp [SpecMap.get, Std.ReflOrd.compare_self]
  have hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf X86_64 env.prog := by rw [← hretTy]; exact hret_wf
  ihave Hrlive_uninit' := (show live_place_pts_uninit X86_64 env (cachePlace ret_ptr) (.own 1) entry.retTy ⊢@{IProp GF}
      live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) from by rw [hretTy]) $$ Hrlive_uninit
  iapply (live_wp_assign_addrOf_zst_global_shr_uninit arc_widePtrWf env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk0
    retLocal zstGlobName rawTy pointee ret_ptr zstPtr hblk0 hne1 hst1 hfty_ret hloc_ret hraw hgetZ hinbZ hnzZ hlay_pt hinh_pt hwf_ref)
  inext; isplitl [Hrlive_uninit']; { iexact Hrlive_uninit' }; isplitr; { iexact Hzpts_disc }; isplitr; { iexact Hzinb }; iintro Hret_pts1
  let fr2 : StackFrame (BasicMem X86_64) := { fr1 with next_stmt := fr1.next_stmt + 1 }
  have heq2 : (fr2.next_stmt == blk0.statements.len) = true := by change (fr_in.next_stmt + 1 + 1 == 2) = true; rw [hfstmt]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr2 up blk0 storeRetBb hblk0 heq2 rfl)
  inext; let fr_sr : StackFrame (BasicMem X86_64) := fr2.jumpToBlock storeRetBb
  have hrid_eq : rid' = rid := by rw [hrprov] at hrprov'; cases hrprov'; rfl
  have hsz_eq : rsz' = rsz := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  have hal_eq : ral' = ral := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  subst hrid_eq hsz_eq hal_eq
  have hplace_eq : ({ ptr := ret_ptr.widen none, aligned := true } : MrPlace) = cachePlace ret_ptr := rfl
  ihave Hret_pts2 := (show live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (zstPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) ⊢@{IProp GF}
      live_place_pts X86_64 env (cachePlace ret_ptr) (.own 1) (.Ptr (zstPtr.widen none)) entry.retTy from by rw [hplace_eq, ← hretTy]) $$ Hret_pts1
  iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
  isplitr; { ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up }
  rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(.Ptr (zstPtr.widen none))
  isplitr; { ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩ }
  isplitl [Hrtok]; { iexact Hrtok }; isplitl [Hret_pts2]; { iexact Hret_pts2 }
  isplitr
  · rw [hP]; unfold promotedZstConstPred; iexists zstPtr
    isplitr; { ipureintro; exact ⟨rfl, hgetZ, hinbZ, hnzZ⟩ }; isplitr; { iexact Hzpts_disc }; iexact Hzinb
  · itrivial

arc_norm_bb zci_entryBb := zstConstInnerMfnFast.start
arc_norm_bb zci_checkBb := callNextBb (bbAt zstConstInnerMfnFast zci_entryBb)
arc_norm_bb zci_goBb := ((switchInfo (bbAt zstConstInnerMfnFast zci_checkBb)).1.get 0).getD dfltBb
arc_norm_bb zci_cachedBb := (switchInfo (bbAt zstConstInnerMfnFast zci_checkBb)).2
arc_norm_bb zci_innerStartBb := gotoBb (bbAt zstConstInnerMfnFast zci_goBb)
arc_norm_bb zci_storeRetBb := gotoBb (bbAt zstConstInnerMfnFast zci_innerStartBb)
arc_norm_bb zci_doneRetBb := callNextBb (bbAt zstConstInnerMfnFast zci_storeRetBb)
arc_norm_loc zci_flagIn := (slLocs (bbAt zstConstInnerMfnFast zci_entryBb).statements)[0]?.getD dfltLoc
arc_norm_loc zci_unitIn := (slLocs (bbAt zstConstInnerMfnFast zci_storeRetBb).statements)[0]?.getD dfltLoc
arc_norm_bb zco_postStartBb := callNextBb (bbAt zstConstOuterMfnFast (cacheBb 8))
arc_norm_bb zco_unlockBb := callNextBb (bbAt zstConstOuterMfnFast zco_postStartBb)
arc_norm_loc zco_flagOut := (slLocs (bbAt zstConstOuterMfnFast (cacheBb 0)).statements)[0]?.getD dfltLoc
arc_norm_loc zco_unitOut := (slLocs (bbAt zstConstOuterMfnFast zco_postStartBb).statements)[0]?.getD dfltLoc

theorem arc_zstConstOuter_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let caches := [arcLayoutCacheEntry (GF := GF) idLay, arcZstCacheEntry (GF := GF) env idZst,
      arcIsizeMaxCacheEntry (GF := GF) idIsize, arcUsizeMaxCacheEntry (GF := GF) idUsize]
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName caches ⊢@{IProp GF}
      live_fn_spec env TermPost zstConstOuterMfn (fun args => iprop(⌜args = []⌝)) (promotedZstConstPred env arcZstTargetGlobName) := by
  intro caches; rw [zstConstOuterMfn_fast_eq]
  change _ ⊢@{IProp GF} live_fn_spec env TermPost zstConstOuterMfnFast (fun args => iprop(⌜args = []⌝)) (arcZstCacheEntry env idZst).P
  iintro #Hinv
  obtain ⟨pIn, hpIn, hfrIn, hwfIn, hvszIn⟩ := arc_dom_resolve env hpc hdom zstConstInnerName zstConstInnerMfnFast (by sc)
  have hgref_wf : stdGlobalRefTy.Wf X86_64 env.prog := hpc ▸ arc_stdGlobalRefTy_wf
  have hu8_wf : (Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := arc_unit_wf env.prog
  have hmemZ : arcZstCacheEntry (GF := GF) env idZst ∈ caches := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hinner_wf : PromotedCacheInnerWf zstConstInnerMfnFast arcZstFlagGlobName arcZstBufGlobName stdGlobalRefTy
      zstConstInnerMfnFast.ret zci_flagIn zci_unitIn zci_entryBb zci_checkBb zci_goBb zci_storeRetBb zci_doneRetBb zci_cachedBb zci_innerStartBb :=
    ⟨by sc, rfl, rfl, by sc, by sc, by sc, by dc, by dc, by dc, by sc, by sc, by sc, by sc, by sc, by sc⟩
  ihave #Hinner := arc_zstConstInner_live_fn_spec env TermPost arcCacheN zstConstInnerMfnFast
    arcLockGlobName arcZstTargetGlobName caches (arcZstCacheEntry env idZst)
    unitPointee cacheRawPtrTy zstConstInnerMfnFast.ret zci_flagIn zci_unitIn
    zci_entryBb zci_checkBb zci_goBb zci_storeRetBb zci_doneRetBb zci_cachedBb zci_innerStartBb
    rfl rfl rfl rfl (by unfold arcZstCacheEntry; dsimp only; iintro ⟨_, H⟩; iexact H) rfl hinner_wf hmemZ
    hgref_wf hu8_wf hunit_wf hvszIn (by dc) (by sc) $$ Hinv
  have hvszOut := (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get zstConstOuterName = some zstConstOuterMfnFast)).2
  have houter_wf : PromotedCacheOuterWf zstConstOuterMfnFast arcLockGlobName arcZstFlagGlobName arcZstBufGlobName
      stdGlobalRefTy zstConstOuterMfnFast.ret zco_flagOut zco_unitOut (cacheBb 6) zco_postStartBb zco_unlockBb [arcZstFlagGlobName] :=
    ⟨by sc, by sc, rfl, by sc, by sc, by sc, by dc, by dc, by dc,
      by sc, by sc, by sc, by sc, by sc, by sc, ⟨⟨zco_unlockBb, by sc, .nil _ rfl⟩, by sc⟩⟩
  iapply (live_fn_spec_promotedZstConst_outer arc_widePtrWf env TermPost arcCacheN
    zstConstOuterMfnFast arcLockGlobName arcZstTargetGlobName caches (arcZstCacheEntry env idZst) unitPointee
    zstConstInnerName zstConstInnerMfnFast zstConstOuterMfnFast.ret zco_flagOut zco_unitOut zco_postStartBb zco_unlockBb rfl rfl rfl
    houter_wf hmemZ (by sc) (by sc) (by sc) hgref_wf hu8_wf hunit_wf hvszOut (by dc)
    pIn hpIn hfrIn hwfIn hvszIn (by sc) (by sc) std_abi_self_ref_global (by sc))
  iframe Hinv Hinner

/-! ### 4-Cache `usize::MAX` & `isize::MAX` Shims -/

arc_def_shim_fn isizeMaxInnerName isizeMaxInnerMfn := callCallee (bbAt isizeMaxCacheMfnFast (cacheBb 8))
arc_def_shim_fn usizeMaxInnerName usizeMaxInnerMfn := callCallee (bbAt isizeMaxInnerMfn (cacheBb 1))
arc_norm_bbs imi_bb isizeMaxInnerMfn [0, 1, 4, 5, 6, 7, 8, 9, 10]

private theorem arc_usizeMaxInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (idLay idZst idIsize idUsize : AllocId) (Extra : IProp GF := emp) :
    let eL := arcLayoutCacheEntry (GF := GF) idLay; let eZ := arcZstCacheEntry (GF := GF) env idZst
    let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize; let eU := arcUsizeMaxCacheEntry (GF := GF) idUsize
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost usizeMaxInnerMfn
        (fun args => iprop(⌜args = []⌝ ∗ (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fIn) ∗ Extra))
        (fun ret_val => iprop(⌜ret_val = .Int 18446744073709551615⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ Extra)) := by
  intro eL eZ eI eU
  have hwf132 := function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get usizeMaxInnerName = some usizeMaxInnerMfn)
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ arc_unit_wf _
  have hret_wf : eU.retTy.Wf X86_64 env.prog := hpc ▸ arc_u64_wf _
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by dc
  have hmemU : eU ∈ [eL, eZ, eI, eU] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  have hwfU : PromotedCacheInnerWf usizeMaxInnerMfn eU.flagName eU.retBufName eU.retTy
      (ln 0) (ln 1) (ln 2) (cacheBb 1) (cacheBb 2) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 0) := by
    dsimp only [eU, arcUsizeMaxCacheEntry]
    exact ⟨by sc, rfl, rfl, rfl, rfl, rfl, by dc, by dc, by dc, by sc, rfl, rfl, by sc, rfl, rfl⟩
  change _ ⊢@{IProp GF} live_fn_spec env TermPost usizeMaxInnerMfn _ (fun ret_val => iprop(eU.P ret_val ∗
    (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ Extra))
  iintro #Hinv
  iapply (live_fn_spec_promotedCacheInner arc_widePtrWf env TermPost arcCacheN usizeMaxInnerMfn
    arcLockGlobName [eL, eZ, eI, eU] eU (ln 0) (ln 1) (ln 2) (cacheBb 1) (cacheBb 2) (cacheBb 3) (cacheBb 4) (cacheBb 5) (cacheBb 6) (cacheBb 0)
    hwfU hmemU hret_wf hu8_wf hunit_wf hwf132.2 hmax1 Extra)
  isplitr; { iexact Hinv }
  isplitr; { iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost eU.retTy eU.P (by dsimp only [eU, arcUsizeMaxCacheEntry]; exact arc_u64_noSafePtrs)) }
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
    %⟨hff, hfspa, hfbb, hfstmt, hfex, hflocs, hrprov, _, _, hrlay⟩ #_ _ Hextra Hret_pts Hk
  iunfold live_frame_ret_pts at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  have hrid_eq : rid' = rid := by rw [hrprov] at hrprov'; cases hrprov'; rfl
  have hsz_eq : rsz' = rsz := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  have hal_eq : ral' = ral := by rw [hrlay] at hrlay'; cases hrlay'; rfl
  subst hrid_eq hsz_eq hal_eq; let blk0 := bbAt usizeMaxInnerMfn (cacheBb 0)
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; rfl
  have hne0 : (fr_in.next_stmt == blk0.statements.len) = false := by rw [hfstmt]; rfl
  have hst0 : blk0.statements.indexAtM fr_in.next_stmt =
      .ret (.Assign (.Local (ln 0)) (.UnOp (.Int .BitNot) (.Constant (.Int 0) u64Ty))) := by rw [hfstmt]; rfl
  have hfty0 : fr_in.func.locals.get (ln 0) = some u64Ty := by rw [hff]; rfl
  have hloc0 : fr_in.locals.get (ln 0) = some ret_ptr := by rw [hflocs]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem X86_64))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (arcBox_assign_pure_uninit env TermPost tid exits (callers ++ [caller_fr]) fr_in up blk0
    (ln 0) (.UnOp (.Int .BitNot) (.Constant (.Int 0) u64Ty)) u64Ty (.Int 18446744073709551615) ret_ptr
    hblk0 hne0 hst0 hfty0 hloc0 (by dsimp only [eU, arcUsizeMaxCacheEntry] at hret_wf; exact hret_wf)
    (fun th => by
      rw [Thread.evalValueLang.eq_def]; dsimp only; rw [Thread.evalValueLang.eq_def]
      dsimp only [GlobalEnv.evalConstant, GlobalEnv.evalUnOpLang, Bind.bind, Pure.pure,
        ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift,
        liftM, monadLift, MonadLift.monadLift, Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
      have hev : GlobalEnv.evalIntUnOp .BitNot 0 u64IntTy = .ret (.ok 18446744073709551615) := by cbv
      rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
      have hchk : env.checkValue (.Int 18446744073709551615) (.Int u64IntTy) = .ret (.ok ()) := by
        rw [GlobalEnv.checkValue.eq_def]; dsimp only
        have hrep : u64IntTy.canRepresent 18446744073709551615 = true := by dc
        rw [hrep]; rfl
      rw [hchk]; rfl)
    (by unfold val_valid; ipureintro; dc))
  inext; isplitl [Hrlive_uninit]; · (dsimp only [eU, arcUsizeMaxCacheEntry]; iexact Hrlive_uninit)
  iintro Hret_live
  let fr1 : StackFrame (BasicMem X86_64) := { fr_in with next_stmt := fr_in.next_stmt + 1 }
  have heq1 : (fr1.next_stmt == blk0.statements.len) = true := by change (fr_in.next_stmt + 1 == 1) = true; rw [hfstmt]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk0 (cacheBb 4) hblk0 heq1 rfl)
  inext
  let fr_sr : StackFrame (BasicMem X86_64) := fr1.jumpToBlock (cacheBb 4)
  iapply (cfg_region_wp_exit env TermPost tid exits (cacheBb 4)
    { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
  isplitr; · (ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up)
  rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem X86_64))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(.Int 18446744073709551615)
  isplitr; · (ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩)
  isplitl [Hrtok]; · iexact Hrtok
  isplitl [Hret_live]; · (dsimp only [eU, arcUsizeMaxCacheEntry, cachePlace]; iexact Hret_live)
  isplitr; · (dsimp only [eU, arcUsizeMaxCacheEntry]; ipureintro; rfl)
  iexact Hextra

@[reducible] private def arcLiveLocalsMap {b : LocalName} {m : SpecMap LocalName MrThinPtr}
    {l : List (LocalName × MrThinPtr)} (_ : LiveLocals b m l) : SpecMap LocalName MrThinPtr := m

private theorem arc_isizeMaxInner_cached_branch {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locals : SpecMap LocalName MrThinPtr) (ret_ptr pt5 : MrThinPtr) (id0 id5 : AllocId)
    (idIsize : AllocId) (fIn : Int) (hf12 : fIn = 1 ∨ fIn = 2)
    (TokU Extra : IProp GF)
    (hwf_i64 : stdI64Ty.Wf X86_64 env.prog)
    (hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog)
    (hlive : LiveLocals (ln 1) (fr_locals.insertOnly (ln 5) pt5) [((ln 5), pt5), (isizeMaxInnerMfn.ret, ret_ptr)])
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov5 : pt5.provenance = some (id5, ())) :
    let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize
    let Post119 : MrValue → IProp GF := fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
      (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ Extra);
    live_place_pts X86_64 env (cachePlace pt5) (.own 1) (.Int fIn) (.Int cacheU8IntTy) -∗
    stackSlotTok X86_64 id5 .Stack pt5.addr (Size.fromBytesConst 1) Align.ONE -∗
    cacheEntryLockTok X86_64 env eI fIn -∗
    TokU -∗ Extra -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty -∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post119 ret_val -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := isizeMaxInnerMfn, locals := fr_locals.insertOnly (ln 5) pt5,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := cacheBb 6, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  intro eI Post119
  have hf0 : isizeMaxInnerMfn.locals.get (ln 0) = some stdI64Ty := rfl
  have hf5 : isizeMaxInnerMfn.locals.get (ln 5) = some (.Int cacheU8IntTy) := rfl
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hlay_u8 : (MiniRust.Ty.Int cacheU8IntTy).layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by dc
  have hbb6 : isizeMaxInnerMfn.blocks.get (cacheBb 6) = some imi_bb6 := by sc
  have hbb10 : isizeMaxInnerMfn.blocks.get (cacheBb 10) = some imi_bb10 := by sc
  have hge5 : compare (ln 1) (ln 5) ≠ .gt := (by dc); have hne05 : ln 0 ≠ ln 5 := (by dc); let t5 := ln 5
  iintro Hp5 Htok5 HtokI HtokU Hextra Htok0 Hun0 Hdst Hcont
  have hsw12 : (((switchInfo imi_bb6).1.get fIn).getD (cacheBb 10)) = cacheBb 10 := by
    rcases hf12 with rfl | rfl <;> dc
  iapply (std_live_wp_switch_int (d := fIn) (fallback := cacheBb 10) (target := cacheBb 10))
  { exact hbb6 }; { rfl }; { rfl }; { exact hsw12 }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hu8_wf }
  inext; isplitl [Hp5]; { iexact Hp5 }; iintro Hp5; dsimp only [StackFrame.jumpToBlock]
  arc_sd_hb hlive Htok5 Hp5 at t5 with hbb10, hf5
  icases (cacheEntryLockTok_published_witness env eI fIn hf12) $$ HtokI with
    ⟨HtokI_c, %retBufPtr_c, %v_c, %⟨hgetB_c, hinbB_c⟩, #Hro_c, _, #HP_c⟩
  ihave %hvc_eq :=
    (show eI.P v_c ⊢@{IProp GF} ⌜v_c = .Int 9223372036854775807⌝ from by dsimp only [eI, arcIsizeMaxCacheEntry]; exact .rfl) $$ HP_c
  subst hvc_eq; iunfold global_ro_pts at Hro_c; icases Hro_c with ⟨%_, #Hro_pts⟩
  ieval (dsimp only [eI, arcIsizeMaxCacheEntry]) at Hro_pts
  icases place_pts_decode (GF := GF) X86_64 env (cachePlace retBufPtr_c) .discard (.Int 9223372036854775807) stdI64Ty $$ Hro_pts with
    ⟨%_, %_, Hraw_b, #_⟩
  iunfold place_pts_raw at Hraw_b
  icases Hraw_b with ⟨%_, %_, %_, %_, %_, %_, %sz_b, %al_b, %⟨_, _, _, hblopt, _, hal_b, _⟩, #_, _⟩
  have hal_eq_b : al_b = arcAl8 := (LayoutStrategy.Sized.inj (Option.some.inj (hblopt.symm.trans hlay_i64))).2
  subst hal_eq_b
  have hplace_bc : ({ ptr := retBufPtr_c.widen none, aligned := arcAl8.isAligned (retBufPtr_c.widen none).thin_pointer.addr } : MrPlace) = cachePlace retBufPtr_c := by
    simp only [cachePlace, ThinPointer.widen] at hal_b ⊢; simp [hal_b]
  have hinbBc0 : SpecInt.inBounds (retBufPtr_c.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbB_c
  have hptrBc0 : ({ addr := retBufPtr_c.addr + Size.ZERO.bytes, provenance := retBufPtr_c.provenance } : MrThinPtr) = retBufPtr_c := by
    rcases retBufPtr_c with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hloc0_10 := hlive.get (by live_mem : (ln 0, ret_ptr) ∈ _)
  let Kcaller : IProp GF := iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
    Post119 ret_val -∗
    live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
    threadWP env TermPost tid caller_th')
  let P10 : IProp GF := iprop(
    place_pts X86_64 env (cachePlace retBufPtr_c) .discard (.Int 9223372036854775807) stdI64Ty ∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    cacheEntryLockTok X86_64 env eI fIn ∗ TokU ∗ Extra ∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗ Kcaller)
  iapply (live_wp_assign_place_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up imi_bb10
    (.Local (ln 0)) (.Load (.Deref (cachePtrExpr eI.retBufName) stdI64Ty)) P10 hbb10 rfl rfl)
  · iintro HP10
    iapply (wpi_apply_frame_emp P10
      (wpi_evalPlace_local_pure env TermPost tid (callers ++ [caller_fr]) _ up (ln 0) stdI64Ty ret_ptr hf0 hloc0_10)) $$ HP10
    intro ((rp0, rt0), th10_a)
    iintro ⟨%hrp0, Hro_pts10, Hun0, HtokI_c, HtokU, Hextra, Htok0, Hdst, Hcont⟩
    rcases Prod.mk.inj hrp0 with ⟨hrp0_pt, rfl⟩; rcases Prod.mk.inj hrp0_pt with ⟨rfl, rfl⟩; dsimp only
    iapply (iwp_evalValue_load_noSafePtrs (threadWP env TermPost) NoErrPost tid _ env (.Deref (cachePtrExpr eI.retBufName) stdI64Ty) _ P10)
    · iintro ⟨Hro_pts10, Hun0, HtokI_c, HtokU, Hextra, Htok0, Hdst, Hcont⟩
      iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env (cachePtrExpr eI.retBufName) stdI64Ty _ P10)
      · iintro ⟨Hro_pts10, Hun0, HtokI_c, HtokU, Hextra, Htok0, Hdst, Hcont⟩
        iapply IrisITree.wpi_wand
        · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
            { name := eI.retBufName, offset := Size.ZERO } cacheRawPtrTy retBufPtr_c hgetB_c hinbBc0); itrivial
        iintro %rbc %hrbc; rw [hptrBc0] at hrbc; subst hrbc; dsimp only
        iexists retBufPtr_c.widen none, .Raw .None, (.Sized arcSz8 arcAl8), arcAl8
        isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 stdI64Ty _ hlay_i64, rfl⟩)
        rw [hplace_bc]; iexists .discard, (.Int 9223372036854775807)
        isplitr; { ipureintro; exact ⟨hwf_i64, by cbv⟩ }; isplitl [Hro_pts10]; { iexact Hro_pts10 }; iintro _
        isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_i64⟩ }; isplitl [Hun0]; { iexact Hun0 }
        isplitr; { unfold val_valid; ipureintro; dc }; iintro Hp0
        iexists (callers ++ [caller_fr]),
          { func := isizeMaxInnerMfn, locals := arcLiveLocalsMap hlive,
            stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
            next_block := cacheBb 10, next_stmt := 0 + 1, extra := () }
        isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        iapply (live_wp_return_fn_live arc_widePtrWf (Post := Post119))
        { exact hbb10 }; { rfl }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
        { apply hlive.perm_ret []; { live_mem }; { rw [std_removeLocal_cons_eq, std_removeLocal_nil] } }
        { exact hprov0 }; { exact hlay_i64 }; { exact hwf_i64 }; { cbv }
        isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
        isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
        isplitr [HtokI_c HtokU Hextra]; { dsimp only [listSep]; itrivial }
        dsimp only [Post119]; isplitr; { ipureintro; rfl }
        isplitl [HtokI_c]; { iexists fIn; isplitr; { ipureintro; exact hf12 }; iexact HtokI_c }
        iframe HtokU Hextra
      · dsimp only [P10]; iframe Hro_pts10 Hun0 HtokI_c HtokU Hextra Htok0 Hdst Hcont
    · dsimp only [P10]; iframe Hro_pts10 Hun0 HtokI_c HtokU Hextra Htok0 Hdst Hcont
  · inext; dsimp only [P10]; iframe Hro_pts Hun0 HtokI_c HtokU Hextra Htok0 Hdst Hcont

private theorem arc_isizeMaxInner_publish_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (locs_b8 : SpecMap LocalName MrThinPtr) (ret_ptr pt2 pt3 flagPtrI retBufPtrI : MrThinPtr)
    (id0 id2 id3 idLay idZst idIsize idUsize : AllocId)
    (fU_pub : Int) (hfU_pub : fU_pub = 1 ∨ fU_pub = 2)
    (Extra : IProp GF)
    (hwf_i64 : stdI64Ty.Wf X86_64 env.prog)
    (hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog)
    (hlive : LiveLocals (ln 1) locs_b8 [((ln 3), pt3), ((ln 2), pt2), (isizeMaxInnerMfn.ret, ret_ptr)])
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov2 : pt2.provenance = some (id2, ()))
    (hprov3 : pt3.provenance = some (id3, ()))
    (hgetFI : env.global_ptrs.get (arcIsizeMaxCacheEntry (GF := GF) idIsize).flagName = some flagPtrI)
    (hinbFI : SpecInt.inBounds flagPtrI.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hgetBI : env.global_ptrs.get (arcIsizeMaxCacheEntry (GF := GF) idIsize).retBufName = some retBufPtrI)
    (hinbBI : SpecInt.inBounds retBufPtrI.addr .Unsigned (Target.ptrSize X86_64) = true) :
    let eL := arcLayoutCacheEntry (GF := GF) idLay
    let eZ := arcZstCacheEntry (GF := GF) env idZst
    let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := arcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokU : IProp GF := iprop(∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU)
    let u32Ty : MiniRust.Ty := .Int ⟨.Unsigned, Size.fromBytesConst 4⟩
    let Post119 : MrValue → IProp GF := fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
      (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ Extra);
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] -∗
    place_pts_uninit X86_64 env (cachePlace retBufPtrI) (.own 1) eI.retTy -∗
    live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) stdI64Ty -∗
    cacheEntryFlagHalfTok X86_64 env eI 0 -∗
    cacheEntryLockTok X86_64 env eU fU_pub -∗
    Extra -∗
    stackSlotTok X86_64 id2 .Stack pt2.addr ⟨4⟩ ⟨2⟩ -∗
    live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 1) u32Ty -∗
    stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE -∗
    live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty -∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post119 ret_val -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := isizeMaxInnerMfn, locals := locs_b8,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  intro eL eZ eI eU TokU u32Ty Post119
  let t2 := ln 2; let t3 := ln 3; let t6 := ln 6
  have hf0 : isizeMaxInnerMfn.locals.get (ln 0) = some stdI64Ty := rfl
  have hf2 : isizeMaxInnerMfn.locals.get (ln 2) = some u32Ty := rfl
  have hf3 : isizeMaxInnerMfn.locals.get (ln 3) = some .Bool := rfl
  have hf6 : isizeMaxInnerMfn.locals.get (ln 6) = some MiniRust.unitTy := rfl
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hlay_u32 : u32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by dc
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_unit : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_unit : Target.validSize X86_64 Size.ZERO = true := by dc
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by dc
  have hmemI : eI ∈ [eL, eZ, eI, eU] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hbb8 : isizeMaxInnerMfn.blocks.get (cacheBb 8) = some imi_bb8 := by sc
  have hbb9 : isizeMaxInnerMfn.blocks.get (cacheBb 9) = some imi_bb9 := by sc
  have hge6 : compare (ln 1) t6 ≠ .gt := (by dc); have hne06 : ln 0 ≠ t6 := by dc
  have hne26 : t2 ≠ t6 := (by dc); have hne36 : t3 ≠ t6 := by dc
  have hinbFI0 : SpecInt.inBounds (flagPtrI.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbFI
  have hptrFI0 : ({ addr := flagPtrI.addr + Size.ZERO.bytes, provenance := flagPtrI.provenance } : MrThinPtr) = flagPtrI := by
    rcases flagPtrI with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hinbBI0 : SpecInt.inBounds (retBufPtrI.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbBI
  have hptrBI0 : ({ addr := retBufPtrI.addr + Size.ZERO.bytes, provenance := retBufPtrI.provenance } : MrThinPtr) = retBufPtrI := by
    rcases retBufPtrI with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hloc0_b8 : locs_b8.get (ln 0) = some ret_ptr := hlive.get (by live_mem)
  iintro #Hinv5 HbufI_uninit Hp0 HfhI HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hdst Hcont
  let Kcaller : IProp GF := iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
    Post119 ret_val -∗
    live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
    threadWP env TermPost tid caller_th')
  let P8_st : IProp GF := iprop(
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] ∗
    place_pts_uninit X86_64 env (cachePlace retBufPtrI) (.own 1) stdI64Ty ∗
    live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) stdI64Ty ∗
    cacheEntryFlagHalfTok X86_64 env eI 0 ∗ cacheEntryLockTok X86_64 env eU fU_pub ∗ Extra ∗
    stackSlotTok X86_64 id2 .Stack pt2.addr ⟨4⟩ ⟨2⟩ ∗
    live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 1) u32Ty ∗
    stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE ∗
    live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗ Kcaller)
  iapply (cfg_region_wp_stmt_wp env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up imi_bb8
    (.Assign (.Deref (cachePtrExpr eI.retBufName) stdI64Ty) (.Load (.Local (ln 0)))) hbb8 rfl rfl)
  inext; iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid _ env _ _ _ _ .rfl)
  iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env (cachePtrExpr eI.retBufName) stdI64Ty _ P8_st)
  · iintro ⟨#Hinv5, Hbuf_u, Hp0, HfhI, HtokU', Hextra, Htok2, Hp2, Htok3, Hp3, Htok0, Hdst, Hcont⟩
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
        { name := eI.retBufName, offset := Size.ZERO } cacheRawPtrTy retBufPtrI hgetBI hinbBI0); itrivial
    iintro %rb %hrb; rw [hptrBI0] at hrb; subst hrb; dsimp only
    iunfold place_pts_uninit at Hbuf_u; icases Hbuf_u with ⟨%bs_b, Hraw_b⟩; iunfold place_pts_raw at Hraw_b
    icases Hraw_b with ⟨%bid, %bkind, %bba, %bsz, %bal, %boff, %sz_b, %al_b,
      %⟨hbpa, hbprov, hboff, hblopt, hlay_bi, hal_b, hblen⟩, #Hbinfo, Hbsl⟩
    iexists retBufPtrI.widen none, .Raw .None, (.Sized sz_b al_b), al_b
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, hlay_bi, rfl⟩)
    have hplace_b : ({ ptr := retBufPtrI.widen none, aligned := al_b.isAligned (retBufPtrI.widen none).thin_pointer.addr } : MrPlace) = cachePlace retBufPtrI := by
      simp only [cachePlace, ThinPointer.widen] at hal_b ⊢; simp [hal_b]
    rw [hplace_b]
    ihave Hld0 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := (callers ++ [caller_fr]) ++
          [{ func := isizeMaxInnerMfn, locals := locs_b8, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up }
      env
      { func := isizeMaxInnerMfn, locals := locs_b8, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
        next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }
      (ln 0) stdI64Ty ret_ptr (.own 1) (.Int 9223372036854775807)
      (Thread.curFrame_append_singleton (callers ++ [caller_fr]) _ .Enabled up) hf0 hloc0_b8 hwf_i64 (by cbv) $$ Hp0
    iapply IrisITree.wpi_wand $$ Hld0; iintro %rv0 ⟨%hrv0, Hp0⟩; subst hrv0; dsimp only
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_i64⟩)
    isplitl [Hbsl]
    · unfold place_pts_uninit; iexists bs_b; unfold place_pts_raw
      iexists bid, bkind, bba, bsz, bal, boff, sz_b, al_b
      isplitr; { ipureintro; exact ⟨hbpa, hbprov, hboff, hblopt, hlay_bi, hal_b, hblen⟩ }; iframe Hbinfo Hbsl
    isplitr; { unfold val_valid; ipureintro; dc }; iintro Hbuf_pl
    iexists (callers ++ [caller_fr]),
      { func := isizeMaxInnerMfn, locals := locs_b8, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
        next_block := { raw := mkName 8 }, next_stmt := 0, extra := () }
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; dsimp only
    arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb8, hf6, hsz_unit
    icases live_place_pts_uninit_acc_write env (cachePlace pt6) (.own 1) MiniRust.unitTy $$ Hun6 with ⟨Hun6_pl, Hclose6⟩
    ihave Hclose6_l := BI.and_elim_l $$ Hclose6
    let P8 : IProp GF := iprop(
      staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] ∗
      cacheEntryFlagHalfTok X86_64 env eI 0 ∗
      place_pts X86_64 env (cachePlace retBufPtrI) (.own 1) (.Int 9223372036854775807) stdI64Ty ∗
      place_pts_uninit X86_64 env (cachePlace pt6) (.own 1) MiniRust.unitTy ∗
      (∀ v', place_pts X86_64 env (cachePlace pt6) (.own 1) v' MiniRust.unitTy -∗
        live_place_pts X86_64 env (cachePlace pt6) (.own 1) v' MiniRust.unitTy) ∗
      stackSlotTok X86_64 id6 .Stack pt6.addr Size.ZERO Align.ONE ∗ cacheEntryLockTok X86_64 env eU fU_pub ∗ Extra ∗
      stackSlotTok X86_64 id2 .Stack pt2.addr ⟨4⟩ ⟨2⟩ ∗
      live_place_pts X86_64 env { ptr := pt2.widen none, aligned := true } (.own 1) (.Int 1) u32Ty ∗
      stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE ∗
      live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 ∗
      live_place_pts X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) stdI64Ty ∗
      live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗ Kcaller)
    iapply (arcBox_cfg_region_wp_intrinsic_local env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up
      imi_bb8 .AtomicStore [cachePtrExpr eI.flagName, cacheConstU8 1] t6 pt6 MiniRust.unitTy (cacheBb 9)
      hbb8 rfl rfl hf6 (hlive.get (by live_mem)) hunit_wf P8)
    · iintro ⟨#Hinv8, HfhI, Hbuf_pl, Hun6_pl, Hclose6_l, Htok6, HtokU', Hextra, Htok2, Hp2, Htok3, Hp3, Htok0, Hp0, Hdst, Hcont⟩
      rw [arcBox_mapStateM_cons]
      iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ _)
      iapply IrisITree.wpi_wand
      · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
          { name := eI.flagName, offset := Size.ZERO } cacheRawPtrTy flagPtrI hgetFI hinbFI0); itrivial
      iintro %rf1 %hrf1; rw [hptrFI0] at hrf1; subst hrf1; dsimp only
      rw [arcBox_mapStateM_cons]; simp only [bind_assoc]
      iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ _)
      iapply IrisITree.wpi_wand
      · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env 1 (.Int cacheU8IntTy)); itrivial
      iintro %rf2 %hrf2; subst hrf2; dsimp only
      simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; dsimp only
      ihave Hst1 := staticInitLock_store_flag_1 (threadWP env TermPost) NoErrPost tid _ env
        arcCacheN arcLockGlobName [eL, eZ, eI, eU] eI flagPtrI retBufPtrI (.Int 9223372036854775807) hmemI hmax1 hgetFI hgetBI $$ [HfhI Hbuf_pl]
      · isplitr; { iexact Hinv8 }; isplitl [HfhI]; { iexact HfhI }; dsimp only [eI, arcIsizeMaxCacheEntry]; isplitl [Hbuf_pl]; { iexact Hbuf_pl }; ipureintro; rfl
      iapply IrisITree.wpi_wand $$ Hst1; iintro %rst ⟨%hrst, HtokI_1⟩; subst hrst; dsimp only
      isplitr; { ipureintro; rfl }; isplitr; { iapply val_valid_unit; itrivial }; isplitl [Hun6_pl]; { iexact Hun6_pl }
      iintro Hpts6_pl; dsimp only [StackFrame.jumpToBlock]
      ihave Hp6 := Hclose6_l $$ %unitValue Hpts6_pl
      arc_sd_hb hlive Htok6 Hp6 at t6 with hbb9, hf6
      iapply (live_wp_return_fn_live arc_widePtrWf (Post := Post119))
      { exact hbb9 }; { rfl }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
      { apply hlive.perm_ret [(t3, pt3), (t2, pt2)]; { live_mem }
        { rw [std_removeLocal_cons_ne (by dsimp only; dc), std_removeLocal_cons_ne (by dsimp only; dc), std_removeLocal_cons_eq, std_removeLocal_nil] } }
      { exact hprov0 }; { exact hlay_i64 }; { exact hwf_i64 }; { cbv }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
      isplitl [Htok2 Hp2 Htok3 Hp3]
      · dsimp only [listSep]
        isplitl [Htok3 Hp3]
        · iapply (live_local_slot_res_of_pts env isizeMaxInnerMfn t3 pt3 id3 (Size.fromBytesConst 1) Align.ONE (.Bool true) .Bool hf3 hlay_b hprov3)
          iframe Htok3 Hp3
        isplitl [Htok2 Hp2]
        · iapply (live_local_slot_res_of_pts env isizeMaxInnerMfn t2 pt2 id2 ⟨4⟩ ⟨2⟩ (.Int 1) u32Ty hf2 hlay_u32 hprov2)
          iframe Htok2 Hp2
        itrivial
      · dsimp only [Post119]; isplitr; { ipureintro; rfl }
        isplitl [HtokI_1]; { iexists 1; isplitr; { ipureintro; exact Or.inl rfl }; iexact HtokI_1 }
        isplitl [HtokU']
        · iexists fU_pub; isplitr; { ipureintro; rcases hfU_pub with rfl | rfl; { exact Or.inr (Or.inl rfl) }; { exact Or.inr (Or.inr rfl) } }
          iexact HtokU'
        iexact Hextra
    · inext; dsimp only [P8]; isplitr; { iexact Hinv5 }
      iframe HfhI Hbuf_pl Hun6_pl Hclose6_l Htok6 HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hp0 Hdst Hcont
  · ieval (dsimp only [eI, arcIsizeMaxCacheEntry]) at HbufI_uninit
    dsimp only [P8_st]; isplitr; { iexact Hinv5 }
    iframe HbufI_uninit Hp0 HfhI HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hdst Hcont

private theorem arc_isizeMaxInner_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) (Extra : IProp GF := emp) :
    let eL := arcLayoutCacheEntry (GF := GF) idLay
    let eZ := arcZstCacheEntry (GF := GF) env idZst
    let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := arcUsizeMaxCacheEntry (GF := GF) idUsize
    let TokU : IProp GF := iprop(∃ fU : Int, ⌜fU = 0 ∨ fU = 1 ∨ fU = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fU);
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost isizeMaxInnerMfn
        (fun args => iprop(⌜args = []⌝ ∗
          (∃ fIn : Int, ⌜fIn = 0 ∨ fIn = 1 ∨ fIn = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fIn) ∗
          TokU ∗ Extra))
        (fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗
          TokU ∗ Extra)) := by
  intro eL eZ eI eU TokU
  obtain ⟨p132, hp132, hfr132, hwf132, hvsz132⟩ :=
    arc_dom_resolve env hpc hdom usizeMaxInnerName usizeMaxInnerMfn (by sc)
  have hwf119 := (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isizeMaxInnerName = some isizeMaxInnerMfn)).1
  have hwf_fn : isizeMaxInnerMfn.Wf X86_64 env.prog := hpc ▸ hwf119
  let u32IntTy : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩
  let u32Ty : MiniRust.Ty := .Int u32IntTy
  have hf0 : isizeMaxInnerMfn.locals.get (ln 0) = some stdI64Ty := rfl
  have hf1 : isizeMaxInnerMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : isizeMaxInnerMfn.locals.get (ln 2) = some u32Ty := rfl
  have hf3 : isizeMaxInnerMfn.locals.get (ln 3) = some .Bool := rfl
  have hf4 : isizeMaxInnerMfn.locals.get (ln 4) = some u64Ty := rfl
  have hf5 : isizeMaxInnerMfn.locals.get (ln 5) = some (.Int cacheU8IntTy) := rfl
  have hf6 : isizeMaxInnerMfn.locals.get (ln 6) = some MiniRust.unitTy := rfl
  have hwf_i64 : stdI64Ty.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_u64 : u64Ty.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_u32 : u32Ty.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf_b : MiniRust.Ty.Bool.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := (Function.wf_locals_get hwf_fn hf6).1
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_u32 : u32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by dc
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u8 : (MiniRust.Ty.Int cacheU8IntTy).layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by dc
  have hsz_u8 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := by dc
  have hsz_u32 : Target.validSize X86_64 ⟨4⟩ = true := by dc
  have hsz_u64 : Target.validSize X86_64 arcSz8 = true := by dc
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by dc
  have hmemI : eI ∈ [eL, eZ, eI, eU] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let t1 := ln 1; let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  have hbb5 : isizeMaxInnerMfn.blocks.get (cacheBb 5) = some imi_bb5 := (by sc); have hbb6 : isizeMaxInnerMfn.blocks.get (cacheBb 6) = some imi_bb6 := by sc
  have hbb7 : isizeMaxInnerMfn.blocks.get (cacheBb 7) = some imi_bb7 := (by sc); have hbb0 : isizeMaxInnerMfn.blocks.get (cacheBb 0) = some imi_bb0 := by sc
  have hbb1 : isizeMaxInnerMfn.blocks.get (cacheBb 1) = some imi_bb1 := (by sc); have hbb4 : isizeMaxInnerMfn.blocks.get (cacheBb 4) = some imi_bb4 := by sc
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_0 env TermPost isizeMaxInnerMfn (ln 1) stdI64Ty arcSz8 arcAl8 _ _ rfl hf0 (by dc) hlay_i64 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨⟨#Hinv, %_, ⟨%fIn, %hfIn, HtokI⟩, HtokU, Hextra⟩, Htok0, Hun0, Hdst, Hcont⟩
  ihave #Hu132 := arc_usizeMaxInner_live_fn_spec env hpc TermPost idLay idZst idIsize idUsize emp $$ Hinv
  ihave Hinv_u := Hinv; ieval (unfold staticInitLockInv) at Hinv_u
  icases Hinv_u with ⟨%_, %⟨_, _, hentriesPtr⟩, _⟩
  obtain ⟨⟨flagPtrI, hgetFI, hinbFI⟩, _⟩ := hentriesPtr eI hmemI
  have hinbFI0 : SpecInt.inBounds (flagPtrI.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [Size.bytes, Size.ZERO] using hinbFI
  have hptrFI0 : ({ addr := flagPtrI.addr + Size.ZERO.bytes, provenance := flagPtrI.provenance } : MrThinPtr) = flagPtrI := by
    rcases flagPtrI with ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  dsimp only [fr]
  have hge5 : compare (ln 1) t5 ≠ .gt := (by dc); have hne05 : ln 0 ≠ t5 := by dc
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb5, hf5, hsz_u8
  icases live_place_pts_uninit_acc_write env (cachePlace pt5) (.own 1) (.Int cacheU8IntTy) $$ Hun5 with ⟨Hun5_pl, Hclose5⟩
  let Post119 : MrValue → IProp GF := fun ret_val => iprop(⌜ret_val = .Int 9223372036854775807⌝ ∗
    (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ Extra)
  let Kcaller : IProp GF := iprop(∀ ret_val caller_th',
    ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
    Post119 ret_val -∗
    live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdI64Ty -∗
    threadWP env TermPost tid caller_th')
  let Spec132 : IProp GF :=
    live_fn_spec env TermPost usizeMaxInnerMfn
      (fun args => iprop(⌜args = []⌝ ∗ TokU ∗ emp))
      (fun ret_val => iprop(⌜ret_val = .Int 18446744073709551615⌝ ∗
        (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ emp))
  let P5 : IProp GF := iprop(
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] ∗ Spec132 ∗
    cacheEntryLockTok X86_64 env eI fIn ∗ TokU ∗ Extra ∗
    place_pts_uninit X86_64 env (cachePlace pt5) (.own 1) (.Int cacheU8IntTy) ∗
    (∀ v', place_pts X86_64 env (cachePlace pt5) (.own 1) v' (.Int cacheU8IntTy) -∗
      live_place_pts X86_64 env (cachePlace pt5) (.own 1) v' (.Int cacheU8IntTy)) ∗
    stackSlotTok X86_64 id5 .Stack pt5.addr (Size.fromBytesConst 1) Align.ONE ∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz8 arcAl8 ∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdI64Ty ∗ Kcaller)
  iapply (arcBox_cfg_region_wp_intrinsic_local env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up
    imi_bb5 .AtomicLoad [cachePtrExpr eI.flagName] t5 pt5 (.Int cacheU8IntTy) (cacheBb 6)
    hbb5 rfl rfl hf5 (hlive.get (by live_mem)) hu8_wf P5)
  · iintro ⟨#Hinv5, #Hu132_5, HtokI, HtokU, Hextra, Hun5_pl, Hclose5_l, Htok5, Htok0, Hun0, Hdst, Hcont⟩
    rw [arcBox_mapStateM_cons]
    iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ _)
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) _ env
        { name := eI.flagName, offset := Size.ZERO } cacheRawPtrTy flagPtrI hgetFI hinbFI0); itrivial
    iintro %r1 %hr1; rw [hptrFI0] at hr1; subst hr1; dsimp only
    simp only [SpecList.mapStateM, pure_bind, embedLangStep_pure]; iapply wpi_pure; dsimp only
    ihave Hld := staticInitLock_atomicLoad_flag_locked (threadWP env TermPost) NoErrPost tid _ env
      arcCacheN arcLockGlobName [eL, eZ, eI, eU] eI flagPtrI fIn hmemI hmax1 hgetFI $$ [HtokI]
    · isplitr; { iexact Hinv5 }; iexact HtokI
    iapply IrisITree.wpi_wand $$ Hld; iintro %r2 ⟨%hr2, HtokI⟩; subst hr2; dsimp only
    isplitr; { ipureintro; rfl }
    isplitr; { unfold val_valid; ipureintro; rcases hfIn with rfl | rfl | rfl <;> dc }
    isplitl [Hun5_pl]; { iexact Hun5_pl }; iintro Hpts5_pl; dsimp only [StackFrame.jumpToBlock]
    ihave Hp5 := Hclose5_l $$ %(.Int fIn) Hpts5_pl
    rcases hfIn with rfl | hf12
    · iapply (std_live_wp_switch_int (d := 0) (fallback := cacheBb 10) (target := cacheBb 7))
      { exact hbb6 }; { rfl }; { rfl }; { dc }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hu8_wf }
      inext; isplitl [Hp5]; { iexact Hp5 }; iintro Hp5; dsimp only [StackFrame.jumpToBlock]
      arc_sd_hb hlive Htok5 Hp5 at t5 with hbb7, hf5
      std_goto_hb hbb7; dsimp only [StackFrame.jumpToBlock]
      icases (cacheEntryLockTok_0_checkout env eI) $$ HtokI with
        ⟨HfhI, %retBufPtrI, %⟨hgetBI, hinbBI⟩, HbufI_uninit, _⟩
      have hge2 : compare (ln 1) t2 ≠ .gt := (by dc); have hge3 : compare (ln 1) t3 ≠ .gt := by dc
      have hge1 : compare (ln 1) t1 ≠ .gt := (by dc); have hge4 : compare (ln 1) t4 ≠ .gt := by dc
      have hne02 : ln 0 ≠ t2 := (by dc); have hne03 : ln 0 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := by dc
      have hne01 : ln 0 ≠ t1 := (by dc); have hne12 : t1 ≠ t2 := (by dc); have hne13 : t1 ≠ t3 := by dc
      have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : t1 ≠ t4 := (by dc); have hne24 : t2 ≠ t4 := (by dc); have hne34 : t3 ≠ t4 := by dc
      arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz_u32
      arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz_u8
      arc_sl_hl hlive pt1 id1 hprov1 Htok1 Hun1 at t1 with hbb0, hf1, hsz_u64
      let i32Ty : MiniRust.Ty := .Int ⟨.Signed, Size.fromBytesConst 4⟩
      have hno_u32 : u32Ty.hasNoSafePtrs = true := by cbv
      iapply (arcBox_assign_pure_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up imi_bb0
        t2 (.UnOp (.Cast (.IntToInt u32IntTy)) (.Constant (.Int 1) i32Ty)) u32Ty (.Int 1) pt2
        hbb0 rfl rfl hf2 (hlive.get (by live_mem)) hwf_u32
        (fun th => by
          rw [Thread.evalValueLang.eq_def]; dsimp only; rw [Thread.evalValueLang.eq_def]
          dsimp only [GlobalEnv.evalConstant, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang,
            Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont,
            liftM, monadLift, MonadLift.monadLift, Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
          have hb1 : u32IntTy.bringInBounds 1 = 1 := by dc
          rw [hb1])
        (by unfold val_valid; ipureintro; dc))
      inext; isplitl [Hun2]; { iexact Hun2 }; iintro Hp2
      iapply (arcBox_assign_binOp_local_const_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up imi_bb0
        t3 t2 (.Rel .Lt) 64 u32Ty u32Ty .Bool (.Int 1) (.Bool true) pt3 pt2 (.own 1)
        hbb0 rfl rfl hf3 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem)) hwf_b hwf_u32 hno_u32
        (by dsimp only [u32Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
              ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]; rfl)
        (by unfold val_valid; ipureintro; trivial))
      inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp3 Hp2
      iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
      { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
      inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; dsimp only [StackFrame.jumpToBlock]
      arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hsz_u64
      iapply (live_wp_call_frame arc_widePtrWf env TermPost tid _ (callers ++ [caller_fr]) _ up
        imi_bb1 usizeMaxInnerName stdFnPtrTy .Rust [] t4 (cacheBb 4) none
        usizeMaxInnerMfn p132 pt4 u64Ty u64Ty
        (fun args => iprop(⌜args = []⌝ ∗ TokU ∗ emp))
        (fun ret_val => iprop(⌜ret_val = .Int 18446744073709551615⌝ ∗
          (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eU fPub) ∗ emp))
        hbb1 rfl rfl hf4 (hlive.get (by live_mem)) hp132 hfr132 hwf132 hvsz132 rfl rfl rfl std_abi_self_u64
        TokU iprop(emp) []
        (by iintro Ht; iapply evalArgsWP_nil; dsimp only [listSep]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { itrivial }; isplitl [Ht]; { isplitr; { ipureintro; rfl }; isplitl [Ht]; { iexact Ht }; itrivial }; itrivial)
        rfl (by intro _ _ _ hm; simp at hm))
      inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [HtokU]; { iexact HtokU }; isplitr; { iexact Hu132_5 }
      iintro %rv4 _ ⟨%hrv4, ⟨%fU_pub, %hfU_pub, HtokU'⟩, _⟩ Hp4; subst hrv4; dsimp only [StackFrame.jumpToBlock]
      iapply (arcBox_assign_binOp_local_const_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up imi_bb4
        t1 t4 (.Int .Shr) 1 i32Ty u64Ty u64Ty (.Int 18446744073709551615) (.Int 9223372036854775807) pt1 pt4 (.own 1)
        hbb4 rfl rfl hf1 (hlive.get (by live_mem)) hf4 (hlive.get (by live_mem)) hwf_u64 hwf_u64 arc_u64_noSafePtrs
        (by
          dsimp only [u64Ty, i32Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
            ExceptT.bind, ExceptT.pure, ExceptT.bindCont, liftM, monadLift, MonadLift.monadLift,
            Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
          have hev : GlobalEnv.evalIntBinOp .Shr 18446744073709551615 1 u64IntTy = .ret (.ok 9223372036854775807) := by cbv
          have hb : u64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 := by dc
          rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]; rw [hb])
        (by unfold val_valid; ipureintro; dc))
      inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hp4]; { iexact Hp4 }; iintro Hp1 Hp4
      arc_sd_hb hlive Htok4 Hp4 at t4 with hbb4, hf4
      iapply (arcBox_assign_unOp_local_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up imi_bb4
        (ln 0) t1 (.Cast (.IntToInt stdI64IntTy)) u64Ty stdI64Ty (.Int 9223372036854775807) (.Int 9223372036854775807) ret_ptr pt1 (.own 1)
        hbb4 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hwf_i64 hwf_u64 arc_u64_noSafePtrs
        (by
          dsimp only [u64Ty, stdI64Ty, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang, Bind.bind, Pure.pure,
            ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
          have hb : stdI64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 := by dc
          rw [hb])
        (by unfold val_valid; ipureintro; dc))
      inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; iintro Hp0 Hp1
      arc_sd_hb hlive Htok1 Hp1 at t1 with hbb4, hf1
      std_goto_hb hbb4; dsimp only [StackFrame.jumpToBlock]
      iapply (arc_isizeMaxInner_publish_tail env TermPost tid callers caller_fr nb ub caller_ret_ptr up
        _ ret_ptr pt2 pt3 flagPtrI retBufPtrI id0 id2 id3 idLay idZst idIsize idUsize fU_pub hfU_pub
        Extra hwf_i64 hunit_wf hlive hprov0 hprov2 hprov3 hgetFI hinbFI hgetBI hinbBI) $$
        Hinv5 HbufI_uninit Hp0 HfhI HtokU' Hextra Htok2 Hp2 Htok3 Hp3 Htok0 Hdst Hcont
    · iapply (arc_isizeMaxInner_cached_branch env TermPost tid callers caller_fr nb ub caller_ret_ptr up
        fr_locals ret_ptr pt5 id0 id5 idIsize fIn hf12 TokU Extra hwf_i64 hu8_wf hlive hprov0 hprov5) $$
        Hp5 Htok5 HtokI HtokU Hextra Htok0 Hun0 Hdst Hcont
  · inext; dsimp only [P5]
    ihave Hclose5_l := BI.and_elim_l $$ Hclose5
    isplitr; { iexact Hinv }; isplitr; { iexact Hu132 }
    iframe HtokI HtokU Hextra Hun5_pl Hclose5_l Htok5 Htok0 Hun0 Hdst Hcont

theorem arc_isizeMaxOuter_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let eL := arcLayoutCacheEntry (GF := GF) idLay; let eZ := arcZstCacheEntry (GF := GF) env idZst
    let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize; let eU := arcUsizeMaxCacheEntry (GF := GF) idUsize
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName [eL, eZ, eI, eU] ⊢@{IProp GF}
      live_fn_spec env TermPost isizeMaxCacheMfnFast (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝)) := by
  intro eL eZ eI eU
  obtain ⟨p119, hp119, hfr119, hwf119, hvsz119⟩ := arc_dom_resolve env hpc hdom isizeMaxInnerName isizeMaxInnerMfn (by sc)
  have hwf127 := function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isizeMaxCacheName = some isizeMaxCacheMfnFast)
  have hu8_wf : (MiniRust.Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := hpc ▸ arc_unit_wf _
  have hret_wf : eI.retTy.Wf X86_64 env.prog := (Function.wf_locals_get (hpc ▸ hwf127.1) (rfl : isizeMaxCacheMfnFast.locals.get (ln 0) = some stdI64Ty)).1
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by dc
  have hwfI_out : PromotedCacheOuterWf isizeMaxCacheMfnFast arcLockGlobName eI.flagName eI.retBufName eI.retTy
      (ln 0) (ln 1) (ln 2) (cacheBb 6) (cacheBb 9) (cacheBb 10) [eI.flagName] := by
    dsimp only [eI, arcIsizeMaxCacheEntry]
    exact ⟨by sc, by sc, rfl, rfl, rfl, rfl, by dc, by dc, by dc, by sc, by sc, rfl, by sc, rfl, rfl, ⟨cacheBb 10, by sc, .nil _ rfl⟩, by sc⟩
  have hAbiI : checkAbiCompatibility eI.retTy eI.retTy = .ret true := by dsimp only [eI, arcIsizeMaxCacheEntry]; rw [checkAbiCompatibility.eq_def]; cbv
  have hpermI : ([eL, eZ, eI, eU] : List (PromotedCacheEntry GF)).Perm ([eI] ++ [eL, eZ, eU]) := by
    change [eL, eZ, eI, eU].Perm [eI, eL, eZ, eU]; exact (List.Perm.cons eL (List.Perm.swap eI eZ [eU])).trans (List.Perm.swap eI eL [eZ, eU])
  let OtherLZ : IProp GF := iprop(
    (∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eL f) ∗
    (∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eZ f))
  change _ ⊢@{IProp GF} live_fn_spec env TermPost isizeMaxCacheMfnFast (fun args => iprop(⌜args = []⌝)) eI.P
  iintro #Hinv
  ihave #Hin119 := arc_isizeMaxInner_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize OtherLZ $$ Hinv
  iapply (arcBox_promotedCacheOuter_withOthers env TermPost arcCacheN isizeMaxCacheMfnFast arcLockGlobName
    [eL, eZ, eI, eU] [eL, eZ, eU] eI isizeMaxInnerName isizeMaxInnerMfn (ln 0) (ln 1) (ln 2)
    (cacheBb 9) (cacheBb 10) hwfI_out hpermI (by sc) rfl rfl hret_wf hu8_wf hunit_wf hwf127.2 hmax1
    (by dsimp only [eI, arcIsizeMaxCacheEntry]; cbv)
    p119 hp119 hfr119 hwf119 hvsz119 rfl rfl hAbiI rfl)
  isplitr; · iexact Hinv
  iapply (arcBox_live_fn_spec_wand env TermPost isizeMaxInnerMfn _ _ _ _ ?_ ?_) $$ Hin119
  · intro args; iintro ⟨%ha, HtokI0, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HL, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HZ, Hothers⟩
    icases (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with HU
    isplitr; · (ipureintro; exact ha)
    isplitl [HtokI0]; · (iexists 0; isplitr; { ipureintro; exact Or.inl rfl }; iexact HtokI0)
    isplitl [HU]; · iexact HU
    dsimp only [OtherLZ]; iframe HL HZ
  · intro rv; iintro ⟨%hrv, HpubI, HU, ⟨HL, HZ⟩⟩
    isplitr; · (dsimp only [eI, arcIsizeMaxCacheEntry]; ipureintro; exact hrv)
    isplitl [HpubI]; · iexact HpubI
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HL]; · iexact HL
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HZ]; · iexact HZ
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    iexact HU

/-! ### `ub_checks = true` `Layout::from_size_align{,ment}_unchecked` Precondition Chain (`sz = 16, al = 8`) -/

arc_def_shim_fn fromSizeAlignUnchkName fromSizeAlignUnchkMfn := ((fnDirectCallees boxNewLayoutInnerMfnFast)[0]?).getD dfltFn
arc_def_shim_fn fromSizeAlignPrechkName fromSizeAlignPrechkMfn :=
  callCallee (bbAt fromSizeAlignUnchkMfn (switchInfo (bbAt fromSizeAlignUnchkMfn fromSizeAlignUnchkMfn.start)).2)
arc_def_shim_fn isSizeAlignValidName isSizeAlignValidMfn := callCallee (bbAt fromSizeAlignPrechkMfn fromSizeAlignPrechkMfn.start)
arc_def_shim_fn alignNewName alignNewMfn := callCallee (bbAt isSizeAlignValidMfn isSizeAlignValidMfn.start)
arc_def_shim_fn isPow2Name isPow2Mfn := callCallee (bbAt alignNewMfn alignNewMfn.start)
arc_def_shim_fn countOnesName countOnesMfn := callCallee (bbAt isPow2Mfn isPow2Mfn.start)
arc_def_shim_fn ctpopName ctpopMfn := callCallee (bbAt countOnesMfn countOnesMfn.start)
arc_def_shim_fn alignNewUnchkInNewName alignNewUnchkInNewMfn := callCallee (bbAt alignNewMfn (cacheBb 6))
arc_def_shim_fn chkUbInNewName chkUbInNewMfn := callCallee (bbAt alignNewUnchkInNewMfn alignNewUnchkInNewMfn.start)
arc_def_shim_fn chkUbRtInNewName chkUbRtInNewMfn := callCallee (bbAt chkUbInNewMfn chkUbInNewMfn.start)
arc_def_shim_fn isSizeAlignmentValidInName isSizeAlignmentValidInMfn := callCallee (bbAt isSizeAlignValidMfn (cacheBb 7))
arc_def_shim_fn maxSizeForAlignInName maxSizeForAlignInMfn := callCallee (bbAt isSizeAlignmentValidInMfn (cacheBb 0))
arc_def_shim_fn addOverflowUsizeName addOverflowUsizeMfn := callCallee (bbAt maxSizeForAlignInMfn (cacheBb 7))
arc_def_shim_fn alignAsUsizeName alignAsUsizeMfn := callCallee (bbAt maxSizeForAlignInMfn (cacheBb 3))
arc_def_shim_fn alignAsNonZeroName alignAsNonZeroMfn := callCallee (bbAt alignAsUsizeMfn (cacheBb 0))
arc_def_shim_fn nonZeroGetUsizeName nonZeroGetUsizeMfn :=
  callCallee (bbAt alignAsUsizeMfn (gotoBb (bbAt alignAsUsizeMfn (callNextBb (bbAt alignAsUsizeMfn (cacheBb 0))))))

private def arcU32IntTy : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩
private def arcU32Ty : MiniRust.Ty := .Int arcU32IntTy
private def arcOptAlignTy : MiniRust.Ty :=
  .Enum (SpecMap.mk
      [ (0, { ty := .Tuple [] ⟨arcSz8, arcAl8, none⟩ none, tagger := SpecMap.mk [(Size.ZERO, (u64IntTy, 0))] })
      , (1, { ty := .Tuple [(Size.ZERO, stdAlignTy)] ⟨arcSz8, arcAl8, none⟩ none, tagger := SpecMap.mk [] }) ])
    stdI64IntTy (.Branch Size.ZERO u64IntTy (.Known 1) (SpecMap.mk [((0, 1), .Known 0), ((9223372036854775809, 18446744073709551616), .Invalid)])) arcSz8 arcAl8
private theorem arcOptAlignTy_hasNoSafePtrs : arcOptAlignTy.hasNoSafePtrs = true := by
  simp [arcOptAlignTy, MiniRust.Ty.hasNoSafePtrs, MiniRust.Ty.hasNoSafePtrsVariants, MiniRust.Ty.hasNoSafePtrsFields, stdAlignTy_hasNoSafePtrs]
arc_norm_ty arcNonZeroUsizeTy := arcFnLocTy alignAsNonZeroMfn (ln 0)

arc_norm_bb anu_rt_b0 := chkUbRtInNewMfn.start
arc_norm_bb anu_rt_b1 := gotoBb (bbAt chkUbRtInNewMfn anu_rt_b0)
arc_norm_loc anu_rt_t1 := (slLocs (bbAt chkUbRtInNewMfn anu_rt_b1).statements)[0]?.getD dfltLoc
arc_norm_bb anu_rt_b3 := ((switchInfo (bbAt chkUbRtInNewMfn anu_rt_b1)).1.get 0).getD dfltBb
arc_norm_bb anu_rt_b2 := (switchInfo (bbAt chkUbRtInNewMfn anu_rt_b1)).2
arc_norm_bb anu_rt_b4 := gotoBb (bbAt chkUbRtInNewMfn anu_rt_b2)
arc_norm_bb anu_rt_b5 := gotoBb (bbAt chkUbRtInNewMfn anu_rt_b4)
arc_norm_bb anu_u_b0 := chkUbInNewMfn.start
arc_norm_bb anu_u_b3 := callNextBb (bbAt chkUbInNewMfn anu_u_b0)
arc_norm_bb anu_u_b1 := gotoBb (bbAt chkUbInNewMfn anu_u_b3)
arc_norm_bb anu_b0 := alignNewUnchkInNewMfn.start
arc_norm_loc anu_t2 := (slLocs (bbAt alignNewUnchkInNewMfn anu_b0).statements)[0]?.getD dfltLoc
arc_norm_bb anu_b8 := callNextBb (bbAt alignNewUnchkInNewMfn anu_b0)
arc_norm_bb anu_b1 := gotoBb (bbAt alignNewUnchkInNewMfn anu_b8)
arc_norm_bb anu_b4 := ((switchInfo (bbAt alignNewUnchkInNewMfn anu_b1)).1.get 0).getD dfltBb
arc_norm_bb anu_b3 := (switchInfo (bbAt alignNewUnchkInNewMfn anu_b1)).2
arc_norm_bb anu_b7 := gotoBb (bbAt alignNewUnchkInNewMfn anu_b4)
arc_norm_loc anu_t5 := (slLocs (bbAt alignNewUnchkInNewMfn anu_b7).statements)[0]?.getD dfltLoc

private theorem arc_alignNewUnchkInNew_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost alignNewUnchkInNewMfn
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = stdAlignVal 8⌝)) := by
  obtain ⟨pRt, hpRt, hfrRt, hwfRt, hvszRt⟩ := arc_dom_resolve env hpc hdom chkUbRtInNewName chkUbRtInNewMfn (by sc)
  have hrt_spec : ⊢@{IProp GF} live_fn_spec env TermPost chkUbRtInNewMfn
      (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) :=
    live_fn_spec_checkLanguageUb_false arc_widePtrWf env TermPost chkUbRtInNewMfn chkUbRtInNewMfn.ret anu_rt_t1
      anu_rt_b0 anu_rt_b1 anu_rt_b2 anu_rt_b3 anu_rt_b4 anu_rt_b5 hwfRt (by sc) rfl rfl (by dc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
  obtain ⟨pUb, hpUb, hfrUb, hwfUb, hvszUb⟩ := arc_dom_resolve env hpc hdom chkUbInNewName chkUbInNewMfn (by sc)
  have hub_spec : ⊢@{IProp GF} live_fn_spec env TermPost chkUbInNewMfn
      (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) :=
    BI.entails_trans hrt_spec
      (std_live_fn_spec_checkLanguageUb arc_widePtrWf env TermPost chkUbInNewMfn chkUbRtInNewMfn chkUbRtInNewName
        anu_u_b0 anu_u_b1 anu_u_b3 (callUwBb (bbAt chkUbInNewMfn anu_u_b0)) pRt hwfUb rfl (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
        hpRt hfrRt hwfRt hvszRt (by sc) (by sc) (by sc))
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get alignNewUnchkInNewName = some alignNewUnchkInNewMfn)).1
  exact BI.entails_trans hub_spec
    (std_live_fn_spec_alignmentNewUnchecked arc_widePtrWf rfl env TermPost alignNewUnchkInNewMfn
      chkUbInNewMfn chkUbInNewName anu_t2 anu_t5 anu_b0 anu_b1 anu_b3 anu_b4 anu_b7 anu_b8 (callUwBb (bbAt alignNewUnchkInNewMfn anu_b0))
      pUb 8 isValidStdAlign_eight hwf rfl (by sc) (by sc)
      (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
      (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc)
      hpUb hfrUb hwfUb hvszUb (by sc) (by sc) (by sc))

private theorem arc_ctpop8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost ctpopMfn
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = .Int 1⌝)) := by
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get ctpopName = some ctpopMfn)).1
  have hf0 : ctpopMfn.locals.get (ln 0) = some arcU32Ty := rfl; have hf1 : ctpopMfn.locals.get (ln 1) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hlay0 : arcU32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by dc
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hbb0 : ctpopMfn.blocks.get (cacheBb 0) = some (bbAt ctpopMfn (cacheBb 0)) := rfl
  refine std_enter_fn_1 env TermPost ctpopMfn (ln 2) (ln 1) arcU32Ty u64Ty ⟨4⟩ arcSz8 ⟨2⟩ arcAl8 _ _
    rfl hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩; dsimp only [fr]
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  iapply (arcBox_assign_unOp_local_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt ctpopMfn (cacheBb 0))
    (ln 0) (ln 1) (.Int .CountOnes) u64Ty arcU32Ty (.Int 8) (.Int 1) ret_ptr p1 (.own 1)
    hbb0 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hwf0 hwf1 arc_u64_noSafePtrs
    (by
      dsimp only [u64Ty, arcU32Ty, arcU32IntTy, GlobalEnv.evalUnOpLang, Bind.bind, Pure.pure,
        ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift,
        liftM, monadLift, MonadLift.monadLift, Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
      have hev : GlobalEnv.evalIntUnOp .CountOnes 8 u64IntTy = .ret (.ok 1) := by cbv
      rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]
      have hchk : env.checkValue (.Int 1) (.Int ⟨.Unsigned, Size.fromBytesConst 4⟩) = .ret (.ok ()) := by
        rw [GlobalEnv.checkValue.eq_def]; dsimp only
        have hrep : (⟨.Unsigned, Size.fromBytesConst 4⟩ : IntType).canRepresent 1 = true := by dc
        rw [hrep]; rfl
      rw [hchk]; rfl)
    (by unfold val_valid arcU32Ty; ipureintro; dc))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; iintro Hp0 Hp1
  have hret0 : ctpopMfn.ret = ln 0 := rfl; have hne01 : ln 0 ≠ ln 1 := (by dc); rw [hret0] at hlive
  std_ret1_hb arc_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb0, hret0, hf0, hlay0, hwf0, (by cbv), id1, (.Int 8), u64Ty, hf1, hlay1, hprov1
  ipureintro; rfl

private theorem arc_isPowerOfTwo8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost isPow2Mfn
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = .Bool true⌝)) := by
  obtain ⟨p130, hp130, hfr130, hwf130, hvsz130⟩ := arc_dom_resolve env hpc hdom ctpopName ctpopMfn (by sc)
  obtain ⟨p116, hp116, hfr116, hwf116, hvsz116⟩ := arc_dom_resolve env hpc hdom countOnesName countOnesMfn (by sc)
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isPow2Name = some isPow2Mfn)).1
  have habi_u32 : checkAbiCompatibility arcU32Ty arcU32Ty = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  ihave #Hs116 := live_fn_spec_1arg_call_wrap arc_widePtrWf env TermPost countOnesMfn ctpopMfn ctpopName
    (ln 0) (ln 1) (ln 2) (ln 1) (cacheBb 0) (cacheBb 1) (cacheBb 2) (cacheBb 3)
    u64Ty arcU32Ty u64Ty arcSz8 ⟨4⟩ arcAl8 ⟨2⟩ (.Int 8) (.Int 1) []
    (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (fun rv => iprop(⌜rv = .Int 1⌝))
    hwf116 rfl rfl rfl (by dc) (by dc) (by dc) rfl rfl rfl (by dc) (by dc) arc_u64_noSafePtrs (by cbv) rfl rfl (Or.inl rfl) rfl
    p130 hp130 hfr130 hwf130 hvsz130 rfl rfl rfl rfl habi_u32 std_abi_self_u64
    (fun _ => by iintro %h; subst h; isplitr <;> (ipureintro; rfl)) (fun _ => .rfl) $$ []
  · iapply (arc_ctpop8_live_fn_spec env hpc TermPost)
  have hf0 : isPow2Mfn.locals.get (ln 0) = some .Bool := rfl; have hf1 : isPow2Mfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : isPow2Mfn.locals.get (ln 2) = some arcU32Ty := rfl; have hf3 : isPow2Mfn.locals.get (ln 3) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hlay0 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hlay2 : arcU32Ty.layout? X86_64 = some (.Sized ⟨4⟩ ⟨2⟩) := by dc
  have hsz2 : Target.validSize X86_64 ⟨4⟩ = true := (by dc); have hsz3 : Target.validSize X86_64 arcSz8 = true := by dc
  have hbb0 : isPow2Mfn.blocks.get (cacheBb 0) = some (bbAt isPow2Mfn (cacheBb 0)) := rfl
  have hbb3 : isPow2Mfn.blocks.get (cacheBb 3) = some (bbAt isPow2Mfn (cacheBb 3)) := rfl
  have hbb1 : isPow2Mfn.blocks.get (cacheBb 1) = some (bbAt isPow2Mfn (cacheBb 1)) := rfl; have hret100 : isPow2Mfn.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost isPow2Mfn (ln 2) (ln 1) .Bool u64Ty (Size.fromBytesConst 1) arcSz8 Align.ONE arcAl8 _ _
    rfl hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hs116, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret100] at hlive; let t2 := ln 2; let t3 := ln 3
  have hge2 : compare (ln 2) t2 ≠ .gt := (by dc); have hge3 : compare (ln 2) t3 ≠ .gt := by dc
  have hne01 : ln 0 ≠ ln 1 := (by dc); have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := by dc
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz2
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz3
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, arc_u64_noSafePtrs
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝)) (Post := fun rv => iprop(⌜rv = .Int 1⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact arc_u64_noSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hp116 }; { exact hfr116 }; { exact hwf116 }; { exact hvsz116 }
  { rfl }; { rfl }; { exact habi_u32 }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }; isplitr; { ipureintro; rfl }; isplitr; { iexact Hs116 }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3; arc_sd_un_hb hlive Htok3 Hun3 at t3 with hbb1, hf3
  iapply (arcBox_assign_binOp_local_const_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt isPow2Mfn (cacheBb 1))
    (ln 0) t2 (.Rel .Eq) 1 arcU32Ty arcU32Ty .Bool (.Int 1) (.Bool true) ret_ptr pt2 (.own 1)
    hbb1 rfl rfl hf0 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem)) hwf0 hwf2 (by cbv)
    (by dsimp only [arcU32Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
          ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]; rfl)
    (by unfold val_valid; ipureintro; trivial))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp2
  arc_sd_hb hlive Htok2 Hp2 at t2 with hbb1, hf2
  std_ret1_hb arc_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb1, hret100, hf0, hlay0, hwf0, arc_bool_noSafePtrs, id1, (.Int 8), u64Ty, hf1, hlay1, hprov1
  ipureintro; rfl

private theorem arcBox_assign_variant_tuple1_local_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (discr : Int) (srcTy tupTy dstTy : MiniRust.Ty)
    (srcVal : MrValue) (dst_ptr src_ptr : MrThinPtr) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Variant discr (.Tuple [.Load (.Local src)] tupTy) dstTy)))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf X86_64 env.prog) (hwf_src : srcTy.Wf X86_64 env.prog) (hno_src : srcTy.hasNoSafePtrs = true)
    (hvalid : ⊢@{IProp GF} val_valid X86_64 env (.Variant discr (.Tuple [srcVal])) dstTy) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗
      live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Variant discr (.Tuple [srcVal])) dstTy -∗
        live_place_pts X86_64 env { ptr := src_ptr.widen none, aligned := true } dq srcVal srcTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  std_live_wp_assign_variant_tuple1_uninit arc_widePtrWf env TermPost tid exits callers fr up blk
    dst src discr dstTy tupTy srcTy dst_ptr src_ptr dq srcVal hblk hne hstmt hfdst hdst hfsrc hsrc
    hwf_dst hwf_src hno_src (by iintro _; iapply hvalid)

theorem arc_opt_validate_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : SpecList MiniRust.Statement) (term : Terminator) (kind : BbKind)
    (loc : LocalName) (ty : MiniRust.Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, Hk⟩; cases retag
  · have hfr : ({ fr with next_stmt := pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    rw [hfr]; iapply Hk $$ Hp
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [MiniRust.Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [MiniRust.Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = ITree.ret (.Validate (.Local loc) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid exits callers fr up _ loc false ty p v hblk hne hidx hfloc hloc hwf hno)
    inext; isplitl [Hp]; { iexact Hp }; iintro Hp; rw [← hn]; iapply Hk $$ Hp

arc_norm_bbs alignNew_bb alignNewMfn [0, 10, 1, 3, 4, 6, 11, 8, 7]

private theorem arc_alignNew8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost alignNewMfn
        (fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [stdAlignVal 8])⌝)) := by
  obtain ⟨p100, hp100, hfr100, hwf100, hvsz100⟩ := arc_dom_resolve env hpc hdom isPow2Name isPow2Mfn (by sc)
  obtain ⟨p101, hp101, hfr101, hwf101, hvsz101⟩ := arc_dom_resolve env hpc hdom alignNewUnchkInNewName alignNewUnchkInNewMfn (by sc)
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get alignNewName = some alignNewMfn)).1
  ihave #Hs100 := arc_isPowerOfTwo8_live_fn_spec env hpc TermPost hdom
  ihave #Hs101 := arc_alignNewUnchkInNew_live_fn_spec env hpc TermPost hdom
  have hf0 : alignNewMfn.locals.get (ln 0) = some arcOptAlignTy := (by sc); have hf1 : alignNewMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : alignNewMfn.locals.get (ln 2) = some .Bool := rfl; have hf3 : alignNewMfn.locals.get (ln 3) = some u64Ty := rfl
  have hf4 : alignNewMfn.locals.get (ln 4) = some stdAlignTy := (by sc); have hf5 : alignNewMfn.locals.get (ln 5) = some u64Ty := rfl
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1; have hwf4 := (Function.wf_locals_get hwf hf4).1
  have hlay0 : arcOptAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay2 : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay4 : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hsz2 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := (by dc); have hno0 : arcOptAlignTy.hasNoSafePtrs = true := arcOptAlignTy_hasNoSafePtrs
  have hbb0 : alignNewMfn.blocks.get (cacheBb 0) = some alignNew_bb0 := (by sc); have hbb10 : alignNewMfn.blocks.get (cacheBb 10) = some alignNew_bb10 := by sc
  have hbb1 : alignNewMfn.blocks.get (cacheBb 1) = some alignNew_bb1 := (by sc); have hbb3 : alignNewMfn.blocks.get (cacheBb 3) = some alignNew_bb3 := by sc
  have hbb4 : alignNewMfn.blocks.get (cacheBb 4) = some alignNew_bb4 := (by sc); have hbb6 : alignNewMfn.blocks.get (cacheBb 6) = some alignNew_bb6 := by sc
  have hbb11 : alignNewMfn.blocks.get (cacheBb 11) = some alignNew_bb11 := (by sc); have hbb8 : alignNewMfn.blocks.get (cacheBb 8) = some alignNew_bb8 := by sc
  have hbb7 : alignNewMfn.blocks.get (cacheBb 7) = some alignNew_bb7 := (by sc); have hret80 : alignNewMfn.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost alignNewMfn (ln 2) (ln 1) arcOptAlignTy u64Ty arcSz8 arcSz8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#Hs100, #Hs101⟩, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret80] at hlive; let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  have hge2 : compare (ln 2) t2 ≠ .gt := (by dc); have hge3 : compare (ln 2) t3 ≠ .gt := by dc
  have hge4 : compare (ln 2) t4 ≠ .gt := (by dc); have hge5 : compare (ln 2) t5 ≠ .gt := by dc
  have hne01 : ln 0 ≠ ln 1 := (by dc); have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := (by dc); have hne24 : t2 ≠ t4 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : t2 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := by dc
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz2
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, arc_u64_noSafePtrs
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Bool true⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact arc_u64_noSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hp100 }; { exact hfr100 }; { exact hwf100 }; { exact hvsz100 }
  { rfl }; { rfl }; { exact std_abi_self_bool }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hs100 }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto arc_widePtrWf hlive hwf2 Hp2 arc_bool_noSafePtrs at hbb10, hf2, (by sc)
  std_goto_hb hbb1
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }
  inext; isplitl [Hp2]; { iexact Hp2 }; isplitr; { itrivial }; iintro Hp2 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb4
  arc_sd_un_hb hlive Htok3 Hun3 at t3 with hbb6, hf3
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb6, hf4, hsz8
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb6, hf5, hsz8
  std_load_un_hb arc_widePtrWf hlive Hun5 Hp1 Hp5 with hbb6, hf5, hf1, hwf1, arc_u64_noSafePtrs
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = stdAlignVal 8⌝)))
  { exact hbb6 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact arc_u64_noSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hp101 }; { exact hfr101 }; { exact hwf101 }; { exact hvsz101 }
  { rfl }; { sc }; { exact std_abi_self_align }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hs101 }
  iintro %rv4 %hrv4 _ Hp4 Hun5; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto arc_widePtrWf hlive hwf4 Hp4 stdAlignTy_hasNoSafePtrs at hbb11, hf4, (by sc)
  arc_sd_un_hb hlive Htok5 Hun5 at t5 with hbb8, hf5
  let someTupTy : MiniRust.Ty := .Tuple [(Size.ZERO, stdAlignTy)] ⟨arcSz8, arcAl8, none⟩ none
  iapply (arcBox_assign_variant_tuple1_local_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up alignNew_bb8
    (ln 0) t4 1 stdAlignTy someTupTy arcOptAlignTy (stdAlignVal 8) ret_ptr pt4 (.own 1)
    hbb8 rfl rfl hf0 (hlive.get (by live_mem)) hf4 (hlive.get (by live_mem)) hwf0 hwf4 stdAlignTy_hasNoSafePtrs
    (by
      unfold val_valid arcOptAlignTy; dsimp only [SpecMap.get, List.find?, compare, compareOfLessAndEq]
      exact val_valid_tuple1 env (stdAlignVal 8) Size.ZERO stdAlignTy ⟨arcSz8, arcAl8, none⟩
        (stdAlignTy_val_valid env isValidStdAlign_eight)))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp4]; { iexact Hp4 }; iintro Hp0 Hp4
  iapply (arc_opt_validate_noSafe arc_widePtrWf env TermPost tid _ (callers ++ [caller_fr]) _ up
    (hasValidateLocal alignNew_bb8.statements (ln 0))
    [.StorageDead t5, .Assign (.Local (ln 0)) (.Variant 1 (.Tuple [.Load (.Local t4)] someTupTy) arcOptAlignTy)]
    [.StorageDead t4] (.Goto (cacheBb 7)) .Regular (ln 0) arcOptAlignTy ret_ptr (.Variant 1 (.Tuple [stdAlignVal 8]))
    (by sc) rfl hf0 (hlive.get (by live_mem)) hwf0 hno0)
  isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; dsimp only
  arc_sd_hb hlive Htok4 Hp4 at t4 with hbb8, hf4
  std_goto_hb hbb8
  arc_sd_hb hlive Htok2 Hp2 at t2 with hbb7, hf2
  std_ret1_hb arc_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb7, hret80, hf0, hlay0, hwf0, hno0, id1, (.Int 8), u64Ty, hf1, hlay1, hprov1
  ipureintro; rfl

private def mkNestedTupleIntVal : MiniRust.Ty → Int → MrValue
  | .Tuple [(_, sub)] _ none, n => .Tuple [mkNestedTupleIntVal sub n]
  | _, n => .Int n

private def checkNestedNonZeroIntValid (n : Int) : Nat → MiniRust.Ty → Bool
  | 0, _ => false
  | _ + 1, .Int it => it.canRepresent n
  | _ + 1, .PatternedPrim (.Int it) (.PatternedInt niches) =>
    it.canRepresent n && !(niches.any fun x => decide (x.1 ≤ n) && decide (n < x.2))
  | k + 1, .Tuple [(_, sub)] _ none => checkNestedNonZeroIntValid n k sub
  | _ + 1, _ => false

private theorem checkNestedNonZeroIntValid_sound {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (n : Int) :
    ∀ (fuel : Nat) (ty : MiniRust.Ty),
      checkNestedNonZeroIntValid n fuel ty = true →
      ⊢@{IProp GF} val_valid X86_64 env (mkNestedTupleIntVal ty n) ty
  | 0, _, h => by cases h
  | fuel + 1, ty, h => by
    cases ty with
    | Int it =>
      dsimp only [checkNestedNonZeroIntValid, mkNestedTupleIntVal] at h ⊢
      unfold val_valid; ipureintro; exact h
    | PatternedPrim inner pat =>
      cases inner <;> cases pat <;> try (cases h; done)
      rename_i it niches
      dsimp only [checkNestedNonZeroIntValid, mkNestedTupleIntVal] at h ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      unfold val_valid; isplitr; { unfold val_valid; ipureintro; exact h.1 }; ipureintro; exact h.2
    | Tuple fs hd unsz =>
      rcases fs with _ | ⟨⟨off, sub⟩, _ | _⟩ <;> cases unsz <;> try (cases h; done)
      dsimp only [checkNestedNonZeroIntValid, mkNestedTupleIntVal] at h ⊢
      exact val_valid_tuple1 env (mkNestedTupleIntVal sub n) off sub hd (checkNestedNonZeroIntValid_sound env n fuel sub h)
    | _ => cases h

private theorem arc_1bb_transmute_noSafe_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (srcTy dstTy : MiniRust.Ty) (sz : Size) (al_s al_d : Align)
    (inVal outVal : MrValue) (bs : List (AbstractByte (BasicProvenance Unit)))
    (retagTmp retagRet : Bool)
    (hwf : func.Wf X86_64 env.prog) (hstart : func.start = cacheBb 0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some dstTy) (hf1 : func.locals.get (ln 1) = some srcTy)
    (hf2 : func.locals.get (ln 2) = some srcTy)
    (hlay_s : srcTy.layout? X86_64 = some (.Sized sz al_s))
    (hlay_d : dstTy.layout? X86_64 = some (.Sized sz al_d))
    (hno_s : srcTy.hasNoSafePtrs = true) (hno_d : dstTy.hasNoSafePtrs = true)
    (henc : srcTy.encode X86_64 inVal = .ret bs)
    (hdec : OptionT.run (@Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd dstTy bs) = .ret (some outVal))
    (hval : ⊢@{IProp GF} val_valid X86_64 env outVal dstTy)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive (ln 2), .Assign (.Local (ln 2)) (.Load (.Local (ln 1)))] ++
      (if retagTmp then [.Validate (.Local (ln 2)) false] else []) ++
      [.Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local (ln 2))))] ++
      (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++
      [.StorageDead (ln 2)], .Return, .Regular⟩) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(inVal, srcTy)]⌝)) (fun rv => iprop(⌜rv = outVal⌝)) := by
  have hwf_s := (Function.wf_locals_get hwf hf1).1
  have hwf_d := (Function.wf_locals_get hwf hf0).1
  have hsz_s := ty_wf_layout_sized_validSize X86_64 env.prog srcTy sz al_s hwf_s hlay_s
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) dstTy srcTy sz sz al_d al_s _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; dc) (by dc) (by rw [hret]; dc) hlay_d hlay_s ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt.symm with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some dstTy := by rw [hret]; exact hf0
  let t2 := ln 2; have hge2 : compare (ln 2) t2 ≠ .gt := (by dc); have hne01 : ln 0 ≠ ln 1 := by dc
  have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := by dc
  std_val_hb arc_widePtrWf hlive hwf_s Hp1 hno_s at hbb0, hf1
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz_s
  std_load_un_hb arc_widePtrWf hlive Hun2 Hp1 Hp2 with hbb0, hf2, hf1, hwf_s, hno_s
  let pre1 : List MiniRust.Statement := [.Validate (.Local (ln 1)) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Local (ln 1)))]
  let post1 : List MiniRust.Statement :=
    [.Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local t2)))] ++
    (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead t2]
  iapply (arc_opt_validate_noSafe arc_widePtrWf (retag := retagTmp) (pre := pre1) (post := post1) (term := .Return) (kind := .Regular))
  { simpa [pre1, post1, List.append_assoc] using hbb0 }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf_s }; { exact hno_s }
  isplitl [Hp2]; { iexact Hp2 }; iintro Hp2; dsimp only
  iapply (std_live_wp_assign_transmute_local_core arc_widePtrWf (dst := ln 0) (src := t2)
    (src_ty := srcTy) (dst_ty := dstTy) (dq := .own 1) (v_src := inVal) (v_dst := outVal) (al_old := al_s) (al_new := al_d) (sz := sz) (bs := bs))
  { exact hbb0 }; { cases retagTmp <;> cases retagRet <;> rfl }; { cases retagTmp <;> cases retagRet <;> rfl }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hf2 }; { exact hlive.get (by live_mem) }
  { exact hwf_d }; { exact hwf_s }; { exact hno_s }; { exact hno_d }
  { exact Ty.layout_eq_ret_of_layout? X86_64 srcTy _ hlay_s }; { exact Ty.layout_eq_ret_of_layout? X86_64 dstTy _ hlay_d }
  { exact henc }; { exact hdec }; { iintro _; iapply hval }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp2
  let pre2 : List MiniRust.Statement :=
    pre1 ++ (if retagTmp then [.Validate (.Local t2) false] else []) ++ [.Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local t2)))]
  iapply (arc_opt_validate_noSafe arc_widePtrWf (retag := retagRet) (pre := pre2) (post := [.StorageDead t2]) (term := .Return) (kind := .Regular))
  { simpa [pre2, pre1, List.append_assoc] using hbb0 }; { cases retagTmp <;> rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_d }; { exact hno_d }
  isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; dsimp only
  obtain ⟨locals', hrem2, hlive'⟩ := hlive.remove hge2 (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne02, std_removeLocal_cons_ne hne12, std_removeLocal_nil] at hlive'
  iapply (live_wp_storageDead (loc := t2) (locals' := locals'))
  { exact hbb0 }; { cases retagTmp <;> cases retagRet <;> rfl }; { cases retagTmp <;> cases retagRet <;> rfl }
  { exact hf2 }; { exact hlay_s }; { exact hrem2 }; { exact hprov2 }
  inext; isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  iapply (live_wp_return_fn_live arc_widePtrWf)
  { exact hbb0 }; { cases retagTmp <;> cases retagRet <;> rfl }; { rfl }; { rfl }; { exact hrl0 }
  { rw [hret]; exact hlive'.get (by live_mem) }
  { rw [hret]; apply hlive'.perm_ret [(ln 1, p1)]; { live_mem }; { rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil] } }
  { exact hprov0 }; { exact hlay_d }; { exact hwf_d }; { exact hno_d }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok1 Hp1]
  · dsimp only [listSep]; isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 sz al_s inVal srcTy hf1 hlay_s hprov1); iframe Htok1 Hp1
    itrivial
  · ipureintro; rfl

private def align8Bytes : List (AbstractByte (BasicProvenance Unit)) :=
  match u64Ty.encode X86_64 (.Int 8) with | .ret bs => bs | _ => []
private def arcNonZeroUsize8Val : MrValue := mkNestedTupleIntVal arcNonZeroUsizeTy 8
arc_norm_bb alignAsUsize_w1 := callNextBb (bbAt alignAsUsizeMfn alignAsUsizeMfn.start)
arc_norm_bb alignAsUsize_b1 := gotoBb (bbAt alignAsUsizeMfn alignAsUsize_w1)
arc_norm_bb alignAsUsize_w2 := callNextBb (bbAt alignAsUsizeMfn alignAsUsize_b1)
arc_norm_bb alignAsUsize_b2 := gotoBb (bbAt alignAsUsizeMfn alignAsUsize_w2)

theorem arc_alignAsUsize8_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr) :
    ⊢@{IProp GF} live_fn_spec env TermPost alignAsUsizeMfn
        (fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝)) (fun rv => iprop(⌜rv = .Int 8⌝)) := by
  obtain ⟨pNz, hpNz, hfrNz, hwfNz, hvszNz⟩ := arc_dom_resolve env hpc hdom alignAsNonZeroName alignAsNonZeroMfn (by sc)
  obtain ⟨pGt, hpGt, hfrGt, hwfGt, hvszGt⟩ := arc_dom_resolve env hpc hdom nonZeroGetUsizeName nonZeroGetUsizeMfn (by sc)
  have hanz_spec := arc_1bb_transmute_noSafe_live_fn_spec (GF := GF) env TermPost alignAsNonZeroMfn
    stdAlignTy arcNonZeroUsizeTy arcSz8 arcAl8 arcAl8 (stdAlignVal 8) arcNonZeroUsize8Val align8Bytes
    (hasValidateLocal (bbAt alignAsNonZeroMfn (cacheBb 0)).statements (ln 2)) (hasValidateLocal (bbAt alignAsNonZeroMfn (cacheBb 0)).statements (ln 0))
    hwfNz rfl (by sc) (by sc) (by sc) (by sc) (by sc) (stdAlignTy_layout? X86_64) (by sc) stdAlignTy_hasNoSafePtrs (by cbv)
    (by rw [stdAlignTy_encode_eq_u64 X86_64 isValidStdAlign_eight]; cbv) (by cbv) (checkNestedNonZeroIntValid_sound env 8 4 arcNonZeroUsizeTy (by sc)) (by sc)
  have hgt_spec := arc_1bb_transmute_noSafe_live_fn_spec (GF := GF) env TermPost nonZeroGetUsizeMfn
    arcNonZeroUsizeTy u64Ty arcSz8 arcAl8 arcAl8 arcNonZeroUsize8Val (.Int 8) align8Bytes
    (hasValidateLocal (bbAt nonZeroGetUsizeMfn (cacheBb 0)).statements (ln 2)) (hasValidateLocal (bbAt nonZeroGetUsizeMfn (cacheBb 0)).statements (ln 0))
    hwfGt rfl (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) rfl (by cbv) arc_u64_noSafePtrs
    (by cbv) (by cbv) (by unfold val_valid; ipureintro; dc) (by sc)
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get alignAsUsizeName = some alignAsUsizeMfn)).1
  have hf0 : alignAsUsizeMfn.locals.get (ln 0) = some u64Ty := rfl; have hf1 : alignAsUsizeMfn.locals.get (ln 1) = some stdAlignTy := by sc
  have hf2 : alignAsUsizeMfn.locals.get (ln 2) = some arcNonZeroUsizeTy := (by sc); have hf3 : alignAsUsizeMfn.locals.get (ln 3) = some stdAlignTy := by sc
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf2 := (Function.wf_locals_get hwf hf2).1
  have hlay0 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay1 : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay2 : arcNonZeroUsizeTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by sc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := (by dc); have hno2 : arcNonZeroUsizeTy.hasNoSafePtrs = true := by cbv
  have habi2 : checkAbiCompatibility arcNonZeroUsizeTy arcNonZeroUsizeTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have hbb0 : alignAsUsizeMfn.blocks.get alignAsUsizeMfn.start = some (bbAt alignAsUsizeMfn alignAsUsizeMfn.start) := by sc
  have hbbW1 : alignAsUsizeMfn.blocks.get alignAsUsize_w1 = some (bbAt alignAsUsizeMfn alignAsUsize_w1) := by sc
  have hbb1 : alignAsUsizeMfn.blocks.get alignAsUsize_b1 = some (bbAt alignAsUsizeMfn alignAsUsize_b1) := by sc
  have hbbW2 : alignAsUsizeMfn.blocks.get alignAsUsize_w2 = some (bbAt alignAsUsizeMfn alignAsUsize_w2) := by sc
  have hbb2 : alignAsUsizeMfn.blocks.get alignAsUsize_b2 = some (bbAt alignAsUsizeMfn alignAsUsize_b2) := by sc
  have hret_f : alignAsUsizeMfn.ret = ln 0 := rfl
  refine std_enter_fn_1 env TermPost alignAsUsizeMfn (ln 2) (ln 1) u64Ty stdAlignTy arcSz8 arcSz8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 (by dc) (by dc) (by dc) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hret_f] at hlive; let t2 := ln 2; let t3 := ln 3
  have hge2 : compare (ln 2) t2 ≠ .gt := (by dc); have hge3 : compare (ln 2) t3 ≠ .gt := by dc
  have hne01 : ln 0 ≠ ln 1 := (by dc); have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := by dc
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 stdAlignTy_hasNoSafePtrs at hbb0, hf1
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf1, stdAlignTy_hasNoSafePtrs
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(stdAlignVal 8, stdAlignTy)]⌝))
    (Post := fun rv => iprop(⌜rv = arcNonZeroUsize8Val⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hpNz }; { exact hfrNz }; { exact hwfNz }; { exact hvszNz }
  { rfl }; { rfl }; { exact habi2 }; { rfl }; { sc }; { exact std_abi_self_align }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply hanz_spec }
  iintro %rv2 %hrv2 _ Hp2 Hun3; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto arc_widePtrWf hlive hwf2 Hp2 hno2 at hbbW1, hf2, (by sc)
  arc_sd_un_hb hlive Htok3 Hun3 at t3 with hbb1, hf3
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(arcNonZeroUsize8Val, arcNonZeroUsizeTy)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int 8⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno2 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hpGt }; { exact hfrGt }; { exact hwfGt }; { exact hvszGt }
  { rfl }; { rfl }; { exact std_abi_self_u64 }; { rfl }; { rfl }; { exact habi2 }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply hgt_spec }
  iintro %rv0 %hrv0 _ Hp0 Hun2; subst hrv0; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto arc_widePtrWf hlive hwf0 Hp0 arc_u64_noSafePtrs at hbbW2, hf0, (by sc)
  arc_sd_un_hb hlive Htok2 Hun2 at t2 with hbb2, hf2
  std_ret1_hb arc_widePtrWf hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb2, hret_f, hf0, hlay0, hwf0, arc_u64_noSafePtrs, id1, (stdAlignVal 8), stdAlignTy, hf1, hlay1, hprov1
  ipureintro; rfl

private theorem arc_addOverflowUsize_isizeMax1_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) :
    ⊢@{IProp GF} live_fn_spec env TermPost addOverflowUsizeMfn
        (fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝)) := by
  let f := addOverflowUsizeMfn
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get addOverflowUsizeName = some f)).1
  have hf0 : f.locals.get (ln 0) = some arcTupleU64BoolTy := rfl; have hf1 : f.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : f.locals.get (ln 2) = some u64Ty := rfl; have hwf0 := (Function.wf_locals_get hwf hf0).1
  have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hlay0 : arcTupleU64BoolTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl
  have hlay1 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hbb0 : f.blocks.get (cacheBb 0) = some (bbAt f (cacheBb 0)) := rfl; have hret_f : f.ret = ln 0 := rfl
  refine std_enter_fn_2 env TermPost f (ln 3) (ln 1) (ln 2) arcTupleU64BoolTy u64Ty u64Ty
    arcSz16 arcSz8 arcSz8 arcAl8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 hf2 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) hlay0 hlay1 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; dsimp only [fr]; rw [hret_f] at hlive
  std_val_hb arc_widePtrWf hlive hwf1 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf1 Hp2 arc_u64_noSafePtrs at hbb0, hf2
  iapply (arcBox_assign_binOp_locals_uninit env TermPost tid _ (callers ++ [caller_fr]) _ up (bbAt f (cacheBb 0))
    (ln 0) (ln 1) (ln 2) (.IntWithOverflow .Add) u64Ty u64Ty arcTupleU64BoolTy
    (.Int 9223372036854775807) (.Int 1) (.Tuple [.Int 9223372036854775808, .Bool false]) ret_ptr p1 p2 (.own 1) (.own 1)
    hbb0 rfl rfl hf0 (hlive.get (by live_mem)) hf1 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem))
    hwf0 hwf1 hwf1 arc_u64_noSafePtrs arc_u64_noSafePtrs
    (by
      dsimp only [u64Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
        ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift, liftM, monadLift, MonadLift.monadLift,
        Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
      have hwo : u64IntTy.withOverflow (Memory.T (BasicMem X86_64)) = .ret arcTupleU64BoolTy := by
        change u64IntTy.withOverflow X86_64 = .ret arcTupleU64BoolTy
        have h : u64IntTy.withOverflow? X86_64 = some arcTupleU64BoolTy := rfl
        simp [IntType.withOverflow, h, Option.unwrapM, pure, Specr.ITree.pure]
      have hrep : u64IntTy.canRepresent (9223372036854775807 + 1) = true := by dc
      have hb : u64IntTy.bringInBounds (9223372036854775807 + 1) = 9223372036854775808 := by dc
      rw [hrep, hb, hwo]; rfl)
    (by
      unfold val_valid arcTupleU64BoolTy tuple_fields_valid
      isplitr; { ipureintro; rfl }; isplitr; { unfold val_valid arcU64Ty; ipureintro; dc }
      unfold tuple_fields_valid; isplitr; { unfold val_valid; ipureintro; trivial }; unfold tuple_fields_valid; itrivial))
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hp2]; { iexact Hp2 }; iintro Hp0 Hp1 Hp2
  iapply (std_return_fn_2 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (ret_ty := arcTupleU64BoolTy) (ty1 := u64Ty) (ty2 := u64Ty)
    (ret_val := .Tuple [.Int 9223372036854775808, .Bool false]) (v1 := .Int 9223372036854775807) (v2 := .Int 1))
  { rfl }; { exact hbb0 }; { rfl }; { rfl }; { exact hret_f }; { dc }; { dc }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay1 }; { exact hwf0 }; { exact arc_tupleU64Bool_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

private theorem evalArgsWP_byValue_load_local_noSafePtrs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ty : MiniRust.Ty) (ptr : MrThinPtr) (dq : DFrac) (v : MrValue)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf X86_64 env.prog) (hno : ty.hasNoSafePtrs = true)
    (Φ : SpecList (MrValue × MiniRust.Ty) × Thread (BasicMem X86_64) → IProp GF) :
    live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq v ty ∗
      (live_place_pts X86_64 env { ptr := ptr.widen none, aligned := true } dq v ty -∗
        val_valid X86_64 env v ty -∗
        evalArgsWP (threadWP env TermPost) tid env rest
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
          (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢@{IProp GF}
      evalArgsWP (threadWP env TermPost) tid env (.ByValue (.Load (.Local loc)) :: rest)
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  dsimp only [evalArgsWP]
  let th : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid th env (.Load (.Local loc))
    (fun (vt, th1) => evalArgsWP (threadWP env TermPost) tid env rest th1 (fun (vs, th2) => Φ (vt :: vs, th2))) _ ?_
  iintro ⟨Hp, Hk⟩
  icases live_place_pts_extract_val_valid env _ dq v ty $$ Hp with ⟨Hp, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr loc ty ptr dq v
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget hwf hno $$ Hp
  iapply IrisITree.wpi_wand $$ Hld
  iintro %res ⟨%hres, Hp'⟩; subst hres; dsimp only
  iapply Hk $$ Hp' Hv

private theorem arcBox_switch_tupleU64Bool_field1_false {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (s : LocalName) (s_ptr : MrThinPtr) (cases : SpecMap Int BbName) (defaultBb okBb : BbName)
    (n : Int) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Field (.Local s) 1))) cases defaultBb)
    (hsw0 : (cases.get 0).getD defaultBb = okBb)
    (hfs : fr.func.locals.get s = some arcTupleU64BoolTy) (hs : fr.locals.get s = some s_ptr)
    (hwf_tup : arcTupleU64BoolTy.Wf X86_64 env.prog)
    (hal_s : arcAl8.isAligned s_ptr.addr = true)
    (hinb_end : SpecInt.inBounds (s_ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hpos_s : 0 < s_ptr.addr) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true };
    ▷ (live_place_pts X86_64 env root dq (.Tuple [.Int n, .Bool false]) arcTupleU64BoolTy ∗
      live_place_inbounds X86_64 root arcSz16 ∗
      (live_place_pts X86_64 env root dq (.Tuple [.Int n, .Bool false]) arcTupleU64BoolTy -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock okBb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro root; have hwf_b : MiniRust.Ty.Bool.Wf X86_64 env.prog := arc_bool_wf env.prog
  have hinb_8 : SpecInt.inBounds (s_ptr.addr + (⟨8⟩ : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (x := s_ptr.addr + (⟨8⟩ : Offset).bytes) (y := s_ptr.addr + 16)
      (Int.le_trans (Int.le_of_lt hpos_s) (Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 8)))
      (Int.add_le_add_left (by decide : (8 : Int) ≤ 16) s_ptr.addr) hinb_end
  have hal_flds : ∀ f ∈ ([({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (s_ptr.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; rcases List.mem_cons.mp hf with rfl | hf
    · cases hfl; change arcAl8.isAligned (s_ptr.addr + 0) = true; simpa using hal_s
    · rcases List.mem_cons.mp hf with rfl | hf
      · cases hfl; simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
      · cases hf
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk
    (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Field (.Local s) 1))) cases defaultBb hblk heq hterm _ ?_
  dsimp only [u8IntTy]; let self : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid self env (.Load (.Field (.Local s) 1)) _ _ ?_
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid); iintro ⟨Hs, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up s arcTupleU64BoolTy s_ptr hfs hs
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env root dq (.Tuple [.Int n, .Bool false])
    arcTupleU64BoolTy arcSz16 arcAl8 Size.ZERO ⟨8⟩ rfl (by dc) $$ [Hs] with ⟨%dq_a, Hraw, Halive, Hclose⟩; · iframe Hs Hinb
  have hplace_zero : (placeOffset root Size.ZERO).ptr.thin_pointer = root.ptr.thin_pointer := by
    simp [placeOffset, Size.ZERO, Size.bytes, root, ThinPointer.widen]
  iexists [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)], ⟨arcSz16, arcAl8, none⟩, none,
    ⟨8⟩, .Bool, (.Sized arcSz16 arcAl8), arcSz16, (.Sized arcSz1 arcAl1), dq_a
  isplitr; { ipureintro; exact ⟨rfl, by dc, by dc, rfl, rfl, rfl, by dc, rfl, by dc, hinb_8⟩ }
  isplitl [Halive]; { rw [← hplace_zero]; iexact Halive }; iintro Halive'
  ihave Hs' := Hclose $$ Hraw [Halive']; { rw [hplace_zero]; iexact Halive' }
  have his_sized : (!(LayoutStrategy.Sized arcSz1 arcAl1).isSized) = false := rfl
  simp only [his_sized, Bool.false_eq_true, ↓reduceIte]; ieval (unfold arcTupleU64BoolTy) at Hs'
  icases live_place_pts_tuple_field_acc_read (GF := GF) env root dq [.Int n, .Bool false]
    [({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] ⟨arcSz16, arcAl8, none⟩ 1 ⟨8⟩ .Bool
    hwf_tup hal_flds rfl $$ Hs' with ⟨%vi, %hvi, Hfld, Hclose_f⟩
  injection hvi with hvi_eq; subst hvi_eq
  have hp8_eq : ({ ptr := { thin_pointer := { addr := s_ptr.addr + (⟨8⟩ : Offset).bytes, provenance := s_ptr.provenance }, metadata := none }, aligned := true } : MrPlace) =
      placeOffset root ⟨8⟩ := by simp [placeOffset, root, ThinPointer.widen]
  dsimp only [ThinPointer.widen]; rw [hp8_eq]; iexists dq, (.Bool false); isplitr; { ipureintro; exact ⟨hwf_b, arc_bool_noSafePtrs⟩ }
  isplitl [Hfld]; { iexact Hfld }; iintro Hfld'; ihave Hs'' := Hclose_f $$ Hfld'
  iexists false; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }
  iexists 0, { stack := callers ++ [fr.jumpToBlock okBb], state := .Enabled, unwind_payloads := up }
  isplitr; { ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [hsw0]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up okBb }
  iapply Hk; unfold arcTupleU64BoolTy; iexact Hs''

theorem arc_iprop_cast {GF : BundledGFunctors} (P Q : IProp GF) (h : P = Q := by rfl) : P ⊢ Q := h ▸ .rfl

theorem arc_maxSizeForAlignment_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (func isizeFn : Function) (isizeName : FnName) (alTy : MiniRust.Ty) (alVal : MrValue) (R : IProp GF)
    (hwf : func.Wf X86_64 env.prog) (hisize_get : arcMonoProg.functions.get isizeName = some isizeFn)
    (hlay_al : alTy.layout? X86_64 = some (.Sized arcSz8 arcAl8)) (hno_al : alTy.hasNoSafePtrs = true)
    (habi_al : checkAbiCompatibility alTy alTy = .ret true) (hcal_au : alignAsUsizeMfn.locals.get (ln 1) = some alTy)
    (hau_spec : ⊢@{IProp GF} live_fn_spec env TermPost alignAsUsizeMfn (fun args => iprop(⌜args = [(alVal, alTy)]⌝)) (fun rv => iprop(⌜rv = .Int 8⌝)))
    (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some alTy)
    (hf2 : func.locals.get (ln 2) = some u64Ty) (hf3 : func.locals.get (ln 3) = some u64Ty)
    (hf4 : func.locals.get (ln 4) = some arcTupleU64BoolTy) (hf5 : func.locals.get (ln 5) = some u64Ty)
    (hf6 : func.locals.get (ln 6) = some alTy) (hf7 : func.locals.get (ln 7) = some stdI64Ty)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive (ln 4), .StorageLive (ln 2), .StorageLive (ln 3), .StorageLive (ln 7)],
      .Call (.Constant (.FnPointer isizeName) stdFnPtrTy) .Rust [] (.Local (ln 7)) (some (cacheBb 7)) none, .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨
      [.Assign (.Local (ln 3)) (.UnOp (.Cast (.IntToInt u64IntTy)) (.Load (.Local (ln 7)))), .StorageDead (ln 7)],
      .Call (.Constant (.FnPointer addOverflowUsizeName) stdFnPtrTy) .Rust
        [.ByValue (.Load (.Local (ln 3))), .ByValue (.Constant (.Int 1) u64Ty)] (.Local (ln 4)) (some (cacheBb 8)) (some (cacheBb 2)), .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[.Validate (.Local (ln 4)) false], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Field (.Local (ln 4)) 1))) ⟨[(0, cacheBb 3)]⟩ (cacheBb 9), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨
      [.Assign (.Local (ln 2)) (.Load (.Field (.Local (ln 4)) 0)), .StorageDead (ln 3),
       .StorageLive (ln 5), .StorageLive (ln 6), .Assign (.Local (ln 6)) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer alignAsUsizeName) stdFnPtrTy) .Rust [.InPlace (.Local (ln 6))] (.Local (ln 5)) (some (cacheBb 10)) (some (cacheBb 6)), .Regular⟩)
    (hbb10 : func.blocks.get (cacheBb 10) = some ⟨[], .Goto (cacheBb 5), .Regular⟩)
    (hbb5 : func.blocks.get (cacheBb 5) = some ⟨
      [.StorageDead (ln 6), .Assign (.Local (ln 0)) (.BinOp (.Int .SubUnchecked) (.Load (.Local (ln 2))) (.Load (.Local (ln 5)))),
       .StorageDead (ln 5), .StorageDead (ln 2)], .Return, .Regular⟩)
    (hisize_conv : isizeFn.calling_convention = .Rust) (hisize_ret : isizeFn.locals.get isizeFn.ret = some stdI64Ty) (hisize_args : isizeFn.args = []) :
    live_fn_spec env TermPost isizeFn (fun args => iprop(⌜args = []⌝ ∗ R)) (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ R)) ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = [(alVal, alTy)]⌝ ∗ R)) (fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ R)) := by
  obtain ⟨pIs, hpIs, hfrIs, hwfIs, hvszIs⟩ := arc_dom_resolve env hpc hdom isizeName isizeFn hisize_get
  obtain ⟨pAo, hpAo, hfrAo, hwfAo, hvszAo⟩ := arc_dom_resolve env hpc hdom addOverflowUsizeName addOverflowUsizeMfn (by sc)
  obtain ⟨pAu, hpAu, hfrAu, hwfAu, hvszAu⟩ := arc_dom_resolve env hpc hdom alignAsUsizeName alignAsUsizeMfn (by sc)
  have hao_spec := arc_addOverflowUsize_isizeMax1_live_fn_spec (GF := GF) env hpc TermPost
  have hwf_u64 := (Function.wf_locals_get hwf hf0).1; have hwf_al := (Function.wf_locals_get hwf hf1).1
  have hwf_tup := (Function.wf_locals_get hwf hf4).1; have hwf_i64 := (Function.wf_locals_get hwf hf7).1
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_tup : arcTupleU64BoolTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := rfl
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := (by dc); have hsz16 : Target.validSize X86_64 arcSz16 = true := by dc
  have habi_i64 : checkAbiCompatibility stdI64Ty stdI64Ty = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  have habi_tup : checkAbiCompatibility arcTupleU64BoolTy arcTupleU64BoolTy = .ret true := by rw [checkAbiCompatibility.eq_def]; cbv
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty alTy arcSz8 arcSz8 arcAl8 arcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; dc) (by dc) (by rw [hret]; dc) hlay_u64 hlay_al ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#His_fn, %harg, HR⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases List.cons.inj harg with ⟨hvt, _⟩; rcases Prod.mk.inj hvt.symm with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  let t2 := ln 2; let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7
  have hge4 : compare (ln 2) t4 ≠ .gt := (by dc); have hge2 : compare (ln 2) t2 ≠ .gt := by dc
  have hge3 : compare (ln 2) t3 ≠ .gt := (by dc); have hge7 : compare (ln 2) t7 ≠ .gt := by dc
  have hge5 : compare (ln 2) t5 ≠ .gt := (by dc); have hge6 : compare (ln 2) t6 ≠ .gt := (by dc); have hne01 : ln 0 ≠ ln 1 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := by dc
  have hne02 : ln 0 ≠ t2 := (by dc); have hne12 : ln 1 ≠ t2 := (by dc); have hne24 : t2 ≠ t4 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : t2 ≠ t3 := (by dc); have hne34 : t3 ≠ t4 := by dc
  have hne07 : ln 0 ≠ t7 := (by dc); have hne17 : ln 1 ≠ t7 := (by dc); have hne27 : t2 ≠ t7 := (by dc); have hne37 : t3 ≠ t7 := (by dc); have hne47 : t4 ≠ t7 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : t2 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := by dc
  have hne06 : ln 0 ≠ t6 := (by dc); have hne16 : ln 1 ≠ t6 := (by dc); have hne26 : t2 ≠ t6 := (by dc); have hne46 : t4 ≠ t6 := (by dc); have hne56 : t5 ≠ t6 := by dc
  std_val_hb arc_widePtrWf hlive hwf_al Hp1 hno_al at hbb0, hf1
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hsz16
  rename_i addr4 hbounds4
  arc_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz8
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  arc_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb0, hf7, hsz8
  iapply (live_wp_call_frame arc_widePtrWf (fnName := isizeName) (fnPtrTy := stdFnPtrTy) (caller_conv := .Rust)
    (arguments := []) (retLoc := t7) (nb := cacheBb 7) (ub := none) (callee_fn := isizeFn) (fnPtr := pIs) (retPtr := pt7)
    (ret_ty := stdI64Ty) (callee_ret_ty := stdI64Ty)
    (Pre := fun args => iprop(⌜args = []⌝ ∗ R)) (Post := fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ R))
    (Pargs := R) (Qargs := iprop(emp)) (evalArgs := []))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf7 }; { exact hlive.get (by live_mem) }
  { exact hpIs }; { exact hfrIs }; { exact hwfIs }; { exact hvszIs }; { exact hisize_conv.symm }; { exact hisize_ret }; { rfl }; { exact habi_i64 }
  { iintro HR'; iapply evalArgsWP_nil; dsimp only [listSep]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { itrivial }
    isplitl [HR']; { isplitr; { ipureintro; rfl }; iexact HR' }; itrivial }
  { rw [hisize_args]; rfl }; { intro _ _ _ hm; rw [hisize_args] at hm; simp at hm }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [HR]; { iexact HR }; isplitr; { iexact His_fn }
  iintro %rv7 _ ⟨%hrv7, HR⟩ Hp7; subst hrv7; dsimp only [StackFrame.jumpToBlock]
  iapply (arcBox_assign_unOp_local_uninit (dst := t3) (src := t7) (op := .Cast (.IntToInt u64IntTy))
    (srcTy := stdI64Ty) (dstTy := u64Ty) (srcVal := .Int 9223372036854775807) (outVal := .Int 9223372036854775807) (dq := .own 1))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf7 }; { exact hlive.get (by live_mem) }
  { exact hwf_u64 }; { exact hwf_i64 }; { cbv }
  { dsimp only [u64Ty, stdI64Ty, GlobalEnv.evalUnOpLang, GlobalEnv.evalCastOpLang, Bind.bind, Pure.pure,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]
    have hb : u64IntTy.bringInBounds 9223372036854775807 = 9223372036854775807 := by dc
    rw [hb] }
  { unfold val_valid; ipureintro; dc }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp7]; { iexact Hp7 }; iintro Hp3 Hp7
  arc_sd_hb hlive Htok7 Hp7 at t7 with hbb7, hf7
  iapply (live_wp_call_frame arc_widePtrWf (fnName := addOverflowUsizeName) (fnPtrTy := stdFnPtrTy) (caller_conv := .Rust)
    (arguments := [.ByValue (.Load (.Local t3)), .ByValue (.Constant (.Int 1) u64Ty)])
    (retLoc := t4) (nb := cacheBb 8) (ub := some (cacheBb 2)) (callee_fn := addOverflowUsizeMfn) (fnPtr := pAo) (retPtr := pt4)
    (ret_ty := arcTupleU64BoolTy) (callee_ret_ty := arcTupleU64BoolTy)
    (Pre := fun args => iprop(⌜args = [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Tuple [.Int 9223372036854775808, .Bool false]⌝))
    (Pargs := live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) u64Ty)
    (Qargs := live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int 9223372036854775807) u64Ty)
    (evalArgs := [(.Int 9223372036854775807, u64Ty), (.Int 1, u64Ty)]))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hpAo }; { exact hfrAo }; { exact hwfAo }; { exact hvszAo }; { rfl }; { rfl }; { rfl }; { exact habi_tup }
  { iintro Hp3'
    iapply (evalArgsWP_byValue_load_local_noSafePtrs (loc := t3) (ty := u64Ty) (ptr := pt3) (dq := .own 1) (v := .Int 9223372036854775807))
    { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
    isplitl [Hp3']; { iexact Hp3' }; iintro Hp3' #Hv3
    iapply evalArgsWP_byValue_const_int; iapply evalArgsWP_nil; dsimp only [listSep]
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { isplitr; { iexact Hv3 }; isplitr; { iapply (show ⊢@{IProp GF} val_valid X86_64 env (.Int 1) u64Ty from by unfold val_valid; ipureintro; dc) }; itrivial }
    isplitr; { ipureintro; rfl }; iexact Hp3' }
  { rfl }
  { intro loc cval cty hm
    change (loc, cval, cty) ∈ [(ln 1, .Int 9223372036854775807, u64Ty), (ln 2, .Int 1, u64Ty)] at hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨u64Ty, rfl, std_abi_self_u64, hwf_u64⟩ }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp3]; { iexact Hp3 }; isplitr; { iapply hao_spec }
  iintro %rv4 Hp3 %hrv4 Hp4; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto arc_widePtrWf hlive hwf_tup Hp4 arc_tupleU64Bool_noSafePtrs at hbb8, hf4, (Or.inr rfl)
  icases stackSlotTok_to_live_place_inbounds id4 .Stack addr4 arcSz16 arcAl8 $$ Htok4 with ⟨Htok4, #Hinb4⟩
  have hpt4_eq : ({ addr := addr4, provenance := some (id4, ()) } : MrThinPtr) = pt4 := rfl
  iapply (arcBox_switch_tupleU64Bool_field1_false (s := t4) (s_ptr := pt4) (cases := ⟨[(0, cacheBb 3)]⟩)
    (defaultBb := cacheBb 9) (okBb := cacheBb 3) (n := 9223372036854775808) (dq := .own 1))
  { exact hbb1 }; { rfl }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_tup }
  { exact hbounds4.2.1 }; { exact hbounds4.2.2 }; { exact hbounds4.1 }
  inext; isplitl [Hp4]; { iexact Hp4 }; isplitr; { rw [← hpt4_eq]; iexact Hinb4 }; iintro Hp4; dsimp only [StackFrame.jumpToBlock]
  have hinb4_0 : SpecInt.inBounds (pt4.addr + ({ raw := 0 } : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [pt4, Size.bytes, ThinPointer.widen] using live_place_inbounds_of_stack (p := { ptr := pt4.widen none, aligned := true }) hbounds4.1 hbounds4.2.2
  have hal_flds4 : ∀ f ∈ ([({ raw := 0 }, arcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (pt4.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; rcases List.mem_cons.mp hf with rfl | hf
    · cases hfl; change arcAl8.isAligned (pt4.addr + 0) = true; simpa [pt4] using hbounds4.2.1
    · rcases List.mem_cons.mp hf with rfl | hf
      · cases hfl; simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
      · cases hf
  iapply (live_wp_assign_field_load_local_uninit arc_widePtrWf (vals := [.Int 9223372036854775808, .Bool false]) (dq := .own 1))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_tup }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { rfl }; { rfl }; { exact hlay_tup }; { exact hlay_u64 }; { dc }; { dc }; { exact hinb4_0 }; { exact hal_flds4 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp4]; { ieval (unfold arcTupleU64BoolTy) at Hp4; iexact Hp4 }; isplitr; { rw [← hpt4_eq]; iexact Hinb4 }
  iintro Hp2 Hp4 _
  ihave Hp4 := arc_iprop_cast _ (live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1) (.Tuple [.Int 9223372036854775808, .Bool false]) arcTupleU64BoolTy) $$ Hp4
  arc_sd_hb hlive Htok3 Hp3 at t3 with hbb3, hf3
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb3, hf5, hsz8
  arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb3, hf6, hsz8
  std_load_un_hb arc_widePtrWf hlive Hun6 Hp1 Hp6 with hbb3, hf6, hf1, hwf_al, hno_al
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(alVal, alTy)]⌝)) (Post := fun rv => iprop(⌜rv = .Int 8⌝)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact hno_al }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hpAu }; { exact hfrAu }; { exact hwfAu }; { exact hvszAu }
  { rfl }; { rfl }; { exact std_abi_self_u64 }; { rfl }; { exact hcal_au }; { exact habi_al }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply hau_spec }
  iintro %rv5 %hrv5 _ Hp5 Hun6; subst hrv5; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb10; arc_sd_un_hb hlive Htok6 Hun6 at t6 with hbb5, hf6
  iapply (arcBox_assign_binOp_locals_uninit (dst := ln 0) (src1 := t2) (src2 := t5) (op := .Int .SubUnchecked)
    (ty1 := u64Ty) (ty2 := u64Ty) (dstTy := u64Ty) (v1 := .Int 9223372036854775808) (v2 := .Int 8) (outVal := .Int 9223372036854775800)
    (dq1 := .own 1) (dq2 := .own 1))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hf5 }; { exact hlive.get (by live_mem) }
  { exact hwf_u64 }; { exact hwf_u64 }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }; { exact arc_u64_noSafePtrs }
  { dsimp only [u64Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.pure, ExceptT.bindCont, ExceptT.lift, liftM, monadLift, MonadLift.monadLift,
      Specr.ITree.bind, Specr.ITree.pure, Specr.ITree.liftPanic]
    have hev : GlobalEnv.evalIntBinOp .SubUnchecked 9223372036854775808 8 u64IntTy = .ret (.ok 9223372036854775800) := by cbv
    have hb : u64IntTy.bringInBounds 9223372036854775800 = 9223372036854775800 := by dc
    rw [hev]; dsimp only [Specr.ITree.bind, ExceptT.bindCont]; rw [hb] }
  { unfold val_valid; ipureintro; dc }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hp5]; { iexact Hp5 }
  iintro Hp0 Hp2 Hp5
  arc_sd_hb hlive Htok5 Hp5 at t5 with hbb5, hf5
  arc_sd_hb hlive Htok2 Hp2 at t2 with hbb5, hf2
  let Post_ms : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ R)
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  iapply (live_wp_return_fn_live arc_widePtrWf (Post := Post_ms))
  { exact hbb5 }; { rfl }; { rfl }; { rfl }; { exact hrl0 }
  { rw [hret]; exact hlive.get (by live_mem) }
  { rw [hret]; apply hlive.perm_ret [(t4, pt4), (ln 1, p1)]; { live_mem }
    { rw [std_removeLocal_cons_ne (by dc), std_removeLocal_cons_eq, std_removeLocal_cons_ne (by dc), std_removeLocal_nil] } }
  { exact hprov0 }; { exact hlay_u64 }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok4 Hp4 Htok1 Hp1]
  · dsimp only [listSep]
    isplitl [Htok4 Hp4]
    · iapply (live_local_slot_res_of_pts env func t4 pt4 id4 arcSz16 arcAl8
        (.Tuple [.Int 9223372036854775808, .Bool false]) arcTupleU64BoolTy hf4 hlay_tup hprov4)
      iframe Htok4 Hp4
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 arcSz8 arcAl8 alVal alTy hf1 hlay_al hprov1); iframe Htok1 Hp1
    itrivial
  · dsimp only [Post_ms]; isplitr; { ipureintro; rfl }; iexact HR

theorem arc_isSizeAlignmentValid_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (func maxFn : Function) (maxName : FnName) (alTy : MiniRust.Ty) (alVal : MrValue) (R : IProp GF)
    (hwf : func.Wf X86_64 env.prog) (hmax_get : arcMonoProg.functions.get maxName = some maxFn)
    (hlay_al : alTy.layout? X86_64 = some (.Sized arcSz8 arcAl8)) (hno_al : alTy.hasNoSafePtrs = true)
    (habi_al : checkAbiCompatibility alTy alTy = .ret true)
    (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some .Bool) (hf1 : func.locals.get (ln 1) = some u64Ty)
    (hf2 : func.locals.get (ln 2) = some alTy) (hf3 : func.locals.get (ln 3) = some u64Ty)
    (hf4 : func.locals.get (ln 4) = some u64Ty) (hf5 : func.locals.get (ln 5) = some alTy)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive (ln 3), .Assign (.Local (ln 3)) (.Load (.Local (ln 1))),
       .StorageLive (ln 4), .StorageLive (ln 5), .Assign (.Local (ln 5)) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer maxName) stdFnPtrTy) .Rust [.InPlace (.Local (ln 5))] (.Local (ln 4)) (some (cacheBb 3)) (some (cacheBb 2)), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨
      [.StorageDead (ln 5), .Assign (.Local (ln 0)) (.BinOp (.Rel .Le) (.Load (.Local (ln 3))) (.Load (.Local (ln 4)))),
       .StorageDead (ln 4), .StorageDead (ln 3)], .Return, .Regular⟩)
    (hmax_conv : maxFn.calling_convention = .Rust) (hmax_ret : maxFn.locals.get maxFn.ret = some u64Ty)
    (hmax_args : maxFn.args = [ln 1]) (hmax_a1 : maxFn.locals.get (ln 1) = some alTy) :
    live_fn_spec env TermPost maxFn (fun args => iprop(⌜args = [(alVal, alTy)]⌝ ∗ R)) (fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ R)) ⊢@{IProp GF}
      live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Int 16, u64Ty), (alVal, alTy)]⌝ ∗ R)) (fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)) := by
  obtain ⟨pMx, hpMx, hfrMx, hwfMx, hvszMx⟩ := arc_dom_resolve env hpc hdom maxName maxFn hmax_get
  have hwf_b := (Function.wf_locals_get hwf hf0).1; have hwf_u64 := (Function.wf_locals_get hwf hf1).1
  have hwf_al := (Function.wf_locals_get hwf hf2).1
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) .Bool u64Ty alTy
    (Size.fromBytesConst 1) arcSz8 arcSz8 Align.ONE arcAl8 arcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; dc) (by dc) (by dc)
    (by rw [hret]; dc) (by rw [hret]; dc) (by dc) hlay_b hlay_u64 hlay_al ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hmx_fn, %harg, HR⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; cases hv2.symm; cases hty2.symm; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  have hge3 : compare (ln 3) t3 ≠ .gt := (by dc); have hge4 : compare (ln 3) t4 ≠ .gt := (by dc); have hge5 : compare (ln 3) t5 ≠ .gt := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : ln 2 ≠ t3 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := (by dc); have hne24 : ln 2 ≠ t4 := (by dc); have hne34 : t3 ≠ t4 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : ln 2 ≠ t5 := (by dc); have hne35 : t3 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := by dc
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf_al Hp2 hno_al at hbb0, hf2
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz8
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp1 Hp3 with hbb0, hf3, hf1, hwf_u64, arc_u64_noSafePtrs
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hsz8
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hsz8
  std_load_un_hb arc_widePtrWf hlive Hun5 Hp2 Hp5 with hbb0, hf5, hf2, hwf_al, hno_al
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(alVal, alTy)]⌝ ∗ R)) (Post := fun rv => iprop(⌜rv = .Int 9223372036854775800⌝ ∗ R)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact hno_al }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hpMx }; { exact hfrMx }; { exact hwfMx }; { exact hvszMx }
  { exact hmax_conv.symm }; { exact hmax_ret }; { exact std_abi_self_u64 }; { exact hmax_args }; { exact hmax_a1 }; { exact habi_al }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitl [HR]; { isplitr; { ipureintro; rfl }; iexact HR }; isplitr; { iexact Hmx_fn }
  iintro %rv4 ⟨%hrv4, HR⟩ _ Hp4 Hun5; subst hrv4; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3; arc_sd_un_hb hlive Htok5 Hun5 at t5 with hbb1, hf5
  iapply (arcBox_assign_binOp_locals_uninit (dst := ln 0) (src1 := t3) (src2 := t4) (op := .Rel .Le)
    (ty1 := u64Ty) (ty2 := u64Ty) (dstTy := .Bool) (v1 := .Int 16) (v2 := .Int 9223372036854775800) (outVal := .Bool true)
    (dq1 := .own 1) (dq2 := .own 1))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hwf_b }; { exact hwf_u64 }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }; { exact arc_u64_noSafePtrs }
  { dsimp only [u64Ty, GlobalEnv.evalBinOpLang, Bind.bind, Pure.pure, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.pure, ExceptT.bindCont, Specr.ITree.bind, Specr.ITree.pure]; rfl }
  { unfold val_valid; ipureintro; trivial }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp3]; { iexact Hp3 }; isplitl [Hp4]; { iexact Hp4 }; iintro Hp0 Hp3 Hp4
  arc_sd_hb hlive Htok4 Hp4 at t4 with hbb1, hf4; arc_sd_hb hlive Htok3 Hp3 at t3 with hbb1, hf3
  iapply (std_return_fn_2 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (ret_ty := .Bool) (ty1 := u64Ty) (ty2 := alTy)
    (ret_val := .Bool true) (v1 := .Int 16) (v2 := alVal) (Post := fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }; { dc }; { dc }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay_b }; { exact hlay_u64 }; { exact hlay_al }; { exact hwf_b }; { exact arc_bool_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact HR

macro "arc_dsimp_fr" : tactic => `(tactic|
  try dsimp only [StackFrame.jumpToBlock, StackFrame.func, StackFrame.locals,
    StackFrame.stack_pop_action, StackFrame.next_block, StackFrame.next_stmt, StackFrame.extra])

arc_norm_bbs sav_bb isSizeAlignValidMfn [0, 10, 1, 3, 5, 7, 11, 8, 6]

private theorem arcOptAlignTy_abiCompat : checkAbiCompatibility arcOptAlignTy arcOptAlignTy = .ret true := by
  refine std_abi_self_enum2 arcOptAlignTy _ _ stdI64IntTy _ arcSz8 arcAl8 rfl (by dc)
    std_abi_self_emptyTuple (std_abi_self_tuple1 stdAlignTy arcSz8 arcAl8 std_abi_self_align (by dc) (by dc))
    (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)

private theorem arc_isSizeAlignValid_bb7_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr) (up : SpecList MrThinPtr)
    (locs : SpecMap LocalName MrThinPtr) (ret_ptr p1 p2 pt3 pt6 : MrThinPtr)
    (id0 id1 id2 id3 id6 : AllocId) (R : IProp GF)
    (hlive : LiveLocals (ln 3) locs [(ln 3, pt3), (ln 6, pt6), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ()))
    (hprov6 : pt6.provenance = some (id6, ())) :
    live_fn_spec env TermPost isSizeAlignmentValidInMfn
      (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ R))
      (fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)) -∗
    R -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr (Size.fromBytesConst 1) Align.ONE -∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) .Bool -∗
    stackSlotTok X86_64 id1 .Stack p1.addr arcSz8 arcAl8 -∗
    live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Int 16) u64Ty -∗
    stackSlotTok X86_64 id2 .Stack p2.addr arcSz8 arcAl8 -∗
    live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } (.own 1) (.Int 8) u64Ty -∗
    stackSlotTok X86_64 id3 .Stack pt3.addr arcSz8 arcAl8 -∗
    live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (stdAlignVal 8) stdAlignTy -∗
    stackSlotTok X86_64 id6 .Stack pt6.addr arcSz8 arcAl8 -∗
    live_place_pts X86_64 env { ptr := pt6.widen none, aligned := true } (.own 1) (.Int 1) stdI64Ty -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) .Bool -∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      (⌜ret_val = .Bool true⌝ ∗ R) -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val .Bool -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := isSizeAlignValidMfn, locals := locs,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := { raw := mkName 7 }, next_stmt := 0 + 1 + 1 + 1, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  obtain ⟨pSv, hpSv, hfrSv, hwfSv, hvszSv⟩ := arc_dom_resolve env hpc hdom isSizeAlignmentValidInName isSizeAlignmentValidInMfn (by sc)
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isSizeAlignValidName = some isSizeAlignValidMfn)).1
  have hf0 : isSizeAlignValidMfn.locals.get (ln 0) = some .Bool := rfl; have hf1 : isSizeAlignValidMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : isSizeAlignValidMfn.locals.get (ln 2) = some u64Ty := rfl; have hf3 : isSizeAlignValidMfn.locals.get (ln 3) = some stdAlignTy := by sc
  have hf6 : isSizeAlignValidMfn.locals.get (ln 6) = some stdI64Ty := rfl; have hf7 : isSizeAlignValidMfn.locals.get (ln 7) = some u64Ty := rfl
  have hf8 : isSizeAlignValidMfn.locals.get (ln 8) = some stdAlignTy := by sc
  have hwf_b := (Function.wf_locals_get hwf hf0).1; have hwf_u64 := (Function.wf_locals_get hwf hf1).1
  have hwf_al := (Function.wf_locals_get hwf hf3).1
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have hbb7 : isSizeAlignValidMfn.blocks.get (cacheBb 7) = some sav_bb7 := (by sc); have hbb11 : isSizeAlignValidMfn.blocks.get (cacheBb 11) = some sav_bb11 := by sc
  have hbb8 : isSizeAlignValidMfn.blocks.get (cacheBb 8) = some sav_bb8 := (by sc); have hbb6 : isSizeAlignValidMfn.blocks.get (cacheBb 6) = some sav_bb6 := by sc
  have hret_f : isSizeAlignValidMfn.ret = ln 0 := rfl
  let t3 := ln 3; let t6 := ln 6; let t7 := ln 7; let t8 := ln 8
  have hge7 : compare (ln 3) t7 ≠ .gt := (by dc); have hge8 : compare (ln 3) t8 ≠ .gt := (by dc); have hne06 : ln 0 ≠ t6 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : ln 2 ≠ t3 := (by dc); have hne36 : t3 ≠ t6 := by dc
  have hne07 : ln 0 ≠ t7 := (by dc); have hne17 : ln 1 ≠ t7 := (by dc); have hne27 : ln 2 ≠ t7 := (by dc); have hne37 : t3 ≠ t7 := (by dc); have hne67 : t6 ≠ t7 := by dc
  have hne08 : ln 0 ≠ t8 := (by dc); have hne18 : ln 1 ≠ t8 := (by dc); have hne28 : ln 2 ≠ t8 := (by dc); have hne38 : t3 ≠ t8 := (by dc); have hne68 : t6 ≠ t8 := (by dc); have hne78 : t7 ≠ t8 := by dc
  iintro #Hsv_fn HR Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok6 Hp6 Hdst Hcont
  arc_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb7, hf7, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun7 Hp1 Hp7 with hbb7, hf7, hf1, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  arc_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb7, hf8, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun8 Hp3 Hp8 with hbb7, hf8, hf3, hwf_al, stdAlignTy_hasNoSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_call_2 arc_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ R))
    (Post := fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)))
  { exact hbb7 }; { rfl }; { rfl }
  { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { exact hf8 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact stdAlignTy_hasNoSafePtrs }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hpSv }; { exact hfrSv }; { exact hwfSv }; { exact hvszSv }
  { rfl }; { rfl }; { exact std_abi_self_bool }; { rfl }; { rfl }; { sc }; { exact std_abi_self_u64 }; { exact std_abi_self_align }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp7]; { iexact Hp7 }; isplitl [Hp8]; { iexact Hp8 }
  isplitl [HR]; { isplitr; { ipureintro; rfl }; iexact HR }; isplitr; { iexact Hsv_fn }
  iintro %rv0 ⟨%hrv0, HR⟩ _ Hp0 Hun7 Hun8; subst hrv0; arc_dsimp_fr
  std_opt_val_goto arc_widePtrWf hlive hwf_b Hp0 arc_bool_noSafePtrs at hbb11, hf0, (Or.inr rfl); arc_dsimp_fr
  arc_sd_un_hb hlive Htok8 Hun8 at t8 with hbb8, hf8; arc_dsimp_fr
  arc_sd_un_hb hlive Htok7 Hun7 at t7 with hbb8, hf7; arc_dsimp_fr
  arc_sd_hb hlive Htok3 Hp3 at t3 with hbb8, hf3; arc_dsimp_fr
  std_goto_hb hbb8; arc_dsimp_fr
  iapply (std_return_fn_2_with1 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t6) (ret_ty := .Bool) (ty1 := u64Ty) (ty2 := u64Ty) (tyex := stdI64Ty)
    (ret_val := .Bool true) (v1 := .Int 16) (v2 := .Int 8) (vex := .Int 1) (Post := fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)))
  { rfl }; { exact hbb6 }; { rfl }; { rfl }; { exact hret_f }; { dc }; { dc }; { exact hne06 }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf6 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov6 }
  { exact hlay_b }; { exact hlay_u64 }; { exact hlay_u64 }; { exact hlay_i64 }; { exact hwf_b }; { exact arc_bool_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }; isplitr; { ipureintro; rfl }; iexact HR

private theorem arc_isSizeAlignValid_inStaticInit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (R : IProp GF) :
    live_fn_spec env TermPost isSizeAlignmentValidInMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (stdAlignVal 8, stdAlignTy)]⌝ ∗ R))
        (fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)) ⊢@{IProp GF}
      live_fn_spec env TermPost isSizeAlignValidMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (.Int 8, u64Ty)]⌝ ∗ R))
        (fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)) := by
  obtain ⟨pAn, hpAn, hfrAn, hwfAn, hvszAn⟩ := arc_dom_resolve env hpc hdom alignNewName alignNewMfn (by sc)
  have han_spec := arc_alignNew8_live_fn_spec (GF := GF) env hpc TermPost hdom
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isSizeAlignValidName = some isSizeAlignValidMfn)).1
  have hf0 : isSizeAlignValidMfn.locals.get (ln 0) = some .Bool := rfl; have hf1 : isSizeAlignValidMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : isSizeAlignValidMfn.locals.get (ln 2) = some u64Ty := rfl; have hf3 : isSizeAlignValidMfn.locals.get (ln 3) = some stdAlignTy := by sc
  have hf4 : isSizeAlignValidMfn.locals.get (ln 4) = some arcOptAlignTy := (by sc); have hf5 : isSizeAlignValidMfn.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : isSizeAlignValidMfn.locals.get (ln 6) = some stdI64Ty := rfl
  have hwf_u64 := (Function.wf_locals_get hwf hf1).1; have hwf_al := (Function.wf_locals_get hwf hf3).1
  have hwf_opt := (Function.wf_locals_get hwf hf4).1; have hwf_i64 := (Function.wf_locals_get hwf hf6).1
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_opt : arcOptAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_i64 : stdI64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := (by dc); have hno_opt : arcOptAlignTy.hasNoSafePtrs = true := arcOptAlignTy_hasNoSafePtrs
  have hbb0 : isSizeAlignValidMfn.blocks.get (cacheBb 0) = some sav_bb0 := (by sc); have hbb10 : isSizeAlignValidMfn.blocks.get (cacheBb 10) = some sav_bb10 := by sc
  have hbb1 : isSizeAlignValidMfn.blocks.get (cacheBb 1) = some sav_bb1 := (by sc); have hbb3 : isSizeAlignValidMfn.blocks.get (cacheBb 3) = some sav_bb3 := by sc
  have hbb5 : isSizeAlignValidMfn.blocks.get (cacheBb 5) = some sav_bb5 := (by sc); have hbb7 : isSizeAlignValidMfn.blocks.get (cacheBb 7) = some sav_bb7 := by sc
  have hret_f : isSizeAlignValidMfn.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost isSizeAlignValidMfn (ln 3) (ln 1) (ln 2) .Bool u64Ty u64Ty
    (Size.fromBytesConst 1) arcSz8 arcSz8 Align.ONE arcAl8 arcAl8 _ _
    rfl hf0 hf1 hf2 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) hlay_b hlay_u64 hlay_u64 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hsv_fn, %harg, HR⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; dsimp only [fr]; rw [hret_f] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6
  have hge6 : compare (ln 3) t6 ≠ .gt := (by dc); have hge4 : compare (ln 3) t4 ≠ .gt := by dc
  have hge5 : compare (ln 3) t5 ≠ .gt := (by dc); have hge3 : compare (ln 3) t3 ≠ .gt := by dc
  have hne06 : ln 0 ≠ t6 := (by dc); have hne16 : ln 1 ≠ t6 := (by dc); have hne26 : ln 2 ≠ t6 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := (by dc); have hne24 : ln 2 ≠ t4 := (by dc); have hne46 : t4 ≠ t6 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : ln 2 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := (by dc); have hne56 : t5 ≠ t6 := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : ln 2 ≠ t3 := (by dc); have hne34 : t3 ≠ t4 := (by dc); have hne36 : t3 ≠ t6 := by dc
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp2 arc_u64_noSafePtrs at hbb0, hf2; arc_dsimp_fr
  arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb0, hf6, hsz8
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hsz8
  rename_i addr4 hbounds4
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun5 Hp2 Hp5 with hbb0, hf5, hf2, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_call_1 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 8, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Variant 1 (.Tuple [stdAlignVal 8])⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hpAn }; { exact hfrAn }; { exact hwfAn }; { exact hvszAn }
  { rfl }; { sc }; { exact arcOptAlignTy_abiCompat }; { rfl }; { rfl }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply han_spec }
  iintro %rv4 %hrv4 _ Hp4 Hun5; subst hrv4; arc_dsimp_fr
  std_opt_val_goto arc_widePtrWf hlive hwf_opt Hp4 hno_opt at hbb10, hf4, (Or.inr rfl); arc_dsimp_fr
  std_goto_hb hbb1; arc_dsimp_fr
  arc_sd_un_hb hlive Htok5 Hun5 at t5 with hbb3, hf5; arc_dsimp_fr
  icases stackSlotTok_to_live_place_inbounds id4 .Stack addr4 arcSz8 arcAl8 $$ Htok4 with ⟨Htok4, #Hinb4⟩
  have hpt4_eq : ({ addr := addr4, provenance := some (id4, ()) } : MrThinPtr) = pt4 := rfl
  have hinb4_0 : SpecInt.inBounds pt4.addr .Unsigned (Target.ptrSize X86_64) = true :=
    live_place_inbounds_of_stack (p := { ptr := pt4.widen none, aligned := true }) hbounds4.1 hbounds4.2.2
  iapply (std_live_wp_assign_intToInt_getDiscriminant_local_uninit arc_widePtrWf (d := 1) (data := .Tuple [stdAlignVal 8]))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_i64 }; { exact hwf_opt }
  { dc }; { dc }; { exact hinb4_0 }; { exact hbounds4.2.2 }
  inext; isplitl [Hun6]; { ieval (dsimp [stdI64Ty, stdI64IntTy, Size.fromBytesConst, pt6]) at Hun6; iexact Hun6 }
  isplitl [Hp4]; { ieval (unfold arcOptAlignTy) at Hp4; iexact Hp4 }
  isplitr; { rw [← hpt4_eq]; iexact Hinb4 }
  iintro Hp6 Hp4 _; arc_dsimp_fr
  ihave Hp6 := arc_iprop_cast _ (live_place_pts X86_64 env { ptr := pt6.widen none, aligned := true } (.own 1) (.Int 1) stdI64Ty)
    (by dsimp [stdI64Ty, stdI64IntTy, Size.fromBytesConst]; rw [show ({ signed := .Signed, size := ⟨8⟩ } : IntType).bringInBounds 1 = 1 from by dc]) $$ Hp6
  iapply (std_live_wp_switch_int (d := 1) (fallback := cacheBb 4) (target := cacheBb 5))
  { exact hbb3 }; { rfl }; { rfl }; { dc }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf_i64 }
  inext; isplitl [Hp6]; { iexact Hp6 }; iintro Hp6; arc_dsimp_fr
  std_goto_hb hbb5; arc_dsimp_fr
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb7, hf3, hsz8; arc_dsimp_fr
  iapply (std_live_wp_assign_field_load_downcast_local_uninit arc_widePtrWf (dq := .own 1) (vals := [stdAlignVal 8]) (v_f := stdAlignVal 8))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_opt }; { exact hwf_al }; { exact stdAlignTy_hasNoSafePtrs }
  { rfl }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hlay_al }; { dc }; { dc }
  { simpa [ThinPointer.widen, Size.bytes, Size.ZERO, Int.add_zero] using hinb4_0 }
  { intro fld hfld fsz fal hlayf; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfld; subst hfld
    rw [hlay_al] at hlayf; cases hlayf; simpa [pt4, Size.bytes, Size.ZERO, Int.add_zero] using hbounds4.2.1 }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp4]; { iexact Hp4 }; isplitr; { rw [← hpt4_eq]; iexact Hinb4 }
  iintro Hp3 Hp4 _; arc_dsimp_fr
  ihave Hp4 := arc_iprop_cast _ (live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1) (.Variant 1 (.Tuple [stdAlignVal 8])) arcOptAlignTy) $$ Hp4
  arc_sd_hb hlive Htok4 Hp4 at t4 with hbb7, hf4; arc_dsimp_fr
  iapply (arc_isSizeAlignValid_bb7_tail env hpc TermPost hdom tid callers caller_fr nb ub caller_ret_ptr up
    _ ret_ptr p1 p2 pt3 pt6 id0 id1 id2 id3 id6 R hlive hprov0 hprov1 hprov2 hprov3 hprov6) $$
    Hsv_fn HR Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok6 Hp6 Hdst Hcont

theorem arc_preconditionCheck2_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (func validFn : Function) (validName : FnName) (ty2 : MiniRust.Ty) (v2 : MrValue) (R : IProp GF)
    (hwf : func.Wf X86_64 env.prog)
    (hval_get : arcMonoProg.functions.get validName = some validFn)
    (hlay2 : ty2.layout? X86_64 = some (.Sized arcSz8 arcAl8))
    (hno2 : ty2.hasNoSafePtrs = true)
    (habi2 : checkAbiCompatibility ty2 ty2 = .ret true)
    (hstart : func.start = cacheBb 0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some MiniRust.unitTy) (hf1 : func.locals.get (ln 1) = some u64Ty)
    (hf2 : func.locals.get (ln 2) = some ty2) (hf3 : func.locals.get (ln 3) = some .Bool)
    (hf4 : func.locals.get (ln 4) = some u64Ty) (hf5 : func.locals.get (ln 5) = some ty2)
    (hbb0 : func.blocks.get (cacheBb 0) = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive (ln 3), .StorageLive (ln 4), .Assign (.Local (ln 4)) (.Load (.Local (ln 1))),
       .StorageLive (ln 5), .Assign (.Local (ln 5)) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer validName) stdFnPtrTy) .Rust
        [.InPlace (.Local (ln 4)), .InPlace (.Local (ln 5))]
        (.Local (ln 3)) (some (cacheBb 10)) (some (cacheBb 2)), .Regular⟩)
    (hbb10 : func.blocks.get (cacheBb 10) = some ⟨[.Validate (.Local (ln 3)) false], .Goto (cacheBb 1), .Regular⟩)
    (hbb1 : func.blocks.get (cacheBb 1) = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local (ln 3))))
        ⟨[(0, cacheBb 4)]⟩ (cacheBb 3), .Regular⟩)
    (hbb3 : func.blocks.get (cacheBb 3) = some ⟨[], .Goto (cacheBb 5), .Regular⟩)
    (hbb5 : func.blocks.get (cacheBb 5) = some ⟨
      [.StorageDead (ln 5), .StorageDead (ln 4),
       .Assign (.Local (ln 0)) (.Tuple [] MiniRust.unitTy), .StorageDead (ln 3)],
      .Return, .Regular⟩)
    (hval_conv : validFn.calling_convention = .Rust)
    (hval_ret : validFn.locals.get validFn.ret = some .Bool)
    (hval_args : validFn.args = [ln 1, ln 2])
    (hval_a1 : validFn.locals.get (ln 1) = some u64Ty)
    (hval_a2 : validFn.locals.get (ln 2) = some ty2) :
    live_fn_spec env TermPost validFn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (v2, ty2)]⌝ ∗ R))
        (fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)) ⊢@{IProp GF}
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (v2, ty2)]⌝ ∗ R))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ R)) := by
  obtain ⟨pVl, hpVl, hfrVl, hwfVl, hvszVl⟩ := arc_dom_resolve env hpc hdom validName validFn hval_get
  have hwf_u := (Function.wf_locals_get hwf hf0).1; have hwf_u64 := (Function.wf_locals_get hwf hf1).1
  have hwf2 := (Function.wf_locals_get hwf hf2).1; have hwf_b := (Function.wf_locals_get hwf hf3).1
  have hlay_u : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz1 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := by dc
  have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) MiniRust.unitTy u64Ty ty2
    Size.ZERO arcSz8 arcSz8 Align.ONE arcAl8 arcAl8 _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; dc) (by dc) (by dc)
    (by rw [hret]; dc) (by rw [hret]; dc) (by dc) hlay_u hlay_u64 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2' ty1 ty2'
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hvl_fn, %harg, HR⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, hv2, hty2⟩; cases hv2.symm; cases hty2.symm; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5
  have hge3 : compare (ln 3) t3 ≠ .gt := (by dc); have hge4 : compare (ln 3) t4 ≠ .gt := (by dc); have hge5 : compare (ln 3) t5 ≠ .gt := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : ln 2 ≠ t3 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := (by dc); have hne24 : ln 2 ≠ t4 := (by dc); have hne34 : t3 ≠ t4 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : ln 2 ≠ t5 := (by dc); have hne35 : t3 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := by dc
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf2 Hp2 hno2 at hbb0, hf2; arc_dsimp_fr
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz1
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hf4, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun4 Hp1 Hp4 with hbb0, hf4, hf1, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hf5, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun5 Hp2 Hp5 with hbb0, hf5, hf2, hwf2, hno2; arc_dsimp_fr
  iapply (std_live_wp_call_2 arc_widePtrWf (Pre := fun args => iprop(⌜args = [(.Int 16, u64Ty), (v2, ty2)]⌝ ∗ R))
    (Post := fun rv => iprop(⌜rv = .Bool true⌝ ∗ R)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno2 }
  { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hpVl }; { exact hfrVl }; { exact hwfVl }; { exact hvszVl }
  { exact hval_conv.symm }; { exact hval_ret }; { exact std_abi_self_bool }
  { exact hval_args }; { exact hval_a1 }; { exact hval_a2 }; { exact std_abi_self_u64 }; { exact habi2 }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp4]; { iexact Hp4 }; isplitl [Hp5]; { iexact Hp5 }
  isplitl [HR]; { isplitr; { ipureintro; rfl }; iexact HR }; isplitr; { iexact Hvl_fn }
  iintro %rv3 ⟨%hrv3, HR⟩ _ Hp3 Hun4 Hun5; subst hrv3; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto arc_widePtrWf hlive hwf_b Hp3 arc_bool_noSafePtrs at hbb10, hf3, (Or.inr rfl)
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3; arc_dsimp_fr
  arc_sd_un_hb hlive Htok5 Hun5 at t5 with hbb5, hf5; arc_dsimp_fr
  arc_sd_un_hb hlive Htok4 Hun4 at t4 with hbb5, hf4; arc_dsimp_fr
  iapply (std_live_wp_assign_unitTuple_uninit arc_widePtrWf (dst := ln 0) (dst_ptr := ret_ptr))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_u }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0; arc_dsimp_fr
  arc_sd_hb hlive Htok3 Hp3 at t3 with hbb5, hf3; arc_dsimp_fr
  iapply (std_return_fn_2 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (ret_ty := MiniRust.unitTy) (ty1 := u64Ty) (ty2 := ty2)
    (ret_val := .Tuple []) (v1 := .Int 16) (v2 := v2) (Post := fun rv => iprop(⌜rv = unitValue⌝ ∗ R)))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret }; { dc }; { dc }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay_u }; { exact hlay_u64 }; { exact hlay2 }; { exact hwf_u }; { exact arc_unit_noSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iexact HR

arc_norm_bbs fsa_bb fromSizeAlignUnchkMfn [0, 1, 6, 3, 5]

private theorem arc_fromSizeAlignUnchk_bb6_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem X86_64))) (caller_fr : StackFrame (BasicMem X86_64))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : MrThinPtr) (up : SpecList MrThinPtr)
    (locs goal_locs : SpecMap LocalName MrThinPtr) (ret_ptr p1 p2 pt3 pt4 pt5 pt6 pt10 : MrThinPtr)
    (id0 id1 id2 id3 id4 id5 id6 id10 : AllocId) (R : IProp GF)
    (hlive : LiveLocals (ln 3) locs
      [(ln 6, pt6), (ln 5, pt5), (ln 4, pt4), (ln 10, pt10), (ln 3, pt3), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
    (hlocs : locs = goal_locs)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ()))
    (hprov4 : pt4.provenance = some (id4, ())) (hprov5 : pt5.provenance = some (id5, ()))
    (hprov6 : pt6.provenance = some (id6, ())) (hprov10 : pt10.provenance = some (id10, ())) :
    R -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr arcSz16 arcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdLayoutTy -∗
    stackSlotTok X86_64 id1 .Stack p1.addr arcSz8 arcAl8 -∗
    live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } (.own 1) (.Int 16) u64Ty -∗
    stackSlotTok X86_64 id2 .Stack p2.addr arcSz8 arcAl8 -∗
    live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } (.own 1) (.Int 8) u64Ty -∗
    stackSlotTok X86_64 id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE -∗
    live_place_pts X86_64 env { ptr := pt3.widen none, aligned := true } (.own 1) (.Bool true) .Bool -∗
    stackSlotTok X86_64 id4 .Stack pt4.addr Size.ZERO Align.ONE -∗
    live_place_pts X86_64 env { ptr := pt4.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
    stackSlotTok X86_64 id5 .Stack pt5.addr arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := pt5.widen none, aligned := true } (.own 1) u64Ty -∗
    stackSlotTok X86_64 id6 .Stack pt6.addr arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 env { ptr := pt6.widen none, aligned := true } (.own 1) u64Ty -∗
    stackSlotTok X86_64 id10 .Stack pt10.addr (Size.fromBytesConst 1) Align.ONE -∗
    live_place_pts X86_64 env { ptr := pt10.widen none, aligned := true } (.own 1) (.Bool true) .Bool -∗
    live_place_pts_uninit X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdLayoutTy -∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      (⌜ret_val = stdLayoutVal 16 8⌝ ∗ R) -∗
      live_place_pts X86_64 env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdLayoutTy -∗
      threadWP env TermPost tid caller_th') -∗
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++
          [{ func := fromSizeAlignUnchkMfn, locals := goal_locs,
             stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
             next_block := { raw := mkName 6 }, next_stmt := 0, extra := () }],
        state := .Enabled, unwind_payloads := up } := by
  subst hlocs
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get fromSizeAlignUnchkName = some fromSizeAlignUnchkMfn)).1
  have hf0 : fromSizeAlignUnchkMfn.locals.get (ln 0) = some stdLayoutTy := (by sc); have hf1 : fromSizeAlignUnchkMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : fromSizeAlignUnchkMfn.locals.get (ln 2) = some u64Ty := rfl; have hf3 : fromSizeAlignUnchkMfn.locals.get (ln 3) = some .Bool := rfl
  have hf4 : fromSizeAlignUnchkMfn.locals.get (ln 4) = some MiniRust.unitTy := rfl; have hf5 : fromSizeAlignUnchkMfn.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : fromSizeAlignUnchkMfn.locals.get (ln 6) = some u64Ty := rfl; have hf7 : fromSizeAlignUnchkMfn.locals.get (ln 7) = some u64Ty := rfl
  have hf8 : fromSizeAlignUnchkMfn.locals.get (ln 8) = some stdAlignTy := (by sc); have hf9 : fromSizeAlignUnchkMfn.locals.get (ln 9) = some u64Ty := rfl
  have hf10 : fromSizeAlignUnchkMfn.locals.get (ln 10) = some .Bool := rfl
  have hwf_lay := (Function.wf_locals_get hwf hf0).1; have hwf_u64 := (Function.wf_locals_get hwf hf1).1
  have hwf_u := (Function.wf_locals_get hwf hf4).1; have hwf_al := (Function.wf_locals_get hwf hf8).1
  have hlay_lay : stdLayoutTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := stdLayoutTy_layout? X86_64
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_al : stdAlignTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := stdAlignTy_layout? X86_64
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have hval_tup : val_valid (GF := GF) X86_64 env (.Int 16) u64Ty ∗ val_valid (GF := GF) X86_64 env (stdAlignVal 8) stdAlignTy ⊢
      val_valid (GF := GF) X86_64 env (stdLayoutVal 16 8) stdLayoutTy := by
    iintro ⟨_, _⟩; iapply (stdLayoutTy_val_valid env (by dc) isValidStdAlign_eight); itrivial
  have hbb6 : fromSizeAlignUnchkMfn.blocks.get (cacheBb 6) = some fsa_bb6 := (by sc); have hbb3 : fromSizeAlignUnchkMfn.blocks.get (cacheBb 3) = some fsa_bb3 := by sc
  have hbb5 : fromSizeAlignUnchkMfn.blocks.get (cacheBb 5) = some fsa_bb5 := (by sc); have hret_f : fromSizeAlignUnchkMfn.ret = ln 0 := rfl
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t7 := ln 7; let t8 := ln 8; let t9 := ln 9; let t10 := ln 10
  have hge7 : compare (ln 3) t7 ≠ .gt := (by dc); have hge8 : compare (ln 3) t8 ≠ .gt := (by dc); have hge9 : compare (ln 3) t9 ≠ .gt := by dc
  have hne010 : ln 0 ≠ t10 := (by dc); have hne310 : t3 ≠ t10 := by dc
  have hne07 : ln 0 ≠ t7 := (by dc); have hne17 : ln 1 ≠ t7 := (by dc); have hne27 : ln 2 ≠ t7 := (by dc); have hne710 : t7 ≠ t10 := by dc
  have hne08 : ln 0 ≠ t8 := (by dc); have hne18 : ln 1 ≠ t8 := (by dc); have hne28 : ln 2 ≠ t8 := (by dc); have hne78 : t7 ≠ t8 := (by dc); have hne810 : t8 ≠ t10 := by dc
  have hne09 : ln 0 ≠ t9 := (by dc); have hne19 : ln 1 ≠ t9 := (by dc); have hne29 : ln 2 ≠ t9 := (by dc); have hne79 : t7 ≠ t9 := (by dc); have hne89 : t8 ≠ t9 := (by dc); have hne910 : t9 ≠ t10 := by dc
  iintro HR Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Hun5 Htok6 Hun6 Htok10 Hp10 Hdst Hcont
  std_opt_val_goto arc_widePtrWf hlive hwf_u Hp4 arc_unit_noSafePtrs at hbb6, hf4, (by sc); arc_dsimp_fr
  arc_sd_un_hb hlive Htok6 Hun6 at t6 with hbb3, hf6; arc_dsimp_fr
  arc_sd_un_hb hlive Htok5 Hun5 at t5 with hbb3, hf5; arc_dsimp_fr
  arc_sd_hb hlive Htok4 Hp4 at t4 with hbb3, hf4; arc_dsimp_fr
  std_goto_hb hbb3; arc_dsimp_fr
  arc_sd_hb hlive Htok3 Hp3 at t3 with hbb5, hf3; arc_dsimp_fr
  arc_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb5, hf7, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun7 Hp1 Hp7 with hbb5, hf7, hf1, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  arc_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb5, hf8, hsz8
  arc_sl_hl hlive pt9 id9 hprov9 Htok9 Hun9 at t9 with hbb5, hf9, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun9 Hp2 Hp9 with hbb5, hf9, hf2, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_assign_transmute_u64_to_align_uninit arc_widePtrWf)
  { exact isValidStdAlign_eight }; { exact hbb5 }; { rfl }; { rfl }; { exact hf8 }; { exact hlive.get (by live_mem) }
  { exact hf9 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact hwf_u64 }
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hp9]; { iexact Hp9 }; iintro Hp8 Hp9; arc_dsimp_fr
  arc_sd_hb hlive Htok9 Hp9 at t9 with hbb5, hf9; arc_dsimp_fr
  iapply (std_live_wp_assign_tuple2_uninit arc_widePtrWf)
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hf8 }; { exact hlive.get (by live_mem) }
  { exact hwf_lay }; { exact hwf_u64 }; { exact hwf_al }; { exact arc_u64_noSafePtrs }; { exact stdAlignTy_hasNoSafePtrs }; { exact hval_tup }
  inext; isplitl [Hun0]; { iapply (arc_iprop_cast _ _ (by sc)) $$ Hun0 }; isplitl [Hp7]; { iexact Hp7 }; isplitl [Hp8]; { iexact Hp8 }; iintro Hp0 Hp7 Hp8; arc_dsimp_fr
  arc_sd_hb hlive Htok8 Hp8 at t8 with hbb5, hf8; arc_dsimp_fr
  arc_sd_hb hlive Htok7 Hp7 at t7 with hbb5, hf7; arc_dsimp_fr
  iapply (std_return_fn_2_with1 arc_widePtrWf (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t10) (ret_ty := stdLayoutTy) (ty1 := u64Ty) (ty2 := u64Ty) (tyex := .Bool)
    (ret_val := .Tuple [.Int 16, stdAlignVal 8]) (v1 := .Int 16) (v2 := .Int 8) (vex := .Bool true)
    (Post := fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝ ∗ R)))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret_f }; { dc }; { dc }; { exact hne010 }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf10 }; { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov10 }
  { exact hlay_lay }; { exact hlay_u64 }; { exact hlay_u64 }; { exact hlay_b }; { exact hwf_lay }; { exact stdLayoutTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iapply (arc_iprop_cast _ _ (by sc)) $$ Hp0 }; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Htok10]; { iexact Htok10 }; isplitl [Hp10]; { iexact Hp10 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }; isplitr; { ipureintro; rfl }; iexact HR

private theorem arc_fromSizeAlignUnchk_ubTrue {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (R : IProp GF) :
    live_fn_spec env TermPost fromSizeAlignPrechkMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (.Int 8, u64Ty)]⌝ ∗ R))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ R)) ⊢@{IProp GF}
      live_fn_spec env TermPost fromSizeAlignUnchkMfn
        (fun args => iprop(⌜args = [(.Int 16, u64Ty), (.Int 8, u64Ty)]⌝ ∗ R))
        (fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝ ∗ R)) := by
  obtain ⟨pPc, hpPc, hfrPc, hwfPc, hvszPc⟩ := arc_dom_resolve env hpc hdom fromSizeAlignPrechkName fromSizeAlignPrechkMfn (by sc)
  have hwf := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get fromSizeAlignUnchkName = some fromSizeAlignUnchkMfn)).1
  have hf0 : fromSizeAlignUnchkMfn.locals.get (ln 0) = some stdLayoutTy := (by sc); have hf1 : fromSizeAlignUnchkMfn.locals.get (ln 1) = some u64Ty := rfl
  have hf2 : fromSizeAlignUnchkMfn.locals.get (ln 2) = some u64Ty := rfl; have hf3 : fromSizeAlignUnchkMfn.locals.get (ln 3) = some .Bool := rfl
  have hf4 : fromSizeAlignUnchkMfn.locals.get (ln 4) = some MiniRust.unitTy := rfl; have hf5 : fromSizeAlignUnchkMfn.locals.get (ln 5) = some u64Ty := rfl
  have hf6 : fromSizeAlignUnchkMfn.locals.get (ln 6) = some u64Ty := rfl; have hf10 : fromSizeAlignUnchkMfn.locals.get (ln 10) = some .Bool := rfl
  have hwf_u64 := (Function.wf_locals_get hwf hf1).1; have hwf_b := (Function.wf_locals_get hwf hf3).1
  have hlay_lay : stdLayoutTy.layout? X86_64 = some (.Sized arcSz16 arcAl8) := stdLayoutTy_layout? X86_64
  have hlay_u64 : u64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
  have hlay_b : MiniRust.Ty.Bool.layout? X86_64 = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_u : MiniRust.unitTy.layout? X86_64 = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz1 : Target.validSize X86_64 (Size.fromBytesConst 1) = true := by dc
  have hsz0 : Target.validSize X86_64 Size.ZERO = true := (by dc); have hsz8 : Target.validSize X86_64 arcSz8 = true := by dc
  have hbb0 : fromSizeAlignUnchkMfn.blocks.get (cacheBb 0) = some fsa_bb0 := (by sc); have hbb1 : fromSizeAlignUnchkMfn.blocks.get (cacheBb 1) = some fsa_bb1 := by sc
  have hret_f : fromSizeAlignUnchkMfn.ret = ln 0 := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost fromSizeAlignUnchkMfn (ln 3) (ln 1) (ln 2) stdLayoutTy u64Ty u64Ty
    arcSz16 arcSz8 arcSz8 arcAl8 arcAl8 arcAl8 _ _
    rfl hf0 hf1 hf2 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) hlay_lay hlay_u64 hlay_u64 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hpc_fn, %harg, HR⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  dsimp only [fr]; rw [hret_f] at hlive
  let t3 := ln 3; let t4 := ln 4; let t5 := ln 5; let t6 := ln 6; let t10 := ln 10
  have hge3 : compare (ln 3) t3 ≠ .gt := (by dc); have hge10 : compare (ln 3) t10 ≠ .gt := by dc
  have hge4 : compare (ln 3) t4 ≠ .gt := (by dc); have hge5 : compare (ln 3) t5 ≠ .gt := (by dc); have hge6 : compare (ln 3) t6 ≠ .gt := by dc
  have hne03 : ln 0 ≠ t3 := (by dc); have hne13 : ln 1 ≠ t3 := (by dc); have hne23 : ln 2 ≠ t3 := by dc
  have hne010 : ln 0 ≠ t10 := (by dc); have hne110 : ln 1 ≠ t10 := (by dc); have hne210 : ln 2 ≠ t10 := (by dc); have hne310 : t3 ≠ t10 := by dc
  have hne04 : ln 0 ≠ t4 := (by dc); have hne14 : ln 1 ≠ t4 := (by dc); have hne24 : ln 2 ≠ t4 := (by dc); have hne34 : t3 ≠ t4 := (by dc); have hne410 : t4 ≠ t10 := by dc
  have hne05 : ln 0 ≠ t5 := (by dc); have hne15 : ln 1 ≠ t5 := (by dc); have hne25 : ln 2 ≠ t5 := (by dc); have hne35 : t3 ≠ t5 := (by dc); have hne45 : t4 ≠ t5 := (by dc); have hne510 : t5 ≠ t10 := by dc
  have hne06 : ln 0 ≠ t6 := (by dc); have hne16 : ln 1 ≠ t6 := (by dc); have hne26 : ln 2 ≠ t6 := (by dc); have hne36 : t3 ≠ t6 := (by dc); have hne46 : t4 ≠ t6 := (by dc); have hne56 : t5 ≠ t6 := (by dc); have hne610 : t6 ≠ t10 := by dc
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp1 arc_u64_noSafePtrs at hbb0, hf1
  std_val_hb arc_widePtrWf hlive hwf_u64 Hp2 arc_u64_noSafePtrs at hbb0, hf2; arc_dsimp_fr
  arc_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hf3, hsz1
  arc_sl_hl hlive pt10 id10 hprov10 Htok10 Hun10 at t10 with hbb0, hf10, hsz1; arc_dsimp_fr
  iapply (std_live_wp_assign_const_bool_uninit arc_widePtrWf)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf10 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun10]; { iexact Hun10 }; iintro Hp10; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun3 Hp10 Hp3 with hbb0, hf3, hf10, hwf_b, arc_bool_noSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hp3]; { iexact Hp3 }; isplitr; { itrivial }; iintro Hp3 _; arc_dsimp_fr
  arc_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hf4, hsz0
  arc_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hf5, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun5 Hp1 Hp5 with hbb1, hf5, hf1, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  arc_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hf6, hsz8; arc_dsimp_fr
  std_load_un_hb arc_widePtrWf hlive Hun6 Hp2 Hp6 with hbb1, hf6, hf2, hwf_u64, arc_u64_noSafePtrs; arc_dsimp_fr
  iapply (std_live_wp_call_2 arc_widePtrWf
    (Pre := fun args => iprop(⌜args = [(.Int 16, u64Ty), (.Int 8, u64Ty)]⌝ ∗ R))
    (Post := fun rv => iprop(⌜rv = unitValue⌝ ∗ R)))
  { exact hbb1 }; { rfl }; { rfl }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact arc_u64_noSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hpPc }; { exact hfrPc }; { exact hwfPc }; { exact hvszPc }
  { rfl }; { rfl }; { exact std_abi_self_unit }; { rfl }; { rfl }; { rfl }; { exact std_abi_self_u64 }; { exact std_abi_self_u64 }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp5]; { iexact Hp5 }; isplitl [Hp6]; { iexact Hp6 }
  isplitl [HR]; { isplitr; { ipureintro; rfl }; iexact HR }; isplitr; { iexact Hpc_fn }
  iintro %rv4 ⟨%hrv4, HR⟩ _ Hp4 Hun5 Hun6; subst hrv4; arc_dsimp_fr
  iapply (arc_fromSizeAlignUnchk_bb6_tail env hpc TermPost tid callers caller_fr nb ub caller_ret_ptr up
    _ _ ret_ptr p1 p2 pt3 pt4 pt5 pt6 pt10 id0 id1 id2 id3 id4 id5 id6 id10 R
    hlive rfl hprov0 hprov1 hprov2 hprov3 hprov4 hprov5 hprov6 hprov10) $$
    HR Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4 Htok5 Hun5 Htok6 Hun6 Htok10 Hp10 Hdst Hcont

arc_norm_bb bnli_entryBb := boxNewLayoutInnerMfnFast.start
arc_norm_bb bnli_checkBb := callNextBb (bbAt boxNewLayoutInnerMfnFast bnli_entryBb)
arc_norm_bb bnli_goBb := ((switchInfo (bbAt boxNewLayoutInnerMfnFast bnli_checkBb)).1.get 0).getD dfltBb
arc_norm_bb bnli_cachedBb := (switchInfo (bbAt boxNewLayoutInnerMfnFast bnli_checkBb)).2
arc_norm_bb bnli_innerStartBb := gotoBb (bbAt boxNewLayoutInnerMfnFast bnli_goBb)
arc_norm_bb bnli_afterCallBb := callNextBb (bbAt boxNewLayoutInnerMfnFast bnli_innerStartBb)
arc_norm_bb bnli_postCallBb := gotoBb (bbAt boxNewLayoutInnerMfnFast bnli_afterCallBb)
arc_norm_bb bnli_storeRetBb := gotoBb (bbAt boxNewLayoutInnerMfnFast bnli_postCallBb)
arc_norm_bb bnli_doneRetBb := callNextBb (bbAt boxNewLayoutInnerMfnFast bnli_storeRetBb)
arc_norm_bb bnlo_postStartBb := callNextBb (bbAt boxNewLayoutOuterMfnFast (cacheBb 8))
arc_norm_bb bnlo_unlockBb := callNextBb (bbAt boxNewLayoutOuterMfnFast bnlo_postStartBb)

theorem arc_boxNewLayoutOuter_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hdom : ∀ fnName func, env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr)
    (idLay idZst idIsize idUsize : AllocId) :
    let eL := arcLayoutCacheEntry (GF := GF) idLay
    let eZ := arcZstCacheEntry (GF := GF) env idZst
    let eI := arcIsizeMaxCacheEntry (GF := GF) idIsize
    let eU := arcUsizeMaxCacheEntry (GF := GF) idUsize
    let caches := [eL, eZ, eI, eU]
    staticInitLockInv X86_64 arcCacheN env arcLockGlobName caches ⊢@{IProp GF}
      live_fn_spec env TermPost boxNewLayoutOuterMfn
        (fun args => iprop(⌜args = []⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal 16 8⌝)) := by
  intro eL eZ eI eU caches
  rw [boxNewLayoutOuterMfn_fast_eq]
  change _ ⊢@{IProp GF} live_fn_spec env TermPost boxNewLayoutOuterMfnFast (fun args => iprop(⌜args = []⌝)) eL.P
  let TokZ : IProp GF := iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eZ f)
  let TokI : IProp GF := iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eI f)
  let TokU : IProp GF := iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env eU f)
  let Extra : IProp GF := iprop(TokZ ∗ TokI ∗ TokU)
  iintro #Hinv
  ihave #HisIn0 := arc_isizeMaxInner_live_fn_spec env hpc TermPost hdom idLay idZst idIsize idUsize TokZ $$ Hinv
  ihave #HisIn := arcBox_live_fn_spec_wand env TermPost isizeMaxInnerMfn
    (fun args => iprop(⌜args = []⌝ ∗ TokI ∗ TokU ∗ TokZ))
    (fun args => iprop(⌜args = []⌝ ∗ Extra))
    (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ (∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 env eI fPub) ∗ TokU ∗ TokZ))
    (fun rv => iprop(⌜rv = .Int 9223372036854775807⌝ ∗ Extra))
    (fun _ => by iintro ⟨%ha, HZ, HI, HU⟩; isplitr; { ipureintro; exact ha }; iframe HI HU HZ)
    (fun _ => by
      iintro ⟨%hrv, ⟨%fPub, %hfPub, HtokI⟩, HU, HZ⟩
      isplitr; { ipureintro; exact hrv }; isplitl [HZ]; { iexact HZ }
      isplitl [HtokI]; { iexists fPub; isplitr; { ipureintro; rcases hfPub with rfl | rfl; { exact Or.inr (Or.inl rfl) }; { exact Or.inr (Or.inr rfl) } }; iexact HtokI }
      iexact HU) $$ HisIn0
  have hwfMsIn := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get maxSizeForAlignInName = some maxSizeForAlignInMfn)).1
  ihave #HmsIn := arc_maxSizeForAlignment_gen env hpc TermPost hdom maxSizeForAlignInMfn isizeMaxInnerMfn
    isizeMaxInnerName stdAlignTy (stdAlignVal 8) Extra hwfMsIn (by sc) (stdAlignTy_layout? X86_64) stdAlignTy_hasNoSafePtrs std_abi_self_align
    (by sc) (arc_alignAsUsize8_live_fn_spec env hpc TermPost hdom)
    rfl rfl rfl rfl (by sc) rfl rfl rfl rfl (by sc) rfl
    (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) (by sc) rfl rfl rfl $$ HisIn
  have hwfSavIn := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get isSizeAlignmentValidInName = some isSizeAlignmentValidInMfn)).1
  ihave #HsavIn := arc_isSizeAlignmentValid_gen env hpc TermPost hdom isSizeAlignmentValidInMfn maxSizeForAlignInMfn
    maxSizeForAlignInName stdAlignTy (stdAlignVal 8) Extra hwfSavIn (by sc) (stdAlignTy_layout? X86_64) stdAlignTy_hasNoSafePtrs std_abi_self_align
    rfl rfl rfl rfl rfl (by sc) rfl rfl (by sc) (by sc) (by sc) (by sc) rfl rfl rfl (by sc) $$ HmsIn
  ihave #Hsav := arc_isSizeAlignValid_inStaticInit env hpc TermPost hdom Extra $$ HsavIn
  have hwfPc := hpc ▸ (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get fromSizeAlignPrechkName = some fromSizeAlignPrechkMfn)).1
  ihave #Hpc := arc_preconditionCheck2_gen env hpc TermPost hdom fromSizeAlignPrechkMfn isSizeAlignValidMfn
    isSizeAlignValidName u64Ty (.Int 8) Extra hwfPc (by sc) rfl arc_u64_noSafePtrs std_abi_self_u64
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by sc) (by sc) (by sc) (by sc) (by sc) rfl rfl rfl rfl rfl $$ Hsav
  ihave #Hfsa := arc_fromSizeAlignUnchk_ubTrue env hpc TermPost hdom Extra $$ Hpc
  obtain ⟨pFsa, hpFsa, hfrFsa, hwfFsa, hvszFsa⟩ := arc_dom_resolve env hpc hdom fromSizeAlignUnchkName fromSizeAlignUnchkMfn (by sc)
  let flagIn := (slLocs (bbAt boxNewLayoutInnerMfnFast bnli_entryBb).statements)[0]?.getD dfltLoc
  let uwBb := callUwBb (bbAt boxNewLayoutInnerMfnFast bnli_innerStartBb)
  let unitIn := (slLocs (bbAt boxNewLayoutInnerMfnFast bnli_storeRetBb).statements)[0]?.getD dfltLoc
  obtain ⟨pIn, hpIn, hfrIn, hwfIn, hvszIn⟩ := arc_dom_resolve env hpc hdom boxNewLayoutInnerName boxNewLayoutInnerMfnFast (by sc)
  have hlay_wf : stdLayoutTy.Wf X86_64 env.prog := hpc ▸ arc_stdLayoutTy_wf
  have hu8_wf : (Ty.Int cacheU8IntTy).Wf X86_64 env.prog := by unfold MiniRust.Ty.Wf cacheU8IntTy MiniRust.Ty.checkWf IntType.checkWf; rfl
  have hunit_wf : MiniRust.unitTy.Wf X86_64 env.prog := arc_unit_wf env.prog
  have hwf_usize : u64Ty.Wf X86_64 env.prog := arc_u64_wf env.prog
  have hinner_wf : PromotedCacheInnerWf boxNewLayoutInnerMfnFast arcLayoutFlagGlobName arcLayoutBufGlobName stdLayoutTy
      boxNewLayoutInnerMfnFast.ret flagIn unitIn bnli_entryBb bnli_checkBb bnli_goBb bnli_storeRetBb bnli_doneRetBb bnli_cachedBb bnli_innerStartBb :=
    ⟨by sc, rfl, rfl, by sc, by sc, by sc, by dc, by dc, by dc, by sc, by sc, by sc, by sc, by sc, by sc⟩
  ihave #Hinner := arc_sizedTypePropertiesLayout_inner_withExtra env TermPost arcCacheN
    boxNewLayoutInnerMfnFast arcLockGlobName caches eL Extra boxNewLayoutInnerMfnFast.ret flagIn unitIn
    bnli_entryBb bnli_checkBb bnli_goBb bnli_storeRetBb bnli_doneRetBb bnli_cachedBb bnli_innerStartBb bnli_afterCallBb bnli_postCallBb uwBb
    fromSizeAlignUnchkName fromSizeAlignUnchkMfn 16 8 hinner_wf (List.mem_cons_self ..) hlay_wf hu8_wf hunit_wf
    hvszIn (by dc) stdLayoutTy_hasNoSafePtrs (by iintro _; iempintro)
    (by sc) (by sc) (by sc) (by dc) (by dc) hwf_usize
    pFsa hpFsa hfrFsa hwfFsa hvszFsa (by sc) (by sc) std_abi_self_layout
    (ln 1) (ln 2) (by sc) (by sc) (by sc) $$ [Hinv]
  · isplitr; { iexact Hinv }; dsimp only [eL, arcLayoutCacheEntry]; iexact Hfsa
  let flagOut := (slLocs (bbAt boxNewLayoutOuterMfnFast (cacheBb 0)).statements)[0]?.getD dfltLoc
  let unitOut := (slLocs (bbAt boxNewLayoutOuterMfnFast bnlo_postStartBb).statements)[0]?.getD dfltLoc
  have hvszOut := (function_wf_of_initOk arcMonoProg_initOk (by sc : arcMonoProg.functions.get boxNewLayoutOuterName = some boxNewLayoutOuterMfnFast)).2
  have houter_wf : PromotedCacheOuterWf boxNewLayoutOuterMfnFast arcLockGlobName arcLayoutFlagGlobName arcLayoutBufGlobName
      stdLayoutTy boxNewLayoutOuterMfnFast.ret flagOut unitOut (cacheBb 6) bnlo_postStartBb bnlo_unlockBb [arcLayoutFlagGlobName] :=
    ⟨by sc, by sc, rfl, by sc, by sc, by sc, by dc, by dc, by dc,
      by sc, by sc, by sc, by sc, by sc, by sc, ⟨⟨bnlo_unlockBb, by sc, .nil _ rfl⟩, by sc⟩⟩
  iapply (arcBox_promotedCacheOuter_withOthers env TermPost arcCacheN
    boxNewLayoutOuterMfnFast arcLockGlobName caches [eZ, eI, eU] eL boxNewLayoutInnerName boxNewLayoutInnerMfnFast
    boxNewLayoutOuterMfnFast.ret flagOut unitOut bnlo_postStartBb bnlo_unlockBb houter_wf (List.Perm.refl _)
    (by sc) (by sc) (by sc) hlay_wf hu8_wf hunit_wf hvszOut (by dc) stdLayoutTy_hasNoSafePtrs
    pIn hpIn hfrIn hwfIn hvszIn (by sc) (by sc) std_abi_self_layout (by sc))
  isplitr; { iexact Hinv }
  iapply (arcBox_live_fn_spec_wand env TermPost boxNewLayoutInnerMfnFast _ _ _ _ ?_ ?_) $$ Hinner
  · intro args; iintro ⟨%ha, HL0, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HZ, Hothers⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with ⟨HI, Hothers⟩
    icases (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).1 $$ Hothers with HU
    isplitr; { ipureintro; exact ha }; isplitl [HL0]; { iexact HL0 }; dsimp only [Extra]; iframe HZ HI HU
  · intro rv; iintro ⟨#HP, HLpub, HZ, HI, HU⟩
    isplitr; { iexact HP }; isplitl [HLpub]; { iexact HLpub }
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HZ]; { iexact HZ }
    iapply (BigSepL.bigSepL_cons (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    isplitl [HI]; { iexact HI }
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok X86_64 env e f))).2
    iexact HU

end ArcCacheAndLayoutShims

end LLBC.Showcases.UnsafeCellAndArcImported
