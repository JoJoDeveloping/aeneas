/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tools.ImportMeta
import Proofs.LLBC.AstWP
import Proofs.LLBC.Reorg
import Proofs.LLBC.ReorgMut

/-!
# Ergonomic Tactics and Certificate Automation for Structured LLBC AST Verification (`AstTactics`)

Provides high-level tactics and combinators on top of `Proofs.LLBC.AstWP` for verifying
Charon `0.1.340` `MiniRust.LLBC.FunDecl`s purely at the structured LLBC AST level (`LAstWP`),
with zero hand-written lowering/instantiation certificates and zero raw CFG block IDs or
statement indices in proof scripts:

1. **Certificate Synthesis & Context Construction** (`last_prove_lowered`, `last_prove_inst`,
   `last_mk_ctx`): evaluates `buildAstFunCert?`, `buildAstFunInstCert?`, and
   `buildStandardFunInstCert?` at elaboration time and discharges kernel soundness proofs via
   `checkAstFunLowers_sound ... (by decide)` and `checkAstFunInst_sound ... (by cbv)` /
   `checkStandardFunInst_sound ... (by cbv)` with strict 3-axiom closure.
2. **Function Entry** (`last_enter` / `ast_enter` and 0/1/2/3-arg wrappers): supports both
   `locOwn`-registered entry (`AstEntryFrame` + `astEntry_insert_*`) and raw-slot entry
   (`lfn_wp_of_AstFun*`, `live_fn_spec_of_AstFun*`), landing directly on `LAstWP ... fd.body.statements`.
3. **Statement Stepping & Reorg** (`last_step`, `last_steps`, `last_lupd_step`, `last_reorg`):
   dispatches `Nop`, `StorageLive`, `StorageDead`, `PlaceMention`, `SetDiscriminant`, common
   `Assign` forms, and borrow reorganization (`reorg_endMutBorrow`, `reorg_endSharedBorrow`,
   `reorg_endSharedLoan`, `reorg_activateReserved`, return slot extraction).
4. **Control Flow, Calls & Drops** (`last_if` / `last_switch_bool`, `last_match` /
   `last_switch_enum` / `last_switch_enum_val` / `last_switch_int`, `last_loop` /
   `last_loop_loeb`, `last_assert`, `last_call` / `last_call_live`, `last_drop`,
   `last_break`, `last_continue`, `last_return`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open LLBC.IrisExt

/-! ## Section 1: Certificate Reflection, Synthesis & Kernel Proof Tactics -/

section CertReflection

open Lean Elab Tactic Meta

-- Ensure `ToExpr` instances for `AstLower` and `AstMonoInst` certificates.
deriving instance ToExpr for AstStepCert
deriving instance ToExpr for AstBlockCert
deriving instance ToExpr for AstFunCert
deriving instance ToExpr for InstHint
deriving instance ToExpr for StmtListCert
deriving instance ToExpr for BlockCert
deriving instance ToExpr for StandardFunInstCert

private unsafe def evalExprUnsafe (α : Type) (type : Expr) (e : Expr) : MetaM α :=
  Lean.Meta.evalExpr α type e

@[implemented_by evalExprUnsafe]
private def evalExprSafe (α : Type) (_type : Expr) (_e : Expr) : MetaM α :=
  throwError "evalExprSafe: requires VM/native implementation during elaboration"

/-- Unfold local `let`-bindings and structural projections on `ProgCtx`/`GlobalEnv`/`InstCtx`
    without normalizing large AST payloads (`Crate`, `PolyBundle`, `FunDecl`, `PolyFunction`). -/
private def reduceCertInputs (e : Expr) : MetaM Expr := do
  let e ← Meta.zetaReduce (← instantiateMVars e)
  let unfoldNames : List Name :=
    [``LLBC.InstCtx.monoEnv, ``LLBC.ProgCtx.bundle, ``LLBC.ProgCtx.env, ``MiniRust.GlobalEnv.prog]
  Meta.transform e (pre := fun sub => do
    if let .proj _ _ _ := sub then
      if let some r ← Meta.reduceProj? sub then
        return .visit r
    let fn := sub.getAppFn
    if let .const n _ := fn then
      let env ← getEnv
      if env.isProjectionFn n || unfoldNames.contains n then
        if let some r ← Meta.unfoldDefinition? sub then
          return .visit r.headBeta
    if fn.isLambda && sub.isApp then
      return .visit sub.headBeta
    return .continue)

/-- Normalize a `MonoEnv` expression (typically `κ.monoEnv`) recursively so type-level
    references to theorem parameters inside nested `ResolvedTy`/`ResolvedTraitRef` lists
    and options are eliminated before `evalExprSafe`. -/
private partial def reduceMonoEnv (e : Expr) : MetaM Expr := do
  let e ← reduceCertInputs e
  if !e.hasFVar then
    return e
  let e ← Meta.whnf e
  if !e.hasFVar then
    return e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConst then
    let env ← getEnv
    if (env.find? fn.constName!).any (·.isCtor) then
      let args' ← args.mapM fun a => do
        if a.hasFVar then reduceMonoEnv a else pure a
      return mkAppN fn args'
  return e

/-- Synthesize an `AstFunCert` via `buildAstFunCert?` and close an `AstFunLowered` goal
    with `checkAstFunLowers_sound ... (by decide)` (or `by cbv` fallback). -/
elab "last_prove_lowered" : tactic => withMainContext do
  let goalType ← instantiateMVars (← getMainTarget)
  let goalType ← whnfR goalType
  let args := goalType.getAppArgs
  if !goalType.isAppOfArity ``LLBC.AstFunLowered 5 then
    throwError "last_prove_lowered: expected goal of shape `AstFunLowered krate ptrSize bundle fd pf`, got:\n{goalType}"
  let krate ← reduceCertInputs args[0]!
  let ptrSize ← reduceCertInputs args[1]!
  let bundle ← reduceCertInputs args[2]!
  let fd ← reduceCertInputs args[3]!
  let pf ← reduceCertInputs args[4]!
  let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunCert?)
    #[krate, ptrSize, bundle, fd, pf, mkNatLit 1024]
  let expectedTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``LLBC.AstFunCert)
  let certOpt ← evalExprSafe (Option AstFunCert) expectedTy synthExpr
  let some cert := certOpt
    | throwError "last_prove_lowered: `buildAstFunCert?` returned `none` for function `{fd}`"
  let certStx ← Term.exprToSyntax (Lean.toExpr cert)
  evalTactic (← `(tactic|
    exact LLBC.checkAstFunLowers_sound (cert := $certStx) (by first | decide | cbv)))

/-- Synthesize a `StandardFunInstCert` via `buildAstFunInstCert?` or `buildStandardFunInstCert?`
    and close an `AstFunInst` or `StandardFunInst` goal via `by cbv` (strict 3-axiom proof). -/
elab "last_prove_inst" : tactic => withMainContext do
  let goalType ← instantiateMVars (← getMainTarget)
  let goalType ← whnfR goalType
  let args := goalType.getAppArgs
  if goalType.isAppOfArity ``LLBC.AstFunInst 8 then
    let T ← reduceCertInputs args[0]!
    let instT ← reduceCertInputs args[1]!
    let bundle ← reduceCertInputs args[2]!
    let prog ← reduceCertInputs args[3]!
    let tbl ← reduceCertInputs args[4]!
    let pf ← reduceCertInputs args[5]!
    let env ← reduceMonoEnv args[6]!
    let mfn ← reduceCertInputs args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let expectedTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``LLBC.StandardFunInstCert)
    let certOpt ← evalExprSafe (Option StandardFunInstCert) expectedTy synthExpr
    let some cert := certOpt
      | throwError "last_prove_inst: `buildAstFunInstCert?` returned `none`"
    let certStx ← Term.exprToSyntax (Lean.toExpr cert)
    evalTactic (← `(tactic| exact LLBC.checkAstFunInst_sound _ (cert := $certStx) (by cbv)))
  else if goalType.isAppOfArity ``LLBC.Poly.StandardFunInst 8 then
    let T ← reduceCertInputs args[0]!
    let instT ← reduceCertInputs args[1]!
    let bundle ← reduceCertInputs args[2]!
    let prog ← reduceCertInputs args[3]!
    let tbl ← reduceCertInputs args[4]!
    let pf ← reduceCertInputs args[5]!
    let env ← reduceMonoEnv args[6]!
    let mfn ← reduceCertInputs args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildStandardFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let expectedTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``LLBC.StandardFunInstCert)
    let certOpt ← evalExprSafe (Option StandardFunInstCert) expectedTy synthExpr
    let some cert := certOpt
      | throwError "last_prove_inst: `buildStandardFunInstCert?` returned `none`"
    let certStx ← Term.exprToSyntax (Lean.toExpr cert)
    evalTactic (← `(tactic| exact LLBC.checkStandardFunInst_sound _ (cert := $certStx) (by cbv)))
  else
    throwError "last_prove_inst: expected goal `AstFunInst ...` or `StandardFunInst ...`, got:\n{goalType}"

/-- Close an `AstFunCtx T GF pc sem` goal by constructing `AstFunCtx.mk` with concrete
    `sb` (`fd.body = some sb`), proving `WidePtrWf` automatically, and synthesizing both
    `AstFunLowered` (`last_prove_lowered`) and `AstFunInst` (`last_prove_inst`). -/
syntax "last_mk_ctx " term:max term:max term:max term:max term:max term:max term:max : tactic
syntax "last_mk_ctx " term:max term:max term:max term:max term:max term:max term:max term:max : tactic

elab_rules : tactic
  | `(tactic| last_mk_ctx $κ $tbl $krate $ptrSize $fd $sb $pf $mfn) => do
    evalTactic (← `(tactic|
      refine AstFunCtx.mk $κ $tbl $krate $ptrSize $fd $sb $pf $mfn ?_ ?_ ?_ ?_))
    evalTactic (← `(tactic| · (first | rfl | assumption | decide | (simp [MiniRust.Iris.Target.WidePtrWf]; done) | (cbv; done))))
    evalTactic (← `(tactic| · rfl))
    evalTactic (← `(tactic| · last_prove_lowered))
    evalTactic (← `(tactic| · last_prove_inst))
  | `(tactic| last_mk_ctx $κ $tbl $krate $ptrSize $fd $pf $mfn) => do
    evalTactic (← `(tactic|
      refine AstFunCtx.mk $κ $tbl $krate $ptrSize $fd
        (($fd).body.getD { argCount := 0, locals := [], body := { statements := [] } }) $pf $mfn ?_ ?_ ?_ ?_))
    evalTactic (← `(tactic| · (first | rfl | assumption | decide | (simp [MiniRust.Iris.Target.WidePtrWf]; done) | (cbv; done))))
    evalTactic (← `(tactic| · (first | rfl | (cbv; done))))
    evalTactic (← `(tactic| · last_prove_lowered))
    evalTactic (← `(tactic| · last_prove_inst))

/-- Introduce a transparent `let ctx : AstFunCtx T GF pc sem` in the current proof context
    without requiring the caller to write `StructuredBody` or lowering/instantiation certificates. -/
macro "last_let_ctx " id:ident " := "
    κ:term:max tbl:term:max krate:term:max ptrSize:term:max fd:term:max pf:term:max mfn:term:max : tactic =>
  `(tactic| let $id : AstFunCtx _ _ _ _ := by last_mk_ctx $κ $tbl $krate $ptrSize $fd $pf $mfn)

end CertReflection

/-! ## Section 2: Function Entry Wrappers & Tactics (`last_enter` / `ast_enter`) -/

section AstEntryListHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]

/-- Helper to unpack a 1-element list from a length equality. -/
private theorem list_eq_singleton_of_length {α : Type _} {xs : List α} (h : xs.length = 1) :
    ∃ x, xs = [x] := by
  rcases xs with _ | ⟨x, _ | _⟩ <;> simp at h
  exact ⟨x, rfl⟩

/-- Helper to unpack a 2-element list from a length equality. -/
private theorem list_eq_pair_of_length {α : Type _} {xs : List α} (h : xs.length = 2) :
    ∃ x₁ x₂, xs = [x₁, x₂] := by
  rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at h
  exact ⟨x₁, x₂, rfl⟩

/-- Helper to unpack a 3-element list from a length equality. -/
private theorem list_eq_triple_of_length {α : Type _} {xs : List α} (h : xs.length = 3) :
    ∃ x₁ x₂ x₃, xs = [x₁, x₂, x₃] := by
  rcases xs with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩ <;> simp at h
  exact ⟨x₁, x₂, x₃, rfl⟩

/-- Helper unpacking `live_frame_args_pts` for 1-arg functions. -/
private theorem live_frame_args_pts_1 {a₁ : LocalName} {arg_locs : List LocalName}
    (hargs : arg_locs = [a₁])
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (p₁ : ThinPointer (BasicProvenance Unit)) (v₁ : MrValue) (ty₁ : Ty) :
    live_frame_args_pts T env frame arg_locs [p₁] [(v₁, ty₁)] ⊢@{IProp GF}
      live_frame_arg_pts T env frame (a₁, p₁, (v₁, ty₁)) := by
  subst hargs
  dsimp only [live_frame_args_pts]
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨H₁, _⟩
  iexact H₁

/-- Helper unpacking `live_frame_args_pts` for 2-arg functions. -/
private theorem live_frame_args_pts_2 {a₁ a₂ : LocalName} {arg_locs : List LocalName}
    (hargs : arg_locs = [a₁, a₂])
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (p₁ p₂ : ThinPointer (BasicProvenance Unit))
    (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty) :
    live_frame_args_pts T env frame arg_locs [p₁, p₂] [(v₁, ty₁), (v₂, ty₂)] ⊢@{IProp GF}
      live_frame_arg_pts T env frame (a₁, p₁, (v₁, ty₁)) ∗
      live_frame_arg_pts T env frame (a₂, p₂, (v₂, ty₂)) := by
  subst hargs
  dsimp only [live_frame_args_pts]
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨H₁, H₂, _⟩
  iframe H₁ H₂

/-- Helper unpacking `live_frame_args_pts` for 3-arg functions. -/
private theorem live_frame_args_pts_3 {a₁ a₂ a₃ : LocalName} {arg_locs : List LocalName}
    (hargs : arg_locs = [a₁, a₂, a₃])
    (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (p₁ p₂ p₃ : ThinPointer (BasicProvenance Unit))
    (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty) :
    live_frame_args_pts T env frame arg_locs [p₁, p₂, p₃] [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] ⊢@{IProp GF}
      live_frame_arg_pts T env frame (a₁, p₁, (v₁, ty₁)) ∗
      live_frame_arg_pts T env frame (a₂, p₂, (v₂, ty₂)) ∗
      live_frame_arg_pts T env frame (a₃, p₃, (v₃, ty₃)) := by
  subst hargs
  dsimp only [live_frame_args_pts]
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨H₁, H₂, H₃, _⟩
  iframe H₁ H₂ H₃

end AstEntryListHelpers

section AstEntryHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Register `.ret` as `.bot` inside the empty `AstEntryFrame ctx ci ∅`, discharging
    `get? ∅ (.alloc id) = none` automatically. -/
theorem astEntry_insert_ret_bot_init (ctx : AstFunCtx T GF pc sem)
    (ci : AstCallerInfo T ctx) (fr0 : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) {pty : PolyTyId} {rty : ResolvedTy}
    (_hmem : (0, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty = .ok rty)
    (hty : rty.ty = ci.callee_ret_ty) :
    ⊢ AstEntryFrame ctx ci ∅ -∗
      live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty ==∗
        ∃ (id : AllocId) (sz : Specr.Size) (al : Specr.Align),
          ⌜fr0.locals.get fr0.func.ret = some ret_ptr ∧
            ret_ptr.provenance = some (id, ()) ∧
            0 < ret_ptr.addr ∧
            al.isAligned ret_ptr.addr = true ∧
            Ty.layout? T ci.callee_ret_ty = some (LayoutStrategy.Sized sz al) ∧
            Specr.SpecInt.inBounds (ret_ptr.addr + sz.bytes) Specr.Unsigned (Target.ptrSize T) = true⌝ ∗
          AstEntryFrame ctx ci (Std.insert ∅ (RtLoc.alloc id) { pty := pty, val := .bot }) ∗
          locOwn ci.γf (RtLoc.alloc id) pty .bot := by
  iintro Hframe Hret
  icases astEntry_insert_ret_bot ctx ci ∅ fr0 ret_ptr hres hty $$ Hframe Hret with
    ⟨%id, %sz, %al, %hmeta, Hupd⟩
  imod Hupd $$ %(astEntry_get?_empty (.alloc id)) with ⟨Hframe', Hown⟩
  imodintro
  iexists id, sz, al
  isplitr; · ipureintro; exact hmeta
  iframe Hframe' Hown

/-- 0-arg `locOwn`-registered entry rule via `AstEntryFrame`. -/
theorem lfn_wp_of_AstFun_entryReg_0arg_ctx (ctx : AstFunCtx T GF pc sem)
    (hcnt : ctx.sb.argCount = 0) (hargs : ctx.mfn.args = [])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost spec P
  · intro _ _ hm; rw [hargs] at hm; cases hm
  · intro _ _; iintro Hp; isplitl [Hp]; · iexact Hp
    ipureintro; intro _ _ _ hm; rw [hargs, List.zip_nil_left] at hm; cases hm
  · intro ci ret_ptr arg_ptrs args fr0 st0
    iintro %hst HP Hpre Hframe Hret _ Htok
    rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩
    rw [hcnt] at h1 h2; subst_vars
    have hap := List.length_eq_zero_iff.mp h1; have ha := List.length_eq_zero_iff.mp h2; subst hap ha
    rw [hargs, List.zip_nil_left] at hperm
    iapply (hbody ci ret_ptr fr0 st0) $$ [] HP Hpre Hframe Hret Htok
    ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 1-arg raw-slot `noSafePtrs` entry rule unpacking `arg_ptr₁` and `(v₁, ty₁)`. -/
theorem lfn_wp_of_AstFun_1arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ : LocalName} (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit))
        (v₁ : MrValue) (ty₁ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [(v₁, ty₁)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_noSafePtrs_ctx ctx TermPost spec P hnoSafe hpre
  intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst HP Hpre Hret Hargs Htok
  rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩; rw [hcnt] at h1 h2
  rcases list_eq_singleton_of_length h1 with ⟨p₁, rfl⟩
  rcases list_eq_singleton_of_length h2 with ⟨⟨v₁, ty₁⟩, rfl⟩
  rw [hargs] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
  ihave Ha₁ := live_frame_args_pts_1 hargs pc.env fr0 p₁ v₁ ty₁ $$ Hargs
  iapply (hbody ci ret_ptr p₁ v₁ ty₁ fr0 st0) $$ [] HP Hpre Hret Ha₁ Htok
  ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 2-arg raw-slot `noSafePtrs` entry rule unpacking `arg_ptr₁, arg_ptr₂` and `(v₁, ty₁), (v₂, ty₂)`. -/
theorem lfn_wp_of_AstFun_2arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ a₂ : LocalName} (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit))
        (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_noSafePtrs_ctx ctx TermPost spec P hnoSafe hpre
  intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst HP Hpre Hret Hargs Htok
  rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩; rw [hcnt] at h1 h2
  rcases list_eq_pair_of_length h1 with ⟨p₁, p₂, rfl⟩
  rcases list_eq_pair_of_length h2 with ⟨⟨v₁, ty₁⟩, ⟨v₂, ty₂⟩, rfl⟩
  rw [hargs] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
  ihave ⟨Ha₁, Ha₂⟩ := live_frame_args_pts_2 hargs pc.env fr0 p₁ p₂ v₁ v₂ ty₁ ty₂ $$ Hargs
  iapply (hbody ci ret_ptr p₁ p₂ v₁ v₂ ty₁ ty₂ fr0 st0) $$ [] HP Hpre Hret Ha₁ Ha₂ Htok
  ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 3-arg raw-slot `noSafePtrs` entry rule. -/
theorem lfn_wp_of_AstFun_3arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ a₂ a₃ : LocalName} (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit))
        (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧
          specMapSorted fr0.locals ∧ ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_noSafePtrs_ctx ctx TermPost spec P hnoSafe hpre
  intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst HP Hpre Hret Hargs Htok
  rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩; rw [hcnt] at h1 h2
  rcases list_eq_triple_of_length h1 with ⟨p₁, p₂, p₃, rfl⟩
  rcases list_eq_triple_of_length h2 with ⟨⟨v₁, ty₁⟩, ⟨v₂, ty₂⟩, ⟨v₃, ty₃⟩, rfl⟩
  rw [hargs] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
  ihave ⟨Ha₁, Ha₂, Ha₃⟩ := live_frame_args_pts_3 hargs pc.env fr0 p₁ p₂ p₃ v₁ v₂ v₃ ty₁ ty₂ ty₃ $$ Hargs
  iapply (hbody ci ret_ptr p₁ p₂ p₃ v₁ v₂ v₃ ty₁ ty₂ ty₃ fr0 st0) $$ [] HP Hpre Hret Ha₁ Ha₂ Ha₃ Htok
  ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 1-arg `locOwn`-registered entry rule via `AstEntryFrame`. -/
theorem lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ : LocalName} (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit))
        (v₁ : MrValue) (ty₁ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [(v₁, ty₁)] -∗ AstEntryFrame ctx ci ∅ -∗
        live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost spec P hnoSafe hpre
  intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst HP Hpre Hframe Hret Hargs Htok
  rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩; rw [hcnt] at h1 h2
  rcases list_eq_singleton_of_length h1 with ⟨p₁, rfl⟩
  rcases list_eq_singleton_of_length h2 with ⟨⟨v₁, ty₁⟩, rfl⟩
  rw [hargs] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
  ihave Ha₁ := live_frame_args_pts_1 hargs pc.env fr0 p₁ v₁ ty₁ $$ Hargs
  iapply (hbody ci ret_ptr p₁ v₁ ty₁ fr0 st0) $$ [] HP Hpre Hframe Hret Ha₁ Htok
  ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 2-arg `locOwn`-registered entry rule via `AstEntryFrame`. -/
theorem lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ a₂ : LocalName} (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit))
        (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂)] -∗ AstEntryFrame ctx ci ∅ -∗
        live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗
        live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost spec P hnoSafe hpre
  intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst HP Hpre Hframe Hret Hargs Htok
  rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩; rw [hcnt] at h1 h2
  rcases list_eq_pair_of_length h1 with ⟨p₁, p₂, rfl⟩
  rcases list_eq_pair_of_length h2 with ⟨⟨v₁, ty₁⟩, ⟨v₂, ty₂⟩, rfl⟩
  rw [hargs] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
  ihave ⟨Ha₁, Ha₂⟩ := live_frame_args_pts_2 hargs pc.env fr0 p₁ p₂ v₁ v₂ ty₁ ty₂ $$ Hargs
  iapply (hbody ci ret_ptr p₁ p₂ v₁ v₂ ty₁ ty₂ fr0 st0) $$ [] HP Hpre Hframe Hret Ha₁ Ha₂ Htok
  ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 3-arg `locOwn`-registered entry rule via `AstEntryFrame`. -/
theorem lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ a₂ a₃ : LocalName} (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃])
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) (P : IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit))
        (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧
          specMapSorted fr0.locals ∧ ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        P -∗ spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ AstEntryFrame ctx ci ∅ -∗
        live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗
        live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    P ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost spec P hnoSafe hpre
  intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst HP Hpre Hframe Hret Hargs Htok
  rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, hdom⟩; rw [hcnt] at h1 h2
  rcases list_eq_triple_of_length h1 with ⟨p₁, p₂, p₃, rfl⟩
  rcases list_eq_triple_of_length h2 with ⟨⟨v₁, ty₁⟩, ⟨v₂, ty₂⟩, ⟨v₃, ty₃⟩, rfl⟩
  rw [hargs] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
  ihave ⟨Ha₁, Ha₂, Ha₃⟩ := live_frame_args_pts_3 hargs pc.env fr0 p₁ p₂ p₃ v₁ v₂ v₃ ty₁ ty₂ ty₃ $$ Hargs
  iapply (hbody ci ret_ptr p₁ p₂ p₃ v₁ v₂ v₃ ty₁ ty₂ ty₃ fr0 st0) $$ [] HP Hpre Hframe Hret Ha₁ Ha₂ Ha₃ Htok
  ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort, hdom⟩

/-- 1-arg `live_fn_spec` entry rule. -/
theorem live_fn_spec_of_AstFun_1arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ : LocalName} (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁])
    (TermPost : TerminationInfo → IProp GF) (Pre : Specr.SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ args, Pre args ⊢ Pre args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit))
        (v₁ : MrValue) (ty₁ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        Pre [(v₁, ty₁)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost Post -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢ live_fn_spec pc.env TermPost ctx.mfn Pre Post := by
  apply live_fn_spec_of_AstFun ctx
  apply lfn_wp_of_AstFun_1arg_noSafePtrs ctx hcnt hargs TermPost
    { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv } iprop(emp) hnoSafe (fun _ => hpre)
  intro ci r p₁ v₁ t₁ f s; iintro %h _ H1 H2 H3 H4
  iapply (hbody ci r p₁ v₁ t₁ f s) $$ [] H1 H2 H3 H4; ipureintro; exact h

/-- 2-arg `live_fn_spec` entry rule. -/
theorem live_fn_spec_of_AstFun_2arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ a₂ : LocalName} (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂])
    (TermPost : TerminationInfo → IProp GF) (Pre : Specr.SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ args, Pre args ⊢ Pre args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit))
        (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        Pre [(v₁, ty₁), (v₂, ty₂)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗
        live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗ AstRetToken ctx ci TermPost Post -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢ live_fn_spec pc.env TermPost ctx.mfn Pre Post := by
  apply live_fn_spec_of_AstFun ctx
  apply lfn_wp_of_AstFun_2arg_noSafePtrs ctx hcnt hargs TermPost
    { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv } iprop(emp) hnoSafe (fun _ => hpre)
  intro ci r p₁ p₂ v₁ v₂ t₁ t₂ f s; iintro %h _ H1 H2 H3 H4 H5
  iapply (hbody ci r p₁ p₂ v₁ v₂ t₁ t₂ f s) $$ [] H1 H2 H3 H4 H5; ipureintro; exact h

/-- 3-arg `live_fn_spec` entry rule. -/
theorem live_fn_spec_of_AstFun_3arg_noSafePtrs (ctx : AstFunCtx T GF pc sem)
    {a₁ a₂ a₃ : LocalName} (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃])
    (TermPost : TerminationInfo → IProp GF) (Pre : Specr.SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ args, Pre args ⊢ Pre args ∗
      ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit))
        (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty) (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧
          specMapSorted fr0.locals ∧ ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))),
            fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        Pre [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗
        live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost Post -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢ live_fn_spec pc.env TermPost ctx.mfn Pre Post := by
  apply live_fn_spec_of_AstFun ctx
  apply lfn_wp_of_AstFun_3arg_noSafePtrs ctx hcnt hargs TermPost
    { Pre := fun _ args => Pre args, Post := fun _ rv => Post rv } iprop(emp) hnoSafe (fun _ => hpre)
  intro ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s; iintro %h _ H1 H2 H3 H4 H5 H6
  iapply (hbody ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s) $$ [] H1 H2 H3 H4 H5 H6; ipureintro; exact h

/-- `⊢ lfn_wp` (empty context) variants of `lfn_wp_of_AstFun_*`. -/
theorem lfn_wp_of_AstFun_0arg_emp (ctx : AstFunCtx T GF pc sem) (hcnt : ctx.sb.argCount = 0)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries = [(ctx.mfn.ret, ret_ptr)] ∧ specMapSorted fr0.locals⌝ -∗
        spec.Pre ci.γt [] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) :
    ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_0arg_ctx ctx hcnt TermPost spec iprop(emp))
  · intro ci r f s; iintro %h _ H1 H2 H3; iapply (hbody ci r f s) $$ [] H1 H2 H3; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_1arg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) {a₁ : LocalName}
    (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit)) (v₁ : MrValue) (ty₁ : Ty)
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [(v₁, ty₁)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_1arg_noSafePtrs ctx hcnt hargs TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci r p₁ v₁ t₁ f s; iintro %h _ H1 H2 H3 H4; iapply (hbody ci r p₁ v₁ t₁ f s) $$ [] H1 H2 H3 H4; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_2arg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) {a₁ a₂ : LocalName}
    (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty)
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_2arg_noSafePtrs ctx hcnt hargs TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci r p₁ p₂ v₁ v₂ t₁ t₂ f s; iintro %h _ H1 H2 H3 H4 H5; iapply (hbody ci r p₁ p₂ v₁ v₂ t₁ t₂ f s) $$ [] H1 H2 H3 H4 H5; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_3arg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) {a₁ a₂ a₃ : LocalName}
    (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty)
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
        LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_3arg_noSafePtrs ctx hcnt hargs TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s; iintro %h _ H1 H2 H3 H4 H5 H6; iapply (hbody ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s) $$ [] H1 H2 H3 H4 H5 H6; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_entryReg_emp (ctx : AstFunCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
        (arg_ptrs : Specr.SpecList (ThinPointer (BasicProvenance Unit))) (args : Specr.SpecList (MrValue × Ty)),
      arg_ptrs.length = ctx.sb.argCount → args.length = ctx.sb.argCount →
      ⊢ spec.Pre ci.γt args -∗ ∃ D : IProp GF, ⌜AstEntryDerefAll pc TermPost ci.tid ctx.mfn D ctx.mfn.args args⌝ ∗ D ∗
        (∀ (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
          ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
            fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
            fr0.extra = () ∧ List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
            specMapSorted fr0.locals ∧ ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩⌝ -∗
          AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
          live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗ D ==∗
          ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0)) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_entryReg_ctx ctx TermPost spec iprop(emp))
  · intro ci rp ap args h1 h2; iintro _ Hpre; iapply (hbody ci rp ap args h1 h2) $$ Hpre
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_entryReg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
        (arg_ptrs : Specr.SpecList (ThinPointer (BasicProvenance Unit))) (args : Specr.SpecList (MrValue × Ty))
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ arg_ptrs.length = ctx.sb.argCount ∧ args.length = ctx.sb.argCount ∧
          List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
          specMapSorted fr0.locals ∧ ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩⌝ -∗
        spec.Pre ci.γt args -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci rp ap args f s; iintro %h _ H1 H2 H3 H4 H5; iapply (hbody ci rp ap args f s) $$ [] H1 H2 H3 H4 H5; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_entryReg_0arg_emp (ctx : AstFunCtx T GF pc sem)
    (hcnt : ctx.sb.argCount = 0) (hargs : ctx.mfn.args = []) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_entryReg_0arg_ctx ctx hcnt hargs TermPost spec iprop(emp))
  · intro ci r f s; iintro %h _ H1 H2 H3 H4; iapply (hbody ci r f s) $$ [] H1 H2 H3 H4; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) {a₁ : LocalName}
    (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit)) (v₁ : MrValue) (ty₁ : Ty)
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [(v₁, ty₁)] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs ctx hcnt hargs TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci r p₁ v₁ t₁ f s; iintro %h _ H1 H2 H3 H4 H5; iapply (hbody ci r p₁ v₁ t₁ f s) $$ [] H1 H2 H3 H4 H5; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) {a₁ a₂ : LocalName}
    (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty)
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂)] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs ctx hcnt hargs TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci r p₁ p₂ v₁ v₂ t₁ t₂ f s; iintro %h _ H1 H2 H3 H4 H5 H6; iapply (hbody ci r p₁ p₂ v₁ v₂ t₁ t₂ f s) $$ [] H1 H2 H3 H4 H5 H6; ipureintro; exact h
  · ipureintro; trivial

theorem lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs_emp (ctx : AstFunCtx T GF pc sem) {a₁ a₂ a₃ : LocalName}
    (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝)
    (hbody : ∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty)
        (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
          fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
          fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧ specMapSorted fr0.locals ∧
          ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
        spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
        live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
        live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
        ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) : ⊢ lfn_wp pc TermPost ctx.mfn spec := by
  iapply (lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs ctx hcnt hargs TermPost spec iprop(emp) hnoSafe hpre)
  · intro ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s; iintro %h _ H1 H2 H3 H4 H5 H6 H7; iapply (hbody ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s) $$ [] H1 H2 H3 H4 H5 H6 H7; ipureintro; exact h
  · ipureintro; trivial

/-- ProofMode-native (`iapply`) entry corollaries preserving the spatial/persistent context `Δ` (e.g. Löb `#IH`). -/
theorem lfn_wp_of_AstFun_ipm (ctx : AstFunCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
       (arg_ptrs : Specr.SpecList (ThinPointer (BasicProvenance Unit))) (args : Specr.SpecList (MrValue × Ty)),
      ⌜arg_ptrs.length = ctx.sb.argCount ∧ args.length = ctx.sb.argCount⌝ -∗ spec.Pre ci.γt args -∗
      ∃ D : IProp GF, ⌜AstEntryDerefAll pc TermPost ci.tid ctx.mfn D ctx.mfn.args args⌝ ∗ D ∗
        ∀ (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
          ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
            fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
            fr0.extra = () ∧ List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
            specMapSorted fr0.locals ∧ ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩⌝ -∗
          live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗ live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗
          AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗ D -∗
          LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_ctx ctx TermPost spec; intro ci rp ap args hap hargs; iintro H Hpre
  iapply H $$ %ci %rp %ap %args [] Hpre; ipureintro; exact ⟨hap, hargs⟩

theorem lfn_wp_of_AstFun_0arg_ipm (ctx : AstFunCtx T GF pc sem) (h0 : ctx.sb.argCount = 0)
    (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries = [(ctx.mfn.ret, ret_ptr)] ∧ specMapSorted fr0.locals⌝ -∗
      spec.Pre ci.γt [] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_0arg_ctx ctx h0 TermPost spec; intro ci r f s; iintro %h H H1 H2 H3; iapply H $$ %ci %r %f %s [] H1 H2 H3; ipureintro; exact h

theorem lfn_wp_of_AstFun_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
       (arg_ptrs : Specr.SpecList (ThinPointer (BasicProvenance Unit))) (args : Specr.SpecList (MrValue × Ty))
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ arg_ptrs.length = ctx.sb.argCount ∧ args.length = ctx.sb.argCount ∧
        List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
        specMapSorted fr0.locals ∧ ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩⌝ -∗
      spec.Pre ci.γt args -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_noSafePtrs_ctx ctx TermPost spec _ hnoSafe hpre
  intro ci r ap args f s; iintro %h H H1 H2 H3 H4; iapply H $$ %ci %r %ap %args %f %s [] H1 H2 H3 H4; ipureintro; exact h

theorem lfn_wp_of_AstFun_1arg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) {a₁ : LocalName}
    (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit)) (v₁ : MrValue) (ty₁ : Ty)
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [(v₁, ty₁)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_1arg_noSafePtrs ctx hcnt hargs TermPost spec _ hnoSafe hpre
  intro ci r p₁ v₁ t₁ f s; iintro %h H H1 H2 H3 H4; iapply H $$ %ci %r %p₁ %v₁ %t₁ %f %s [] H1 H2 H3 H4; ipureintro; exact h

theorem lfn_wp_of_AstFun_2arg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) {a₁ a₂ : LocalName}
    (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty)
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_2arg_noSafePtrs ctx hcnt hargs TermPost spec _ hnoSafe hpre
  intro ci r p₁ p₂ v₁ v₂ t₁ t₂ f s; iintro %h H H1 H2 H3 H4 H5; iapply H $$ %ci %r %p₁ %p₂ %v₁ %v₂ %t₁ %t₂ %f %s [] H1 H2 H3 H4 H5; ipureintro; exact h

theorem lfn_wp_of_AstFun_3arg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) {a₁ a₂ a₃ : LocalName}
    (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty)
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
      live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_3arg_noSafePtrs ctx hcnt hargs TermPost spec _ hnoSafe hpre
  intro ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s; iintro %h H H1 H2 H3 H4 H5 H6; iapply H $$ %ci %r %p₁ %p₂ %p₃ %v₁ %v₂ %v₃ %t₁ %t₂ %t₃ %f %s [] H1 H2 H3 H4 H5 H6; ipureintro; exact h

theorem lfn_wp_of_AstFun_entryReg_ipm (ctx : AstFunCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
       (arg_ptrs : Specr.SpecList (ThinPointer (BasicProvenance Unit))) (args : Specr.SpecList (MrValue × Ty)),
      ⌜arg_ptrs.length = ctx.sb.argCount ∧ args.length = ctx.sb.argCount⌝ -∗ spec.Pre ci.γt args -∗
      ∃ D : IProp GF, ⌜AstEntryDerefAll pc TermPost ci.tid ctx.mfn D ctx.mfn.args args⌝ ∗ D ∗
        ∀ (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
          ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
            fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
            fr0.extra = () ∧ List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
            specMapSorted fr0.locals ∧ ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩⌝ -∗
          AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
          live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) -∗ D ==∗
          ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_ctx ctx TermPost spec; intro ci rp ap args hap hargs; iintro H Hpre
  iapply H $$ %ci %rp %ap %args [] Hpre; ipureintro; exact ⟨hap, hargs⟩

theorem lfn_wp_of_AstFun_entryReg_0arg_ipm (ctx : AstFunCtx T GF pc sem)
    (hcnt : ctx.sb.argCount = 0) (hargs : ctx.mfn.args = []) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
      ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_0arg_ctx ctx hcnt hargs TermPost spec; intro ci r f s; iintro %h H H1 H2 H3 H4; iapply H $$ %ci %r %f %s [] H1 H2 H3 H4; ipureintro; exact h

theorem lfn_wp_of_AstFun_entryReg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr : ThinPointer (BasicProvenance Unit))
       (arg_ptrs : Specr.SpecList (ThinPointer (BasicProvenance Unit))) (args : Specr.SpecList (MrValue × Ty))
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ arg_ptrs.length = ctx.sb.argCount ∧ args.length = ctx.sb.argCount ∧
        List.Perm fr0.locals.entries ((ctx.mfn.ret, ret_ptr) :: ctx.mfn.args.zip arg_ptrs) ∧
        specMapSorted fr0.locals ∧ ∀ l p, fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = ⟨mkName lid⟩⌝ -∗
      spec.Pre ci.γt args -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_args_pts T pc.env fr0 ctx.mfn.args arg_ptrs args -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
      ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost spec _ hnoSafe hpre
  intro ci r ap args f s; iintro %h H H1 H2 H3 H4 H5; iapply H $$ %ci %r %ap %args %f %s [] H1 H2 H3 H4 H5; ipureintro; exact h

theorem lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) {a₁ : LocalName}
    (hcnt : ctx.sb.argCount = 1) (hargs : ctx.mfn.args = [a₁]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit)) (v₁ : MrValue) (ty₁ : Ty)
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [(v₁, ty₁)] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
      ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs ctx hcnt hargs TermPost spec _ hnoSafe hpre
  intro ci r p₁ v₁ t₁ f s; iintro %h H H1 H2 H3 H4 H5; iapply H $$ %ci %r %p₁ %v₁ %t₁ %f %s [] H1 H2 H3 H4 H5; ipureintro; exact h

theorem lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) {a₁ a₂ : LocalName}
    (hcnt : ctx.sb.argCount = 2) (hargs : ctx.mfn.args = [a₁, a₂]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ : MrValue) (ty₁ ty₂ : Ty)
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂)] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
      AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
      ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs ctx hcnt hargs TermPost spec _ hnoSafe hpre
  intro ci r p₁ p₂ v₁ v₂ t₁ t₂ f s; iintro %h H H1 H2 H3 H4 H5 H6; iapply H $$ %ci %r %p₁ %p₂ %v₁ %v₂ %t₁ %t₂ %f %s [] H1 H2 H3 H4 H5 H6; ipureintro; exact h

theorem lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs_ipm (ctx : AstFunCtx T GF pc sem) {a₁ a₂ a₃ : LocalName}
    (hcnt : ctx.sb.argCount = 3) (hargs : ctx.mfn.args = [a₁, a₂, a₃]) (TermPost : TerminationInfo → IProp GF) (spec : LFnSpec GF)
    (hnoSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → Ty.Wf T pc.env.prog aty ∧ aty.hasNoSafePtrs = true)
    (hpre : ∀ γt args, spec.Pre γt args ⊢ spec.Pre γt args ∗ ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip ctx.mfn.args args → ctx.mfn.locals.get loc = some cty⌝) :
    (∀ (ci : AstCallerInfo T ctx) (ret_ptr arg_ptr₁ arg_ptr₂ arg_ptr₃ : ThinPointer (BasicProvenance Unit)) (v₁ v₂ v₃ : MrValue) (ty₁ ty₂ ty₃ : Ty)
       (fr0 : StackFrame (BasicMem T)) (st0 : AstState T ctx ci ctx.sb.body.statements),
      ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = ctx.mfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (a₁, arg_ptr₁), (a₂, arg_ptr₂), (a₃, arg_ptr₃)] ∧ specMapSorted fr0.locals ∧
        ∀ (l : LocalName) (p : ThinPointer (Memory.Provenance (BasicMem T))), fr0.locals.get l = some p → ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }⌝ -∗
      spec.Pre ci.γt [(v₁, ty₁), (v₂, ty₂), (v₃, ty₃)] -∗ AstEntryFrame ctx ci ∅ -∗ live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts T pc.env fr0 (a₁, arg_ptr₁, (v₁, ty₁)) -∗ live_frame_arg_pts T pc.env fr0 (a₂, arg_ptr₂, (v₂, ty₂)) -∗
      live_frame_arg_pts T pc.env fr0 (a₃, arg_ptr₃, (v₃, ty₃)) -∗ AstRetToken ctx ci TermPost (spec.Post ci.γt) ==∗
      ∃ Ω, AstEntryFrame ctx ci Ω ∗ LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0) ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec := by
  apply lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs ctx hcnt hargs TermPost spec _ hnoSafe hpre
  intro ci r p₁ p₂ p₃ v₁ v₂ v₃ t₁ t₂ t₃ f s; iintro %h H H1 H2 H3 H4 H5 H6 H7; iapply H $$ %ci %r %p₁ %p₂ %p₃ %v₁ %v₂ %v₃ %t₁ %t₂ %t₃ %f %s [] H1 H2 H3 H4 H5 H6 H7; ipureintro; exact h

end AstEntryHelpers

/-- Guard rejecting Iris ProofMode / BI entailment goals so `<;> try` side-condition automation
    never runs `cbv` or `assumption` on `LAstWP` continuation goals. -/
elab "ast_not_iris_goal" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.Meta.whnfR (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget))
  let isIris :=
    if t.isAppOf ``_root_.Iris.ProofMode.Entails' then true
    else if t.isAppOf ``_root_.Iris.BI.BIBase.Entails then true
    else t.isAppOf ``_root_.Iris.BI.BIBase.EmpValid
  if isIris then
    Lean.Meta.throwTacticEx `ast_not_iris_goal (← Lean.Elab.Tactic.getMainGoal) "Iris entailment goal"

/-- Helper tactic to discharge concrete equality/decidable side conditions (`rfl`, `decide`, `cbv`). -/
macro "ast_side_eq" : tactic =>
  `(tactic| (ast_not_iris_goal; first | rfl | decide | (cbv; done)))

/-- Helper tactic to discharge well-formedness / assumption side conditions. -/
macro "ast_wf_side" : tactic =>
  `(tactic| (ast_not_iris_goal; first | assumption | decide | (cbv; done)))

private theorem noSafePtrs_of_all {T : Type} [Target T] (prog : MiniRust.Program)
    (args : List MiniRust.LocalName) (locals : Specr.SpecMap MiniRust.LocalName MiniRust.Ty)
    (h : args.all (fun loc => match locals.get loc with
      | some aty => decide (MiniRust.Ty.Wf T prog aty) && aty.hasNoSafePtrs
      | none => true) = true) :
    ∀ loc aty, loc ∈ args → locals.get loc = some aty →
      MiniRust.Ty.Wf T prog aty ∧ aty.hasNoSafePtrs = true := by
  intro loc aty hmem hget
  rw [List.all_eq_true] at h
  have h1 := h loc hmem
  rw [hget] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

section DischargeNoSafePtrs
open Lean Elab Tactic Meta

/-- Return `some true` if the head statement of `LAstWP ... stmts ...` is `StorageLive loc`
    or `StorageDead loc` with `loc == 0 || loc ≤ ctx.sb.argCount`, `some false` otherwise. -/
private def isStorageArgOrRet? (goalType : Expr) : MetaM (Option Bool) := do
  let t ← whnfR (← instantiateMVars goalType)
  let concl :=
    if t.isAppOf ``_root_.Iris.ProofMode.Entails' || t.isAppOf ``_root_.Iris.BI.BIBase.Entails then
      t.getAppArgs.back!
    else t
  let concl ← whnfR concl
  if concl.isAppOf ``LLBC.LAstWP && concl.getAppNumArgs ≥ 7 then
    let args := concl.getAppArgs
    let ctx := args[args.size - 7]!
    let stmts ← Meta.whnf (args[args.size - 3]!)
    if stmts.isAppOfArity ``List.cons 3 then
      let head ← whnfR (stmts.getAppArgs[1]!)
      if head.isAppOfArity ``MiniRust.LLBC.Statement.StorageLive 1 ||
         head.isAppOfArity ``MiniRust.LLBC.Statement.StorageDead 1 then
        let locExpr ← Meta.whnf (head.getAppArgs[0]!)
        let sbExpr ← Meta.mkAppM ``LLBC.AstFunCtx.sb #[ctx]
        let cntExpr ← Meta.whnf (← Meta.mkAppM ``MiniRust.LLBC.StructuredBody.argCount #[sbExpr])
        if let (some loc, some cnt) := (← Meta.evalNat locExpr |>.run, ← Meta.evalNat cntExpr |>.run) then
          return some (Bool.or (loc == 0) (Nat.ble loc cnt))
  return none

/-- Discharge `∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty → ...` goals. -/
elab "ast_discharge_noSafePtrs" : tactic => withMainContext do
  evalTactic (← `(tactic| apply noSafePtrs_of_all))
  evalTactic (← `(tactic| first | (cbv; done) | decide | rfl))

private partial def normStmtSpine (e : Expr) : MetaM Expr := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``List.cons 3 then
    let la := e.getAppArgs
    let hd ← Meta.whnf la[1]!
    let tl ← normStmtSpine la[2]!
    return mkApp3 (mkConst ``List.cons [Level.zero]) la[0]! hd tl
  return e

/-- Unfold `AstFunCtx` projections and normalize `List MiniRust.LLBC.Statement` spines
    so `LAstWP` goals expose concrete `[stmt₁, stmt₂, ...]` lists. -/
elab "ast_unfold_body" : tactic => withMainContext do
  evalTactic (← `(tactic|
    try dsimp only [AstFunCtx.sb, AstFunCtx.mfn, AstFunCtx.pf, AstFunCtx.krate,
      AstFunCtx.ptrSize, AstFunCtx.tbl, AstFunCtx.fd,
      MiniRust.LLBC.StructuredBody.body, MiniRust.LLBC.StructuredBody.argCount,
      MiniRust.LLBC.Block.statements]))
  let goalTy ← instantiateMVars (← getMainTarget)
  let newGoalTy ← Meta.transform goalTy (pre := fun sub => do
    if sub.isAppOf ``LLBC.LAstWP && sub.getAppNumArgs ≥ 3 then
      let args := sub.getAppArgs
      let idx := args.size - 3
      let stmts' ← normStmtSpine args[idx]!
      if stmts' != args[idx]! then
        return .visit (mkAppN sub.getAppFn (args.set! idx stmts'))
    else if sub.isAppOf ``LLBC.AstState && sub.getAppNumArgs ≥ 1 then
      let args := sub.getAppArgs
      let idx := args.size - 1
      let stmts' ← normStmtSpine args[idx]!
      if stmts' != args[idx]! then
        return .visit (mkAppN sub.getAppFn (args.set! idx stmts'))
    return .continue)
  if newGoalTy != goalTy then
    let mvarId ← getMainGoal
    let mvarId ← mvarId.replaceTargetDefEq newGoalTy
    replaceMainGoal [mvarId]

end DischargeNoSafePtrs

/-- Normalize entry goals when entering an `AstFunCtx`, converting `lfn_spec` / `live_fn_spec`
    goals into `lfn_wp` and delegating to `lfn_wp_of_AstFun_*` (raw-slot or 0-arg),
    leaving the `LAstWP` body goal as Goal #1 with zero residual `⊢ emp` subgoals. -/
macro "last_enter " ctx:term:max : tactic =>
  `(tactic| (
    try apply (lfn_spec_of_AstFun $ctx)
    try apply (live_fn_spec_of_AstFun $ctx)
    try iapply (lfn_spec_of_AstFun $ctx)
    try iapply (live_fn_spec_of_AstFun $ctx)
    first
      | (apply (lfn_wp_of_AstFun_0arg $ctx);
          (focus (ast_side_eq; done)); ast_unfold_body)
      | (apply (lfn_wp_of_AstFun_noSafePtrs $ctx);
          (focus ast_discharge_noSafePtrs); rotate_left 1; ast_unfold_body)
      | (apply (lfn_wp_of_AstFun $ctx); ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_0arg_ipm $ctx);
          (focus (ast_side_eq; done)); ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_noSafePtrs_ipm $ctx);
          (focus ast_discharge_noSafePtrs); rotate_left 1; ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_ipm $ctx); ast_unfold_body)))

/-- Alias for `last_enter`. -/
macro "ast_enter " ctx:term:max : tactic => `(tactic| last_enter $ctx)

/-- Enter a recursive function specification via Löb induction (`lfn_spec_of_AstFun_loeb`),
    binding `#IH` (or `as <ident>`) in the persistent ProofMode context. -/
syntax "last_enter_loeb " term:max (" as " ident)? : tactic
macro_rules
  | `(tactic| last_enter_loeb $ctx $[as $ih]?) =>
    let ih := ih.getD (Lean.mkIdent `IH)
    `(tactic| (iapply (lfn_spec_of_AstFun_loeb $ctx); imodintro; iintro #$ih:ident; last_enter $ctx))

/-- Enter using `locOwn`-registered stack slots (`lfn_wp_of_AstFun_entryReg_*`),
    leaving the `LAstWP` body goal as Goal #1 with zero residual `⊢ emp` subgoals. -/
macro "last_enter_reg " ctx:term:max : tactic =>
  `(tactic| (
    try apply (lfn_spec_of_AstFun $ctx)
    try apply (live_fn_spec_of_AstFun $ctx)
    try iapply (lfn_spec_of_AstFun $ctx)
    try iapply (live_fn_spec_of_AstFun $ctx)
    first
      | (apply (lfn_wp_of_AstFun_entryReg_0arg_emp $ctx);
          (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); ast_unfold_body)
      | (apply (lfn_wp_of_AstFun_entryReg_noSafePtrs_emp $ctx);
          (focus ast_discharge_noSafePtrs); rotate_left 1; ast_unfold_body)
      | (apply (lfn_wp_of_AstFun_entryReg_emp $ctx); ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_entryReg_0arg_ipm $ctx);
          (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_entryReg_noSafePtrs_ipm $ctx);
          (focus ast_discharge_noSafePtrs); rotate_left 1; ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_entryReg_ipm $ctx); ast_unfold_body)))

/-- Enter a recursive function specification via Löb induction with `locOwn`-registered stack slots. -/
syntax "last_enter_reg_loeb " term:max (" as " ident)? : tactic
macro_rules
  | `(tactic| last_enter_reg_loeb $ctx $[as $ih]?) =>
    let ih := ih.getD (Lean.mkIdent `IH)
    `(tactic| (iapply (lfn_spec_of_AstFun_loeb $ctx); imodintro; iintro #$ih:ident; last_enter_reg $ctx))

/-- Helper finishing `noSafePtrs` N-arg entry tactics with `LAstWP` body as Goal #1. -/
macro "ast_enter_finish_noSafePtrs" : tactic =>
  `(tactic| (
    (focus (ast_side_eq; done)); (focus (ast_side_eq; done));
    (first | ((focus ast_discharge_noSafePtrs); rotate_left 1; ast_unfold_body) | (rotate_left 2; ast_unfold_body))))

/-- Arity-specialized entry tactics (raw-slot `noSafePtrs` / 0-arg), with `LAstWP` body as Goal #1. -/
macro "last_enter_0arg " ctx:term:max : tactic =>
  `(tactic| first
      | (apply (live_fn_spec_of_AstFun_0arg $ctx); (focus (ast_side_eq; done)); ast_unfold_body)
      | ((try apply (lfn_spec_of_AstFun $ctx)); apply (lfn_wp_of_AstFun_0arg_emp $ctx); (focus (ast_side_eq; done)); ast_unfold_body)
      | ((try iapply (lfn_spec_of_AstFun $ctx)); iapply (lfn_wp_of_AstFun_0arg_ipm $ctx); (focus (ast_side_eq; done)); ast_unfold_body))

macro "last_enter_1arg " ctx:term:max : tactic =>
  `(tactic| first
      | (apply (live_fn_spec_of_AstFun_1arg_noSafePtrs $ctx); ast_enter_finish_noSafePtrs)
      | ((try apply (lfn_spec_of_AstFun $ctx)); apply (lfn_wp_of_AstFun_1arg_noSafePtrs_emp $ctx); ast_enter_finish_noSafePtrs)
      | ((try iapply (lfn_spec_of_AstFun $ctx)); iapply (lfn_wp_of_AstFun_1arg_noSafePtrs_ipm $ctx); ast_enter_finish_noSafePtrs))

macro "last_enter_2arg " ctx:term:max : tactic =>
  `(tactic| first
      | (apply (live_fn_spec_of_AstFun_2arg_noSafePtrs $ctx); ast_enter_finish_noSafePtrs)
      | ((try apply (lfn_spec_of_AstFun $ctx)); apply (lfn_wp_of_AstFun_2arg_noSafePtrs_emp $ctx); ast_enter_finish_noSafePtrs)
      | ((try iapply (lfn_spec_of_AstFun $ctx)); iapply (lfn_wp_of_AstFun_2arg_noSafePtrs_ipm $ctx); ast_enter_finish_noSafePtrs))

macro "last_enter_3arg " ctx:term:max : tactic =>
  `(tactic| first
      | (apply (live_fn_spec_of_AstFun_3arg_noSafePtrs $ctx); ast_enter_finish_noSafePtrs)
      | ((try apply (lfn_spec_of_AstFun $ctx)); apply (lfn_wp_of_AstFun_3arg_noSafePtrs_emp $ctx); ast_enter_finish_noSafePtrs)
      | ((try iapply (lfn_spec_of_AstFun $ctx)); iapply (lfn_wp_of_AstFun_3arg_noSafePtrs_ipm $ctx); ast_enter_finish_noSafePtrs))

/-- Arity-specialized `locOwn`-registered entry tactics, with `LAstWP` body as Goal #1. -/
macro "last_enter_reg_0arg " ctx:term:max : tactic =>
  `(tactic| (
    try apply (lfn_spec_of_AstFun $ctx); try apply (live_fn_spec_of_AstFun $ctx)
    try iapply (lfn_spec_of_AstFun $ctx); try iapply (live_fn_spec_of_AstFun $ctx)
    first
      | (apply (lfn_wp_of_AstFun_entryReg_0arg_emp $ctx); (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); ast_unfold_body)
      | (iapply (lfn_wp_of_AstFun_entryReg_0arg_ipm $ctx); (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); ast_unfold_body)))

macro "last_enter_reg_1arg " ctx:term:max : tactic =>
  `(tactic| (
    try apply (lfn_spec_of_AstFun $ctx); try apply (live_fn_spec_of_AstFun $ctx)
    try iapply (lfn_spec_of_AstFun $ctx); try iapply (live_fn_spec_of_AstFun $ctx)
    first
      | (apply (lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs_emp $ctx); ast_enter_finish_noSafePtrs)
      | (iapply (lfn_wp_of_AstFun_entryReg_1arg_noSafePtrs_ipm $ctx); ast_enter_finish_noSafePtrs)))

macro "last_enter_reg_2arg " ctx:term:max : tactic =>
  `(tactic| (
    try apply (lfn_spec_of_AstFun $ctx); try apply (live_fn_spec_of_AstFun $ctx)
    try iapply (lfn_spec_of_AstFun $ctx); try iapply (live_fn_spec_of_AstFun $ctx)
    first
      | (apply (lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs_emp $ctx); ast_enter_finish_noSafePtrs)
      | (iapply (lfn_wp_of_AstFun_entryReg_2arg_noSafePtrs_ipm $ctx); ast_enter_finish_noSafePtrs)))

macro "last_enter_reg_3arg " ctx:term:max : tactic =>
  `(tactic| (
    try apply (lfn_spec_of_AstFun $ctx); try apply (live_fn_spec_of_AstFun $ctx)
    try iapply (lfn_spec_of_AstFun $ctx); try iapply (live_fn_spec_of_AstFun $ctx)
    first
      | (apply (lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs_emp $ctx); ast_enter_finish_noSafePtrs)
      | (iapply (lfn_wp_of_AstFun_entryReg_3arg_noSafePtrs_ipm $ctx); ast_enter_finish_noSafePtrs)))

/-- Helper tactic wrapping `astEntry_insert_ret_bot_init` to register `.ret` as `.bot` inside `AstEntryFrame`. -/
macro "last_entry_ret_bot " ctx:term:max : tactic =>
  `(tactic| (
    iapply (astEntry_insert_ret_bot_init $ctx _ _ _ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | assumption | ast_side_eq)))

/-! ## Section 3: Statement Stepping, `LUpd` & Borrow Reorganization (`last_step`, `last_reorg`) -/

section AstStepHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Lookup `(loc, pty)` in `pf.locals` by computable `List.find?` so `rfl` can instantiate `pty`. -/
theorem mem_locals_of_find? {locals : List (Nat × PolyTyId)} {loc : Nat} {pty : PolyTyId}
    (h : (locals.find? (fun p => p.1 == loc)).map Prod.snd = some pty) :
    (loc, pty) ∈ locals := by
  cases hfind : locals.find? (fun p => p.1 == loc) with
  | none => simp [hfind] at h
  | some p =>
    simp [hfind] at h
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [beq_iff_eq] at hp
    rcases p with ⟨k, v⟩
    simp only at hp h
    subst hp h
    exact hmem

/-- `▷`-free corollary of `last_storageLive_fresh`. -/
theorem last_storageLive_fresh' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hnot_arg : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {pty : PolyTyId} {rty : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    (hmem : (loc, pty) ∈ ctx.pf.locals) (hres : ctx.κ.resolvePoly? pty = .ok rty)
    (hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) (hwf : Ty.Wf T pc.env.prog rty.ty) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ⌜fr.locals.get { raw := mkName loc } = none⌝ ∗
      ∀ id ba fr' st', ⌜0 < ba ∧ al.isAligned ba = true ∧
          Specr.SpecInt.inBounds (ba + sz.bytes) Specr.Unsigned (Target.ptrSize T) = true ∧
          specMapSorted fr'.locals ∧ fr'.func = ctx.mfn ∧
          fr'.locals = fr.locals.insertOnly { raw := mkName loc } { addr := ba, provenance := some (id, ()) } ∧
          (∀ y, y ≠ { raw := mkName loc } → fr'.locals.get y = fr.locals.get y) ∧
          st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
        localPlace T fr' loc id ba rty.ty sz al -∗ locOwn ci.γf (RtLoc.alloc id) pty .bot -∗
        LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageLive_fresh hnot_arg pty rty sz al hmem hres hlay hwf _ (.refl _))

/-- `▷`-free corollary of `last_storageLive_reuse`. -/
theorem last_storageLive_reuse' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hnot_arg : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {pty : PolyTyId} {rty : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    (hmem : (loc, pty) ∈ ctx.pf.locals) (hres : ctx.κ.resolvePoly? pty = .ok rty)
    (hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) (hwf : Ty.Wf T pc.env.prog rty.ty) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ old_id old_ba, localPlace T fr loc old_id old_ba rty.ty sz al ∗ locOwn ci.γf (RtLoc.alloc old_id) pty .bot ∗
        ∀ new_id new_ptr fr' st', ⌜new_ptr.provenance = some (new_id, ()) ∧ 0 < new_ptr.addr ∧
            al.isAligned new_ptr.addr = true ∧
            Specr.SpecInt.inBounds (new_ptr.addr + sz.bytes) Specr.Unsigned (Target.ptrSize T) = true ∧
            specMapSorted fr'.locals ∧ fr'.func = ctx.mfn ∧
            fr'.locals = fr.locals.insertOnly { raw := mkName loc } new_ptr ∧
            (∀ y, y ≠ { raw := mkName loc } → fr'.locals.get y = fr.locals.get y) ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗ locOwn ci.γf (RtLoc.alloc new_id) pty .bot -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageLive_reuse hnot_arg pty rty sz al hmem hres hlay hwf _ (.refl _))

/-- `▷`-free corollary of `last_storageLive_reuse_live`. -/
theorem last_storageLive_reuse_live' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hnot_arg : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {pty : PolyTyId} {rty : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    (hmem : (loc, pty) ∈ ctx.pf.locals) (hres : ctx.κ.resolvePoly? pty = .ok rty)
    (hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) (hwf : Ty.Wf T pc.env.prog rty.ty) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ old_id old_ba v, localPlace T fr loc old_id old_ba rty.ty sz al ∗ locOwn ci.γf (RtLoc.alloc old_id) pty v ∗
        (ownValPlace ctx.κ ci.γt (stackPlace old_id old_ba) pty v ==∗
          live_place_pts_uninit T pc.env (stackPlace old_id old_ba) (DFrac.own 1) rty.ty) ∗
        ∀ new_id new_ptr fr' st', ⌜new_ptr.provenance = some (new_id, ()) ∧ 0 < new_ptr.addr ∧
            al.isAligned new_ptr.addr = true ∧
            Specr.SpecInt.inBounds (new_ptr.addr + sz.bytes) Specr.Unsigned (Target.ptrSize T) = true ∧
            specMapSorted fr'.locals ∧ fr'.func = ctx.mfn ∧
            fr'.locals = fr.locals.insertOnly { raw := mkName loc } new_ptr ∧
            (∀ y, y ≠ { raw := mkName loc } → fr'.locals.get y = fr.locals.get y) ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          localPlace T fr' loc new_id new_ptr.addr rty.ty sz al -∗ locOwn ci.γf (RtLoc.alloc new_id) pty .bot -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageLive_reuse_live hnot_arg pty rty sz al hmem hres hlay hwf _ (.refl _))

/-- `▷`-free corollary of `last_storageDead_uninit`. -/
theorem last_storageDead_uninit' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hnot_arg : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {pty : PolyTyId} {rty : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    (_hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty = .ok rty)
    (_hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ id ba, localPlace T fr loc id ba rty.ty sz al ∗ locOwn ci.γf (RtLoc.alloc id) pty .bot ∗
        ∀ locals' fr' st', ⌜fr.locals.remove { raw := mkName loc } = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
            specMapSorted locals' ∧ locals'.get { raw := mkName loc } = none ∧
            (∀ y, y ≠ { raw := mkName loc } → locals'.get y = fr.locals.get y) ∧
            fr'.func = ctx.mfn ∧ fr'.locals = locals' ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageDead_uninit hnot_arg pty rty sz al hres _ (.refl _))

/-- `▷`-free corollary of `last_storageDead_deinit`. -/
theorem last_storageDead_deinit' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hnot_arg : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {pty : PolyTyId} {rty : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    (_hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty = .ok rty) (hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ id ba v, localPlace T fr loc id ba rty.ty sz al ∗ locOwn ci.γf (RtLoc.alloc id) pty v ∗
        (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
          live_place_pts_uninit T pc.env (stackPlace id ba) (DFrac.own 1) rty.ty) ∗
        ∀ locals' fr' st', ⌜fr.locals.remove { raw := mkName loc } = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
            specMapSorted locals' ∧ locals'.get { raw := mkName loc } = none ∧
            (∀ y, y ≠ { raw := mkName loc } → locals'.get y = fr.locals.get y) ∧
            fr'.func = ctx.mfn ∧ fr'.locals = locals' ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageDead_deinit hnot_arg pty rty sz al hres hlay _ (.refl _))

/-- `▷`-free corollary of `last_storageDead_live`. -/
theorem last_storageDead_live' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hnot_arg : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {pty : PolyTyId} {rty : ResolvedTy} {sz : Specr.Size} {al : Specr.Align}
    (_hmem : (loc, pty) ∈ ctx.pf.locals)
    (hres : ctx.κ.resolvePoly? pty = .ok rty) (hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ id ba v, localPlace T fr loc id ba rty.ty sz al ∗ locOwn ci.γf (RtLoc.alloc id) pty v ∗
        (ownValPlace ctx.κ ci.γt (stackPlace id ba) pty v ==∗
          ∃ mrVal, live_place_pts T pc.env (stackPlace id ba) (DFrac.own 1) mrVal rty.ty) ∗
        ∀ locals' fr' st', ⌜fr.locals.remove { raw := mkName loc } = (some { addr := ba, provenance := some (id, ()) }, locals') ∧
            specMapSorted locals' ∧ locals'.get { raw := mkName loc } = none ∧
            (∀ y, y ≠ { raw := mkName loc } → locals'.get y = fr.locals.get y) ∧
            fr'.func = ctx.mfn ∧ fr'.locals = locals' ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageDead_live hnot_arg pty rty sz al hres hlay _ (.refl _))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
/-- Show `m.get k = none` from a permutation `m.entries.Perm xs` when `k` is not a key in `xs`. -/
theorem localName_specMap_get_none_of_perm {V : Type}
    {m : Specr.SpecMap MiniRust.LocalName V} {xs : List (MiniRust.LocalName × V)}
    (hperm : m.entries.Perm xs) {k : MiniRust.LocalName} (hnot : ∀ p ∈ xs, p.1 ≠ k) :
    m.get k = none := by
  dsimp [Specr.SpecMap.get]
  cases hfind : m.entries.find? (fun (ek, _) => compare ek k == .eq) with
  | none => rfl
  | some p =>
    exfalso
    have hmem : p ∈ xs := hperm.mem_iff.mp (List.mem_of_find?_eq_some hfind)
    have hcmp := List.find?_some hfind
    simp only [beq_iff_eq] at hcmp
    exact hnot p hmem (Std.LawfulEqOrd.eq_of_compare hcmp)

/-- `▷`-free raw-slot corollary of `last_storageLive_raw_fresh`. -/
theorem last_storageLive_raw_fresh' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageLive loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {ty : Ty} {sz : Specr.Size} {al : Specr.Align}
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hwf : ty.Wf T pc.env.prog) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ⌜fr.locals.get { raw := mkName loc } = none⌝ ∗
      ∀ id ba fr' st', ⌜0 < ba ∧ al.isAligned ba = true ∧
          Specr.SpecInt.inBounds (ba + sz.bytes) Specr.Unsigned (Target.ptrSize T) = true ∧
          specMapSorted fr'.locals ∧ fr'.func = ctx.mfn ∧
          fr'.locals = fr.locals.insertOnly { raw := mkName loc } { addr := ba, provenance := some (id, ()) } ∧
          (∀ y, y ≠ { raw := mkName loc } → fr'.locals.get y = fr.locals.get y) ∧
          st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
        stackSlotTok T id .Stack ba sz al -∗
        live_place_pts_uninit T pc.env { ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } (.own 1) ty -∗
        LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageLive loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageLive_raw_fresh hns ty sz al hmfn hlay hwf _ (.refl _))

/-- `▷`-free raw-slot corollary of `last_storageDead_raw_uninit`. -/
theorem last_storageDead_raw_uninit' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {ty : Ty} {sz : Specr.Size} {al : Specr.Align}
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hwf : ty.Wf T pc.env.prog) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ id ptr, ⌜fr.locals.get { raw := mkName loc } = some ptr ∧ ptr.provenance = some (id, ())⌝ ∗
        stackSlotTok T id .Stack ptr.addr sz al ∗
        live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        ∀ locals' fr' st', ⌜fr.locals.remove { raw := mkName loc } = (some ptr, locals') ∧
            specMapSorted locals' ∧ locals'.get { raw := mkName loc } = none ∧
            (∀ y, y ≠ { raw := mkName loc } → locals'.get y = fr.locals.get y) ∧
            fr'.func = ctx.mfn ∧ fr'.locals = locals' ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageDead_raw_uninit hns ty sz al hmfn hlay hwf _ (.refl _))

/-- `▷`-free raw-slot corollary of `last_storageDead_raw_live`. -/
theorem last_storageDead_raw_live' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {loc : Nat}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.StorageDead loc :: rest)}
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false)
    {ty : Ty} {sz : Specr.Size} {al : Specr.Align}
    (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hwf : ty.Wf T pc.env.prog) :
    (∀ fr, ⌜st.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr.func = ctx.mfn ∧ specMapSorted fr.locals⌝ -∗
      ∃ id ptr v, ⌜fr.locals.get { raw := mkName loc } = some ptr ∧ ptr.provenance = some (id, ())⌝ ∗
        stackSlotTok T id .Stack ptr.addr sz al ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        ∀ locals' fr' st', ⌜fr.locals.remove { raw := mkName loc } = (some ptr, locals') ∧
            specMapSorted locals' ∧ locals'.get { raw := mkName loc } = none ∧
            (∀ y, y ≠ { raw := mkName loc } → locals'.get y = fr.locals.get y) ∧
            fr'.func = ctx.mfn ∧ fr'.locals = locals' ∧
            st'.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr'], state := ThreadState.Enabled, unwind_payloads := ci.up }⌝ -∗
          LAstWP ctx ci TermPost F rest post st') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.StorageDead loc :: rest) post st :=
  Iris.BI.later_intro.trans (last_storageDead_raw_live hns ty sz al hmfn hlay hwf _ (.refl _))

/-- `▷`-free corollary of `last_placeMention`. -/
theorem last_placeMention' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.PlaceMention place :: rest)} :
    (∀ mPlace mmPlace,
      ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
        (fun _ _ => iprop(∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.PlaceMention place :: rest) post st :=
  Iris.BI.later_intro.trans (last_placeMention _ (.refl _))

/-- `▷`-free corollary of `last_setDiscriminant`. -/
theorem last_setDiscriminant' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {vid : MiniRust.LLBC.VariantId}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.SetDiscriminant dest vid :: rest)} :
    (∀ ref mDest mmDest disc,
      ⌜dest.ty = MiniRust.LLBC.Ty.Adt ref ∧
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        variantDiscriminant? pc.bundle ref.id vid = Except.ok disc⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
        (fun p ty => iprop(∃ variants discr_ty disc0 size align var data,
          ⌜ty = Ty.Enum variants discr_ty disc0 size align ∧
            Ty.Wf T pc.env.prog ty ∧ variants.get disc = some var ∧
            align.isAligned p.ptr.thin_pointer.addr = true ∧
            Specr.SpecInt.inBounds size.bytes Specr.Signed (Target.ptrSize T) = true ∧
            Specr.SpecInt.inBounds p.ptr.thin_pointer.addr Specr.Unsigned (Target.ptrSize T) = true ∧
            Specr.SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) Specr.Unsigned (Target.ptrSize T) = true⌝ ∗
          live_place_pts T pc.env p (DFrac.own 1) data var.ty ∗
          live_place_inbounds T p size ∗
          (live_place_pts T pc.env p (DFrac.own 1) (Value.Variant disc data) ty -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.SetDiscriminant dest vid :: rest) post st :=
  Iris.BI.later_intro.trans (last_setDiscriminant _ (.refl _))

/-- `▷`-free corollary of `last_assign_simple`. -/
theorem last_assign_simple' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hnot_box : (∀ op, rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ ref ptrOp extraOps, rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps))) (Q : PolyPlaceExpr → IProp GF) :
    (∀ mDest mRval mmDest mmRval, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
        RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th (.Assign mmDest mmRval)
        (fun th1 => iprop(⌜th1 = st.th⌝ ∗
          if (rvalueNeedsRetag rval && !tyDefinitelyNoRetag ctx.krate dest.ty) = true then
            Q mDest ∗
              ((∀ mmDestV thV, ⌜PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV ∧
                    Thread.SameRuntime st.th thV⌝ -∗ Q mDest -∗
                  LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV
                    (.Validate mmDestV false) (fun th2 => iprop(⌜th2 = thV⌝ ∗
                      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))) ∧
                ∀ lid lty, ⌜mDest = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
                    (!tyHasSafePtr lty) = true⌝ -∗ Q mDest -∗
                  ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')
          else ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st :=
  Iris.BI.later_intro.trans (last_assign_simple hnot_box _ Q (.refl _))

/-- `▷`-free corollary of `last_assign_noSafePtrs_uninit`. -/
theorem last_assign_noSafePtrs_uninit' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hnot_box : (∀ op, rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ ref ptrOp extraOps, rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps))) :
    (∀ mDest mRval mmDest mmRval, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
        RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
        (fun p ty_dst => LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
          (fun v ty_src => iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ Ty.Wf T pc.env.prog ty_dst ∧
              ty_dst.hasNoSafePtrs = true⌝ ∗
            live_place_pts_uninit T pc.env p (DFrac.own 1) ty_dst ∗ val_valid T pc.env v ty_dst ∗
            if (rvalueNeedsRetag rval && !tyDefinitelyNoRetag ctx.krate dest.ty) = true then
              live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗
                ((∀ thV mmDestV, ⌜Thread.SameRuntime st.th thV ∧
                      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                      (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗ live_place_pts T pc.env p' (DFrac.own 1) v ty' ∗
                        (live_place_pts T pc.env p' (DFrac.own 1) v ty' -∗
                          ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ∧
                  ∀ lid lty, ⌜mDest = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')
            else live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗
              ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st :=
  Iris.BI.later_intro.trans (last_assign_noSafePtrs_uninit hnot_box _ (.refl _))

/-- `▷`-free corollary of `last_assign_noSafePtrs_live`. -/
theorem last_assign_noSafePtrs_live' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hnot_box : (∀ op, rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ ref ptrOp extraOps, rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps))) :
    (∀ mDest mRval mmDest mmRval, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
        RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
        (fun p ty_dst => LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
          (fun v ty_src => iprop(∃ v_old, ⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ Ty.Wf T pc.env.prog ty_dst ∧
              ty_dst.hasNoSafePtrs = true⌝ ∗
            live_place_pts T pc.env p (DFrac.own 1) v_old ty_dst ∗ val_valid T pc.env v ty_dst ∗
            if (rvalueNeedsRetag rval && !tyDefinitelyNoRetag ctx.krate dest.ty) = true then
              live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗
                ((∀ thV mmDestV, ⌜Thread.SameRuntime st.th thV ∧
                      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                      (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗ live_place_pts T pc.env p' (DFrac.own 1) v ty' ∗
                        (live_place_pts T pc.env p' (DFrac.own 1) v ty' -∗
                          ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ∧
                  ∀ lid lty, ⌜mDest = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
                      (!tyHasSafePtr lty) = true⌝ -∗
                    ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')
            else live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗
              ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st :=
  Iris.BI.later_intro.trans (last_assign_noSafePtrs_live hnot_box _ (.refl _))

/-- `▷`-free corollary of `last_assign_uninit`. -/
theorem last_assign_uninit' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hnot_box : (∀ op, rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ ref ptrOp extraOps, rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps))) :
    (∀ mDest mRval mmDest mmRval, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
        RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
        (fun p ty_dst => LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
          (fun v ty_src => iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ Ty.Wf T pc.env.prog ty_dst⌝ ∗
            live_place_pts_uninit T pc.env p (DFrac.own 1) ty_dst ∗ val_valid T pc.env v ty_dst ∗
            if (rvalueNeedsRetag rval && !tyDefinitelyNoRetag ctx.krate dest.ty) = true then
              ∃ D, ⌜D ⊢ WPi embedLangStep ci.tid (ExceptT.run (pc.env.checkValueDerefLang v ty_dst))
                  @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ _x, D }}⌝ ∗ D ∗
                (live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗ D -∗
                  ((∀ thV mmDestV, ⌜Thread.SameRuntime st.th thV ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                        (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗ live_place_pts T pc.env p' (DFrac.own 1) v ty' ∗ D ∗
                          (live_place_pts T pc.env p' (DFrac.own 1) v ty' -∗ D -∗
                            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ∧
                    ∀ lid lty, ⌜mDest = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
            else live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗
              ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st :=
  Iris.BI.later_intro.trans (last_assign_uninit hnot_box _ (.refl _))

/-- `▷`-free corollary of `last_assign_live`. -/
theorem last_assign_live' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {dest : MiniRust.LLBC.Place} {rval : MiniRust.LLBC.Rvalue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Assign dest rval :: rest)}
    (hnot_box : (∀ op, rval ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate dest.ty = false ∨
        ∀ ref ptrOp extraOps, rval ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps))) :
    (∀ mDest mRval mmDest mmRval, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
        RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval dest.ty mRval ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmDest
        (fun p ty_dst => LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmRval
          (fun v ty_src => iprop(∃ v_old, ⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ Ty.Wf T pc.env.prog ty_dst⌝ ∗
            live_place_pts T pc.env p (DFrac.own 1) v_old ty_dst ∗ val_valid T pc.env v ty_dst ∗
            if (rvalueNeedsRetag rval && !tyDefinitelyNoRetag ctx.krate dest.ty) = true then
              ∃ D, ⌜D ⊢ WPi embedLangStep ci.tid (ExceptT.run (pc.env.checkValueDerefLang v ty_dst))
                  @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ _x, D }}⌝ ∗ D ∗
                (live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗ D -∗
                  ((∀ thV mmDestV, ⌜Thread.SameRuntime st.th thV ∧
                        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F thV mmDestV
                        (fun p' ty' => iprop(⌜p' = p ∧ ty' = ty_dst⌝ ∗ live_place_pts T pc.env p' (DFrac.own 1) v ty' ∗ D ∗
                          (live_place_pts T pc.env p' (DFrac.own 1) v ty' -∗ D -∗
                            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ∧
                    ∀ lid lty, ⌜mDest = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
                        (!tyHasSafePtr lty) = true⌝ -∗
                      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
            else live_place_pts T pc.env p (DFrac.own 1) v ty_dst -∗
              ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest rval :: rest) post st :=
  Iris.BI.later_intro.trans (last_assign_live hnot_box _ (.refl _))

/-- `▷`-free corollary of `last_assign_boxDerefTransmute`. -/
theorem last_assign_boxDerefTransmute' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {dest : MiniRust.LLBC.Place} {op : MiniRust.LLBC.Operand}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest)} :
    (∀ srcPlace boxPlace elem mDest tgt innerVal mmDest mmRval,
      ⌜(op = .Copy srcPlace ∨ op = .Move srcPlace) ∧ srcPlace.kind = .Projection boxPlace elem ∧
        ((∃ mBox, elem = .Field none 0 ∧ isLoweredBoxTy ctx.krate boxPlace.ty = true ∧
            PlaceLowers ctx.krate ctx.ptrSize pc.bundle boxPlace mBox ∧ innerVal = .Load mBox) ∨
          OperandLowers ctx.krate ctx.ptrSize pc.bundle op innerVal) ∧
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧ TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty tgt ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.UnOp (.Cast (.Transmute tgt)) innerVal) mmRval⌝ -∗
      LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th (.Assign mmDest mmRval)
        (fun th1 => iprop(⌜th1 = st.th⌝ ∗ ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assign dest (.UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) :: rest) post st :=
  Iris.BI.later_intro.trans (last_assign_boxDerefTransmute _ (.refl _))

/-! ### `LUpd` & Borrow Reorganization Helpers inside `LAstWP` -/

/-- Run `reorg_endMutBorrow` across two stack slots directly inside `LAstWP`. -/
theorem last_reorg_endMutBorrow {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} {id₁ id₂ : AllocId} {pty₁ pty₂ : PolyTyId}
    {v₁ v₁' v₂ v₂' : LLBCVal} {ba₁ ba₂ : Address} {sz₁ sz₂ : Specr.Size} {al₁ al₂ : Specr.Align}
    {h₁ h₂ : ValHole} {p₁ p₂ : MrPlace} {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp}
    {cArgs : List Int} {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {ℓ : Loan} {v_ret : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner)) :
    ⊢ alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ -∗ alloc_info (T := T) id₂ .Stack ba₂ sz₂ al₂ -∗
      HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty₁) (stackPlace id₁ ba₁) v₁ h₁ (.poly inner tyApps cArgs trArgs) p₁ (.loanMut ℓ) -∗
      HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty₂) (stackPlace id₂ ba₂) v₂ h₂ (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p₂ (.borrowMut ℓ v_ret) -∗
      ⌜setHole v₁ h₁ v_ret = some v₁'⌝ -∗ ⌜setHole v₂ h₂ .bot = some v₂'⌝ -∗
      locOwn (GF := GF) ci.γf (.alloc id₁) pty₁ v₁ -∗ locOwn (GF := GF) ci.γf (.alloc id₂) pty₂ v₂ -∗
      ((locOwn (GF := GF) ci.γf (.alloc id₁) pty₁ v₁' ∗ locOwn (GF := GF) ci.γf (.alloc id₂) pty₂ v₂') -∗
        LAstWP ctx ci TermPost F stmts post st) -∗ LAstWP ctx ci TermPost F stmts post st := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 %hs2 Hown1 Hown2 Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F)
    (P := iprop(locOwn (GF := GF) ci.γf (.alloc id₁) pty₁ v₁' ∗ locOwn (GF := GF) ci.γf (.alloc id₂) pty₂ v₂'))) $$ [Hown1 Hown2]
  · iapply (reorg_endMutBorrow ctx.κ ci.γt ci.γf hgp) $$ Hi1 Hi2 Hh1 Hh2 %hs1 %hs2 Hown1 Hown2
  · iexact Hcont

/-- Run `reorg_endSharedBorrow` directly inside `LAstWP`. -/
theorem last_reorg_endSharedBorrow {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} {id : AllocId} {pty : PolyTyId} {v v' : LLBCVal}
    {baseAddr : Address} {sz₀ : Specr.Size} {al₀ : Specr.Align} {hole : ValHole}
    {nst : Bool} {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {inner : PolyTyId} {p' : MrPlace} {ℓ : Loan}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Immutable inner)) :
    ⊢ alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
      HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty) (stackPlace id baseAddr) v hole (TyApp.polyWith nst id_ref tyApps cArgs trArgs) p' (.borrowShr ℓ) -∗
      ⌜setHole v hole .bot = some v'⌝ -∗ locOwn (GF := GF) ci.γf (.alloc id) pty v -∗
      (locOwn (GF := GF) ci.γf (.alloc id) pty v' -∗ LAstWP ctx ci TermPost F stmts post st) -∗
      LAstWP ctx ci TermPost F stmts post st := by
  iintro #Hinfo #Hhole %hset Hown Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F) (P := locOwn (GF := GF) ci.γf (.alloc id) pty v')) $$ [Hown]
  · iapply (reorg_endSharedBorrow ctx.κ ci.γt ci.γf hgp) $$ Hinfo Hhole %hset Hown
  · iexact Hcont

/-- Run `reorg_endSharedLoan` directly inside `LAstWP`. -/
theorem last_reorg_endSharedLoan {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} (hShareWf : SemCtxShareWf sem)
    {id : AllocId} {pty : PolyTyId} {v : LLBCVal} {baseAddr : Address} {sz₀ : Specr.Size} {al₀ : Specr.Align}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hShareable : ShareableApp ctx.κ t') (hmask : unshareMaskApp ctx.κ hShareWf t' v_sh 64 ⊆ ⊤)
    (hz : unshareStepsApp ctx.κ t' v_sh 64 = 0) :
    ⊢ alloc_info (T := T) id .Stack baseAddr sz₀ al₀ -∗
      HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty) (stackPlace id baseAddr) v hole t' p' (.loanShr ℓ snap) -∗
      locOwn (GF := GF) ci.γf (.alloc id) pty v -∗ loanShrAppTok ctx.κ ci.γt 1 ℓ t' v_sh -∗
      ((∃ (v_ret v' : LLBCVal), ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
          locOwn (GF := GF) ci.γf (.alloc id) pty v') -∗ LAstWP ctx ci TermPost F stmts post st) -∗
      LAstWP ctx ci TermPost F stmts post st := by
  iintro #Hinfo #Hhole Hown Htok Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F)
    (P := iprop(∃ (v_ret v' : LLBCVal), ⌜ShareRel v_ret v_sh ∧ setHole v hole v_ret = some v'⌝ ∗
      locOwn (GF := GF) ci.γf (.alloc id) pty v'))) $$ [Hown Htok]
  · iapply (reorg_endSharedLoan ctx.κ hShareWf ci.γt ci.γf hShareable hmask hz) $$ Hinfo Hhole Hown Htok
  · iexact Hcont

/-- Run `reorg_activateReserved` directly inside `LAstWP`. -/
theorem last_reorg_activateReserved {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} (hShareWf : SemCtxShareWf sem)
    {id₁ id₂ : AllocId} {pty₁ pty₂ : PolyTyId} {v₁ v₁' v₂ : LLBCVal} {ba₁ ba₂ : Address}
    {sz₁ sz₂ : Specr.Size} {al₁ al₂ : Specr.Align} {h₁ h₂ : ValHole} {t₁ : TyApp} {p₁ p₂ : MrPlace}
    {id_ref : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {inner : PolyTyId} {ℓ : Loan} {snap v_sh : LLBCVal}
    (hgp : getPolyTy? pc.bundle id_ref = .ok (.Ref .Mutable inner))
    (hShareable : ShareableApp ctx.κ (.poly inner tyApps cArgs trArgs))
    (hmask : unshareMaskApp ctx.κ hShareWf (.poly inner tyApps cArgs trArgs) v_sh 64 ⊆ ⊤)
    (hz : unshareStepsApp ctx.κ (.poly inner tyApps cArgs trArgs) v_sh 64 = 0) :
    ⊢ alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ -∗ alloc_info (T := T) id₂ .Stack ba₂ sz₂ al₂ -∗
      HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty₁) (stackPlace id₁ ba₁) v₁ h₁ t₁ p₁ (.loanShr ℓ snap) -∗
      HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty₂) (stackPlace id₂ ba₂) v₂ h₂ (.poly id_ref tyApps cArgs trArgs) p₂ (.borrowRes ℓ) -∗
      ⌜setHole v₁ h₁ (.loanMut ℓ) = some v₁'⌝ -∗
      locOwn (GF := GF) ci.γf (.alloc id₁) pty₁ v₁ -∗ locOwn (GF := GF) ci.γf (.alloc id₂) pty₂ v₂ -∗
      loanShrAppTok ctx.κ ci.γt 1 ℓ (.poly inner tyApps cArgs trArgs) v_sh -∗
      ((∃ (v_ret v₂' : LLBCVal), ⌜ShareRel v_ret v_sh ∧ setHole v₂ h₂ (.borrowMut ℓ v_ret) = some v₂'⌝ ∗
          locOwn (GF := GF) ci.γf (.alloc id₁) pty₁ v₁' ∗ locOwn (GF := GF) ci.γf (.alloc id₂) pty₂ v₂') -∗
        LAstWP ctx ci TermPost F stmts post st) -∗ LAstWP ctx ci TermPost F stmts post st := by
  iintro #Hi1 #Hi2 #Hh1 #Hh2 %hs1 Hown1 Hown2 Htok Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F)
    (P := iprop(∃ (v_ret v₂' : LLBCVal), ⌜ShareRel v_ret v_sh ∧ setHole v₂ h₂ (.borrowMut ℓ v_ret) = some v₂'⌝ ∗
      locOwn (GF := GF) ci.γf (.alloc id₁) pty₁ v₁' ∗ locOwn (GF := GF) ci.γf (.alloc id₂) pty₂ v₂'))) $$ [Hown1 Hown2 Htok]
  · iapply (reorg_activateReserved ctx.κ hShareWf ci.γt ci.γf hgp hShareable hmask hz) $$ Hi1 Hi2 Hh1 Hh2 %hs1 Hown1 Hown2 Htok
  · iexact Hcont

/-- Extract `stackSlotTok` + `live_place_pts` for `.ret` from `locOwn` directly inside `LAstWP`. -/
theorem last_lupd_take_ret_pts {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ret_ptr : ThinPointer (BasicProvenance Unit)) (ty : Ty)
    (sz : Specr.Size) (al : Specr.Align) (pty : PolyTyId) (v : LLBCVal) (ret_val : MrValue) :
    ⊢ localPlace T frame x id ret_ptr.addr ty sz al -∗ locOwn ci.γf (RtLoc.alloc id) pty v -∗
      (∀ rty, ⌜ctx.κ.resolvePoly? pty = .ok rty⌝ -∗
        ownValPlace ctx.κ ci.γt (stackPlace id ret_ptr.addr) pty v ==∗
          live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (DFrac.own 1) ret_val ty) -∗
      ((stackSlotTok T id .Stack ret_ptr.addr sz al ∗
          live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (DFrac.own 1) ret_val ty) -∗
        LAstWP ctx ci TermPost F stmts post st) -∗ LAstWP ctx ci TermPost F stmts post st := by
  iintro Hlp Hown Hext Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F)
    (P := iprop(stackSlotTok T id .Stack ret_ptr.addr sz al ∗
      live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (DFrac.own 1) ret_val ty))) $$ [Hlp Hown Hext]
  · iapply (lupd_loc_take_ret_pts ctx.κ ci.γt ci.γf frame x id ret_ptr ty sz al pty v ret_val) $$ Hlp Hown Hext
  · iexact Hcont

/-- Convert a live `locOwn` stack slot into `live_local_slot_res` directly inside `LAstWP`. -/
theorem last_lupd_to_local_slot_res {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit)) (ty : Ty)
    (sz : Specr.Size) (al : Specr.Align) (pty : PolyTyId) (v : LLBCVal)
    (hprov : ptr.provenance = some (id, ())) (hlay : Ty.layout? T ty = some (LayoutStrategy.Sized sz al)) :
    ⊢ localPlace T frame x id ptr.addr ty sz al -∗ locOwn ci.γf (RtLoc.alloc id) pty v -∗
      (∀ rty, ⌜ctx.κ.resolvePoly? pty = .ok rty ∧ Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)⌝ -∗
        ownValPlace ctx.κ ci.γt (stackPlace id ptr.addr) pty v ==∗
          live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (DFrac.own 1) ty) -∗
      (live_local_slot_res T pc.env frame.func ({ raw := mkName x }, ptr) -∗
        LAstWP ctx ci TermPost F stmts post st) -∗ LAstWP ctx ci TermPost F stmts post st := by
  iintro Hlp Hown Hext Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F)
    (P := live_local_slot_res T pc.env frame.func ({ raw := mkName x }, ptr))) $$ [Hlp Hown Hext]
  · iapply (lupd_loc_to_local_slot_res ctx.κ ci.γt ci.γf frame x id ptr ty sz al pty v hprov hlay) $$ Hlp Hown Hext
  · iexact Hcont

/-- Convert a `.bot` `locOwn` stack slot into `live_local_slot_res` directly inside `LAstWP`. -/
theorem last_lupd_bot_to_local_slot_res {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {stmts : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {st : AstState T ctx ci stmts} (frame : StackFrame (BasicMem T))
    (x : Nat) (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit)) (rty : ResolvedTy)
    (sz : Specr.Size) (al : Specr.Align) (pty : PolyTyId)
    (hprov : ptr.provenance = some (id, ())) (hres : ctx.κ.resolvePoly? pty = .ok rty)
    (hlay : Ty.layout? T rty.ty = some (LayoutStrategy.Sized sz al)) :
    ⊢ localPlace T frame x id ptr.addr rty.ty sz al -∗ locOwn ci.γf (RtLoc.alloc id) pty .bot -∗
      (live_local_slot_res T pc.env frame.func ({ raw := mkName x }, ptr) -∗
        LAstWP ctx ci TermPost F stmts post st) -∗ LAstWP ctx ci TermPost F stmts post st := by
  iintro Hlp Hown Hcont
  iapply (last_lupd (ctx := ctx) (ci := ci) (F := F)
    (P := live_local_slot_res T pc.env frame.func ({ raw := mkName x }, ptr))) $$ [Hlp Hown]
  · iapply (lupd_loc_bot_to_local_slot_res ctx.κ ci.γt ci.γf frame x id ptr rty sz al pty hprov hres hlay) $$ Hlp Hown
  · iexact Hcont

end AstStepHelpers

/-- Wrapper around `last_lupd` for running an arbitrary `LUpd1` action inside `LAstWP`. -/
macro "last_lupd_step" : tactic =>
  `(tactic| iapply last_lupd)

/-- Ergonomic borrow reorganization tactics inside `LAstWP`. -/
macro "last_reorg_mut" : tactic =>
  `(tactic| iapply (last_reorg_endMutBorrow ?_) <;> try (first | assumption | ast_side_eq))

macro "last_reorg_shr" : tactic =>
  `(tactic| iapply (last_reorg_endSharedBorrow ?_) <;> try (first | assumption | ast_side_eq))

macro "last_reorg_end_loan" hShareWf:term:max : tactic =>
  `(tactic| iapply (last_reorg_endSharedLoan $hShareWf ?_ ?_ ?_) <;>
      try (first | exact CoPset.subseteq_refl _ | assumption | ast_side_eq))

macro "last_reorg_activate" hShareWf:term:max : tactic =>
  `(tactic| iapply (last_reorg_activateReserved $hShareWf ?_ ?_ ?_ ?_) <;>
      try (first | exact CoPset.subseteq_refl _ | assumption | ast_side_eq))

macro "last_ret_take" : tactic =>
  `(tactic| iapply last_lupd_take_ret_pts)

macro "last_slot_res" : tactic =>
  `(tactic| iapply (last_lupd_to_local_slot_res _ _ _ _ _ _ _ _ _ ?_ ?_) <;>
      try (first | assumption | ast_side_eq))

macro "last_slot_bot_res" : tactic =>
  `(tactic| iapply (last_lupd_bot_to_local_slot_res _ _ _ _ _ _ _ _ ?_ ?_ ?_) <;>
      try (first | assumption | ast_side_eq))

/-- Try standard borrow reorganizations (`endMutBorrow`, `endSharedBorrow`, or open `last_lupd`). -/
macro "last_reorg" : tactic =>
  `(tactic| first | last_reorg_mut | last_reorg_shr | last_lupd_step)

/-- Statement-list sequencing tactics (`last_cons` / `last_append`). -/
macro "last_cons_step" : tactic =>
  `(tactic| (iapply last_cons; iintro %st_head %hst_head))

macro "last_append_step" : tactic =>
  `(tactic| (iapply last_append; iintro %st_head %hst_head))

/-- Step a `.Nop` statement cleanly. -/
macro "last_nop_step" : tactic =>
  `(tactic| (iapply last_nop; iintro %st' %hst_eq))

private def localHasNoSafePtrs (mfn : Function) (lid : Nat) : Bool :=
  match mfn.locals.get { raw := mkName lid } with
  | some ty => ty.hasNoSafePtrs
  | none => false

section StorageStepElab
open Lean Elab Tactic Meta

/-- Step a `.StorageLive` statement (`skip`, `fresh`, `reuse`, or `reuse_live`). -/
macro "last_storage_live_fresh" : tactic =>
  `(tactic| iapply (last_storageLive_fresh' ?_ ?_ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | ast_side_eq | ast_wf_side | assumption))

macro "last_storage_live_reuse" : tactic =>
  `(tactic| iapply (last_storageLive_reuse' ?_ ?_ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | ast_side_eq | ast_wf_side | assumption))

macro "last_storage_live_reuse_live" : tactic =>
  `(tactic| iapply (last_storageLive_reuse_live' ?_ ?_ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | ast_side_eq | ast_wf_side | assumption))

macro "last_storage_live_raw" : tactic =>
  `(tactic| iapply (last_storageLive_raw_fresh' ?_ ?_ ?_ ?_) <;>
      try (first | ast_side_eq | ast_wf_side | assumption))

elab "last_storage_live" : tactic => withMainContext do
  match ← isStorageArgOrRet? (← getMainTarget) with
  | some true =>
    evalTactic (← `(tactic| (
      iapply (last_storageLive_skip ?_)
      (focus (ast_side_eq; done))
      iintro %st' %hst_eq)))
  | _ =>
    evalTactic (← `(tactic| last_storage_live_fresh))

/-- Step a `.StorageDead` statement (`skip`, `uninit`, `deinit`, `live`, or `raw_*`). -/
macro "last_storage_dead_uninit" : tactic =>
  `(tactic| iapply (last_storageDead_uninit' ?_ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | ast_side_eq | assumption))

macro "last_storage_dead_deinit" : tactic =>
  `(tactic| iapply (last_storageDead_deinit' ?_ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | ast_side_eq | assumption))

macro "last_storage_dead_live" : tactic =>
  `(tactic| iapply (last_storageDead_live' ?_ ?_ ?_ ?_) <;>
      try (first | (apply mem_locals_of_find?; rfl) | ast_side_eq | assumption))

macro "last_storage_dead_raw_uninit" : tactic =>
  `(tactic| iapply (last_storageDead_raw_uninit' ?_ ?_ ?_ ?_) <;>
      try (first | ast_side_eq | ast_wf_side | assumption))

macro "last_storage_dead_raw_live" : tactic =>
  `(tactic| iapply (last_storageDead_raw_live' ?_ ?_ ?_ ?_) <;>
      try (first | ast_side_eq | ast_wf_side | assumption))

elab "last_storage_dead" : tactic => withMainContext do
  match ← isStorageArgOrRet? (← getMainTarget) with
  | some true =>
    evalTactic (← `(tactic| (
      iapply (last_storageDead_skip ?_)
      (focus (ast_side_eq; done))
      iintro %st' %hst_eq)))
  | _ =>
    evalTactic (← `(tactic| last_storage_dead_uninit))

end StorageStepElab

/-- Step a `.PlaceMention` statement. -/
macro "last_place_mention" : tactic =>
  `(tactic| iapply last_placeMention')

/-- Step a `.SetDiscriminant` statement. -/
macro "last_set_discriminant" : tactic =>
  `(tactic| iapply last_setDiscriminant')

/-- Discharge `hnot_box` side condition for non-Box `.Assign`. -/
macro "ast_not_box_side" : tactic =>
  `(tactic| (
    ast_not_iris_goal
    constructor
    · (intro _ h; cases h)
    · (first | (left; ast_side_eq; done) | (right; intro _ _ _ h; cases h))))

/-- Step a `.Assign` statement with explicit general (`hasNoSafePtrs`-unrestricted) or Box ADT rules. -/
macro "last_assign_gen_uninit" : tactic =>
  `(tactic| iapply (last_assign_uninit' ?_) <;> try (first | (ast_not_iris_goal; assumption) | ast_not_box_side))

macro "last_assign_gen_live" : tactic =>
  `(tactic| iapply (last_assign_live' ?_) <;> try (first | (ast_not_iris_goal; assumption) | ast_not_box_side))

macro "last_assign_box_adt" : tactic =>
  `(tactic| (
    iapply (Iris.BI.later_intro.trans (last_assign_boxAdt ?_ _ (.refl _)))
    focus (first | ast_side_eq | assumption)))

section AssignElab
open Lean Elab Tactic Meta

private def evalBoolSafe (e : Expr) : MetaM Bool := do
  try
    evalExprSafe Bool (mkConst ``Bool) e
  catch _ =>
    return false

/-- Inspect the head `.Assign dest rval` of an `LAstWP` goal and return `(isBoxDerefTransmute, isBoxAdt, dstNoSafePtrs)`. -/
private def classifyAssign? (goalType : Expr) : MetaM (Option (Bool × Bool × Bool)) := do
  let t ← whnfR (← instantiateMVars goalType)
  let concl :=
    if t.isAppOf ``_root_.Iris.ProofMode.Entails' || t.isAppOf ``_root_.Iris.BI.BIBase.Entails then
      t.getAppArgs.back!
    else t
  let concl ← whnfR concl
  if concl.isAppOf ``LLBC.LAstWP && concl.getAppNumArgs ≥ 7 then
    let args := concl.getAppArgs
    let ctx := args[args.size - 7]!
    let stmts ← Meta.whnf (args[args.size - 3]!)
    if stmts.isAppOfArity ``List.cons 3 then
      let head ← whnfR (stmts.getAppArgs[1]!)
      if head.isAppOfArity ``MiniRust.LLBC.Statement.Assign 2 then
        let dest := head.getAppArgs[0]!
        let rval ← whnfR (head.getAppArgs[1]!)
        let isBoxDeref ← do
          if rval.isAppOfArity ``MiniRust.LLBC.Rvalue.UnaryOp 2 then
            let uop ← whnfR (rval.getAppArgs[0]!)
            if uop.isAppOfArity ``MiniRust.LLBC.UnOp.Cast 1 then
              let ckind ← whnfR (uop.getAppArgs[0]!)
              if ckind.isAppOfArity ``MiniRust.LLBC.CastKind.Other 1 then
                let s ← whnfR (ckind.getAppArgs[0]!)
                pure (s == mkStrLit "BoxDerefTransmute")
              else pure false
            else pure false
          else pure false
        let krate ← reduceCertInputs (← Meta.mkAppM ``LLBC.AstFunCtx.krate #[ctx])
        let destReduced ← reduceCertInputs dest
        let tyExpr ← Meta.mkAppM ``MiniRust.LLBC.Place.ty #[destReduced]
        let isBoxAdt ← do
          if rval.isAppOfArity ``MiniRust.LLBC.Rvalue.Aggregate 2 then
            let ak ← whnfR (rval.getAppArgs[0]!)
            let ops ← Meta.whnf (rval.getAppArgs[1]!)
            if ak.isAppOfArity ``MiniRust.LLBC.AggregateKind.Adt 3 && ops.isAppOfArity ``List.cons 3 then
              let f1 ← whnfR (ak.getAppArgs[1]!)
              let f2 ← whnfR (ak.getAppArgs[2]!)
              if f1.isAppOf ``Option.none && f2.isAppOf ``Option.none then
                evalBoolSafe (mkApp2 (mkConst ``LLBC.isLoweredBoxTy) krate tyExpr)
              else pure false
            else pure false
          else pure false
        let noRetag ← evalBoolSafe (mkApp3 (mkConst ``LLBC.tyDefinitelyNoRetag) krate tyExpr (mkNatLit 12))
        let dstNoSafe ←
          if noRetag then pure true
          else
            let kind ← whnfR (← Meta.mkAppM ``MiniRust.LLBC.Place.kind #[destReduced])
            if kind.isAppOfArity ``MiniRust.LLBC.PlaceKind.Local 1 then
              let lidExpr := kind.getAppArgs[0]!
              let mfn ← reduceCertInputs (← Meta.mkAppM ``LLBC.AstFunCtx.mfn #[ctx])
              evalBoolSafe (mkApp2 (mkConst ``LLBC.localHasNoSafePtrs) mfn lidExpr)
            else pure false
        return some (isBoxDeref, isBoxAdt, dstNoSafe)
  return none

/-- Step an uninitialized `.Assign` statement, choosing `noSafePtrs` only when `MetaM` confirms
    the destination type has no safe pointers (otherwise falling back to `last_assign_gen_uninit`). -/
elab "last_assign_uninit" : tactic => withMainContext do
  match ← classifyAssign? (← getMainTarget) with
  | some (_, _, true) =>
    evalTactic (← `(tactic| iapply (last_assign_noSafePtrs_uninit' ?_) <;> try (first | (ast_not_iris_goal; assumption) | ast_not_box_side)))
  | _ =>
    evalTactic (← `(tactic| last_assign_gen_uninit))

/-- Step an initialized `.Assign` statement, choosing `noSafePtrs` only when `MetaM` confirms
    the destination type has no safe pointers (otherwise falling back to `last_assign_gen_live`). -/
elab "last_assign_live" : tactic => withMainContext do
  match ← classifyAssign? (← getMainTarget) with
  | some (_, _, true) =>
    evalTactic (← `(tactic| iapply (last_assign_noSafePtrs_live' ?_) <;> try (first | (ast_not_iris_goal; assumption) | ast_not_box_side)))
  | _ =>
    evalTactic (← `(tactic| last_assign_gen_live))

/-- Step any `.Assign` statement (`BoxDerefTransmute`, `Box` ADT aggregate, or `last_assign_uninit`). -/
elab "last_assign" : tactic => withMainContext do
  match ← classifyAssign? (← getMainTarget) with
  | some (true, _, _) =>
    evalTactic (← `(tactic| iapply last_assign_boxDerefTransmute'))
  | some (_, true, _) =>
    evalTactic (← `(tactic| first | last_assign_box_adt | last_assign_uninit))
  | _ =>
    evalTactic (← `(tactic| last_assign_uninit))

end AssignElab

/-! ## Section 4: Control Flow, Calls, Drops & Statement Dispatcher (`last_step`, `last_steps`, `last_if`, `last_match`, `last_loop`, `last_call`, `last_drop`) -/

section AstControlHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- `▷`-free corollary of `last_assert`. -/
theorem last_assert' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assert data onUnwind :: rest)} :
    (∀ mCond mmCond,
      ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.cond mCond ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmCond
        (fun v ty => iprop(∃ b,
          ⌜v = Value.Bool b ∧ ty = Ty.Bool ∧ b = data.expected⌝ ∗
          ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assert data onUnwind :: rest) post st :=
  Iris.BI.later_intro.trans (last_assert _ (.refl _))

/-- `▷`-free corollary of `last_assert_may_abort`. -/
theorem last_assert_may_abort' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assert data onUnwind :: rest)}
    {fr : StackFrame (BasicMem T)} (hfr : List.getLast? st.th.stack = some fr)
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    (hret : fr.locals.get { raw := mkName 0 } = some ret_ptr) :
    (∀ mCond mmCond,
      ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.cond mCond ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmCond
        (fun v ty => iprop(∃ b,
          ⌜v = Value.Bool b ∧ ty = Ty.Bool⌝ ∗
          if b = data.expected then
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'
          else if data.onFailureIsUb = true then False else ▷ TermPost TerminationInfo.Abort))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assert data onUnwind :: rest) post st :=
  Iris.BI.later_intro.trans (last_assert_may_abort hfr hret _ (.refl _))

/-- `▷`-free corollary of `last_switch_bool`. -/
theorem last_switch_bool' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {data : MiniRust.LLBC.SwitchData}
    {branches : List MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    (hbool : operandTy data.scrutinee = MiniRust.LLBC.Ty.Scalar MiniRust.LLBC.ScalarTy.Bool)
    (Q_join : Thread (BasicMem T) → IProp GF) :
    (∀ mOp mmOp, ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mOp ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp⌝ -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmOp
        (fun v ty => iprop(∃ b br, ⌜v = Value.Bool b ∧ ty = Ty.Bool ∧
            branches[astSwitchTarget ctx.krate data (if b = true then 1 else 0)]? = some br⌝ ∗
          (∀ st_br, ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
            LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
          ∀ th_br st_rest, ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
            Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st :=
  Iris.BI.later_intro.trans (last_switch_bool hbool Q_join _ (.refl _))

/-- `▷`-free corollary of `last_switch_bool_const`. -/
theorem last_switch_bool_const' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {data : MiniRust.LLBC.SwitchData}
    {branches : List MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    (hbool : operandTy data.scrutinee = MiniRust.LLBC.Ty.Scalar MiniRust.LLBC.ScalarTy.Bool) (Q_join : IProp GF) :
    (∀ mOp mmOp, ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mOp ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp⌝ -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmOp
        (fun v ty => iprop(∃ b br, ⌜v = Value.Bool b ∧ ty = Ty.Bool ∧
            branches[astSwitchTarget ctx.krate data (if b = true then 1 else 0)]? = some br⌝ ∗
          (∀ st_br, ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
            LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch (fun _ => Q_join) post) st_br) ∗
          ∀ st_rest, Q_join -∗ LAstWP ctx ci TermPost F rest post st_rest))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st :=
  Iris.BI.later_intro.trans (last_switch_bool_const hbool Q_join _ (.refl _))

/-- `▷`-free corollary of `last_switch_int`. -/
theorem last_switch_int' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {data : MiniRust.LLBC.SwitchData}
    {branches : List MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)} {it : MiniRust.LLBC.IntegerTy}
    (hint : unwrapPatternTy (operandTy data.scrutinee) = MiniRust.LLBC.Ty.Scalar (MiniRust.LLBC.ScalarTy.Integer it))
    (Q_join : Thread (BasicMem T) → IProp GF) :
    (∀ mOp mmOp, ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mOp ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp⌝ -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmOp
        (fun v _ => iprop(∃ iv br, ⌜v = Value.Int iv ∧ branches[astSwitchTarget ctx.krate data iv]? = some br⌝ ∗
          (∀ st_br, ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
            LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
          ∀ th_br st_rest, ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
            Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st :=
  Iris.BI.later_intro.trans (last_switch_int hint Q_join _ (.refl _))

/-- `▷`-free corollary of `last_switch_enum_val`. -/
theorem last_switch_enum_val' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {data : MiniRust.LLBC.SwitchData}
    {branches : List MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)} {p : MiniRust.LLBC.Place} {isMove : Bool}
    (hscrut : data.scrutinee = if isMove = true then .Move p else .Copy p)
    (henum : isEnumPlaceTy ctx.krate p.ty = true)
    (hresEnum : ∀ ptId mPt, TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = Ty.Enum variants dt d sz al)
    (Q_join : Thread (BasicMem T) → IProp GF) :
    (∀ mPlace mmPlace, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mPlace ∧
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace⌝ -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th (ValueExpr.GetDiscriminant mmPlace)
        (fun val _ => iprop(∃ iv br, ⌜val = Value.Int iv ∧ branches[astSwitchTarget ctx.krate data iv]? = some br⌝ ∗
          (∀ st_br, ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
            LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
          ∀ th_br st_rest, ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
            Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st :=
  Iris.BI.later_intro.trans (last_switch_enum_val hscrut henum hresEnum Q_join _ (.refl _))

/-- `▷`-free corollary of `last_loop`. -/
theorem last_loop' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {body : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Loop body :: rest)}
    (hreach : stmtsReachableBreakDepth 0 body.statements = true) (Inv : IProp GF) (Q_after : Thread (BasicMem T) → IProp GF) :
    (Inv ∗ (□ ∀ st_body cont, ⌜Thread.SameRuntime st.th st_body.th⌝ -∗ Inv -∗
          (▷ ∀ th_end, ⌜Thread.SameRuntime st_body.th th_end⌝ -∗ Inv -∗ cont th_end) -∗
          LAstWP ctx ci TermPost F body.statements (astLoopPost ci post cont Q_after) st_body) ∗
      ∀ th_brk st_rest, ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗ Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: rest) post st :=
  Iris.BI.later_intro.trans (last_loop hreach Inv Q_after _ (.refl _))

/-- `▷`-free corollary of `last_loop_loeb`. -/
theorem last_loop_loeb' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {body : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Loop body :: rest)}
    (hreach : stmtsReachableBreakDepth 0 body.statements = true) (Inv Q_after : Thread (BasicMem T) → IProp GF) :
    ((∀ th0, ⌜Thread.SameRuntime st.th th0 ∧ AstThreadAtEntry ctx ci th0⌝ -∗ Inv th0) ∗
      (□ ∀ st_body cont, ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗ Inv st_body.th -∗
          (▷ ∀ th_end, (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗ Inv th_next) -∗ cont th_end) -∗
          LAstWP ctx ci TermPost F body.statements (astLoopPost ci post cont Q_after) st_body) ∗
      ∀ th_brk st_rest, ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗ Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: rest) post st :=
  Iris.BI.later_intro.trans (last_loop_loeb hreach Inv Q_after _ (.refl _))

/-- `▷`-free corollary of `last_loop_div`. -/
theorem last_loop_div' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {body : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Loop body :: deadRest)} (Inv : IProp GF) :
    (Inv ∗ □ ∀ st_body cont, ⌜Thread.SameRuntime st.th st_body.th⌝ -∗ Inv -∗
          (▷ ∀ th_end, ⌜Thread.SameRuntime st_body.th th_end⌝ -∗ Inv -∗ cont th_end) -∗
          LAstWP ctx ci TermPost F body.statements (astLoopPost ci post cont (fun _ => iprop(False))) st_body) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: deadRest) post st :=
  Iris.BI.later_intro.trans (last_loop_div Inv _ (.refl _))

/-- `▷`-free corollary of `last_loop_div_loeb`. -/
theorem last_loop_div_loeb' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {body : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF} {st : AstState T ctx ci (.Loop body :: deadRest)}
    (Inv : Thread (BasicMem T) → IProp GF) :
    ((∀ th0, ⌜Thread.SameRuntime st.th th0 ∧ AstThreadAtEntry ctx ci th0⌝ -∗ Inv th0) ∗
      □ ∀ st_body cont, ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗ Inv st_body.th -∗
          (▷ ∀ th_end, (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗ Inv th_next) -∗ cont th_end) -∗
          LAstWP ctx ci TermPost F body.statements (astLoopPost ci post cont (fun _ => iprop(False))) st_body) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: deadRest) post st :=
  Iris.BI.later_intro.trans (last_loop_div_loeb Inv _ (.refl _))

/-- `▷`-free corollary of `last_switch_enum`. -/
theorem last_switch_enum' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {data : MiniRust.LLBC.SwitchData}
    {branches : List MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)} {p : MiniRust.LLBC.Place} {isMove : Bool}
    (hscrut : data.scrutinee = if isMove = true then .Move p else .Copy p)
    (henum : isEnumPlaceTy ctx.krate p.ty = true)
    (hmEnum : ∀ ptId mPt, TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = Ty.Enum variants dt d sz al)
    (Q_join : Thread (BasicMem T) → IProp GF) :
    (∀ mPlace mmPlace, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mPlace ∧
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
        (fun pl ty => iprop(∃ variants discr_ty disc size align dq d vdata br,
          ⌜ty = .Enum variants discr_ty disc size align ∧ ty.Wf T pc.env.prog ∧
            Specr.SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
            Specr.SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            Specr.SpecInt.inBounds (pl.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            branches[astSwitchTarget ctx.krate data d]? = some br⌝ ∗
          live_place_pts T pc.env pl dq (.Variant d vdata) ty ∗ live_place_inbounds T pl size ∗
          (live_place_pts T pc.env pl dq (.Variant d vdata) ty -∗
            (∀ st_br : AstState T ctx ci br.statements,
              ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
              LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
            (∀ th_br (st_rest : AstState T ctx ci rest),
              ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
              Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest))))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st :=
  Iris.BI.later_intro.trans (last_switch_enum hscrut henum hmEnum Q_join _ (.refl _))

/-- `▷`-free corollary of `last_drop_precise_noop`. -/
theorem last_drop_precise_noop' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Precise onUnwind :: rest)}
    (hnoop : ∀ callee rc,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok rc →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee rc = .ok false) :
    (∀ mPlace callee mmPlace,
      ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr callee ∧
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
        (fun _ _ => iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Precise onUnwind :: rest) post st :=
  Iris.BI.later_intro.trans (last_drop_precise_noop hnoop _ (.refl _))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private def matchingPolyTys (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (ty : MiniRust.LLBC.Ty) : List PolyTyId :=
  (List.range bundle.polyTypes.size).filter (checkTyLowers krate ptrSize bundle ty)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private def matchingTraitRefs (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (tr : MiniRust.LLBC.TraitRef) : List TraitRefId :=
  (List.range bundle.traitRefs.size).filter (checkTraitRefLowers krate ptrSize bundle tr)

private def listProduct {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProduct xss).map (x :: ·)

private def allLoweredCallees? (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    (fp : MiniRust.LLBC.FnPtr) : Option (List PolyCallee) :=
  if !fp.generics.constGenerics.isEmpty then none
  else
    let tLists := listProduct (fp.generics.types.map (matchingPolyTys krate ptrSize bundle))
    let trLists := listProduct (fp.generics.traitRefs.map (matchingTraitRefs krate ptrSize bundle))
    match fp.kind with
    | .Fun fid =>
      some (tLists.flatMap fun tArgs => trLists.map fun trArgs =>
        .Fun { funId := fid, typeArgs := tArgs, constArgs := [], traitRefs := trArgs })
    | .Trait tr mid =>
      let trCands := matchingTraitRefs krate ptrSize bundle tr
      let selfCands : List (Option PolyTyId) :=
        match tr.traitGenerics.types[0]? with
        | some st => (matchingPolyTys krate ptrSize bundle st).map some
        | none => [none]
      some (trCands.flatMap fun trId => tLists.flatMap fun tArgs =>
        trLists.flatMap fun trArgs => selfCands.map fun selfTy? =>
          .Trait trId mid tArgs [] trArgs selfTy?)
    | .Builtin _ => some []

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem mem_matchingPolyTys (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    {ty : MiniRust.LLBC.Ty} {pt : PolyTyId}
    (h : checkTyLowers krate ptrSize bundle ty pt = true) :
    pt ∈ matchingPolyTys krate ptrSize bundle ty := by
  simp only [matchingPolyTys, List.mem_filter, List.mem_range]
  refine ⟨?_, h⟩
  cases Nat.lt_or_ge pt bundle.polyTypes.size with
  | inl hlt => exact hlt
  | inr hle =>
    have hnone : bundle.polyTypes[pt]? = none := Array.getElem?_eq_none hle
    dsimp only [checkTyLowers] at h
    rw [checkTyLowersAux.eq_def] at h
    simp [hnone] at h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem mem_matchingTraitRefs (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    {tr : MiniRust.LLBC.TraitRef} {tid : TraitRefId}
    (h : checkTraitRefLowers krate ptrSize bundle tr tid = true) :
    tid ∈ matchingTraitRefs krate ptrSize bundle tr := by
  simp only [matchingTraitRefs, List.mem_filter, List.mem_range]
  refine ⟨?_, h⟩
  cases Nat.lt_or_ge tid bundle.traitRefs.size with
  | inl hlt => exact hlt
  | inr hle =>
    have hnone : bundle.traitRefs[tid]? = none := Array.getElem?_eq_none hle
    dsimp only [checkTraitRefLowers] at h
    rw [checkTraitRefLowersAux.eq_def] at h
    simp [hnone] at h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem checkTyListLowersAux_mem (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    {tys : List MiniRust.LLBC.Ty} {pts : List PolyTyId}
    (h : checkTyListLowersAux krate ptrSize bundle tys pts 64 = true) :
    pts ∈ listProduct (tys.map (matchingPolyTys krate ptrSize bundle)) := by
  induction tys generalizing pts with
  | nil =>
    cases pts with
    | nil => simp [listProduct]
    | cons => change false = true at h; cases h
  | cons t ts ih =>
    cases pts with
    | nil => change false = true at h; cases h
    | cons p ps =>
      change (checkTyLowersAux krate ptrSize bundle t p 64 &&
        checkTyListLowersAux krate ptrSize bundle ts ps 64) = true at h
      simp only [Bool.and_eq_true] at h
      simp only [List.map_cons, listProduct, List.mem_flatMap, List.mem_map]
      exact ⟨p, mem_matchingPolyTys krate ptrSize bundle h.1, ps, ih h.2, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem checkTraitRefListLowersAux_mem (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    {trs : List MiniRust.LLBC.TraitRef} {tids : List TraitRefId}
    (h : checkTraitRefListLowersAux krate ptrSize bundle trs tids 64 = true) :
    tids ∈ listProduct (trs.map (matchingTraitRefs krate ptrSize bundle)) := by
  induction trs generalizing tids with
  | nil =>
    cases tids with
    | nil => simp [listProduct]
    | cons => change false = true at h; cases h
  | cons t ts ih =>
    cases tids with
    | nil => change false = true at h; cases h
    | cons p ps =>
      change (checkTraitRefLowersAux krate ptrSize bundle t p 64 &&
        checkTraitRefListLowersAux krate ptrSize bundle ts ps 64) = true at h
      simp only [Bool.and_eq_true] at h
      simp only [List.map_cons, listProduct, List.mem_flatMap, List.mem_map]
      exact ⟨p, mem_matchingTraitRefs krate ptrSize bundle h.1, ps, ih h.2, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem allLoweredCallees?_mem (krate : MiniRust.LLBC.Crate) (ptrSize : Nat) (bundle : PolyBundle)
    {fp : MiniRust.LLBC.FnPtr} {cands : List PolyCallee} {callee : PolyCallee}
    (hc : allLoweredCallees? krate ptrSize bundle fp = some cands)
    (hfp : FnPtrLowers krate ptrSize bundle fp callee) :
    callee ∈ cands := by
  unfold allLoweredCallees? at hc
  split at hc
  · cases hc
  · rename_i hne
    have hcg : fp.generics.constGenerics = [] := by
      cases h : fp.generics.constGenerics with
      | nil => rfl
      | cons => simp [h] at hne
    unfold FnPtrLowers checkFnPtrLowers at hfp
    cases hkind : fp.kind with
    | Fun fid =>
      rw [hkind] at hc hfp
      cases callee with
      | Fun fr =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hfp
        rcases hfp with ⟨⟨⟨hfid, hta⟩, hca⟩, htra⟩
        rw [hcg] at hca
        have hca_nil : fr.constArgs = [] := by
          cases hca_c : fr.constArgs with
          | nil => rfl
          | cons => rw [hca_c] at hca; change false = true at hca; cases hca
        rcases fr with ⟨fid', ta, ca, tra⟩
        dsimp only at hfid hta hca_nil htra
        subst hfid hca_nil
        injection hc with hc_eq
        subst hc_eq
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨ta, checkTyListLowersAux_mem krate ptrSize bundle hta,
          tra, checkTraitRefListLowersAux_mem krate ptrSize bundle htra, rfl⟩
      | _ => simp at hfp
    | Trait tr mid =>
      rw [hkind] at hc hfp
      cases callee with
      | Trait trId pmid ta ca tra selfTy? =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hfp
        rcases hfp with ⟨⟨⟨⟨⟨hmid, htr⟩, hta⟩, hca⟩, htra⟩, hself⟩
        rw [hcg] at hca
        have hca_nil : ca = [] := by
          cases ca with
          | nil => rfl
          | cons => change false = true at hca; cases hca
        subst hmid hca_nil
        injection hc with hc_eq
        subst hc_eq
        simp only [List.mem_flatMap, List.mem_map]
        refine ⟨trId, mem_matchingTraitRefs krate ptrSize bundle htr,
          ta, checkTyListLowersAux_mem krate ptrSize bundle hta,
          tra, checkTraitRefListLowersAux_mem krate ptrSize bundle htra,
          selfTy?, ?_, rfl⟩
        cases hst : tr.traitGenerics.types[0]? with
        | none =>
          rw [hst] at hself
          cases selfTy? with
          | none => simp
          | some _ => simp at hself
        | some st =>
          rw [hst] at hself
          cases selfTy? with
          | none => simp at hself
          | some pst =>
            simp only [List.mem_map]
            exact ⟨pst, mem_matchingPolyTys krate ptrSize bundle hself, rfl⟩
      | _ => simp at hfp
    | Builtin _ =>
      rw [hkind] at hfp
      cases callee <;> simp at hfp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [InvGS_gen hlc GF] [BasicMemGS T GF] in
/-- Prove `hnoop`/`hneeds` for `.Drop .Precise` rules by checking all lowered `PolyCallee` candidates. -/
theorem dropCalleeNeedsDrop_of_fnPtr {T : Type} [Target T]
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle} {env : MonoEnv}
    {fnPtr : MiniRust.LLBC.FnPtr} {expected : Bool}
    (hcheck : (match allLoweredCallees? krate ptrSize bundle fnPtr with
      | some cands => cands.all (fun callee =>
          match resolveCalleeFull? T bundle env callee with
          | .ok rc =>
            match dropCalleeNeedsDropTotal? T bundle env callee rc with
            | .ok b => b == expected
            | .error _ => false
          | .error _ => true)
      | none => false) = true) :
    ∀ callee rc,
      FnPtrLowers krate ptrSize bundle fnPtr callee →
      resolveCalleeFull? T bundle env callee = .ok rc →
      dropCalleeNeedsDropTotal? T bundle env callee rc = .ok expected := by
  intro callee rc hfp hres
  cases hc : allLoweredCallees? krate ptrSize bundle fnPtr with
  | none => simp [hc] at hcheck
  | some cands =>
    rw [hc] at hcheck
    dsimp only at hcheck
    rw [List.all_eq_true] at hcheck
    have hmem := allLoweredCallees?_mem krate ptrSize bundle hc hfp
    have h1 := hcheck callee hmem
    rw [hres] at h1
    dsimp only at h1
    cases hnd : dropCalleeNeedsDropTotal? T bundle env callee rc with
    | error _ => rw [hnd] at h1; cases h1
    | ok b => rw [hnd] at h1; simp only [beq_iff_eq] at h1; rw [h1]

/-- `▷`-free corollary of `last_drop_conditional`. -/
theorem last_drop_conditional' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {place : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Drop place fnPtr .Conditional onUnwind :: rest)} :
    (∀ mPlace mmPlace, ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle place mPlace ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace⌝ -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
        (fun _ _ => iprop(∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Drop place fnPtr .Conditional onUnwind :: rest) post st :=
  Iris.BI.later_intro.trans (last_drop_conditional _ (.refl _))

/-- Direct premise corollary of `last_break_loop`. -/
theorem last_break_loop' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {deadRest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {cont Q_after : Thread (BasicMem T) → IProp GF} {st : AstState T ctx ci (.Break 0 :: deadRest)} :
    (∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ Q_after th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Break 0 :: deadRest) (astLoopPost ci post cont Q_after) st :=
  last_break_loop _ (.refl _)

/-- Direct premise corollary of `last_continue_loop`. -/
theorem last_continue_loop' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {deadRest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {cont Q_after : Thread (BasicMem T) → IProp GF} {st : AstState T ctx ci (.Continue 0 :: deadRest)} :
    (∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ cont th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Continue 0 :: deadRest) (astLoopPost ci post cont Q_after) st :=
  last_continue_loop _ (.refl _)

/-- Direct premise corollary of `last_continue_loop_later`. -/
theorem last_continue_loop_later' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {deadRest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {cont Q_after : Thread (BasicMem T) → IProp GF} {st : AstState T ctx ci (.Continue 0 :: deadRest)} :
    (▷ ∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ cont th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Continue 0 :: deadRest) (astLoopPost ci post cont Q_after) st :=
  last_continue_loop_later _ (.refl _)

/-- Direct premise corollary of `last_break` inside a `switchBranch` inside `astLoopPost`. -/
theorem last_break_switchBranch' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {deadRest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {Q_join cont Q_after : Thread (BasicMem T) → IProp GF}
    {st : AstState T ctx ci (.Break 0 :: deadRest)} :
    (∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ Q_after th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Break 0 :: deadRest)
        (LAstPost.switchBranch Q_join (astLoopPost ci post cont Q_after)) st := by
  refine last_break (d := 0) _ ?_
  iintro H %th' %⟨hsame, hat⟩; dsimp only [LAstPost.switchBranch, astLoopPost]
  isplitr; · ipureintro; exact hat
  iapply H; ipureintro; exact hsame

/-- Direct premise corollary of `last_continue_later` inside a `switchBranch` inside `astLoopPost`. -/
theorem last_continue_switchBranch_later' {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} {deadRest : List MiniRust.LLBC.Statement}
    {post : LAstPost T GF} {Q_join cont Q_after : Thread (BasicMem T) → IProp GF}
    {st : AstState T ctx ci (.Continue 0 :: deadRest)} :
    (▷ ∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ cont th') ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Continue 0 :: deadRest)
        (LAstPost.switchBranch Q_join (astLoopPost ci post cont Q_after)) st := by
  refine last_continue_later (d := 0) _ ?_
  iintro H; inext; iintro %th' %⟨hsame, hat⟩; dsimp only [LAstPost.switchBranch, astLoopPost]
  isplitr; · ipureintro; exact hat
  iapply H; ipureintro; exact hsame

end AstControlHelpers

/-- Step a boolean `Switch` (`if` / `else`) with a join invariant `Q_join`. -/
macro "last_if " qjoin:term:max : tactic =>
  `(tactic| (
    iapply (last_switch_bool' ?_ $qjoin)
    (focus (ast_side_eq; done))))

/-- Step a boolean `Switch` with a thread-independent join invariant `Q_join : IProp GF`. -/
macro "last_if_const " qjoin:term:max : tactic =>
  `(tactic| (
    iapply (last_switch_bool_const' ?_ $qjoin)
    (focus (ast_side_eq; done))))

/-- Alias for `last_if`. -/
macro "last_switch_bool " qjoin:term:max : tactic => `(tactic| last_if $qjoin)

/-- Step an integer `Switch` with a join invariant `Q_join`. -/
macro "last_switch_int " qjoin:term:max : tactic =>
  `(tactic| (
    iapply (last_switch_int' ?_ $qjoin)
    (focus (ast_side_eq; done))))

/-- Step an enum `Switch` via discriminant `LValWP` (`last_switch_enum_val'`), supporting both `Copy` and `Move`. -/
macro "last_switch_enum_val " qjoin:term:max : tactic =>
  `(tactic| (
    first
      | (iapply (last_switch_enum_val' (isMove := false) ?_ ?_ _ $qjoin);
          (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); rotate_left 1)
      | (iapply (last_switch_enum_val' (isMove := true) ?_ ?_ _ $qjoin);
          (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); rotate_left 1)))

/-- Step an enum `Switch` via place ownership (`last_switch_enum'`), supporting both `Copy` and `Move`. -/
macro "last_switch_enum " qjoin:term:max : tactic =>
  `(tactic| (
    first
      | (iapply (last_switch_enum' (isMove := false) ?_ ?_ _ $qjoin);
          (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); rotate_left 1)
      | (iapply (last_switch_enum' (isMove := true) ?_ ?_ _ $qjoin);
          (focus (ast_side_eq; done)); (focus (ast_side_eq; done)); rotate_left 1)))

/-- Generic `match` tactic dispatching across boolean, integer, enum discriminant, and enum place switches. -/
macro "last_match " qjoin:term:max : tactic =>
  `(tactic| (
    first
      | last_if $qjoin
      | last_switch_int $qjoin
      | last_switch_enum_val $qjoin
      | last_switch_enum $qjoin))

/-- Step a `Loop` with a thread-independent invariant `Inv : IProp GF` and break post `Q_after`. -/
macro "last_loop " inv:term:max qafter:term:max : tactic =>
  `(tactic| (
    iapply (last_loop' ?_ $inv $qafter)
    (focus (ast_side_eq; done))))

/-- Step a `Loop` via Löb / thread-indexed invariant `Inv` and break post `Q_after`. -/
macro "last_loop_loeb " inv:term:max qafter:term:max : tactic =>
  `(tactic| (
    iapply (last_loop_loeb' ?_ $inv $qafter)
    (focus (ast_side_eq; done))))

/-- Step a diverging `Loop` with `Inv : IProp GF` or thread-indexed `Inv`. -/
macro "last_loop_div " inv:term:max : tactic =>
  `(tactic| iapply (last_loop_div' $inv))

macro "last_loop_div_loeb " inv:term:max : tactic =>
  `(tactic| iapply (last_loop_div_loeb' $inv))

macro "last_loop_empty_div" : tactic =>
  `(tactic| iapply last_loop_empty_div)

/-- Step an `Assert` statement. -/
macro "last_assert" : tactic =>
  `(tactic| iapply last_assert')

macro "last_assert_may_abort" : tactic =>
  `(tactic| iapply (last_assert_may_abort' ?_ ?_) <;> try (first | assumption | ast_side_eq))

/-- Helper discharging packed/unpacked, `call.func = .Regular`, and `.Fun` `RegularDirectCall`. -/
macro "ast_call_finish" : tactic =>
  `(tactic| (
    (focus (ast_side_eq; done)); (focus (ast_side_eq; done))
    (first | ((focus (exact regularDirectCall_of_funId _)); rotate_left 1) | rotate_left 2)))

/-- Explicit direct `Call` tactics (`uninit` vs `live` destination, `lfn_spec` vs `live_fn_spec`, packed vs unpacked). -/
macro "last_call_uninit " spec:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_lfn_uninit ?_ _ ?_ ?_ ?_ $spec _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_live_dest " spec:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_lfn_live ?_ _ ?_ ?_ ?_ $spec _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_live_uninit " pre:term:max post:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_live_uninit ?_ _ ?_ ?_ ?_ $pre $post _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_live_live_dest " pre:term:max post:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_live_live ?_ _ ?_ ?_ ?_ $pre $post _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_packed_uninit " spec:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_lfn_packed_uninit ?_ _ ?_ ?_ ?_ $spec _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_packed_live " spec:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_lfn_packed_live ?_ _ ?_ ?_ ?_ $spec _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_live_packed_uninit " pre:term:max post:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_live_packed_uninit ?_ _ ?_ ?_ ?_ $pre $post _ (BIBase.Entails.refl _))); ast_call_finish))

macro "last_call_live_packed_live " pre:term:max post:term:max : tactic =>
  `(tactic| (iapply (Iris.BI.later_intro.trans (last_call_live_packed_live ?_ _ ?_ ?_ ?_ $pre $post _ (BIBase.Entails.refl _))); ast_call_finish))

/-- Step a direct `Call` using `lfn_spec` (auto-dispatching unpacked vs packed uninitialized destination). -/
macro "last_call " spec:term:max : tactic =>
  `(tactic| first | last_call_uninit $spec | last_call_packed_uninit $spec)

/-- Step a direct `Call` using `live_fn_spec` (auto-dispatching unpacked vs packed uninitialized destination). -/
macro "last_call_live " pre:term:max post:term:max : tactic =>
  `(tactic| first | last_call_live_uninit $pre $post | last_call_live_packed_uninit $pre $post)

/-- Step a `Drop` statement (`Conditional`, `.Precise` noop, `.Precise` `drop_in_place` call, or unified). -/
macro "last_drop" : tactic =>
  `(tactic| iapply last_drop_conditional')

macro "last_drop_noop" : tactic =>
  `(tactic| (
    iapply (last_drop_precise_noop' ?_)
    (first
      | (focus (apply dropCalleeNeedsDrop_of_fnPtr; (first | (cbv; done) | decide); done))
      | rotate_left 1)))

macro "last_drop_call " spec:term:max : tactic =>
  `(tactic| (
    iapply (Iris.BI.later_intro.trans
      (last_drop_precise_call ?_ ?_ $spec _ (BIBase.Entails.refl _)))
    (first
      | (focus (apply dropCalleeNeedsDrop_of_fnPtr; (first | (cbv; done) | decide); done))
      | rotate_left 1)
    rotate_left 1))

macro "last_drop_call_live " pre:term:max post:term:max : tactic =>
  `(tactic| (
    iapply (Iris.BI.later_intro.trans
      (last_drop_precise_call_live ?_ ?_ $pre $post _ (BIBase.Entails.refl _)))
    (first
      | (focus (apply dropCalleeNeedsDrop_of_fnPtr; (first | (cbv; done) | decide); done))
      | rotate_left 1)
    rotate_left 1))

macro "last_drop_precise " spec:term:max : tactic =>
  `(tactic| (
    iapply (Iris.BI.later_intro.trans
      (last_drop_precise ?_ $spec _ (BIBase.Entails.refl _)))
    rotate_left 1))

/-- Close `Break` / `Continue` / `Return` / abort goals cleanly. -/
macro "last_break" : tactic =>
  `(tactic| (
    first
      | iapply last_break_loop'
      | iapply last_break_switchBranch'
      | iapply (last_break _ (.refl _))))

macro "last_continue" : tactic =>
  `(tactic| (
    first
      | iapply last_continue_loop_later'
      | iapply last_continue_switchBranch_later'
      | iapply last_continue_loop'
      | iapply (last_continue _ (.refl _))))

macro "last_return_unit_step" : tactic =>
  `(tactic| (
    iapply (last_return_unit ?_ _ ?_ _ _ _ _ ?_ ?_ ?_ ?_ ?_) <;>
      try (first | exact CoPset.empty_subseteq _ | exact CoPset.subseteq_refl _ | assumption | ast_side_eq)))

macro "last_return_entry_step" : tactic =>
  `(tactic| (
    iapply (last_return_entry _ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_) <;>
      try (first | assumption | ast_side_eq)))

macro "last_return_step" : tactic =>
  `(tactic| (
    iapply (last_return ?_ _ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_) <;>
      try (first | exact CoPset.subseteq_refl _ | assumption | ast_side_eq)))

macro "last_return" : tactic => `(tactic| last_return_step)

macro "last_unreachable" : tactic =>
  `(tactic| iapply last_unreachable)

macro "last_abort" : tactic =>
  `(tactic| (
    first
      | iapply last_unreachable
      | (iapply (last_panic ?_ ?_) <;> try (first | assumption | ast_side_eq))
      | (iapply (last_unwindResume ?_ ?_) <;> try (first | assumption | ast_side_eq))
      | (iapply (last_unwindTerminate ?_ ?_) <;> try (first | assumption | ast_side_eq))))

section LastStepElab

open Lean Elab Tactic Meta

/-- Extract `stmts` from an Iris or Lean goal whose conclusion is `LAstWP ... stmts post st`. -/
private def extractLastWpStmts? (goalType : Expr) : MetaM (Option Expr) := do
  let t ← instantiateMVars goalType
  let t ← whnfR t
  let concl :=
    if t.isAppOf ``_root_.Iris.ProofMode.Entails' || t.isAppOf ``_root_.Iris.BI.BIBase.Entails then
      t.getAppArgs.back!
    else
      t
  let concl ← whnfR concl
  if concl.isAppOf ``LLBC.LAstWP && concl.getAppNumArgs ≥ 3 then
    let args := concl.getAppArgs
    let stmts ← whnfR (args[args.size - 3]!)
    return some stmts
  return none

/-- Single-step AST tactic: inspects the head statement of `LAstWP ... stmts ...` and
    dispatches `last_nil`, `last_nop_step`, `last_storage_live`, `last_storage_dead`,
    `last_place_mention`, `last_set_discriminant`, `last_assign`, `last_assert`,
    `last_drop` (`Conditional`), `last_break`, `last_continue`, `last_return`, or `last_abort`. -/
elab "last_step" : tactic => withMainContext do
  let goalType ← instantiateMVars (← getMainTarget)
  let some stmts ← extractLastWpStmts? goalType
    | throwError "last_step: current goal is not `LAstWP ... stmts ...`"
  let stmts ←
    if stmts.isAppOfArity ``List.nil 1 || stmts.isAppOfArity ``List.cons 3 then
      pure stmts
    else
      evalTactic (← `(tactic| ast_unfold_body))
      let goalType' ← instantiateMVars (← getMainTarget)
      let some stmts' ← extractLastWpStmts? goalType'
        | throwError "last_step: current goal is not `LAstWP ... stmts ...`"
      pure stmts'
  if stmts.isAppOfArity ``List.nil 1 then
    evalTactic (← `(tactic| iapply last_nil))
    return
  if stmts.isAppOfArity ``List.cons 3 then
    let head ← whnfR (stmts.getAppArgs[1]!)
    let headFn := head.getAppFn
    let .const headName _ := headFn
      | throwError "last_step: head statement `{head}` is not a concrete `MiniRust.LLBC.Statement`"
    match headName with
    | ``MiniRust.LLBC.Statement.Nop =>
      evalTactic (← `(tactic| last_nop_step))
    | ``MiniRust.LLBC.Statement.StorageLive =>
      evalTactic (← `(tactic| last_storage_live))
    | ``MiniRust.LLBC.Statement.StorageDead =>
      evalTactic (← `(tactic| last_storage_dead))
    | ``MiniRust.LLBC.Statement.PlaceMention =>
      evalTactic (← `(tactic| last_place_mention))
    | ``MiniRust.LLBC.Statement.SetDiscriminant =>
      evalTactic (← `(tactic| last_set_discriminant))
    | ``MiniRust.LLBC.Statement.Assign =>
      evalTactic (← `(tactic| last_assign))
    | ``MiniRust.LLBC.Statement.Assert =>
      evalTactic (← `(tactic| last_assert))
    | ``MiniRust.LLBC.Statement.Break =>
      evalTactic (← `(tactic| last_break))
    | ``MiniRust.LLBC.Statement.Continue =>
      evalTactic (← `(tactic| last_continue))
    | ``MiniRust.LLBC.Statement.Return =>
      evalTactic (← `(tactic| last_return))
    | ``MiniRust.LLBC.Statement.Drop =>
      let args := head.getAppArgs
      if args.size ≥ 3 then
        let kind ← whnfR args[2]!
        if kind.isAppOf ``MiniRust.LLBC.DropKind.Conditional then
          evalTactic (← `(tactic| last_drop))
        else
          try
            evalTactic (← `(tactic| (
              iapply (last_drop_precise_noop' ?_)
              (focus (apply dropCalleeNeedsDrop_of_fnPtr; (first | (cbv; done) | decide); done)))))
          catch _ =>
            throwError "last_step: `.Precise` `Drop` requires drop glue; use `last_drop_call spec` or `last_drop_call_live pre post`"
      else
        throwError "last_step: malformed `Statement.Drop`"
    | ``MiniRust.LLBC.Statement.UndefinedBehavior
    | ``MiniRust.LLBC.Statement.Panic
    | ``MiniRust.LLBC.Statement.UnwindResume
    | ``MiniRust.LLBC.Statement.UnwindTerminate =>
      evalTactic (← `(tactic| last_abort))
    | _ =>
      throwError "last_step: statement `{headName}` requires an explicit control/call tactic (`last_if`, `last_match`, `last_loop`, `last_call`)"
  else
    throwError "last_step: expected `[]` or `stmt :: rest`, got `{stmts}`"

/-- Repeat `last_step` while the head statement can be stepped automatically without extra hints. -/
macro "last_steps" : tactic => `(tactic| repeat last_step)

end LastStepElab

/-! ## Section 5: Non-Vacuous End-to-End AST Verification Smoke Test (`private`) -/

section AstTacticsSmokeTest

private def smokeMeta (name : String) : MiniRust.LLBC.ItemMeta :=
  { name := name, shortName := name }

private abbrev smokeToggleStmts : List MiniRust.LLBC.Statement :=
  let u64Ty : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
  let boolTy : MiniRust.LLBC.Ty := .Scalar .Bool
  let p0 : MiniRust.LLBC.Place := { kind := .Local 0, ty := u64Ty }
  let p1 : MiniRust.LLBC.Place := { kind := .Local 1, ty := boolTy }
  let p2 : MiniRust.LLBC.Place := { kind := .Local 2, ty := u64Ty }
  let c0 : MiniRust.LLBC.ConstExpr := { kind := .Integer { value := 0, ty := .Unsigned .U64 }, ty := u64Ty }
  let c1 : MiniRust.LLBC.ConstExpr := { kind := .Integer { value := 1, ty := .Unsigned .U64 }, ty := u64Ty }
  let c2 : MiniRust.LLBC.ConstExpr := { kind := .Integer { value := 2, ty := .Unsigned .U64 }, ty := u64Ty }
  let bFalse : MiniRust.LLBC.ConstExpr := { kind := .Bool false, ty := boolTy }
  [ .StorageLive 2, .Assign p2 (.Use (.Const c0)),
    .Switch { scrutinee := .Copy p1, branches := [(bFalse, 0)], fallback := 1 }
      [ { statements := [.Assign p2 (.Use (.Const c2))] },
        { statements := [.Loop { statements :=
            [ .Switch { scrutinee := .Copy p2, branches := [(c0, 0)], fallback := 1 }
                [ { statements := [.Assign p2 (.Use (.Const c1)), .Continue 0] },
                  { statements := [.Break 0] } ] ] }] } ],
    .Assign p0 (.Use (.Copy p2)), .StorageDead 2, .Return ]

private def smokeFunDecl : MiniRust.LLBC.FunDecl :=
  let u64Ty : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
  let boolTy : MiniRust.LLBC.Ty := .Scalar .Bool
  { id := 0, itemMeta := smokeMeta "smoke_toggle", generics := {}
    signature := { isUnsafe := false, abi := "Rust", inputs := [boolTy], output := u64Ty, isVariadic := false }
    body := some { argCount := 1, body := { statements := smokeToggleStmts }, locals :=
      [ { index := 0, name := none, ty := u64Ty }, { index := 1, name := some "b", ty := boolTy },
        { index := 2, name := some "acc", ty := u64Ty } ] } }

private def smokeRegFunDecl : MiniRust.LLBC.FunDecl :=
  let u64Ty : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
  let mutU64Ty : MiniRust.LLBC.Ty := .Ref u64Ty .Mut
  let p0 : MiniRust.LLBC.Place := { kind := .Local 0, ty := u64Ty }
  let p1 : MiniRust.LLBC.Place := { kind := .Local 1, ty := u64Ty }
  let p2 : MiniRust.LLBC.Place := { kind := .Local 2, ty := mutU64Ty }
  let ga : MiniRust.LLBC.GenericArgs := { types := [], constGenerics := [], traitRefs := [] }
  let tr : MiniRust.LLBC.TraitRef :=
    MiniRust.LLBC.TraitRef.mk (.BuiltinOrAuto true [] [] false) 0 ga
  let dropFn : MiniRust.LLBC.FnPtr :=
    MiniRust.LLBC.FnPtr.mk (.Trait tr 0) ga
  let regBody : MiniRust.LLBC.Block := { statements :=
    [ .StorageLive 3, .StorageDead 3, .StorageLive 2, .Assign p2 (.Ref p1 .Mut),
      .Drop p2 dropFn .Precise { statements := [] }, .StorageDead 2, .Assign p0 (.Use (.Copy p1)), .Return ] }
  { id := 1, itemMeta := smokeMeta "smoke_reg", generics := {}
    signature := { isUnsafe := false, abi := "Rust", inputs := [u64Ty], output := u64Ty, isVariadic := false }
    body := some { argCount := 1, body := regBody, locals :=
      [ { index := 0, name := none, ty := u64Ty }, { index := 1, name := some "x", ty := u64Ty },
        { index := 2, name := some "r", ty := mutU64Ty }, { index := 3, name := some "tmp", ty := u64Ty } ] } }

private def smokeCrate : MiniRust.LLBC.Crate :=
  { crateName := "smoke"
    targets := [{ triple := "x86_64-unknown-linux-gnu", ptrSize := 8 }]
    typeDecls := #[]
    funDecls := #[some smokeFunDecl, some smokeRegFunDecl]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private def smokePolyFun : PolyFunction :=
  let u64 : IntType := { signed := .Unsigned, size := { raw := 8 } }
  { id := 0
    name := "smoke_toggle"
    safety := .Safe
    numTypeVars := 0
    numConstVars := 0
    numTraitClauses := 0
    locals := [(0, 0), (1, 1), (2, 0)]
    args := [1]
    ret := 0
    callingConvention := .Rust
    implicitWrites := true
    blocks :=
      [ (0, { statements :=
                [ .Validate (.Local 1) true,
                  .StorageLive 2,
                  .Assign (.Local 2) (.Constant (.Int 0 u64) 0) ],
              terminator := .Switch (.UnOp (.Cast (.Transmute 2)) (.Load (.Local 1))) [(0, 2)] 1,
              kind := .Regular }),
        (1, { statements := [], terminator := .Goto 3, kind := .Regular }),
        (2, { statements := [.Assign (.Local 2) (.Constant (.Int 2 u64) 0)],
              terminator := .Goto 4, kind := .Regular }),
        (3, { statements := [],
              terminator := .Switch (.Load (.Local 2)) [(0, 6)] 5,
              kind := .Regular }),
        (4, { statements := [.Assign (.Local 0) (.Load (.Local 2)), .StorageDead 2],
              terminator := .Return, kind := .Regular }),
        (5, { statements := [], terminator := .Goto 7, kind := .Regular }),
        (6, { statements := [.Assign (.Local 2) (.Constant (.Int 1 u64) 0)],
              terminator := .Goto 3, kind := .Regular }),
        (7, { statements := [], terminator := .Goto 4, kind := .Regular }) ]
    start := 0 }

private def smokeRegPolyFun : PolyFunction :=
  { id := 1, name := "smoke_reg", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0
    locals := [(0, 0), (1, 0), (2, 3), (3, 0)], args := [1], ret := 0, callingConvention := .Rust, implicitWrites := true
    blocks :=
      [ (0, { statements :=
                [ .Validate (.Local 1) true, .StorageLive 3, .StorageDead 3, .StorageLive 2,
                  .Assign (.Local 2) (.AddrOf (.Local 1) 3) ],
              terminator := .Drop (.Local 2) 3 (.Trait 0 0 [] [] [] none) 1 none none none [], kind := .Regular }),
        (1, { statements := [.StorageDead 2, .Assign (.Local 0) (.Load (.Local 1))], terminator := .Return, kind := .Regular }) ]
    start := 0 }

private def smokeBundle : PolyBundle :=
  { crateName := "smoke", targetTriple := "x86_64-unknown-linux-gnu", targetPtrBytes := 8
    polyTypes := #[ .Int { signed := .Unsigned, size := { raw := 8 } }, .Bool,
                    .Int { signed := .Unsigned, size := { raw := 1 } }, .Ref .Mutable 0 ]
    monoTypes := #[], traitRefs := #[.BuiltinOrAuto 0 true [] [] none false], oracle := { entries := [] }, adts := #[]
    traits := #[{ id := 0, name := "Destruct", methods := ["drop_glue"], langItem := some "Destruct" }]
    traitImpls := #[], globals := #[], functions := #[smokePolyFun, smokeRegPolyFun], startFn := some 0 }

private def smokeMfn : Function :=
  let u64Ty : Ty := .Int { signed := .Unsigned, size := { raw := 8 } }
  let u8Ty : Ty := .Int { signed := .Unsigned, size := { raw := 1 } }
  let l0 : LocalName := { raw := mkName 0 }; let l1 : LocalName := { raw := mkName 1 }; let l2 : LocalName := { raw := mkName 2 }
  let bb (n : Nat) : BbName := { raw := mkName n }
  { locals := { entries := [(l0, u64Ty), (l1, .Bool), (l2, u64Ty)] }
    args := [l1], ret := l0, calling_convention := .Rust, start := bb 0, implicit_writes := true
    blocks := { entries :=
      [ (bb 0, { statements := [.Validate (.Local l1) true, .StorageLive l2, .Assign (.Local l2) (.Constant (.Int 0) u64Ty)],
                 terminator := .Switch (.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local l1))) { entries := [(0, bb 2)] } (bb 1), kind := .Regular }),
        (bb 1, { statements := [], terminator := .Goto (bb 3), kind := .Regular }),
        (bb 2, { statements := [.Assign (.Local l2) (.Constant (.Int 2) u64Ty)], terminator := .Goto (bb 4), kind := .Regular }),
        (bb 3, { statements := [], terminator := .Switch (.Load (.Local l2)) { entries := [(0, bb 6)] } (bb 5), kind := .Regular }),
        (bb 4, { statements := [.Assign (.Local l0) (.Load (.Local l2)), .StorageDead l2], terminator := .Return, kind := .Regular }),
        (bb 5, { statements := [], terminator := .Goto (bb 7), kind := .Regular }),
        (bb 6, { statements := [.Assign (.Local l2) (.Constant (.Int 1) u64Ty)], terminator := .Goto (bb 3), kind := .Regular }),
        (bb 7, { statements := [], terminator := .Goto (bb 4), kind := .Regular }) ] } }

private def smokeRegMfn : Function :=
  let u64Ty : Ty := .Int { signed := .Unsigned, size := { raw := 8 } }
  let u64Pt : PointeeInfo := { layout := .Sized ⟨8⟩ ⟨3⟩, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
  let mutU64Ty : Ty := .Ptr (.Ref .Mutable u64Pt)
  let l0 : LocalName := { raw := mkName 0 }; let l1 : LocalName := { raw := mkName 1 }
  let l2 : LocalName := { raw := mkName 2 }; let l3 : LocalName := { raw := mkName 3 }
  let bb (n : Nat) : BbName := { raw := mkName n }
  { locals := { entries := [(l0, u64Ty), (l1, u64Ty), (l2, mutU64Ty), (l3, u64Ty)] }
    args := [l1], ret := l0, calling_convention := .Rust, start := bb 0, implicit_writes := true
    blocks := { entries :=
      [ (bb 0, { statements :=
                   [ .Validate (.Local l1) true, .StorageLive l3, .StorageDead l3, .StorageLive l2,
                     .Assign (.Local l2) (.AddrOf (.Local l1) (.Ref .Mutable u64Pt)),
                     .PlaceMention (.Local l2) ],
                 terminator := .Goto (bb 1), kind := .Regular }),
        (bb 1, { statements := [.StorageDead l2, .Assign (.Local l0) (.Load (.Local l1))],
                 terminator := .Return, kind := .Regular }) ] } }

private def smokeProg : Program :=
  { functions := { entries := [({ raw := mkName 0 }, smokeMfn), ({ raw := mkName 1 }, smokeRegMfn)] }
    start := { raw := mkName 0 }, globals := Specr.SpecMap.empty, traits := Specr.SpecMap.empty, vtables := Specr.SpecMap.empty }

private def smokeTbl : MonoTables := buildMonoTablesForBundleProg X86_64 smokeBundle smokeProg

private def smokeEnv : GlobalEnv (BasicMem X86_64) :=
  { prog := smokeProg, global_ptrs := Specr.SpecMap.empty, fn_ptrs := Specr.SpecMap.empty,
    vtable_ptrs := Specr.SpecMap.empty, stdout := .Stdout, stderr := .Stderr }

private theorem smoke_oracleValid : OracleValid X86_64 smokeEnv.prog smokeBundle := ⟨List.Pairwise.nil, fun _ he => by cases he⟩

private theorem smoke_bundlePolyTysWf : BundlePolyTysWf X86_64 smokeEnv.prog smokeBundle := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro it _ hit; simp [smokeBundle] at hit; rcases hit with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  all_goals (intro; intros; simp [smokeBundle] at *)

private theorem smoke_oracleDeclExact : ∀ declId, OracleDeclExactNonLegacy X86_64 smokeEnv.prog smokeBundle declId := fun _ => by
  apply OracleDeclExactNonLegacy.of_no_adt; intro _; simp [findAdt?, smokeBundle]

private theorem smoke_oracleNoCycle : OracleNoCycleStubs smokeBundle := fun _ he => by cases he

private def smokePc : ProgCtx X86_64 :=
  ProgCtx.mk smokeBundle smokeEnv smoke_oracleValid smoke_bundlePolyTysWf smoke_oracleDeclExact smoke_oracleNoCycle

private theorem smoke_tyLowers_u64 {pt : PolyTyId}
    (h : TyLowers smokeCrate 8 smokeBundle (.Scalar (.Integer (.Unsigned .U64))) pt) : pt = 0 := by
  rcases pt with _ | _ | _ | _ | n
  · rfl
  · exfalso; change checkTyLowersAux smokeCrate 8 smokeBundle (.Scalar (.Integer (.Unsigned .U64))) 1 64 = true at h; cbv at h
  · exfalso; change checkTyLowersAux smokeCrate 8 smokeBundle (.Scalar (.Integer (.Unsigned .U64))) 2 64 = true at h; cbv at h
  · exfalso; change checkTyLowersAux smokeCrate 8 smokeBundle (.Scalar (.Integer (.Unsigned .U64))) 3 64 = true at h; cbv at h
  · exfalso
    have hnone : smokeBundle.polyTypes[n + 4]? = none := Array.getElem?_eq_none (by simp [smokeBundle])
    dsimp only [TyLowers, checkTyLowers] at h; rw [checkTyLowersAux] at h; simp [hnone] at h

private theorem lplace_local_step {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F : CoPset}
    (self : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
    (lid : Nat) (id : AllocId) (ba : Address) (ty : Ty) (sz : Specr.Size) (al : Specr.Align)
    (hcur : self.curFrame = .ret fr) (Ψ : MrPlace → Ty → IProp GF) :
    localPlace T fr lid id ba ty sz al -∗ (∀ p ty', ⌜p = stackPlace id ba ∧ ty' = ty⌝ -∗ Ψ p ty') -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F F self (.Local ⟨mkName lid⟩) Ψ := by
  iintro Hlp Hk; iapply (LPlaceWP_wand κ γt γf SpawnOblig TermPost tid) $$ [Hk] [Hlp]
  · iexact Hk
  · iapply (lplace_local κ γt γf SpawnOblig TermPost tid self fr lid id ba ty sz al hcur); iexact Hlp

private theorem LValWP_wand_with {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {ve : ValueExpr} {Φ Ψ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ -∗
      (∀ mv mty, Φ mv mty -∗ Ψ mv mty) -∗ LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Ψ := by
  iintro Hwp Hk; iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [Hk] [Hwp]
  · iexact Hk
  · iexact Hwp

private theorem sameRuntime_stack_frame {T : Type} [Target T]
    {callers : Specr.SpecList (StackFrame (BasicMem T))} {fr1 : StackFrame (BasicMem T)}
    {up : Specr.SpecList (ThinPointer (BasicProvenance Unit))} {th' : Thread (BasicMem T)}
    (hsame : Thread.SameRuntime { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } th') :
    ∃ fr', th' = { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up } ∧
      fr'.func = fr1.func ∧ fr'.locals = fr1.locals := by
  rcases hsame with ⟨c', f1', f2', up', h1', h2', hfn, hloc, _, _⟩
  have hup_eq : up' = up := (congrArg Thread.unwind_payloads h1').symm
  have hstk := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) h1'
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hstk
  have hc_eq : c' = callers := (List.reverse_inj.mp hstk.2).symm
  have hf_eq : f1' = fr1 := hstk.1.symm; subst hc_eq hup_eq hf_eq; exact ⟨f2', h2', hfn, hloc⟩

private theorem localPlace_of_SameRuntime_eq {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {callers : Specr.SpecList (StackFrame (BasicMem T))} {fr1 fr2 : StackFrame (BasicMem T)}
    {up : Specr.SpecList (ThinPointer (BasicProvenance Unit))} {th1 th2 : Thread (BasicMem T)}
    (h1 : th1 = { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up })
    (h2 : th2 = { stack := callers ++ [fr2], state := .Enabled, unwind_payloads := up })
    (hsame : Thread.SameRuntime th1 th2) (x : Nat) (id : AllocId) (ba : Address) (ty : Ty) (sz : Specr.Size) (al : Specr.Align) :
    localPlace T fr1 x id ba ty sz al ⊢@{IProp GF} localPlace T fr2 x id ba ty sz al := by
  subst h1 h2; exact localPlace_of_SameRuntime hsame x id ba ty sz al

private theorem smoke_placeLowersAux_local {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n fuel : Nat}
    (hpl : checkPlaceLowersAux smokeCrate 8 smokeBundle { kind := .Local n, ty := ty } mp (fuel + 1) = true) : mp = .Local n := by
  cases mp with
  | Local k => unfold checkPlaceLowersAux at hpl; simp only [beq_iff_eq] at hpl; exact congrArg PolyPlaceExpr.Local hpl.symm
  | _ => unfold checkPlaceLowersAux at hpl; cases hpl

private theorem smoke_placeLowers_local {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n : Nat}
    (hpl : PlaceLowers smokeCrate 8 smokeBundle { kind := .Local n, ty := ty } mp) : mp = .Local n :=
  smoke_placeLowersAux_local hpl

private theorem smoke_opLowers_copyLocal {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers smokeCrate 8 smokeBundle (.Copy { kind := .Local n, ty := ty }) mOp) : mOp = .Load (.Local n) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  have hnone : packedSubsliceInfoAny? smokeCrate { kind := .Local n, ty := ty } = none := rfl
  cases mOp with
  | Load mp => unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; exact congrArg PolyValueExpr.Load (smoke_placeLowersAux_local hop)
  | _ => unfold checkOperandLowersAux at hop; dsimp only at hop; rw [hnone] at hop; cases hop

private theorem smoke_rvalueLowers_copyLocal {ty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr} {n : Nat}
    (hrl : RvalueLowers smokeCrate 8 smokeBundle (.Use (.Copy { kind := .Local n, ty := ty })) dty mR) : mR = .Load (.Local n) :=
  smoke_opLowers_copyLocal hrl

private theorem smoke_rvalueLowers_constInt {v : Int} {it : MiniRust.LLBC.IntegerTy} {ty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers smokeCrate 8 smokeBundle (.Use (.Const { kind := .Integer { value := v, ty := it }, ty := ty })) dty mR) :
    ∃ pc pt, mR = .Constant pc pt ∧ ConstLowers smokeCrate 8 smokeBundle { kind := .Integer { value := v, ty := it }, ty := ty } pc ∧
      TyLowers smokeCrate 8 smokeBundle ty pt := by
  dsimp only [RvalueLowers, checkRvalueLowers, OperandLowers, checkOperandLowers] at hrl
  cases mR with
  | Constant pc pt => unfold checkOperandLowersAux checkConstOperandLowers at hrl; dsimp only at hrl; simp only [Bool.and_eq_true] at hrl; exact ⟨pc, pt, rfl, hrl.1, hrl.2⟩
  | _ => unfold checkOperandLowersAux checkConstOperandLowers at hrl; dsimp only at hrl; cases hrl

private theorem smoke_constLowers_int {v : Int} {pc : PolyConst}
    (h : ConstLowers smokeCrate 8 smokeBundle { kind := .Integer { value := v, ty := .Unsigned .U64 }, ty := .Scalar (.Integer (.Unsigned .U64)) } pc) :
    pc = .Int v { signed := .Unsigned, size := { raw := 8 } } := by
  cases pc <;> simp [ConstLowers, checkConstLowers, checkConstLowersAux, integerTyToMini] at h; rcases h with ⟨rfl, rfl⟩; rfl

private theorem smoke_constInt_lvalwp {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (E F : CoPset) (self : Thread (BasicMem X86_64))
    {tbl : MonoTables} (v : Int) (it : IntType) (pty : PolyTyId) {u64mTy : Ty} {mvExpr : ValueExpr}
    (hit : u64mTy = Ty.Int { signed := Specr.Unsigned, size := { raw := 8 } })
    (hv : ValueInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv (.Constant (.Int v it) pty) mvExpr)
    (hres : resolvePolyTy? X86_64 pc.bundle κ.monoEnv pty = .ok u64mTy) (Ψ : MrValue → Ty → IProp GF) :
    (∀ mv mty, ⌜mv = .Int v ∧ mty = u64mTy⌝ -∗ Ψ mv mty) ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr Ψ := by
  subst hit; iintro Hk
  have Hbase : (emp : IProp GF) ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F F self mvExpr
      (fun mv mty => iprop(⌜mv = .Int v ∧ mty = Ty.Int { signed := Specr.Unsigned, size := { raw := 8 } }⌝)) :=
    lval_valueInst_constant κ γt γf SpawnOblig TermPost tid self hv hres
      (Or.inl ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩) _ iprop(emp)
      (fun _ hconst => lval_constInst_intPlain κ γt γf SpawnOblig TermPost tid self hconst (fun _ _ h => by cases h))
  iapply (LValWP_wand κ γt γf SpawnOblig TermPost tid) $$ [Hk] []; · iexact Hk
  · iapply Hbase; ipureintro; trivial

private theorem localPlace_of_allocInfo {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId) (ba : Address) (ty : Ty) (sz : Specr.Size) (al : Specr.Align)
    (hfty : frame.func.locals.get ⟨mkName x⟩ = some ty) (hget : frame.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }) :
    alloc_info (T := T) id .Stack ba sz al ⊢@{IProp GF} localPlace T frame x id ba ty sz al := by
  unfold localPlace; iintro Hinfo; isplitr; · ipureintro; exact ⟨hfty, hget⟩
  iexact Hinfo

private noncomputable abbrev smokeSem {hlc : HasLC} (GF : BundledGFunctors)
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] :
    SemCtx X86_64 GF smokePc := SemCtx.mk (fun _ => none)

private noncomputable abbrev smokeKappa {hlc : HasLC} (GF : BundledGFunctors)
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] :
    InstCtx X86_64 GF smokePc (smokeSem GF) := InstCtx.mk [] [] []

private noncomputable abbrev smokeToggleCtx {hlc : HasLC} (GF : BundledGFunctors)
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] :
    AstFunCtx X86_64 GF smokePc (smokeSem GF) := by
  last_mk_ctx (smokeKappa GF) smokeTbl smokeCrate 8 smokeFunDecl smokePolyFun smokeMfn

private abbrev smokeAssignP2Const (c : Int) : MiniRust.LLBC.Statement :=
  let u64Ty := MiniRust.LLBC.Ty.Scalar (.Integer (.Unsigned .U64))
  .Assign { kind := .Local 2, ty := u64Ty } (.Use (.Const { kind := .Integer { value := c, ty := .Unsigned .U64 }, ty := u64Ty }))

private theorem smoke_assign_p2_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {ci : AstCallerInfo X86_64 (smokeToggleCtx GF)} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {c : Int} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (smokeToggleCtx GF) ci (smokeAssignP2Const c :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.th.curFrame = .ret fr)
    (id2 : AllocId) (ba2 : Address) (sz2 : Specr.Size) (al2 : Specr.Align)
    (hval_c : Specr.SpecInt.inBounds c .Unsigned { raw := 8 } = true) :
    let u64mTy : Ty := Ty.Int { signed := Specr.Unsigned, size := { raw := 8 } }
    localPlace X86_64 fr 2 id2 ba2 u64mTy sz2 al2 -∗
    live_place_pts_uninit X86_64 smokePc.env (stackPlace id2 ba2) (.own 1) u64mTy -∗
    (live_place_pts X86_64 smokePc.env (stackPlace id2 ba2) (.own 1) (Value.Int c) u64mTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP (smokeToggleCtx GF) ci TermPost F rest post st') -∗
    LAstWP (smokeToggleCtx GF) ci TermPost F (smokeAssignP2Const c :: rest) post st := by
  intro u64mTy; iintro Hlp Hpts Hcont; last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD_eq : mD = .Local 2 := smoke_placeLowers_local hpl; subst hmD_eq; cases hpi
  rcases smoke_rvalueLowers_constInt hrl with ⟨pc0, pt0, rfl, hpc0, hpt0⟩
  iapply (lplace_local_step (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost
    ci.tid st.th fr 2 id2 ba2 u64mTy sz2 al2 hst_fr) $$ Hlp
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hpc0_eq := smoke_constLowers_int hpc0; subst hpc0_eq
  have hpt0_eq := smoke_tyLowers_u64 hpt0; subst hpt0_eq
  iapply (smoke_constInt_lvalwp (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost
    ci.tid ⊤ F st.th c { signed := .Unsigned, size := { raw := 8 } } 0 rfl hvi (by cbv))
  iintro %v0 %ty0 ⟨%hv0, %hty0⟩; subst hv0 hty0
  isplitr; · ipureintro; exact ⟨rfl, rfl, by decide, by cbv⟩
  isplitl [Hpts]; · iexact Hpts
  isplitr; · unfold val_valid; ipureintro; exact hval_c
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hacc; iapply Hcont $$ Hacc

private theorem smoke_assign_p2_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {ci : AstCallerInfo X86_64 (smokeToggleCtx GF)} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {c : Int} {v_old : MrValue} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (smokeToggleCtx GF) ci (smokeAssignP2Const c :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.th.curFrame = .ret fr)
    (id2 : AllocId) (ba2 : Address) (sz2 : Specr.Size) (al2 : Specr.Align)
    (hval_c : Specr.SpecInt.inBounds c .Unsigned { raw := 8 } = true) :
    let u64mTy : Ty := Ty.Int { signed := Specr.Unsigned, size := { raw := 8 } }
    localPlace X86_64 fr 2 id2 ba2 u64mTy sz2 al2 -∗
    live_place_pts X86_64 smokePc.env (stackPlace id2 ba2) (.own 1) v_old u64mTy -∗
    (live_place_pts X86_64 smokePc.env (stackPlace id2 ba2) (.own 1) (Value.Int c) u64mTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP (smokeToggleCtx GF) ci TermPost F rest post st') -∗
    LAstWP (smokeToggleCtx GF) ci TermPost F (smokeAssignP2Const c :: rest) post st := by
  intro u64mTy; iintro Hlp Hpts Hcont; last_assign_live
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD_eq : mD = .Local 2 := smoke_placeLowers_local hpl; subst hmD_eq; cases hpi
  rcases smoke_rvalueLowers_constInt hrl with ⟨pc0, pt0, rfl, hpc0, hpt0⟩
  iapply (lplace_local_step (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost
    ci.tid st.th fr 2 id2 ba2 u64mTy sz2 al2 hst_fr) $$ Hlp
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hpc0_eq := smoke_constLowers_int hpc0; subst hpc0_eq
  have hpt0_eq := smoke_tyLowers_u64 hpt0; subst hpt0_eq
  iapply (smoke_constInt_lvalwp (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost
    ci.tid ⊤ F st.th c { signed := .Unsigned, size := { raw := 8 } } 0 rfl hvi (by cbv))
  iintro %v0 %ty0 ⟨%hv0, %hty0⟩; subst hv0 hty0
  iexists v_old; isplitr; · ipureintro; exact ⟨rfl, rfl, by decide, by cbv⟩
  isplitl [Hpts]; · iexact Hpts
  isplitr; · unfold val_valid; ipureintro; exact hval_c
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hacc; iapply Hcont $$ Hacc

private theorem smoke_toggle_hbody {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (TermPost : TerminationInfo → IProp GF) (b : Bool)
    (ci : AstCallerInfo X86_64 (smokeToggleCtx GF)) (ret_ptr arg_ptr₁ : ThinPointer (BasicProvenance Unit))
    (v₁ : MrValue) (ty₁ : Ty) (fr0 : StackFrame (BasicMem X86_64))
    (st0 : AstState X86_64 (smokeToggleCtx GF) ci smokeToggleStmts) :
    ⊢ ⌜st0.th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr0], state := ThreadState.Enabled, unwind_payloads := ci.up } ∧
        fr0.func = smokeMfn ∧ fr0.stack_pop_action = StackPopAction.BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
        fr0.extra = () ∧ fr0.locals.entries.Perm [(smokeMfn.ret, ret_ptr), ({ raw := mkName 1 }, arg_ptr₁)] ∧
        specMapSorted fr0.locals⌝ -∗
      ⌜[(v₁, ty₁)] = [(Value.Bool b, Ty.Bool)]⌝ -∗
      live_frame_ret_pts X86_64 smokePc.env fr0 ret_ptr ci.callee_ret_ty -∗
      live_frame_arg_pts X86_64 smokePc.env fr0 ({ raw := mkName 1 }, arg_ptr₁, (v₁, ty₁)) -∗
      AstRetToken (smokeToggleCtx GF) ci TermPost (fun rv => iprop(⌜rv = Value.Int (if b then 1 else 2)⌝)) -∗
      LAstWP (smokeToggleCtx GF) ci TermPost ci.entryMask smokeToggleStmts LAstPost.empty st0 := by
  iintro %hst %hpre Hret Ha₁ Htok
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at hpre; rcases hpre with ⟨rfl, rfl⟩
  let u64mTy : Ty := Ty.Int { signed := Specr.Unsigned, size := { raw := 8 } }
  have hret_ty_eq : ci.callee_ret_ty = u64mTy := by
    have h := ci.hret_ty; have h0 : smokeMfn.locals.get smokeMfn.ret = some u64mTy := by cbv
    rw [show (smokeToggleCtx GF).mfn = smokeMfn from rfl, h0] at h; exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨hret_loc, hret_prov, _, _, hret_lay, _⟩, Htok_ret, Hret_uninit⟩
  rcases ret_ptr with ⟨ret_ba, ret_prov⟩; simp only at hret_prov hret_loc; subst hret_prov
  icases stackSlotTok_extract_info ret_id .Stack ret_ba ret_sz ret_al $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%arg_id, %arg_sz, %arg_al, %arg_cty, %⟨ha1_loc, ha1_fty, _, ha1_prov, _, _, ha1_lay, _⟩, Htok_arg, Ha1_pts⟩
  have ha1_cty_eq : arg_cty = Ty.Bool := by
    rw [hst.2.1] at ha1_fty; have h1 : smokeMfn.locals.get { raw := mkName 1 } = some Ty.Bool := by cbv
    rw [h1] at ha1_fty; exact (Option.some.inj ha1_fty).symm
  subst ha1_cty_eq; rcases arg_ptr₁ with ⟨arg_ba, arg_prov⟩; simp only at ha1_prov ha1_loc; subst ha1_prov
  irevert Ha1_pts
  rw [show ({ ptr := ({ addr := arg_ba, provenance := some (arg_id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = stackPlace arg_id arg_ba from rfl]
  iintro Ha1_pts; icases stackSlotTok_extract_info arg_id .Stack arg_ba arg_sz arg_al $$ Htok_arg with ⟨Htok_arg, #Hinfo_arg⟩
  last_storage_live_raw
  iintro %fr %⟨hst_fr, _, _⟩
  have hfr_eq : fr = fr0 := by
    have hstk := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_fr.symm.trans hst.1)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hstk; exact hstk.1
  have hget2_none : fr.locals.get { raw := mkName 2 } = none := by
    rw [hfr_eq]; apply localName_specMap_get_none_of_perm hst.2.2.2.2.1
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> (dsimp only [smokeMfn]; decide)
  isplitr; · ipureintro; exact hget2_none
  iintro %id2 %ba2 %fr1 %st1 %⟨_, _, _, _, hfr1_func, hfr1_loc, hfr1_other, hst1_th⟩ Htok2 Hpts2
  icases stackSlotTok_extract_info id2 .Stack ba2 _ _ $$ Htok2 with ⟨Htok2, #Hinfo2⟩
  let acc_ptr : MrPlace := stackPlace id2 ba2
  have hfr1_get2 : fr1.locals.get { raw := mkName 2 } = some { addr := ba2, provenance := some (id2, ()) } := by
    rw [hfr1_loc]; exact LLBC.IrisExt.specMap_get_insertOnly_self fr.locals _ _
  have hfr1_get1 : fr1.locals.get { raw := mkName 1 } = some ⟨arg_ba, some (arg_id, ())⟩ := by
    rw [hfr1_other _ (by decide), hfr_eq]; exact ha1_loc
  have hfr1_get0 : fr1.locals.get smokeMfn.ret = some ⟨ret_ba, some (ret_id, ())⟩ := by
    rw [hfr1_other _ (by decide), hfr_eq, ← hst.2.1]; exact hret_loc
  let sz2 : Specr.Size := ({ signed := Specr.Unsigned, size := { raw := 8 } } : IntType).size
  let al2 : Specr.Align := min { log2 := sz2.bytes.toNat.log2 } (Target.intMaxAlign X86_64)
  ihave #Hlp2_fr1 := localPlace_of_allocInfo fr1 2 id2 ba2 u64mTy sz2 al2 (by rw [hfr1_func]; cbv) hfr1_get2 $$ Hinfo2
  ihave #Hlp1_fr1 := localPlace_of_allocInfo fr1 1 arg_id arg_ba Ty.Bool arg_sz arg_al (by rw [hfr1_func]; cbv) hfr1_get1 $$ Hinfo_arg
  ihave #Hlp0_fr1 := localPlace_of_allocInfo fr1 0 ret_id ret_ba u64mTy ret_sz ret_al (by rw [hfr1_func]; cbv) hfr1_get0 $$ Hinfo_ret
  iapply (smoke_assign_p2_uninit fr1 (by rw [hst1_th, Thread.curFrame_append_singleton]) id2 ba2 sz2 al2 (by decide)) $$ Hlp2_fr1 [Hpts2]
  · dsimp only [stackPlace]; iexact Hpts2
  iintro Hacc0 %st2 %hst2_same
  let Q_join : Thread (BasicMem X86_64) → IProp GF := fun th =>
    iprop(⌜Thread.SameRuntime st1.th th⌝ ∗ live_place_pts X86_64 smokePc.env acc_ptr (.own 1) (Value.Int (if b then 1 else 2)) u64mTy)
  have htail_pf : ⊢@{IProp GF} □ localPlace X86_64 fr1 0 ret_id ret_ba u64mTy ret_sz ret_al -∗
      □ localPlace X86_64 fr1 2 id2 ba2 u64mTy sz2 al2 -∗ stackSlotTok X86_64 ret_id .Stack ret_ba ret_sz ret_al -∗
      live_place_pts_uninit X86_64 smokePc.env { ptr := ({ addr := ret_ba, provenance := some (ret_id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } (.own 1) u64mTy -∗
      stackSlotTok X86_64 arg_id .Stack arg_ba arg_sz arg_al -∗ live_place_pts X86_64 smokePc.env (stackPlace arg_id arg_ba) (.own 1) (Value.Bool b) Ty.Bool -∗
      AstRetToken (smokeToggleCtx GF) ci TermPost (fun rv => iprop(⌜rv = Value.Int (if b then 1 else 2)⌝)) -∗ stackSlotTok X86_64 id2 .Stack ba2 sz2 al2 -∗
      ∀ th_br st_rest, ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗ Q_join th_br -∗ LAstWP (smokeToggleCtx GF) ci TermPost ci.entryMask
        [ .Assign { kind := .Local 0, ty := .Scalar (.Integer (.Unsigned .U64)) } (.Use (.Copy { kind := .Local 2, ty := .Scalar (.Integer (.Unsigned .U64)) })),
          .StorageDead 2, .Return ] LAstPost.empty st_rest := by
    iintro #Hlp0_fr1 #Hlp2_fr1 Htok_ret Hret_uninit Htok_arg Ha1_pts Htok Htok2 %th_br %st_rest %hst_rest ⟨%hsame_1, Hacc_fin⟩
    have hsame_fin : Thread.SameRuntime st1.th st_rest.th := hsame_1.trans hst_rest
    rcases sameRuntime_stack_frame (by rw [← hst1_th]; exact hsame_fin) with ⟨fr_fin, hfin_eq, _, _⟩
    ihave Hlp0_fin := localPlace_of_SameRuntime_eq hst1_th hfin_eq hsame_fin 0 ret_id ret_ba u64mTy ret_sz ret_al $$ Hlp0_fr1
    ihave Hlp2_fin := localPlace_of_SameRuntime_eq hst1_th hfin_eq hsame_fin 2 id2 ba2 u64mTy sz2 al2 $$ Hlp2_fr1
    last_assign_uninit; iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
    have hmD_eq : mD = .Local 0 := smoke_placeLowers_local hplD; subst hmD_eq; cases hpiD
    have hmR_eq : mR = .Load (.Local 2) := smoke_rvalueLowers_copyLocal hrlR; subst hmR_eq
    cases hviR with
    | load _ mP2 hpl2 =>
      cases hpl2
      iapply (lplace_local_step (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid st_rest.th fr_fin 0 ret_id ret_ba u64mTy ret_sz ret_al
        (by rw [hfin_eq, Thread.curFrame_append_singleton])) $$ Hlp0_fin
      iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
      ihave Hlv_2 := lval_load_local_noSafePtrs_live (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid
        st_rest.th fr_fin 2 id2 ba2 u64mTy sz2 al2 (.own 1) (Value.Int (if b then 1 else 2))
        (by rw [hfin_eq, Thread.curFrame_append_singleton]) (by decide) (by cbv) $$ Hlp2_fin Hacc_fin
      iapply (LValWP_wand_with (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid) $$ Hlv_2
      iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hacc_fin⟩; subst hvr htyr
      isplitr; · ipureintro; exact ⟨rfl, rfl, by decide, by cbv⟩
      isplitl [Hret_uninit]; · dsimp only [stackPlace]; iexact Hret_uninit
      isplitr; · unfold val_valid; dsimp only [u64mTy]; ipureintro; cases b <;> decide
      simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      iintro Hret_pts %st_sd %hst_sd
      have hsame_sd : Thread.SameRuntime st1.th st_sd.th := hsame_fin.trans hst_sd
      rcases sameRuntime_stack_frame (by rw [← hst1_th]; exact hsame_sd) with ⟨fr_sd, hsd_eq, _, hloc_sd⟩
      last_storage_dead_raw_live; iintro %fr_in %⟨hst_in, _, _⟩
      have hfr_in_eq : fr_in = fr_sd := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_in.symm.trans hsd_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
      subst hfr_in_eq; iexists id2, ⟨ba2, some (id2, ())⟩, (Value.Int (if b then 1 else 2))
      isplitr; · ipureintro; exact ⟨by rw [hloc_sd]; exact hfr1_get2, rfl⟩
      isplitl [Htok2]; · iexact Htok2
      isplitl [Hacc_fin]; · dsimp only [stackPlace]; iexact Hacc_fin
      iintro %locals' %fr_ret %st_ret %⟨hrem, _, _, _, _, hloc_ret, hst_ret⟩
      have hloc'_eq : locals' = fr.locals := by
        rw [hloc_sd, hfr1_loc] at hrem; rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr.locals { raw := mkName 2 } _ hget2_none] at hrem
        injection hrem with _ h_eq; exact h_eq.symm
      iapply (last_return_entry (Post := fun rv => iprop(⌜rv = Value.Int (if b then 1 else 2)⌝))
        fr_ret (by rw [hst_ret]; simp) ⟨ret_ba, some (ret_id, ())⟩ (Value.Int (if b then 1 else 2)) ret_id ret_sz ret_al
        [({ raw := mkName 1 }, ⟨arg_ba, some (arg_id, ())⟩)] (by rw [hloc_ret, hloc'_eq, hfr_eq]; exact hst.2.2.2.2.1) rfl
        (by rw [hret_ty_eq]; exact hret_lay) (by rw [hret_ty_eq]; decide) (by rw [hret_ty_eq]; cbv))
      isplitl [Htok_ret]; · iexact Htok_ret
      isplitl [Hret_pts]; · dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hret_pts
      isplitl [Htok_arg Ha1_pts]
      · dsimp only [listSep]; isplitl [Htok_arg Ha1_pts]
        · iunfold live_local_slot_res; iexists arg_id, arg_sz, arg_al, Ty.Bool
          isplitr; · ipureintro; exact ⟨by rw [← hst.2.1]; exact ha1_fty, ha1_lay, rfl⟩
          isplitl [Htok_arg]; · iexact Htok_arg
          iapply (live_place_pts_to_uninit smokePc.env _ (.own 1) (Value.Bool b) Ty.Bool); dsimp only [stackPlace]; iexact Ha1_pts
        ipureintro; trivial
      isplitl [Htok]; · iexact Htok
      ipureintro; rfl
  last_if Q_join; iintro %mOp %mmOp %⟨hop, hvi⟩
  have hmOp_eq : mOp = .Load (.Local 1) := smoke_opLowers_copyLocal hop; subst hmOp_eq
  cases hvi with
  | load _ mPl1 hpl1 =>
    cases hpl1
    have hsame_st2 : Thread.SameRuntime { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := ci.up } st2.th := by
      rw [← hst1_th]; exact hst2_same
    rcases sameRuntime_stack_frame hsame_st2 with ⟨f2', hst2_stack, _, _⟩
    ihave Hlp1_2 := localPlace_of_SameRuntime_eq rfl hst2_stack hsame_st2 1 arg_id arg_ba Ty.Bool arg_sz arg_al $$ Hlp1_fr1
    ihave Hlv_b := lval_load_local_noSafePtrs_live (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid
      st2.th f2' 1 arg_id arg_ba Ty.Bool arg_sz arg_al (.own 1) (Value.Bool b)
      (by rw [hst2_stack, Thread.curFrame_append_singleton]) (by decide) (by cbv) $$ Hlp1_2 Ha1_pts
    iapply (LValWP_wand_with (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid) $$ Hlv_b
    iintro %vb %tyb ⟨⟨%hvb_eq, %htyb_eq⟩, Ha1_pts⟩; subst hvb_eq htyb_eq; iexists b
    cases b
    · iexists _; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
      isplitl [Hacc0]
      · iintro %st_br %hst_br; dsimp [MiniRust.LLBC.Block.statements]
        have hsame_br : Thread.SameRuntime st1.th st_br.th := hst2_same.trans hst_br
        rcases sameRuntime_stack_frame (by rw [← hst1_th]; exact hsame_br) with ⟨fr_br, hbr_eq, _, _⟩
        ihave Hlp2_br := localPlace_of_SameRuntime_eq hst1_th hbr_eq hsame_br 2 id2 ba2 u64mTy sz2 al2 $$ Hlp2_fr1
        iapply (smoke_assign_p2_live fr_br (by rw [hbr_eq, Thread.curFrame_append_singleton]) id2 ba2 sz2 al2 (by decide)) $$ Hlp2_br [Hacc0]
        · dsimp only [stackPlace]; iexact Hacc0
        iintro Hacc2 %st_end %hst_end; iapply last_nil; dsimp only [LAstPost.switchBranch, Q_join, acc_ptr]; simp only [Bool.false_eq_true, ↓reduceIte]
        isplitr
        · ipureintro; exact hsame_br.trans hst_end
        iexact Hacc2
      · iapply htail_pf $$ Hlp0_fr1 Hlp2_fr1 Htok_ret Hret_uninit Htok_arg Ha1_pts Htok Htok2
    · iexists _; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
      isplitl [Hacc0]
      · iintro %st_br %hst_br; dsimp [MiniRust.LLBC.Block.statements]
        let Inv : IProp GF := iprop(∃ n : Int, ⌜n = 0 ∨ n = 1⌝ ∗ live_place_pts X86_64 smokePc.env acc_ptr (.own 1) (Value.Int n) u64mTy)
        last_loop Inv Q_join
        isplitl [Hacc0]
        · iexists 0; isplitr
          · ipureintro; exact Or.inl rfl
          dsimp only [acc_ptr]; iexact Hacc0
        isplitr
        · imodintro; iintro %st_body %cont %hsame_body ⟨%n, %hn, Hacc_n⟩ Hcont; dsimp [MiniRust.LLBC.Block.statements]
          let Q_loop_join : Thread (BasicMem X86_64) → IProp GF := fun _ => iprop(False)
          last_match Q_loop_join; iintro %mOp %mmOp %⟨hop, hvi⟩
          have hmOp_eq2 : mOp = .Load (.Local 2) := smoke_opLowers_copyLocal hop; subst hmOp_eq2
          cases hvi with
          | load _ mP2 hpl2 =>
            cases hpl2
            have hsame_to_body : Thread.SameRuntime st1.th st_body.th := (hst2_same.trans hst_br).trans hsame_body
            rcases sameRuntime_stack_frame (by rw [← hst1_th]; exact hsame_to_body) with ⟨fr_body, hbody_eq, _, _⟩
            ihave Hlp2_body := localPlace_of_SameRuntime_eq hst1_th hbody_eq hsame_to_body 2 id2 ba2 u64mTy sz2 al2 $$ Hlp2_fr1
            ihave Hlv_n := lval_load_local_noSafePtrs_live (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid
              st_body.th fr_body 2 id2 ba2 u64mTy sz2 al2 (.own 1) (Value.Int n)
              (by rw [hbody_eq, Thread.curFrame_append_singleton]) (by decide) (by cbv) $$ Hlp2_body Hacc_n
            iapply (LValWP_wand_with (smokeKappa GF) ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid) $$ Hlv_n
            iintro %vn %tyn ⟨⟨%hvn, %htyn⟩, Hacc_n⟩; subst hvn htyn; iexists n
            rcases hn with rfl | rfl
            · iexists _; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              isplitl [Hacc_n Hcont]
              · iintro %st_c %hst_c; dsimp [MiniRust.LLBC.Block.statements]
                have hsame_c : Thread.SameRuntime st1.th st_c.th := hsame_to_body.trans hst_c
                rcases sameRuntime_stack_frame (by rw [← hst1_th]; exact hsame_c) with ⟨fr_c, hc_eq, _, _⟩
                ihave Hlp2_c := localPlace_of_SameRuntime_eq hst1_th hc_eq hsame_c 2 id2 ba2 u64mTy sz2 al2 $$ Hlp2_fr1
                iapply (smoke_assign_p2_live fr_c (by rw [hc_eq, Thread.curFrame_append_singleton]) id2 ba2 sz2 al2 (by decide)) $$ Hlp2_c [Hacc_n]
                · dsimp only [stackPlace]; iexact Hacc_n
                iintro Hacc1 %st_cont %hst_cont; last_continue; inext; iintro %th_end %hst_end
                iapply Hcont
                · ipureintro; exact hst_c.trans (hst_cont.trans hst_end)
                · iexists 1; isplitr
                  · ipureintro; exact Or.inr rfl
                  dsimp only [acc_ptr]; iexact Hacc1
              · iintro %_ %_ %_ Hfalse; icases Hfalse with %hf; exact hf.elim
            · iexists _; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              isplitl [Hacc_n]
              · iintro %st_brk %hst_brk; dsimp [MiniRust.LLBC.Block.statements]
                last_break; iintro %th_end %hst_end; dsimp only [Q_join, acc_ptr]; simp only [↓reduceIte]
                isplitr
                · ipureintro; exact (hsame_to_body.trans hst_brk).trans hst_end
                iexact Hacc_n
              · iintro %_ %_ %_ Hfalse; icases Hfalse with %hf; exact hf.elim
        · iintro %th_brk %st_aft %hst_aft ⟨%hsame_1, Hacc1⟩
          iapply last_nil; dsimp only [LAstPost.switchBranch, Q_join, acc_ptr]; simp only [↓reduceIte]
          isplitr
          · ipureintro; exact hsame_1.trans hst_aft
          iexact Hacc1
      · iapply htail_pf $$ Hlp0_fr1 Hlp2_fr1 Htok_ret Hret_uninit Htok_arg Ha1_pts Htok Htok2

private theorem smoke_toggle_hpre {GF : BundledGFunctors} (b : Bool) (mfn : Function) (hmfn : mfn = smokeMfn) :
    ∀ (_γt : LLBCThreadId) (args : Specr.SpecList (MrValue × Ty)),
      (iprop(⌜args = [(Value.Bool b, Ty.Bool)]⌝) : IProp GF) ⊢@{IProp GF} ⌜args = [(Value.Bool b, Ty.Bool)]⌝ ∗
        ⌜∀ loc cval cty, (loc, cval, cty) ∈ List.zip mfn.args args → mfn.locals.get loc = some cty⌝ := by
  intro _ args; iintro %heq; isplitr; · ipureintro; exact heq
  ipureintro; intro loc cval cty hmem; subst heq hmfn; simp [smokeMfn] at hmem ⊢; rcases hmem with ⟨rfl, rfl, rfl⟩; cbv

private theorem smoke_toggle_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (TermPost : TerminationInfo → IProp GF) (b : Bool) :
    ⊢ lfn_spec smokePc TermPost smokeMfn
        { Pre := fun _ args => iprop(⌜args = [(Value.Bool b, Ty.Bool)]⌝)
          Post := fun _ rv => iprop(⌜rv = Value.Int (if b then 1 else 2)⌝) } := by
  let sem := smokeSem GF; let κ := smokeKappa GF
  last_let_ctx ctx := κ smokeTbl smokeCrate 8 smokeFunDecl smokePolyFun smokeMfn
  last_enter_1arg ctx
  · intro ci ret_ptr arg_ptr₁ v₁ ty₁ fr0 st0; iintro %hst %hpre Hret Ha₁ Htok
    iapply (smoke_toggle_hbody TermPost b ci ret_ptr arg_ptr₁ v₁ ty₁ fr0 st0) $$ [] [] Hret Ha₁ Htok
    · ipureintro; exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1⟩
    · ipureintro; exact hpre
  · exact smoke_toggle_hpre b ctx.mfn rfl

private theorem smoke_toggle_last_enter {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (TermPost : TerminationInfo → IProp GF) (b : Bool) :
    ⊢ lfn_spec smokePc TermPost smokeMfn
        { Pre := fun _ args => iprop(⌜args = [(Value.Bool b, Ty.Bool)]⌝)
          Post := fun _ rv => iprop(⌜rv = Value.Int (if b then 1 else 2)⌝) } := by
  let sem := smokeSem GF; let κ := smokeKappa GF
  last_let_ctx ctx := κ smokeTbl smokeCrate 8 smokeFunDecl smokePolyFun smokeMfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args fr0 st0; iintro %hst %hpre Hret Hargs Htok
    rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, _⟩
    rcases list_eq_singleton_of_length h1 with ⟨p₁, rfl⟩; rcases list_eq_singleton_of_length h2 with ⟨⟨v₁, ty₁⟩, rfl⟩
    have ha : ctx.mfn.args = [{ raw := mkName 1 }] := rfl; rw [ha] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
    ihave Ha₁ := live_frame_args_pts_1 ha smokePc.env fr0 p₁ v₁ ty₁ $$ Hargs
    iapply (smoke_toggle_hbody TermPost b ci ret_ptr p₁ v₁ ty₁ fr0 st0) $$ [] [] Hret Ha₁ Htok
    · ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort⟩
    · ipureintro; exact hpre
  · exact smoke_toggle_hpre b ctx.mfn rfl

private theorem smoke_toggle_loeb_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (TermPost : TerminationInfo → IProp GF) (b : Bool) :
    ⊢ lfn_spec smokePc TermPost smokeMfn
        { Pre := fun _ args => iprop(⌜args = [(Value.Bool b, Ty.Bool)]⌝)
          Post := fun _ rv => iprop(⌜rv = Value.Int (if b then 1 else 2)⌝) } := by
  let sem := smokeSem GF; let κ := smokeKappa GF
  last_let_ctx ctx := κ smokeTbl smokeCrate 8 smokeFunDecl smokePolyFun smokeMfn; last_enter_loeb ctx
  · iintro %ci %ret_ptr %arg_ptrs %args %fr0 %st0 %hst %hpre Hret Hargs Htok; iclear IH
    rcases hst with ⟨heq, hfn, hpop, hext, h1, h2, hperm, hsort, _⟩
    rcases list_eq_singleton_of_length h1 with ⟨p₁, rfl⟩; rcases list_eq_singleton_of_length h2 with ⟨⟨v₁, ty₁⟩, rfl⟩
    have ha : ctx.mfn.args = [{ raw := mkName 1 }] := rfl; rw [ha] at hperm; simp only [List.zip_cons_cons, List.zip_nil_left] at hperm
    ihave Ha₁ := live_frame_args_pts_1 ha smokePc.env fr0 p₁ v₁ ty₁ $$ Hargs
    iapply (smoke_toggle_hbody TermPost b ci ret_ptr p₁ v₁ ty₁ fr0 st0) $$ [] [] Hret Ha₁ Htok
    · ipureintro; exact ⟨heq, hfn, hpop, hext, hperm, hsort⟩
    · ipureintro; exact hpre
  · exact smoke_toggle_hpre b ctx.mfn rfl
private noncomputable def smokeRegCtx {hlc : HasLC} (GF : BundledGFunctors)
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] :
    AstFunCtx X86_64 GF smokePc (smokeSem GF) := by
  last_mk_ctx (smokeKappa GF) smokeTbl smokeCrate 8 smokeRegFunDecl smokeRegPolyFun smokeRegMfn

private def smokeEmptyGA : MiniRust.LLBC.GenericArgs := { types := [], constGenerics := [], traitRefs := [] }
private def smokeDropPl : MiniRust.LLBC.Place := { kind := .Local 2, ty := .Ref (.Scalar (.Integer (.Unsigned .U64))) .Mut }
private def smokeDropFp : MiniRust.LLBC.FnPtr := .mk (.Trait (.mk (.BuiltinOrAuto true [] [] false) 0 smokeEmptyGA) 0) smokeEmptyGA

private theorem smoke_reg_drop_noop {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (TermPost : TerminationInfo → IProp GF) (ci : AstCallerInfo X86_64 (smokeRegCtx GF)) (F : CoPset)
    (rest : List MiniRust.LLBC.Statement) (post : LAstPost X86_64 GF)
    (st : AstState X86_64 (smokeRegCtx GF) ci (.Drop smokeDropPl smokeDropFp .Precise { statements := [] } :: rest)) :
    (∀ mPlace callee mmPlace, ⌜PlaceLowers (smokeRegCtx GF).krate (smokeRegCtx GF).ptrSize smokePc.bundle smokeDropPl mPlace ∧
        FnPtrLowers (smokeRegCtx GF).krate (smokeRegCtx GF).ptrSize smokePc.bundle smokeDropFp callee ∧
        PlaceInstCore X86_64 smokePc.bundle smokePc.env.prog (smokeRegCtx GF).tbl (smokeRegCtx GF).κ.monoEnv true mPlace mmPlace⌝ -∗
      LPlaceWP (smokeRegCtx GF).κ ci.γt ci.γf (threadWP smokePc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
        (fun _ _ => iprop(∀ st' : AstState X86_64 (smokeRegCtx GF) ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
          LAstWP (smokeRegCtx GF) ci TermPost F rest post st'))) ⊢@{IProp GF}
      LAstWP (smokeRegCtx GF) ci TermPost F _ post st := by
  iintro H; last_drop_noop; iexact H

end AstTacticsSmokeTest

end LLBC
