/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.GenericsAndContainersDefs

/-!
# Showcase #3 Companion: Polymorphic `first_of_two<T: Copy>` & Dynamic `dyn Eval` Dispatch (`containers.llbc`)

Companion module to `GenericsAndContainersDefs.lean`, `GenericsAndContainersLoops.lean`, and
`GenericsAndContainers.lean`, verifying **100% on the structured LLBC AST** via `LAstWP` / `AstTactics`
(`Proofs.LLBC.AstWP` & `Proofs.LLBC.AstTactics`, zero raw CFG basic-block ID stepping):

1. **Polymorphic `first_of_two<T: Copy>(arr: [T; 2]) -> T`** (`fun[1]`):
   - Genuinely polymorphic `SemTyInterp`-quantified specification `firstOfTwo_poly_lfn_wp`,
     parameterized over arbitrary `(o : LayoutOracle)` (`pc.bundle = { containersBundle with oracle := o, ... }`),
     arbitrary `I : SemTyInterp X86_64 GF pc`, arbitrary `tbl : MonoTables`, and arbitrary
     `mfn : Function` satisfying `StandardFunInst`.
   - Concrete `NonZeroU64` instantiation `firstOfTwo_nonZeroU64_lfn_spec`.
2. **`Eval` Trait Implementations & Dynamic VTable Dispatch**:
   - `<ConstVal as Eval>::eval(&self) -> u64` (`constValEval_lfn_spec`, `fun[11]`).
   - `<DoubleVal as Eval>::eval(&self) -> u64` (`doubleValEval_lfn_spec`, `fun[12]`).
   - `VTableMethod` shims (`constValVtShim_lfn_spec` `fun[38]`, `doubleValVtShim_lfn_spec` `fun[40]`).
   - `eval_dyn(e: &dyn Eval) -> u64` (`evalDyn_lfn_spec`, `fun[4]`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

local stepindex Nat

namespace LLBC.Showcases.GenericsAndContainers

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Showcases

/-! ## Section 1: Polymorphic `first_of_two<T: Copy>(arr: [T; 2]) -> T` & `NonZeroU64` Corollary -/

section GcPolyKernelRfl

open Lean Meta Elab Tactic Command

elab "gc_kernel_rfl" : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let rawGoal ← instantiateMVars (← mvarId.getType)
    let goal ← instantiateMVars (← Meta.zetaReduce rawGoal)
    if !goal.isAppOfArity ``Eq 3 then
      throwTacticEx `gc_kernel_rfl mvarId m!"expected equality goal, got {goal}"
    let lctx ← getLCtx
    let fvars : Array Expr := lctx.decls.toList.foldl (fun acc d? =>
      match d? with
      | some d =>
        if Bool.or d.isLet (Bool.or d.isImplementationDetail d.isAuxDecl) then acc
        else if goal.containsFVar d.fvarId then acc.push d.toExpr
        else acc
      | none => acc) #[]
    let lvls := goal.getAppFn.constLevels!
    let eqArgs := goal.getAppArgs
    let pfBody := mkApp2 (mkConst ``Eq.refl lvls) eqArgs[0]! eqArgs[2]!
    let genTy ← instantiateMVars (← mkForallFVars fvars goal)
    let genPf ← instantiateMVars (← mkLambdaFVars fvars pfBody)
    let lvlParams := (collectLevelParams {} genTy).params.toList
    let auxName ← mkAuxDeclName `_gc_krfl
    addDecl (.thmDecl {
      name := auxName
      levelParams := lvlParams
      type := genTy
      value := genPf
    })
    let cst := mkConst auxName (lvlParams.map Level.param)
    let hint ← mkExpectedTypeHint (mkAppN cst fvars) rawGoal
    mvarId.assign hint

elab "gc_prove_lowered_bundle " baseBundle:term:max : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  if !goalType.isAppOfArity ``LLBC.AstFunLowered 5 then
    throwError "gc_prove_lowered_bundle: expected `AstFunLowered ...`, got {goalType}"
  let args := goalType.getAppArgs
  let baseE ← Term.elabTerm baseBundle (some (mkConst ``MiniRust.Poly.PolyBundle))
  let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunCert?)
    #[args[0]!, args[1]!, baseE, args[3]!, args[4]!, mkNatLit 1024]
  let env ← getEnv
  let rec normCtor (fuel : Nat) (e : Expr) : MetaM Expr := do
    match fuel with
    | 0 => return e
    | fuel' + 1 =>
      if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
      let w ← match Lean.Kernel.whnf env {} e with
        | .ok w => pure w
        | .error err => throwError "Kernel.whnf failed: {err.toMessageData (← getOptions)}"
      let fn := w.getAppFn
      if fn.isConst then
        if let some (.ctorInfo cv) := env.find? fn.constName! then
          let mut a := w.getAppArgs
          for i in [cv.numParams : a.size] do
            a := a.set! i (← normCtor fuel' a[i]!)
          return mkAppN fn a
      return w
  let optCertExpr ← normCtor 2048 synthExpr
  if !optCertExpr.isAppOfArity ``Option.some 2 then
    throwError "gc_prove_lowered_bundle: `buildAstFunCert?` failed"
  let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
  evalTactic (← `(tactic| exact LLBC.checkAstFunLowers_sound (cert := $certStx) (by gc_kernel_rfl)))

elab "gc_def_sb " sbId:ident hsbId:ident " := " fd:term : command =>
  Command.liftTermElabM do
    let fdE ← Term.elabTerm fd (some (mkConst ``MiniRust.LLBC.FunDecl))
    Term.synthesizeSyntheticMVarsNoPostponing
    let fdE ← instantiateMVars fdE
    let bodyOpt := mkApp (mkConst ``MiniRust.LLBC.FunDecl.body) fdE
    let env ← getEnv
    let shouldRecurseCtor (n : Lean.Name) : Bool :=
      Bool.or (n == ``Option.some)
        (Bool.or (n == ``List.cons)
          (Bool.or (n == ``Prod.mk)
            ((`MiniRust.LLBC).isPrefixOf n)))
    let rec normCtor (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => return e
      | fuel' + 1 =>
        if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
        let w ← match Lean.Kernel.whnf env {} e with
          | .ok w => pure w
          | .error err => throwError "Kernel.whnf failed: {err.toMessageData (← getOptions)}"
        if Bool.or w.isLit w.isSort then return w
        if w.isAppOfArity ``Nat.succ 1 then
          if let .lit (.natVal k) := w.appArg! then
            return mkNatLit (k + 1)
          return w
        if w.isAppOfArity ``Int.ofNat 1 then
          let inner ← normCtor fuel' w.appArg!
          return mkApp (mkConst ``Int.ofNat) inner
        if w.isAppOfArity ``Int.negSucc 1 then
          let inner ← normCtor fuel' w.appArg!
          return mkApp (mkConst ``Int.negSucc) inner
        if w.isAppOfArity ``String.mk 1 then
          if let .lit (.strVal s) := e then
            return mkStrLit s
          return w
        let fn := w.getAppFn
        if fn.isConst then
          let cname := fn.constName!
          if shouldRecurseCtor cname then
            if let some (.ctorInfo cv) := env.find? cname then
              let mut a := w.getAppArgs
              for i in [cv.numParams : a.size] do
                a := a.set! i (← normCtor fuel' a[i]!)
              return mkAppN fn a
        return w
    let optSb ← normCtor 2048 bodyOpt
    if !optSb.isAppOfArity ``Option.some 2 then
      throwError "gc_def_sb: `{fd}.body` did not reduce to `some sb`"
    let sbExpr := optSb.getAppArgs[1]!
    let currNs ← getCurrNamespace
    let sbFullName := currNs ++ sbId.getId
    let hsbFullName := currNs ++ hsbId.getId
    addDecl (.defnDecl
      { name := sbFullName, levelParams := [], type := mkConst ``MiniRust.LLBC.StructuredBody,
        value := sbExpr, hints := .abbrev, safety := .safe })
    let optSbTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.LLBC.StructuredBody)
    let someSbConst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``MiniRust.LLBC.StructuredBody) (mkConst sbFullName)
    addDecl (.thmDecl
      { name := hsbFullName, levelParams := [],
        type := mkApp3 (mkConst ``Eq [Level.one]) optSbTy bodyOpt someSbConst,
        value := mkApp2 (mkConst ``Eq.refl [Level.one]) optSbTy someSbConst })

end GcPolyKernelRfl

macro "gc_eq" : tactic => `(tactic| gc_kernel_rfl)

@[reducible] def gcSbLocalTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.locals[idx]? with | some l => l.ty | none => .Never
@[reducible] def gcSbLocalDerefTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match gcSbLocalTy sb idx with | .Ref p _ _ => p | t => t
@[reducible] def gcSbCallFp (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.FnPtr :=
  match sb.body.statements[idx]? with
  | some (.Call { func := .Regular fp, .. } _ _) => fp
  | _ => { kind := .Fun 0, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] } }
@[reducible] def gcSbCallUw (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Block :=
  match sb.body.statements[idx]? with | some (.Call _ _ uw) => uw | _ => ⟨[]⟩
@[reducible] def gcSbAssignCopyTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.UnaryOp _ (.Copy p))) => p.ty
  | _ => .Never

theorem gc_regularDirectCall_of_check
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    (ctx : AstFunCtx X86_64 GF pc0 sem)
    {fp : MiniRust.LLBC.FnPtr} {calleeName : FnName}
    (hchk : checkAllLoweredCalleesResolveTo containersCrate containersProgBundle ctx.tbl ctx.κ.monoEnv fp calleeName = true) :
    RegularDirectCall ctx fp := by
  rcases fp with ⟨fk, fg⟩
  cases fk with
  | Fun _ => exact regularDirectCall_of_funId ctx
  | _ => unfold checkAllLoweredCalleesResolveTo gc_allLoweredCallees? at hchk; cases hchk

@[reducible] noncomputable def gcProgCtxOf (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = containersMonoProg) : ProgCtx X86_64 where
  bundle := containersProgBundle
  env := env
  oracleValid := hprog ▸ containersProgBundle_oracleValid
  polyTysWf := hprog ▸ containersProgBundle_polyTysWf
  oracleExact := fun d => hprog ▸ containersProgBundle_oracleExact d
  noCycleStubs := containersProgBundle_noCycleStubs

theorem gc_get_eq_some_getD {α : Type} {o : Option α} {d : α}
    (h : o.isSome = true) : o = some (o.getD d) := by
  cases hb : o with
  | none => rw [hb] at h; cases h
  | some _ => rfl

theorem gc_mem_of_any_beq {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α}
    (h : (xs.any (· == x)) = true) : x ∈ xs := by
  obtain ⟨y, hmem, hy⟩ := List.any_eq_true.mp h
  exact (beq_iff_eq.mp hy) ▸ hmem

def gcOptBbEqPoly (o : Option BasicBlock) (bb : BasicBlock) : Bool :=
  match o with
  | some b => b.statements == bb.statements && b.terminator == bb.terminator && b.kind == bb.kind
  | none => false

theorem gcOptBbEqPoly_sound {o : Option BasicBlock} {bb : BasicBlock}
    (h : gcOptBbEqPoly o bb = true) : o = some bb := by
  cases o with
  | none => cases h
  | some b =>
    rcases b with ⟨ss, tm, kd⟩; rcases bb with ⟨ss', tm', kd'⟩
    simp only [gcOptBbEqPoly, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, h.2]

private theorem gc_getPolyTy_of_toList {b : PolyBundle} {id : PolyTyId} {d : PolyTyDef}
    (h : b.polyTypes.toList[id]? = some d) : getPolyTy? b id = .ok d := by
  have ha : b.polyTypes[id]? = some d := Array.getElem?_toList.symm.trans h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp ha
  simp [getPolyTy?, hlt, hget, Pure.pure, Except.pure]

private theorem gc_resolvePoly?_typeVar0 {bundle : PolyBundle} {env : MonoEnv}
    {id : PolyTyId} {r0 rty : ResolvedTy} {fuel : Nat} {nst nnt : Bool}
    (hg : getPolyTy? bundle id = .ok (.TypeVar 0 0))
    (hmap : env.tyArgs[0]? = some r0)
    (hres : MiniRust.Poly.resolvePoly? X86_64 bundle env id false (fuel + 1) nst nnt = .ok rty) :
    rty.ty = r0.ty ∧ rty.pointee = r0.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hres
  rw [hg] at hres; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres
  rw [hmap] at hres; dsimp only at hres
  cases hpo : r0.isPointeeOnly with
  | true => rw [hpo] at hres; cases hres
  | false => rw [hpo] at hres; cases hres; exact ⟨rfl, rfl⟩

private theorem gc_resolvePoly?_array_const2 {bundle : PolyBundle} {env : MonoEnv}
    {arrId elemId : PolyTyId} {it : IntType} {r0 rty : ResolvedTy} {fuel : Nat} {nst nnt : Bool}
    (hgA : getPolyTy? bundle arrId = .ok (.Array elemId (.Int 2 it)))
    (hgE : getPolyTy? bundle elemId = .ok (.TypeVar 0 0))
    (hmap : env.tyArgs[0]? = some r0)
    (hres : MiniRust.Poly.resolvePoly? X86_64 bundle env arrId false (fuel + 2) nst nnt = .ok rty) :
    rty.ty = .Array r0.ty 2 := by
  unfold MiniRust.Poly.resolvePoly? at hres
  rw [hgA] at hres
  dsimp only [MiniRust.Poly.resolveConstInt?, bind, Except.bind, Pure.pure, Except.pure] at hres
  rw [ite_eq_right (by decide : ¬((2 : Int) < 0)),
    show (Bool.or false ((2 : Int) == 0)) = false from rfl] at hres
  cases hx : MiniRust.Poly.resolvePoly? X86_64 bundle env elemId false (fuel + 1) nst nnt with
  | error _ => rw [hx] at hres; cases hres
  | ok rE =>
    rw [hx] at hres
    have hre_ty := (gc_resolvePoly?_typeVar0 hgE hmap hx).1
    dsimp only at hres
    cases hlay : (Ty.Array rE.ty 2).layout? X86_64 with
    | none => rw [hlay] at hres; cases hres
    | some alay =>
      rw [hlay] at hres; dsimp only at hres
      cases alay with
      | Sized arrSz arrAl =>
        dsimp only at hres
        by_cases hv : (!Target.validSize X86_64 arrSz) = true
        · rw [ite_eq_left hv] at hres; cases hres
        · rw [ite_eq_right hv] at hres
          cases hpl : rE.pointee.layout <;> rw [hpl] at hres <;> try (cases hres; done)
          cases huc : rE.pointee.unsafe_cells <;> rw [huc] at hres <;> try (cases hres; done)
          dsimp only at hres
          injection hres with hr; rw [← hr, hre_ty]
      | Slice _ _ | TraitObject _ | Tuple _ _ => cases hres

section PolymorphicFirstOfTwo

/-- Lowering certificate for `first_of_two<T: Copy>`, valid over
    `{ containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo }`
    for every `(o, poc, hpo)` because `AstFunLowered` is independent of `bundle.oracle` and pointee closures. -/
theorem firstOfTwo_lowered :
    AstFunLowered containersCrate 8 containersBundle firstOfTwoFd firstOfTwoPf := by
  gc_prove_lowered

theorem firstOfTwo_lowered_withOracle (o : LayoutOracle)
    (poc : Array Nat := containersBundle.pointeeOnlyClosure)
    (hpo : Bool := containersBundle.hasPointeeOnly) :
    AstFunLowered containersCrate 8
      { containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo }
      firstOfTwoFd firstOfTwoPf := by
  gc_prove_lowered_bundle containersBundle

noncomputable def firstOfTwoSb : MiniRust.LLBC.StructuredBody :=
  firstOfTwoFd.body.get (by decide +kernel)

theorem firstOfTwo_noDrop :
    firstOfTwoPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := by
  decide +kernel

/-- Polymorphic specification for `first_of_two<T: Copy>(arr: [T; 2]) -> T` quantified over any
    semantic type interpretation `I : SemTyInterp X86_64 GF pc` at type variable `0`. -/
noncomputable def firstOfTwoPolySpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (I : SemTyInterp X86_64 GF pc)
    (v0 v1 : LLBCVal) (Guard : LLBCVal → IProp GF) : LFnSpec GF where
  Pre := fun γt args => iprop(
    ∃ mv0 mv1 : MrValue,
      ⌜args = [(.Tuple [mv0, mv1], .Array I.resolvedTy.ty 2)] ∧
        v0 ≠ .bot ∧ v1 ≠ .bot ∧
        v0.hasOuterLoan = false ∧ v1.hasOuterLoan = false⌝ ∗
      I.concretizes v0 mv0 ∗
      I.concretizes v1 mv1 ∗
      □ I.ownNoAddr γt v0 ∗
      I.ownNoAddr γt v1 ∗
      Guard v0)
  Post := fun γt rv => iprop(
    I.concretizes v0 rv ∗
    I.ownNoAddr γt v0 ∗
    Guard v0)

/-- Helper: copy-read element `0` out of an array `.Tuple [mv0, mv1]` at `stackPlace id1 ba1` when
    `elemTy` is sized `(sz0, al0)` and `(Ty.Array elemTy 2).Wf X86_64 env.prog`. -/
theorem array2_elem0_pts_acc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (elemTy : MiniRust.Ty)
    (sz0 : Size) (al0 : Align)
    (hwf_arr : (Ty.Array elemTy 2).Wf X86_64 env.prog)
    (hlay0 : elemTy.layout? X86_64 = some (.Sized sz0 al0))
    (id1 : AllocId) (ba1 : Address) (mv0 mv1 : MrValue) :
    live_place_pts X86_64 env (stackPlace id1 ba1) (.own 1) (.Tuple [mv0, mv1]) (.Array elemTy 2) ⊢@{IProp GF}
      live_place_pts X86_64 env (stackPlace id1 ba1) (.own 1) mv0 elemTy ∗
      (live_place_pts X86_64 env (stackPlace id1 ba1) (.own 1) mv0 elemTy -∗
        live_place_pts X86_64 env (stackPlace id1 ba1) (.own 1) (.Tuple [mv0, mv1]) (.Array elemTy 2)) := by
  have hacc := live_place_pts_array_elem_acc_read (T := X86_64) (GF := GF) env
    (stackPlace id1 ba1) (.own 1) [mv0, mv1] elemTy 2 sz0 al0 0 mv0 hwf_arr hlay0 rfl
  have hoff0 : placeOffset (stackPlace id1 ba1) ⟨0 * sz0.raw⟩ = stackPlace id1 ba1 := by
    simp [placeOffset, stackPlace, ThinPointer.widen, Size.bytes]
  simpa only [hoff0] using hacc

private noncomputable def firstOfTwoPt0 : PolyTyId := ((firstOfTwoPf.locals.find? (·.1 == 0)).get (by decide +kernel)).2
private noncomputable def firstOfTwoPt1 : PolyTyId := ((firstOfTwoPf.locals.find? (·.1 == 1)).get (by decide +kernel)).2
private noncomputable def firstOfTwoPt2 : PolyTyId := ((firstOfTwoPf.locals.find? (·.1 == 2)).get (by decide +kernel)).2
private noncomputable def firstOfTwoPt3 : PolyTyId := ((firstOfTwoPf.locals.find? (·.1 == 3)).get (by decide +kernel)).2

private theorem firstOfTwo_noDrop_forall :
    ∀ bid pbb, (bid, pbb) ∈ firstOfTwoPf.blocks → isPolyDropTerm pbb.terminator = false := by
  intro bid pbb hm
  have hall := firstOfTwo_noDrop
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm

private theorem firstOfTwo_getPt0 (o : LayoutOracle) (poc : Array Nat) (hpo : Bool) :
    getPolyTy? { containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo } firstOfTwoPt0 = .ok (.TypeVar 0 0) :=
  gc_getPolyTy_of_toList (by gc_kernel_rfl)
private theorem firstOfTwo_getPt1 (o : LayoutOracle) (poc : Array Nat) (hpo : Bool) :
    getPolyTy? { containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo } firstOfTwoPt1 = .ok (.Array firstOfTwoPt0 (.Int 2 gcU64Int)) :=
  gc_getPolyTy_of_toList (by gc_kernel_rfl)
private theorem firstOfTwo_getPt2 (o : LayoutOracle) (poc : Array Nat) (hpo : Bool) :
    getPolyTy? { containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo } firstOfTwoPt2 = .ok (.Int gcU64Int) :=
  gc_getPolyTy_of_toList (by gc_kernel_rfl)
private theorem firstOfTwo_getPt3 (o : LayoutOracle) (poc : Array Nat) (hpo : Bool) :
    getPolyTy? { containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo } firstOfTwoPt3 = .ok .Bool :=
  gc_getPolyTy_of_toList (by gc_kernel_rfl)

private theorem firstOfTwo_resolveUsize {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {pt : PolyTyId}
    (hlow : TyLowers krate 8 bundle (.Scalar (.Integer (.Unsigned .Usize))) pt) :
    resolvePolyTy? X86_64 bundle env pt = .ok gcU64Ty := by
  have hget : getPolyTy? bundle pt = .ok (.Int gcU64Int) := by
    dsimp only [TyLowers, checkTyLowers] at hlow
    rw [checkTyLowersAux.eq_def] at hlow
    cases hp : bundle.polyTypes[pt]? with
    | none => simp [hp] at hlow
    | some pd =>
      rw [hp] at hlow
      obtain ⟨hlt, hge⟩ := Array.getElem?_eq_some_iff.mp hp
      cases pd <;> try (cases hlow; done)
      next mit =>
        dsimp only at hlow; rw [beq_iff_eq] at hlow; subst hlow
        have hmit : integerTyToMini 8 (.Unsigned .Usize) = gcU64Int := rfl
        rw [hmit] at hge
        simp [getPolyTy?, hlt, hge, Pure.pure, Except.pure]
  unfold resolvePolyTy? MiniRust.Poly.resolvePoly?
  rw [hget]; rfl

private theorem firstOfTwo_placeLowers_index1_2 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {arrTy idxTy elemTy : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {fuel : Nat}
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection { kind := .Local 1, ty := arrTy }
          (.Index (.Copy { kind := .Local 2, ty := idxTy }) false),
        ty := elemTy } mp (fuel + 3) = true) :
    mp = .Index (.Local 1) (.Load (.Local 2)) := by
  unfold checkPlaceLowersAux at hpl
  cases mp with
  | Index mBase mOff =>
    dsimp only at hpl
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl
    rw [gc_placeLowersAux_local hpl.1, gc_opLowersAux_copyLocal hpl.2]
  | Local _ | Global _ _ _ | Deref _ _ | Field _ _ | Downcast _ _ _ =>
    dsimp only at hpl; cases hpl

private theorem firstOfTwo_opLowers_copyIndex1_2 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {arrTy idxTy elemTy : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle
      (.Copy {
        kind := .Projection { kind := .Local 1, ty := arrTy }
          (.Index (.Copy { kind := .Local 2, ty := idxTy }) false),
        ty := elemTy }) mOp) :
    mOp = .Load (.Index (.Local 1) (.Load (.Local 2))) := by
  cases mOp with
  | Load mp =>
    exact congrArg PolyValueExpr.Load (firstOfTwo_placeLowers_index1_2 (fuel := 60) hop)
  | _ => cases hop

/-- Verified polymorphic structured LLBC AST specification for `first_of_two<T: Copy>(arr: [T; 2]) -> T`
    (`fun[1]`), parameterized over arbitrary `(o : LayoutOracle)` (`pc.bundle = { containersBundle with oracle := o }`),
    arbitrary `sem : SemCtx X86_64 GF pc`, arbitrary `κ : InstCtx X86_64 GF pc sem`, arbitrary sized
    `hasNoSafePtrs` semantic type `I : SemTyInterp X86_64 GF pc`, arbitrary `tbl : MonoTables`, and
    arbitrary `mfn : Function` satisfying `StandardFunInst`. -/
theorem firstOfTwo_poly_lfn_wp {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    {o : LayoutOracle} {poc : Array Nat} {hpo : Bool}
    (hbundle : pc.bundle = { containersBundle with oracle := o, pointeeOnlyClosure := poc, hasPointeeOnly := hpo })
    (κ : InstCtx X86_64 GF pc sem) {I : SemTyInterp X86_64 GF pc}
    (hI0 : κ.tyArgs[0]? = some I)
    (hSized0 : I.resolvedTy.pointee.layout.isSized = true)
    (hnsp : I.resolvedTy.ty.hasNoSafePtrs = true)
    {tbl : MonoTables} {mfn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl firstOfTwoPf κ.monoEnv mfn)
    (TermPost : TerminationInfo → IProp GF)
    (v0 v1 : LLBCVal) (Guard : LLBCVal → IProp GF) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn (firstOfTwoPolySpec pc I v0 v1 Guard) := by
  have hlower_pc : AstFunLowered containersCrate 8 pc.bundle firstOfTwoFd firstOfTwoPf := by
    rw [hbundle]; exact firstOfTwo_lowered_withOracle o poc hpo
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl containersCrate 8 firstOfTwoFd firstOfTwoSb firstOfTwoPf mfn
      containers_widePtrWf rfl hlower_pc hstd firstOfTwo_noDrop_forall
  rcases hstd.locals_ok 0 firstOfTwoPt0 (gc_mem_of_any_beq (by decide +kernel)) with ⟨rty0, hres0, hmfn_l0⟩
  rcases hstd.locals_ok 1 firstOfTwoPt1 (gc_mem_of_any_beq (by decide +kernel)) with ⟨rty1, hres1, hmfn_l1⟩
  rcases hstd.locals_ok 2 firstOfTwoPt2 (gc_mem_of_any_beq (by decide +kernel)) with ⟨rty2, hres2, hmfn_l2⟩
  rcases hstd.locals_ok 3 firstOfTwoPt3 (gc_mem_of_any_beq (by decide +kernel)) with ⟨rty3, hres3, hmfn_l3⟩
  have hmap : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by
    dsimp only [InstCtx.monoEnv]; simp [hI0]
  have hg0 : getPolyTy? pc.bundle firstOfTwoPt0 = .ok (.TypeVar 0 0) := by
    rw [hbundle]; exact firstOfTwo_getPt0 o poc hpo
  have hg1 : getPolyTy? pc.bundle firstOfTwoPt1 = .ok (.Array firstOfTwoPt0 (.Int 2 gcU64Int)) := by
    rw [hbundle]; exact firstOfTwo_getPt1 o poc hpo
  have hr0_eq : rty0.ty = I.resolvedTy.ty ∧ rty0.pointee = I.resolvedTy.pointee :=
    gc_resolvePoly?_typeVar0 hg0 hmap hres0
  have hr2_eq : rty2.ty = gcU64Ty := by
    have hg2 : getPolyTy? pc.bundle firstOfTwoPt2 = .ok (.Int gcU64Int) := by
      rw [hbundle]; exact firstOfTwo_getPt2 o poc hpo
    unfold MiniRust.Poly.resolvePoly? at hres2
    rw [hg2] at hres2; cases hres2; rfl
  have hr3_eq : rty3.ty = .Bool := by
    have hg3 : getPolyTy? pc.bundle firstOfTwoPt3 = .ok .Bool := by
      rw [hbundle]; exact firstOfTwo_getPt3 o poc hpo
    unfold MiniRust.Poly.resolvePoly? at hres3
    rw [hg3] at hres3; cases hres3; rfl
  have hr1_eq : rty1.ty = .Array I.resolvedTy.ty 2 :=
    gc_resolvePoly?_array_const2 hg1 hg0 hmap hres1
  rw [hr0_eq.1] at hmfn_l0
  rw [hr1_eq] at hmfn_l1
  rw [hr2_eq] at hmfn_l2
  rw [hr3_eq] at hmfn_l3
  obtain ⟨sz0, al0, hsz0_pt⟩ : ∃ sz0 al0, I.resolvedTy.pointee.layout = .Sized sz0 al0 := by
    cases h : I.resolvedTy.pointee.layout with
    | Sized sz al => exact ⟨sz, al, rfl⟩
    | _ => simp [h, LayoutStrategy.isSized] at hSized0
  have hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0) := by
    rw [I.tyWf.layout_eq, hsz0_pt]
  have hwf0 : I.resolvedTy.ty.Wf X86_64 pc.env.prog := I.tyWf.1
  have hr1_wf := InstCtx.resolvePoly?_wf κ hres1
  have hwf1 : (Ty.Array I.resolvedTy.ty 2).Wf X86_64 pc.env.prog := hr1_eq ▸ hr1_wf.1
  have hnsp1 : (Ty.Array I.resolvedTy.ty 2).hasNoSafePtrs = true := by
    simp [Ty.hasNoSafePtrs, hnsp]
  obtain ⟨sz1, al1, hlay1⟩ : ∃ sz1 al1, (Ty.Array I.resolvedTy.ty 2).layout? X86_64 = some (.Sized sz1 al1) := by
    have hl : (Ty.Array I.resolvedTy.ty 2).layout? X86_64 = some rty1.pointee.layout := by
      rw [← hr1_eq]; exact hr1_wf.layout_eq
    have hl' := hl
    dsimp only [Ty.layout?] at hl'
    rw [hlay0] at hl'
    dsimp only [bind, Option.bind] at hl'
    split at hl'
    · cases hl'
    · injection hl' with hpl; exact ⟨_, _, hl.trans (congrArg some hpl.symm)⟩
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := hstd.args_eq
  have hmfn_ret : ctx.mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
  have hargs_noSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      aty.Wf X86_64 pc.env.prog ∧ aty.hasNoSafePtrs = true := by
    intro loc aty hmem hget
    rw [hmfn_args, List.mem_singleton] at hmem; subst hmem
    change mfn.locals.get ⟨mkName 1⟩ = some aty at hget
    rw [hmfn_l1] at hget; injection hget with haty; subst haty
    exact ⟨hwf1, hnsp1⟩
  change ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn (firstOfTwoPolySpec pc I v0 v1 Guard)
  iapply (lfn_wp_of_AstFun_1arg_noSafePtrs_emp ctx (by rfl) hmfn_args TermPost
    (firstOfTwoPolySpec pc I v0 v1 Guard) hargs_noSafe)
  · intro γt args
    iintro Hpre
    iunfold firstOfTwoPolySpec at Hpre
    icases Hpre with ⟨%mv0, %mv1, %⟨hargs_eq, hne0, hne1, hno0, hno1⟩, Hc0, Hc1, #Hna0, Hna1, Hg⟩
    isplitl [Hc0 Hc1 Hna1 Hg]
    · iunfold firstOfTwoPolySpec
      iexists mv0, mv1
      isplitr; · (ipureintro; exact ⟨hargs_eq, hne0, hne1, hno0, hno1⟩)
      iframe Hc0 Hc1 Hna0 Hna1 Hg
    · ipureintro
      intro loc cval cty hmem
      rw [hmfn_args, hargs_eq] at hmem
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _, rfl⟩
      exact hmfn_l1
  · intro ci ret_ptr p1 v1_arg ty1_arg fr0 st0
    iintro %hp Hpre Hret Ha1 HtokRet
    iunfold firstOfTwoPolySpec at Hpre
    icases Hpre with ⟨%mv0, %mv1, %⟨hargs_eq, _, _, _, _⟩, Hc0, _Hc1, #Hna0, _Hna1, Hg⟩
    injection hargs_eq with hhead _
    rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
    have hret_ty_eq : ci.callee_ret_ty = I.resolvedTy.ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some I.resolvedTy.ty by
        rw [hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0_ret, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, hlay0] at hlay0_ret; cases hlay0_ret
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, hba1_pos, _, hlay1_arg, hba1_inb⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = .Array I.resolvedTy.ty 2 := by
      have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some (.Array I.resolvedTy.ty 2) := by
        rw [hp.2.1]; exact hmfn_l1
      rw [h1] at hfty1; exact (Option.some.inj hfty1).symm
    subst hfty1'
    rw [hlay1] at hlay1_arg; cases hlay1_arg
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz0 al0 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz1 al1 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hloc0_0 : fr0.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← hmfn_ret, ← hp.2.1]; exact hget0
    have hperm0 : fr0.locals.entries.Perm
        [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] := by
      have hpm := hp.2.2.2.2.1
      rwa [hmfn_ret, hret_eq, hp1_eq] at hpm
    have hlocs0 : MainLocals fr0.locals
        [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] :=
      MainLocals.of_perm_sorted hp.2.2.2.2.2.1 hperm0
    have hst0_th : st0.th =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      simpa only [List.append_assoc] using hp.1
    ast_unfold_body
    -- [0] StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl)
    iintro %st1 %hst1
    have hst1_th : st1.th =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } :=
      hst1.trans hst0_th
    -- [1] StorageLive 3 (: bool)
    iapply (gc_step_sl 3 .Bool gcSz1 gcAl1 fr0 hst1_th hp.2.1 hlocs0
      (show Bool.or (3 == 0) (decide (3 ≤ firstOfTwoSb.argCount)) = false by decide +kernel) hmfn_l3
      gc_bool_layout (gc_bool_wf _) rfl)
    iintro %id3 %ba3 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2_th⟩ Htok3 Hun3 #Hinfo3
    -- [2] StorageLive 2 (: usize)
    iapply (gc_step_sl 2 gcU64Ty gcSz8 gcAl8 fr2 hst2_th hfn2 hlocs2
      (show Bool.or (2 == 0) (decide (2 ≤ firstOfTwoSb.argCount)) = false by decide +kernel) hmfn_l2
      gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id2 %ba2 %fr3 %st3 %⟨_, _, _, hfn3, hlocs3, hst3_th⟩ Htok2 Hun2 #Hinfo2
    have hcur3 : st3.th.curFrame = .ret fr3 := by rw [hst3_th, Thread.curFrame_append_singleton]
    ihave #Hlp2_3 := gc_localPlace_of_allocInfo fr3 2 id2 ba2 gcU64Ty gcSz8 gcAl8
      (hfn3 ▸ hmfn_l2) (hlocs3.get (by simp)) $$ Hinfo2
    -- [3] _2 := 0usize
    iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
    have hmD3 := gc_placeLowers_local hpl3; subst hmD3
    have hmmD3 := gc_placeInst_local hpi3; subst hmmD3
    obtain ⟨pt_u3, hmR3, htyl_u3⟩ := gc_opLowers_constInt hrl3; subst hmR3
    have hmmR3 := gc_valueInst_constInt (firstOfTwo_resolveUsize htyl_u3) rfl hvi3; subst hmmR3
    ihave Hpl2_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st3.th fr3 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hcur3 $$ Hlp2_3
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun2 Hun3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hpl2_wp
    iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩; subst hpd3 htyd3
    ihave Hc0_wp := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := ci.entryMask) st3.th 0 (.Int gcU64Int) $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun2 Hun3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hc0_wp
    iintro %vc3 %tyc3 ⟨%hvc3, %htyc3⟩; subst hvc3 htyc3
    isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩)
    isplitl [Hun2]; · iexact Hun2
    isplitr; · (unfold val_valid gcU64Ty; ipureintro; decide)
    rw [show (Bool.and _ (!tyDefinitelyNoRetag ctx.krate (.Scalar (.Integer (.Unsigned .Usize))))) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp2 %st4 %hsr4
    rcases gc_sameRuntime_frame hsr4 hst3_th with ⟨fr4, hst4_th, hfn4, hloc4⟩
    have hfn4_ctx : fr4.func = ctx.mfn := hfn4.trans hfn3
    have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
    have hcur4 : st4.th.curFrame = .ret fr4 := by rw [hst4_th, Thread.curFrame_append_singleton]
    ihave #Hlp3_4 := gc_localPlace_of_allocInfo fr4 3 id3 ba3 .Bool gcSz1 gcAl1
      (hfn4_ctx ▸ hmfn_l3) (hlocs4.get (by simp)) $$ Hinfo3
    ihave #Hlp2_4 := gc_localPlace_of_allocInfo fr4 2 id2 ba2 gcU64Ty gcSz8 gcAl8
      (hfn4_ctx ▸ hmfn_l2) (hlocs4.get (by simp)) $$ Hinfo2
    -- [4] _3 := Copy(_2) < 2usize
    iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mD4 %mR4 %mmD4 %mmR4 %⟨hpl4, hrl4, hpi4, hvi4⟩
    have hmD4 := gc_placeLowers_local hpl4; subst hmD4
    have hmmD4 := gc_placeInst_local hpi4; subst hmmD4
    have hmR4_inv : ∃ pt_u4, mR4 = .BinOp (.Rel .Lt) (.Load (.Local 2)) (.Constant (.Int 2 gcU64Int) pt_u4) ∧
        TyLowers ctx.krate ctx.ptrSize pc.bundle (.Scalar (.Integer (.Unsigned .Usize))) pt_u4 := by
      dsimp only [RvalueLowers, checkRvalueLowers] at hrl4
      cases mR4 with
      | BinOp pbo ml mr =>
        dsimp only [operandTy, unwrapPatternTy] at hrl4
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl4
        have hpbo : pbo = .Rel .Lt := by
          cases pbo with
          | Rel r => cases r <;> first | rfl | (have h := hrl4.1; cases h)
          | _ => have h := hrl4.1; cases h
        subst hpbo
        rw [gc_opLowers_copyLocal hrl4.2.1]
        obtain ⟨pt_u4, hmr, htyl4⟩ := gc_opLowers_constInt hrl4.2.2
        exact ⟨pt_u4, congrArg (PolyValueExpr.BinOp (.Rel .Lt) (.Load (.Local 2))) hmr, htyl4⟩
      | _ => dsimp only at hrl4; cases hrl4
    rcases hmR4_inv with ⟨pt_u4, rfl, htyl_u4⟩
    have hmmR4 : mmR4 = .BinOp (.Rel .Lt) (.Load (.Local ⟨mkName 2⟩)) (.Constant (.Int 2) gcU64Ty) := by
      cases hvi4 with
      | binOp _ _ _ ml mr _ hvl hvr hlow =>
        rw [gc_valueInst_loadLocal hvl, gc_valueInst_constInt (firstOfTwo_resolveUsize htyl_u4) rfl hvr] at hlow
        injection hlow with h; exact h.symm
    subst hmmR4
    ihave Hpl3_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st4.th fr4 3 id3 ba3 .Bool gcSz1 gcAl1 hcur4 $$ Hlp3_4
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hp2 Hun3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hpl3_wp
    iintro %pd4 %tyd4 ⟨%hpd4, %htyd4⟩; subst hpd4 htyd4
    iapply (lval_binOp_rel_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F₂ := ci.entryMask) st4.th .Lt (.Load (.Local ⟨mkName 2⟩)) (.Constant (.Int 2) gcU64Ty) _
      iprop(localPlace X86_64 fr4 2 id2 ba2 gcU64Ty gcSz8 gcAl8 ∗
        alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz0 al0 ∗
        alloc_info (T := X86_64) id1 .Stack p1.addr sz1 al1 ∗
        alloc_info (T := X86_64) id2 .Stack ba2 gcSz8 gcAl8 ∗
        alloc_info (T := X86_64) id3 .Stack ba3 gcSz1 gcAl1 ∗
        □ I.ownNoAddr ci.γt v0 ∗
        live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int 0) gcU64Ty ∗
        live_place_pts_uninit X86_64 pc.env (stackPlace id3 ba3) (.own 1) .Bool ∗
        live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) I.resolvedTy.ty ∗
        live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) (.Tuple [mv0, mv1]) (.Array I.resolvedTy.ty 2) ∗
        stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
        stackSlotTok X86_64 id1 .Stack p1.addr sz1 al1 ∗
        stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 ∗
        stackSlotTok X86_64 id3 .Stack ba3 gcSz1 gcAl1 ∗
        AstRetToken ctx ci TermPost ((firstOfTwoPolySpec pc I v0 v1 Guard).Post ci.γt) ∗
        I.concretizes v0 mv0 ∗ Guard v0))
    · iintro ⟨#Hlp2_4, #Hinfo0, #Hinfo1, #Hinfo2, #Hinfo3, #Hna0, Hp2, Hun3, Hun0, Hp1, Htok0, Htok1, Htok2, Htok3, HtokRet, Hc0, Hg⟩
      ihave Hlv2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st4.th fr4 2 id2 ba2 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int 0) hcur4 (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp2_4 Hp2
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hun3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hlv2
      iintro %vl4 %tyl4 ⟨⟨%hvl4, %htyl4⟩, Hp2⟩; subst hvl4 htyl4
      ihave Hrv4 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := ci.entryMask) st4.th 2 gcU64Ty $$ []; · itrivial
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hp2 Hun3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hrv4
      iintro %vr4 %tyr4 ⟨%hvr4, _⟩; subst hvr4
      iexists gcU64Int, 0, 2
      isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
      dsimp only [GlobalEnv.evalRelOp, compare, compareOfLessAndEq]
      isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_bool_wf _, gc_bool_noSafePtrs⟩)
      isplitl [Hun3]; · iexact Hun3
      isplitr; · (unfold val_valid; itrivial)
      rw [show (Bool.and _ (!tyDefinitelyNoRetag ctx.krate (.Scalar .Bool))) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show ((if (0 : Int) < 2 then Ordering.lt else if (0 : Int) = 2 then Ordering.eq else Ordering.gt) == Ordering.lt) = true from rfl]
      iintro Hp3 %st5 %hsr5
      rcases gc_sameRuntime_frame hsr5 hst4_th with ⟨fr5, hst5_th, hfn5, hloc5⟩
      have hfn5_ctx : fr5.func = ctx.mfn := hfn5.trans hfn4_ctx
      have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4
      have hcur5 : st5.th.curFrame = .ret fr5 := by rw [hst5_th, Thread.curFrame_append_singleton]
      ihave #Hlp3_5 := gc_localPlace_of_allocInfo fr5 3 id3 ba3 .Bool gcSz1 gcAl1
        (hfn5_ctx ▸ hmfn_l3) (hlocs5.get (by simp)) $$ Hinfo3
      -- [5] Assert(Move(_3) == true)
      iapply last_assert'
      iintro %mCond %mmCond %⟨hcond_l, hcond_i⟩
      have hmCond := gc_opLowers_moveLocal hcond_l; subst hmCond
      have hmmCond := gc_valueInst_loadLocal hcond_i; subst hmmCond
      ihave Hlv3 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st5.th fr5 3 id3 ba3 .Bool gcSz1 gcAl1 (.own 1) (.Bool true) hcur5 (gc_bool_wf _) gc_bool_noSafePtrs $$ Hlp3_5 Hp3
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hp2 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hlv3
      iintro %vb5 %tyb5 ⟨⟨%hvb5, %htyb5⟩, Hp3⟩; subst hvb5 htyb5
      iexists true; isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
      iintro %st6 %hsr6
      rcases gc_sameRuntime_frame hsr6 hst5_th with ⟨fr6, hst6_th, hfn6, hloc6⟩
      have hfn6_ctx : fr6.func = ctx.mfn := hfn6.trans hfn5_ctx
      have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
      have hcur6 : st6.th.curFrame = .ret fr6 := by rw [hst6_th, Thread.curFrame_append_singleton]
      ihave #Hlp0_6 := gc_localPlace_of_allocInfo fr6 0 id0 ret_ptr.addr I.resolvedTy.ty sz0 al0
        (hfn6_ctx ▸ hmfn_l0) (hlocs6.get (by simp)) $$ Hinfo0
      ihave #Hlp1_6 := gc_localPlace_of_allocInfo fr6 1 id1 p1.addr (.Array I.resolvedTy.ty 2) sz1 al1
        (hfn6_ctx ▸ hmfn_l1) (hlocs6.get (by simp)) $$ Hinfo1
      ihave #Hlp2_6 := gc_localPlace_of_allocInfo fr6 2 id2 ba2 gcU64Ty gcSz8 gcAl8
        (hfn6_ctx ▸ hmfn_l2) (hlocs6.get (by simp)) $$ Hinfo2
      -- [6] _0 := Copy(_1[Copy(_2)])
      iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
      iintro %mD6 %mR6 %mmD6 %mmR6 %⟨hpl6, hrl6, hpi6, hvi6⟩
      have hmD6 := gc_placeLowers_local hpl6; subst hmD6
      have hmmD6 := gc_placeInst_local hpi6; subst hmmD6
      have hmR6 := firstOfTwo_opLowers_copyIndex1_2 hrl6; subst hmR6
      obtain ⟨mmIdxPl, rfl, hpiIdx⟩ : ∃ mmIdxPl, mmR6 = .Load mmIdxPl ∧
          PlaceInst X86_64 pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
            (.Index (.Local 1) (.Load (.Local 2))) mmIdxPl := by
        cases hvi6 with | load _ mmP hp => exact ⟨mmP, rfl, hp⟩
      ihave Hpl0_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st6.th fr6 0 id0 ret_ptr.addr I.resolvedTy.ty sz0 al0 hcur6 $$ Hlp0_6
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hp2 Hp3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hpl0_wp
      iintro %pd6 %tyd6 ⟨%hpd6, %htyd6⟩; subst hpd6 htyd6
      icases array2_elem0_pts_acc pc.env I.resolvedTy.ty sz0 al0 hwf1 hlay0 id1 p1.addr mv0 mv1 $$ Hp1 with
        ⟨Hp1_0, Hclose1⟩
      ihave #Hvv0 := I.concretizes_valid v0 mv0 $$ Hc0
      have hidx_load :
          iprop(localPlace X86_64 fr6 1 id1 p1.addr (.Array I.resolvedTy.ty 2) sz1 al1 ∗
            localPlace X86_64 fr6 2 id2 ba2 gcU64Ty gcSz8 gcAl8 ∗
            live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int 0) gcU64Ty ∗
            live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) mv0 I.resolvedTy.ty) ⊢@{IProp GF}
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
              st6.th (.Load mmIdxPl)
              (fun mv_out ty_out => iprop(⌜mv_out = mv0 ∧ ty_out = I.resolvedTy.ty⌝ ∗
                live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int 0) gcU64Ty ∗
                live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) mv0 I.resolvedTy.ty)) := by
        refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          st6.th mmIdxPl _ _ ?_
        refine lplace_poly_index_array ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₂ := ci.entryMask) st6.th (.Local 1) (.Load (.Local 2)) _ _ hpiIdx ?_
        intro mRoot mIdx hri hvi_idx
        rw [gc_placeInst_local hri, gc_valueInst_loadLocal hvi_idx]
        iintro ⟨#Hlp1_i, #Hlp2_i, Hp2, Hp1_0⟩
        ihave Hpl1_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          st6.th fr6 1 id1 p1.addr (.Array I.resolvedTy.ty 2) sz1 al1 hcur6 $$ Hlp1_i
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
          [Hp2 Hp1_0] Hpl1_wp
        iintro %pr %tyr ⟨%hpr, %htyr⟩; subst hpr htyr
        ihave Hlv2' := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          st6.th fr6 2 id2 ba2 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int 0) hcur6 (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp2_i Hp2
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp1_0] Hlv2'
        iintro %vi %tyi ⟨⟨%hvi_eq, _⟩, Hp2⟩; subst hvi_eq
        have hlay0_ret' : I.resolvedTy.ty.layout X86_64 = .ret (.Sized sz0 al0) :=
          Ty.layout_eq_ret_of_layout? X86_64 I.resolvedTy.ty (.Sized sz0 al0) hlay0
        have hlay1_ret' : (Ty.Array I.resolvedTy.ty 2).layout X86_64 = .ret (.Sized sz1 al1) :=
          Ty.layout_eq_ret_of_layout? X86_64 (Ty.Array I.resolvedTy.ty 2) (.Sized sz1 al1) hlay1
        have hmul0 : sz0.mulM 0 = .ret Size.ZERO := by
          unfold Size.mulM Size.fromBytes
          simp [Size.bytes, Size.ZERO, Option.unwrapM]
          rfl
        have hinb_p1 : SpecInt.inBounds ((stackPlace id1 p1.addr).ptr.thin_pointer.addr + Size.ZERO.bytes)
            .Unsigned (Target.ptrSize X86_64) = true := by
          have hpos1 : 0 < p1.addr := hba1_pos
          have hinb1 : SpecInt.inBounds (p1.addr + sz1.bytes) .Unsigned (Target.ptrSize X86_64) = true := hba1_inb
          have hlo : 0 ≤ p1.addr := Int.le_of_lt hpos1
          have hle : p1.addr ≤ p1.addr + sz1.bytes :=
            Int.le_add_of_nonneg_right (Int.natCast_nonneg sz1.raw)
          simpa [stackPlace, ThinPointer.widen, Size.ZERO, Size.bytes] using
            specInt_inBounds_unsigned_le hlo hle hinb1
        iexists I.resolvedTy.ty, 2, 0, (.Sized sz0 al0), sz0, Size.ZERO, (.Sized sz1 al1), sz1, .discard
        isplitr
        · ipureintro
          refine ⟨rfl, rfl, by decide, by decide, hlay0_ret', rfl, hmul0, hlay1_ret', rfl,
            Nat.zero_le _, by decide, hinb_p1⟩
        isplitr
        · unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial
        iintro _
        have hoff_z : placeOffset (stackPlace id1 p1.addr) Size.ZERO = stackPlace id1 p1.addr := by
          simp [placeOffset, stackPlace, ThinPointer.widen, Size.ZERO, Size.bytes]
        rw [hoff_z]
        iexists (.own 1), mv0
        isplitr; · (ipureintro; exact ⟨hwf0, hnsp⟩)
        isplitl [Hp1_0]; · iexact Hp1_0
        iintro Hp1_0
        isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        iframe Hp2 Hp1_0
      ihave Hload_wp := hidx_load $$ [Hp2 Hp1_0]; · iframe Hlp1_6 Hlp2_6 Hp2 Hp1_0
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hp3 Hun0 Hclose1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg] Hload_wp
      iintro %mv_out %ty_out ⟨⟨%hmv_out, %hty_out⟩, Hp2, Hp1_0⟩; subst mv_out ty_out
      ihave Hp1 := Hclose1 $$ Hp1_0
      isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hwf0, hnsp⟩)
      isplitl [Hun0]; · iexact Hun0
      isplitr; · iexact Hvv0
      have htail7 : ∀ (st7 : AstState X86_64 ctx ci _), Thread.SameRuntime st6.th st7.th →
          I.ownNoAddr ci.γt v0 -∗
          stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 -∗
          live_place_pts X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) mv0 I.resolvedTy.ty -∗
          stackSlotTok X86_64 id1 .Stack p1.addr sz1 al1 -∗
          live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) (.Tuple [mv0, mv1]) (.Array I.resolvedTy.ty 2) -∗
          stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 -∗
          live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int 0) gcU64Ty -∗
          stackSlotTok X86_64 id3 .Stack ba3 gcSz1 gcAl1 -∗
          live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) (.Bool true) .Bool -∗
          AstRetToken ctx ci TermPost ((firstOfTwoPolySpec pc I v0 v1 Guard).Post ci.γt) -∗
          I.concretizes v0 mv0 -∗ Guard v0 -∗
          LAstWP ctx ci TermPost ci.entryMask [.StorageDead 2, .Return] LAstPost.empty st7 := by
        intro st7 hsr7
        iintro Hna0 Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HtokRet Hc0 Hg
        rcases gc_sameRuntime_frame hsr7 hst6_th with ⟨fr7, hst7_th, hfn7, hloc7⟩
        have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
        -- [7] StorageDead 2
        iapply (gc_step_sd_live 2 gcU64Ty gcSz8 gcAl8 fr7 hst7_th (hfn7.trans hfn6_ctx) hlocs7
          (show Bool.or (2 == 0) (decide (2 ≤ firstOfTwoSb.argCount)) = false by decide +kernel) hmfn_l2
          gc_u64_layout (gc_u64_wf _) id2 ba2 (.Int 0) (by simp))
        isplitl [Htok2]; · iexact Htok2
        isplitl [Hp2]; · iexact Hp2
        iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8_th⟩
        simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs8
        -- [8] Return
        have hfr8_last : st8.th.stack.getLast? = some fr8 := by rw [hst8_th]; exact List.getLast?_concat
        let ptr3 : ThinPointer (BasicProvenance Unit) := ⟨ba3, some (id3, ())⟩
        let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨p1.addr, some (id1, ())⟩
        have hperm_ret : fr8.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 3⟩, ptr3), (⟨mkName 1⟩, ptr1)]) := by
          rw [hmfn_ret, hret_eq]
          exact hlocs8.perm.trans (List.Perm.swap _ _ _)
        iapply (last_return_entry (ctx := ctx) (ci := ci)
          (Post := (firstOfTwoPolySpec pc I v0 v1 Guard).Post ci.γt)
          fr8 hfr8_last ret_ptr mv0 id0 sz0 al0 [(⟨mkName 3⟩, ptr3), (⟨mkName 1⟩, ptr1)]
          hperm_ret hprov0 (hret_ty_eq ▸ hlay0) (hret_ty_eq ▸ hwf0) (hret_ty_eq ▸ hnsp))
        isplitl [Htok0]; · iexact Htok0
        isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0)
        isplitl [Htok3 Hp3 Htok1 Hp1]
        · dsimp only [listSep]
          isplitl [Htok3 Hp3]
          · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn ⟨mkName 3⟩ ptr3 id3 gcSz1 gcAl1
              (.Bool true) .Bool hmfn_l3 gc_bool_layout rfl)
            isplitl [Htok3]; · iexact Htok3
            dsimp only [ptr3]; rw [gc_stackPlace_widen_eq]; iexact Hp3
          isplitl [Htok1 Hp1]
          · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 sz1 al1
              (.Tuple [mv0, mv1]) (.Array I.resolvedTy.ty 2) hmfn_l1 hlay1 rfl)
            isplitl [Htok1]; · iexact Htok1
            dsimp only [ptr1]; rw [gc_stackPlace_widen_eq]; iexact Hp1
          · itrivial
        isplitl [HtokRet]; · iexact HtokRet
        dsimp only [firstOfTwoPolySpec]; iframe Hc0 Hna0 Hg
      rw [show (Bool.and _ (!tyDefinitelyNoRetag ctx.krate (.TypeVar { depth := 0, id := 0 }))) = true from rfl]
      simp only [↓reduceIte]
      iintro Hp0
      isplit
      · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩
        have hmmDV := gc_placeInst_local hpiDV; subst hmmDV
        rcases gc_sameRuntime_frame hsrV hst6_th with ⟨frV, hstV_th, hfnV, hlocV⟩
        have hcurV : thV.curFrame = .ret frV := by rw [hstV_th, Thread.curFrame_append_singleton]
        ihave #Hlp0_V := gc_localPlace_of_allocInfo frV 0 id0 ret_ptr.addr I.resolvedTy.ty sz0 al0
          ((hfnV.trans hfn6_ctx) ▸ hmfn_l0) (hlocV ▸ hlocs6.get (by simp)) $$ Hinfo0
        ihave Hpl0_V := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          thV frV 0 id0 ret_ptr.addr I.resolvedTy.ty sz0 al0 hcurV $$ Hlp0_V
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
          [Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HtokRet Hc0 Hg] Hpl0_V
        iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
        isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        isplitl [Hp0]; · iexact Hp0
        iintro Hp0 %st7 %hsr7
        iapply (htail7 st7 hsr7) $$ Hna0 Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HtokRet Hc0 Hg
      · iintro %_ %_ %_ %st7 %hsr7
        iapply (htail7 st7 hsr7) $$ Hna0 Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HtokRet Hc0 Hg
    · iframe Hlp2_4 Hinfo0 Hinfo1 Hinfo2 Hinfo3 Hna0 Hp2 Hun3 Hun0 Hp1 Htok0 Htok1 Htok2 Htok3 HtokRet Hc0 Hg

noncomputable def gcNonZeroU64Resolved : ResolvedTy :=
  (firstOfTwoNzKey.env.tyArgs[0]?).getD
    { ty := gcNonZeroU64Ty, pointee := gcU64Pointee }

theorem gcNonZeroU64Resolved_ty_eq : gcNonZeroU64Resolved.ty = gcNonZeroU64Ty := by gc_eq

theorem gcNonZeroU64Resolved_wf (prog : Program) (hp : prog = containersMonoProg) :
    ResolvedTyWf X86_64 prog gcNonZeroU64Resolved := by
  subst hp
  exact checkResolvedTyWfSimple_sound (by gc_kernel_cbv)

noncomputable def nonZeroU64SemTyInterp {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = containersMonoProg) :
    SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc gcNonZeroU64Resolved
    (gcNonZeroU64Resolved_wf pc.env.prog hpc)
    (by gc_kernel_cbv)
    (fun v mv => ∃ n : UInt64, v = .int (Int.ofNat n.toNat) ∧
      (⊢@{IProp GF} val_valid X86_64 pc.env mv gcNonZeroU64Resolved.ty))
    (fun ⟨_, _, hv⟩ => hv)
    (fun ⟨_, hv, _⟩ => hv ▸ ShareRel.int _)

noncomputable def firstOfTwoNonZeroU64Spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (_n0 _n1 : UInt64) (mv0 mv1 : MrValue) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Tuple [mv0, mv1], .Array gcNonZeroU64Ty 2)]⌝ ∗
    val_valid X86_64 pc.env mv0 gcNonZeroU64Ty ∗
    val_valid X86_64 pc.env mv1 gcNonZeroU64Ty)
  Post := fun _ rv => iprop(⌜rv = mv0⌝ ∗ val_valid X86_64 pc.env rv gcNonZeroU64Ty)

private def checkNoSafePtrsFuel : Nat → MiniRust.Ty → Bool
  | 0, _ => false
  | _ + 1, .Int _ | _ + 1, .Bool | _ + 1, .Union .. => true
  | _ + 1, .Ptr pt => pt.safePointee.isNone
  | f + 1, .PatternedPrim inner _ => checkNoSafePtrsFuel f inner
  | f + 1, .Array elem _ => checkNoSafePtrsFuel f elem
  | f + 1, .Tuple flds _ none => flds.all (fun p => checkNoSafePtrsFuel f p.2)
  | _ + 1, _ => false

private theorem checkNoSafePtrsFuel_sound :
    ∀ (fuel : Nat) (ty : MiniRust.Ty), checkNoSafePtrsFuel fuel ty = true → ty.hasNoSafePtrs = true
  | 0, _, h => by cases h
  | _ + 1, .Int _, _ | _ + 1, .Bool, _ | _ + 1, .Union .., _ => by unfold Ty.hasNoSafePtrs; rfl
  | _ + 1, .Ptr _, h => by unfold Ty.hasNoSafePtrs; exact h
  | f + 1, .PatternedPrim inner _, h => by unfold Ty.hasNoSafePtrs; exact checkNoSafePtrsFuel_sound f inner h
  | f + 1, .Array elem _, h => by unfold Ty.hasNoSafePtrs; exact checkNoSafePtrsFuel_sound f elem h
  | f + 1, .Tuple flds _ none, h => by
    unfold Ty.hasNoSafePtrs; dsimp only [checkNoSafePtrsFuel] at h
    induction flds with
    | nil => unfold Ty.hasNoSafePtrsFields; rfl
    | cons hd tl ih =>
      rcases hd with ⟨off, fty⟩; simp only [List.all_cons, Bool.and_eq_true] at h
      unfold Ty.hasNoSafePtrsFields; simp only [Bool.and_eq_true]
      exact ⟨checkNoSafePtrsFuel_sound f fty h.1, ih h.2⟩
  | _ + 1, .Tuple _ _ (some _), h | _ + 1, .Enum .., h | _ + 1, .Slice _, h | _ + 1, .TraitObject _, h => by cases h

theorem gcNonZeroU64_noSafePtrs : gcNonZeroU64Ty.hasNoSafePtrs = true :=
  checkNoSafePtrsFuel_sound 16 gcNonZeroU64Ty (by gc_kernel_cbv)

/-- Concrete `NonZeroU64` instantiation of polymorphic `firstOfTwo_poly_lfn_wp` at
    `containersProgBundle` and `mfn = firstOfTwoNzMfn`. -/
theorem firstOfTwo_nonZeroU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (_n0 _n1 : UInt64) (mv0 mv1 : MrValue)
    (hv0 : ⊢@{IProp GF} val_valid X86_64 pc.env mv0 gcNonZeroU64Ty)
    (hv1 : ⊢@{IProp GF} val_valid X86_64 pc.env mv1 gcNonZeroU64Ty) :
    ⊢@{IProp GF} lfn_spec pc TermPost firstOfTwoNzMfn
      { Pre := fun _ args => iprop(⌜args = [(.Tuple [mv0, mv1], .Array gcNonZeroU64Ty 2)]⌝)
        Post := fun _ rv => iprop(⌜rv = mv0⌝) } := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog hv0 hv1; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcProgCtxOf env0 rfl
  rw [lfn_spec_env_eq (pc₁ := { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }) (pc₂ := pc0) rfl]
  let I : SemTyInterp X86_64 GF pc0 :=
    mkPrimSemTyInterp pc0 gcNonZeroU64Resolved (gcNonZeroU64Resolved_wf pc0.env.prog rfl) (by gc_kernel_cbv)
      (fun v mv => (v = .int 0 ∧ mv = mv0) ∨ (v = .int 1 ∧ mv = mv1))
      (fun h => by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (rw [gcNonZeroU64Resolved_ty_eq]; assumption))
      (fun h => by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ShareRel.int _)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := { tyArgs := [I], constArgs := [], traitArgs := [] }
  have hstd0 : StandardFunInst X86_64 containersProgBundle containersMonoProg containersTbl firstOfTwoPf
      { tyArgs := [gcNonZeroU64Resolved], constArgs := [], traitArgs := [] } firstOfTwoNzMfn :=
    checkStandardFunInst_sound X86_64 (cert := {}) (by gc_kernel_cbv)
  have hSized_nz : gcNonZeroU64Resolved.pointee.layout.isSized = true := by gc_kernel_cbv
  have hpoly := firstOfTwo_poly_lfn_wp pc0 SemCtx.empty
    (o := containersProgOracle) (poc := #[]) (hpo := false) (by gc_kernel_rfl) κ (I := I) rfl
    (by dsimp only [I, mkPrimSemTyInterp]; exact hSized_nz)
    (by dsimp only [I, mkPrimSemTyInterp]; rw [gcNonZeroU64Resolved_ty_eq]; exact gcNonZeroU64_noSafePtrs)
    (by dsimp only [pc0, gcProgCtxOf, env0, κ, InstCtx.monoEnv, List.map, I, mkPrimSemTyInterp]; exact hstd0)
    TermPost (.int 0) (.int 1) (fun _ => iprop(emp))
  have hpoly_spec : ⊢@{IProp GF} lfn_spec pc0 TermPost firstOfTwoNzMfn
      (firstOfTwoPolySpec pc0 I (.int 0) (.int 1) (fun _ => iprop(emp))) := by unfold lfn_spec; imodintro; exact hpoly
  refine BI.Entails.trans hpoly_spec (lfn_spec_mono pc0 TermPost firstOfTwoNzMfn _ _ ?_ ?_)
  · intro γt args; iintro %hargs_eq; iunfold firstOfTwoPolySpec; iexists mv0, mv1
    rw [show I.resolvedTy.ty = gcNonZeroU64Ty from gcNonZeroU64Resolved_ty_eq]
    isplitr; · (ipureintro; exact ⟨hargs_eq, (fun h => by cases h), (fun h => by cases h), rfl, rfl⟩)
    dsimp only [I, mkPrimSemTyInterp]
    isplitr; · (ipureintro; exact Or.inl ⟨rfl, rfl⟩)
    isplitr; · (ipureintro; exact Or.inr ⟨rfl, rfl⟩)
    isplitr; · (imodintro; ipureintro; exact ⟨mv0, Or.inl ⟨rfl, rfl⟩⟩)
    isplitr; · (ipureintro; exact ⟨mv1, Or.inr ⟨rfl, rfl⟩⟩)
    itrivial
  · intro γt rv; dsimp only [firstOfTwoPolySpec, I, mkPrimSemTyInterp]
    iintro ⟨%hc, _, _⟩; rcases hc with ⟨_, hrv⟩ | ⟨h01, _⟩
    · ipureintro; exact hrv
    · cases h01

end PolymorphicFirstOfTwo

/-! ## Section 2: `<ConstVal as Eval>::eval`, `<DoubleVal as Eval>::eval`, & `eval_dyn` -/

section EvalTraitAndDyn

def gcDynEvalTraitName : TraitName := ⟨mkName 0⟩

private theorem gc_opt_getD_congr {α : Type} {o1 o2 : Option α} {d1 d2 : α}
    (ho : o1 = o2) (hs : o2.isSome = true) : o1.getD d1 = o2.getD d2 := by
  rw [ho]; cases hb : o2 with | none => rw [hb] at hs; cases hs | some _ => rfl

private theorem gc_some_of_getD_ne {α : Type} {o : Option α} {d v : α}
    (heq : o.getD d = v) (hne : d ≠ v) : o = some v := by
  cases o with | none => exact False.elim (hne heq) | some _ => exact congrArg some heq

private noncomputable def gcFastMfn (k : Nat) : Function := (containersMonoProg.functions.get ⟨mkName k⟩).getD mainMfn

private theorem gc_fastMfn_get {nm : FnName} {mfn : Function} {k : Nat}
    (hnm : nm = ⟨mkName k⟩) (hmfn : mfn = gcFastMfn k)
    (hs : (containersMonoProg.functions.get ⟨mkName k⟩).isSome = true) :
    containersMonoProg.functions.get nm = some mfn := by rw [hnm, hmfn]; exact gc_get_eq_some_getD hs

private theorem constValEvalName_eq : constValEvalName = ⟨mkName 26⟩ := by gc_kernel_rfl
private theorem addOverflowU64Name_eq : addOverflowU64Name = ⟨mkName 18⟩ := by gc_kernel_rfl
private theorem doubleValEvalName_eq : doubleValEvalName = ⟨mkName 27⟩ := by gc_kernel_rfl
private theorem constValVtShimName_eq : constValVtShimName = ⟨mkName 10⟩ := by gc_kernel_rfl
private theorem evalDynName_eq : evalDynName = ⟨mkName 13⟩ := by gc_kernel_rfl

private theorem constValEvalMfn_eq : constValEvalMfn = gcFastMfn 26 :=
  gc_opt_getD_congr (congrArg containersMonoProg.functions.get constValEvalName_eq) (by decide +kernel)
private theorem addOverflowU64Mfn_eq : addOverflowU64Mfn = gcFastMfn 18 :=
  gc_opt_getD_congr (congrArg containersMonoProg.functions.get addOverflowU64Name_eq) (by decide +kernel)
private theorem doubleValEvalMfn_eq : doubleValEvalMfn = gcFastMfn 27 :=
  gc_opt_getD_congr (congrArg containersMonoProg.functions.get doubleValEvalName_eq) (by decide +kernel)
private theorem constValVtShimMfn_eq : constValVtShimMfn = gcFastMfn 10 :=
  gc_opt_getD_congr (congrArg containersMonoProg.functions.get constValVtShimName_eq) (by decide +kernel)
private theorem evalDynMfn_eq : evalDynMfn = gcFastMfn 13 :=
  gc_opt_getD_congr (congrArg containersMonoProg.functions.get evalDynName_eq) (by decide +kernel)

private noncomputable def gcRefShrDynEvalTyFast : MiniRust.Ty := ((gcFastMfn 13).locals.get ⟨mkName 1⟩).getD gcUnitTy

private theorem gcRefShrDynEvalTy_fast : gcRefShrDynEvalTy = gcRefShrDynEvalTyFast := by
  unfold gcRefShrDynEvalTy gcRefShrDynEvalTyFast; rw [evalDynMfn_eq]

private def gcCollectIdx {α : Type} (p : α → Bool) : Nat → List α → List Nat
  | _, [] => []
  | i, x :: xs => if p x then i :: gcCollectIdx p (i + 1) xs else gcCollectIdx p (i + 1) xs

private theorem gc_mem_collectIdx_aux {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {off k : Nat} {x : α}, xs[k]? = some x → p x = true → off + k ∈ gcCollectIdx p off xs
  | _ :: _, off, 0, _, h, hp => by
    injection h with hxeq; subst hxeq; rw [Nat.add_zero]; unfold gcCollectIdx; rw [hp]; exact List.mem_cons_self
  | _ :: xs, off, k + 1, _, h, hp => by
    unfold gcCollectIdx; have ih := gc_mem_collectIdx_aux (xs := xs) (off := off + 1) h hp
    rw [show off + 1 + k = off + (k + 1) by omega] at ih
    split; · exact List.mem_cons_of_mem _ ih
    · exact ih

private theorem gc_eq_of_collectIdx_singleton {α : Type} {p : α → Bool} {arr : Array α} {k target : Nat} {x : α}
    (hc : gcCollectIdx p 0 arr.toList = [target]) (h : arr[k]? = some x) (hp : p x = true) : k = target := by
  have hm := gc_mem_collectIdx_aux (off := 0) (Array.getElem?_toList.trans h) hp
  rw [Nat.zero_add, hc, List.mem_singleton] at hm; exact hm

private theorem gc_matchingPolyTysResolve_of_unique {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {target : PolyTyId}
    (huniq : ∀ pt, checkTyLowers containersCrate 8 containersProgBundle ty pt = true → pt = target)
    (hres : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv target = .ok expectedTy) :
    checkAllMatchingPolyTysResolve containersCrate containersProgBundle emptyMonoEnv ty expectedTy = true := by
  unfold checkAllMatchingPolyTysResolve; rw [List.all_eq_true]; intro pt hmem
  rw [huniq pt (List.mem_filter.mp hmem).2, hres]; exact beq_self_eq_true expectedTy

private theorem gc_tyLowers_u64_eq {fuel : Nat} {pt : PolyTyId}
    (h : checkTyLowersAux containersCrate 8 containersProgBundle (.Scalar (.Integer (.Unsigned .U64))) pt (fuel + 1) = true) :
    pt = 0 := by
  unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    exact gc_eq_of_collectIdx_singleton (p := fun | .Int it => it == gcU64Int | _ => false) (by gc_kernel_rfl) hd h

private theorem gc_tyLowers_adt0_eq {did : Nat} {regs : List MiniRust.LLBC.Region} {target : PolyTyId} {fuel : Nat}
    (hc : gcCollectIdx (fun | .Adt d [] [] [] => d == did | _ => false) 0 containersProgBundle.polyTypes.toList = [target])
    {pt : PolyTyId}
    (h : checkTyLowersAux containersCrate 8 containersProgBundle
      (.Adt { id := did, generics := { regions := regs, types := [], constGenerics := [], traitRefs := [] }, builtin := none })
      pt (fuel + 1) = true) : pt = target := by
  unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; dsimp only [List.head?, Option.isSome] at h
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    split at h; · cases h
    split at h; · cases h
    cases d <;> try (cases h; done)
    rename_i d' tA cA trA
    change (((did == d' && _) && _) && _) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, htA⟩, hcA⟩, htrA⟩
    cases tA with
    | cons _ _ => cases htA
    | nil =>
      cases cA with
      | cons _ _ => cases hcA
      | nil =>
        cases trA with
        | cons _ _ => cases htrA
        | nil => exact gc_eq_of_collectIdx_singleton hc hd (by simp)

private theorem gc_tyLowers_refShr_eq {pointee : MiniRust.LLBC.Ty} {reg : MiniRust.LLBC.Region} {subTarget target : PolyTyId}
    (hvt : LLBC.vtablePointeeTraitId? containersCrate pointee = none)
    (hsub : ∀ sub, checkTyLowersAux containersCrate 8 containersProgBundle pointee sub 63 = true → sub = subTarget)
    (hc : gcCollectIdx (fun | .Ref .Immutable s => s == subTarget | _ => false) 0 containersProgBundle.polyTypes.toList = [target])
    {pt : PolyTyId} (h : checkTyLowers containersCrate 8 containersProgBundle (.Ref pointee .Shared reg) pt = true) :
    pt = target := by
  dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    case VTablePtr => dsimp only at h; rw [hvt] at h; cases h
    case Ref mrk sub =>
      dsimp only [refKindToMini] at h; rw [hvt] at h; cases mrk
      · cases h
      · simp only [Bool.and_eq_true] at h
        have hs : sub = subTarget := hsub sub h.2
        exact gc_eq_of_collectIdx_singleton hc hd (by simp [hs])

private theorem gc_tyLowers_dyn0_eq {assocs : List (Nat × Nat × List Nat × Option MiniRust.LLBC.Ty)}
    {clauses : List Nat} {atArgs : List (Option (List MiniRust.LLBC.Ty × List MiniRust.LLBC.ConstExpr))}
    {fuel : Nat} {pt : PolyTyId}
    (h : checkTyLowersAux containersCrate 8 containersProgBundle (.DynTrait (some 0) assocs clauses atArgs) pt (fuel + 1) = true) :
    pt = 555 := by
  unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    rename_i ptid _ _ _ _; dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hptid, _⟩, _⟩, _⟩, _⟩, _⟩; subst ptid
    exact gc_eq_of_collectIdx_singleton (p := fun | .DynTrait 0 _ _ _ _ => true | _ => false) (by gc_kernel_rfl) hd rfl

private theorem gc_tyLowers_rawPtrVt0_eq {pointee : MiniRust.LLBC.Ty} {rk : MiniRust.LLBC.RefKind}
    (hvt : LLBC.vtablePointeeTraitId? containersCrate pointee = some 0) {pt : PolyTyId}
    (h : checkTyLowers containersCrate 8 containersProgBundle (.RawPtr pointee rk) pt = true) : pt = 557 := by
  dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
  cases hd : containersProgBundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    case RawPtr =>
      change ((LLBC.vtablePointeeTraitId? containersCrate pointee).isNone && _) = true at h
      rw [hvt] at h; cases h
    case VTablePtr vtTid =>
      change (LLBC.vtablePointeeTraitId? containersCrate pointee == some vtTid) = true at h
      rw [hvt] at h
      have h0 : vtTid = 0 := Option.some.inj (beq_iff_eq.mp h).symm; subst vtTid
      exact gc_eq_of_collectIdx_singleton (p := fun | .VTablePtr 0 => true | _ => false) (by gc_kernel_rfl) hd rfl

private theorem gc_traitRefLowers_builtin_eq {tid : Nat} {isNoop isClone : Bool}
    {parents : List MiniRust.LLBC.TraitRef} {tg : MiniRust.LLBC.GenericArgs} {target : TraitRefId}
    (hc : gcCollectIdx (fun | .BuiltinOrAuto pt pn ps [] _ _ => pt == tid && pn == isNoop && ps.length == parents.length | _ => false)
      0 containersProgBundle.traitRefs.toList = [target])
    {trId : TraitRefId}
    (h : checkTraitRefLowers containersCrate 8 containersProgBundle
      { kind := .BuiltinOrAuto isNoop parents [] isClone, traitDeclId := tid, traitGenerics := tg } trId = true) :
    trId = target := by
  dsimp only [checkTraitRefLowers] at h; unfold checkTraitRefLowersAux at h
  cases hd : containersProgBundle.traitRefs[trId]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    rename_i ptid pisNoop pIds aIds _ _
    dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, hp_all2⟩, ha_all2⟩
    cases aIds with
    | cons _ _ => cases ha_all2
    | nil =>
      have hlen : parents.length = pIds.length := by
        clear hd hc ha_all2
        induction parents generalizing pIds with
        | nil => cases pIds with | nil => rfl | cons _ _ => cases hp_all2
        | cons _ ps ih =>
          cases pIds with
          | nil => cases hp_all2
          | cons _ qs =>
            change (_ && _) = true at hp_all2
            simp only [Bool.and_eq_true] at hp_all2; exact congrArg Nat.succ (ih qs hp_all2.2)
      exact gc_eq_of_collectIdx_singleton hc hd (by simp [hlen])

private theorem gc_traitRefLowers_impl0_eq {pid tid : Nat} {irefRegs : List MiniRust.LLBC.Region}
    {tg : MiniRust.LLBC.GenericArgs} {target : TraitRefId}
    (hc : gcCollectIdx (fun | .TraitImpl p t [] [] [] => p == pid && t == tid | _ => false) 0 containersProgBundle.traitRefs.toList = [target])
    {trId : TraitRefId}
    (h : checkTraitRefLowers containersCrate 8 containersProgBundle
      { kind := .TraitImpl { id := pid, generics := { regions := irefRegs, types := [], constGenerics := [], traitRefs := [] } }
        traitDeclId := tid, traitGenerics := tg } trId = true) : trId = target := by
  dsimp only [checkTraitRefLowers] at h; unfold checkTraitRefLowersAux at h
  cases hd : containersProgBundle.traitRefs[trId]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; cases d <;> try (cases h; done)
    rename_i p' t' tA cA trA
    dsimp only at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, htA⟩, hcA⟩, htrA⟩
    cases tA with
    | cons _ _ => cases htA
    | nil =>
      cases cA with
      | cons _ _ => cases hcA
      | nil =>
        cases trA with
        | cons _ _ => cases htrA
        | nil => exact gc_eq_of_collectIdx_singleton hc hd (by simp)

private theorem gc_calleesResolve_0gen {fid : Nat} {regs : List MiniRust.LLBC.Region} {expected : FnName}
    (hres : resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv
      (.Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] }) = .ok (.mono { funId := fid, env := emptyMonoEnv }))
    (htbl : containersTbl.fnOfKey { funId := fid, env := emptyMonoEnv } = some expected) :
    checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersTbl emptyMonoEnv
      { kind := .Fun fid, generics := { regions := regs, types := [], constGenerics := [], traitRefs := [] } } expected = true := by
  have hgc : gc_allLoweredCallees? containersCrate 8 containersProgBundle
      { kind := .Fun fid, generics := { regions := regs, types := [], constGenerics := [], traitRefs := [] } } =
      some [.Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] }] := rfl
  unfold checkAllLoweredCalleesResolveTo; rw [hgc]; dsimp only [List.all]
  rw [hres]; dsimp only; rw [htbl, Bool.and_true]; exact beq_self_eq_true _

private theorem gc_calleesResolve_1ty_3tr {fid : Nat} {regs : List MiniRust.LLBC.Region}
    {ty0 : MiniRust.LLBC.Ty} {tr0 tr1 tr2 : MiniRust.LLBC.TraitRef}
    {pt0 : PolyTyId} {id0 id1 id2 : TraitRefId} {key0 : MonoKey} {expected : FnName}
    (hty0 : ∀ pt, checkTyLowers containersCrate 8 containersProgBundle ty0 pt = true → pt = pt0)
    (htr0 : ∀ id, checkTraitRefLowers containersCrate 8 containersProgBundle tr0 id = true → id = id0)
    (htr1 : ∀ id, checkTraitRefLowers containersCrate 8 containersProgBundle tr1 id = true → id = id1)
    (htr2 : ∀ id, checkTraitRefLowers containersCrate 8 containersProgBundle tr2 id = true → id = id2)
    (hres : resolveCalleeFull? X86_64 containersProgBundle emptyMonoEnv
      (.Fun { funId := fid, typeArgs := [pt0], constArgs := [], traitRefs := [id0, id1, id2] }) = .ok (.mono key0))
    (htbl : containersTbl.fnOfKey key0 = some expected) :
    checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersTbl emptyMonoEnv
      { kind := .Fun fid, generics := { regions := regs, types := [ty0], constGenerics := [], traitRefs := [tr0, tr1, tr2] } }
      expected = true := by
  let Lt := gc_matchingPolyTys containersCrate 8 containersProgBundle ty0
  let L0 := gc_matchingTraitRefs containersCrate 8 containersProgBundle tr0
  let L1 := gc_matchingTraitRefs containersCrate 8 containersProgBundle tr1
  let L2 := gc_matchingTraitRefs containersCrate 8 containersProgBundle tr2
  let cands : List PolyCallee :=
    (Lt.flatMap fun t => ([[]] : List (List PolyTyId)).map (t :: ·)).flatMap fun tArgs =>
      (L0.flatMap fun x0 => (L1.flatMap fun x1 => (L2.flatMap fun x2 =>
        ([[]] : List (List TraitRefId)).map (x2 :: ·)).map (x1 :: ·)).map (x0 :: ·)).map fun trArgs =>
        .Fun { funId := fid, typeArgs := tArgs, constArgs := [], traitRefs := trArgs }
  have hgc : gc_allLoweredCallees? containersCrate 8 containersProgBundle
      { kind := .Fun fid, generics := { regions := regs, types := [ty0], constGenerics := [], traitRefs := [tr0, tr1, tr2] } } =
      some cands := rfl
  unfold checkAllLoweredCalleesResolveTo; rw [hgc]; dsimp only
  rw [List.all_eq_true]; intro callee hmem
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨_, ⟨t, ht, _, ⟨rfl, rfl⟩⟩, _, ⟨x0, hx0, _, ⟨⟨x1, hx1, _, ⟨⟨x2, hx2, _, ⟨rfl, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩, rfl⟩
  rw [hty0 t (List.mem_filter.mp ht).2, htr0 x0 (List.mem_filter.mp hx0).2,
    htr1 x1 (List.mem_filter.mp hx1).2, htr2 x2 (List.mem_filter.mp hx2).2, hres]
  dsimp only; rw [htbl]; exact beq_self_eq_true _

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

def constValEvalSpec (pc : ProgCtx X86_64) (dq : DFrac) (pl : MrPlace) (v : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, gcRefShrStructU64Ty)] ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat v.toNat)⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)

def doubleValEvalSpec (pc : ProgCtx X86_64) (dq : DFrac) (pl : MrPlace) (v : UInt64)
    (_hnoov : v.toNat + v.toNat < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, gcRefShrStructU64Ty)] ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat (v + v).toNat)⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)

theorem gc_structU64_wf (prog : Program) : gcStructU64Ty.Wf X86_64 prog := by
  unfold Ty.Wf gcStructU64Ty gcU64Ty gcU64Int; cbv

theorem gc_refShrStructU64_wf (prog : Program) : gcRefShrStructU64Ty.Wf X86_64 prog := by
  simp [Ty.Wf, Ty.checkWf, PtrType.checkWf, gcRefShrStructU64Ty, gcStructU64Pointee,
    PointeeInfo.checkWf, LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf, Target.validSize]
  rfl

omit [LLBCBaseGS GF] in
theorem gc_iwp_checkValueDeref_ptr_structU64
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (pl : MrPlace) (dq : DFrac) (v : MrValue)
    (hmeta : pl.ptr.metadata = none) :
    iprop(live_place_pts X86_64 env pl dq v gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr pl.ptr) gcRefShrStructU64Ty).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts X86_64 env pl dq v gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8) }} := by
  have hsafe : (PtrType.Ref .Immutable gcStructU64Pointee).safePointee = some gcStructU64Pointee := rfl
  have hsz : env.computeSize gcStructU64Pointee.layout pl.ptr.metadata = .ret gcSz8 := by rw [hmeta]; rfl
  iintro ⟨Hpts, #Hinb⟩
  ihave Hw := iwp_checkValueDerefLang_ptr_live (threadWP env TermPost) NoErrPost tid env
    pl dq v gcStructU64Ty (.Ref .Immutable gcStructU64Pointee) gcStructU64Pointee gcSz8 gcAl8
    hsafe hsz gc_structU64_layout $$ [Hpts Hinb]; · iframe Hpts Hinb
  unfold gcRefShrStructU64Ty
  iapply wpi_wand $$ Hw; iintro %_ Hpts'; iframe Hpts' Hinb

private theorem gc_placeLowers_derefField0 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src fuel : Nat} {rty sty fty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hnn : isNonNullTy krate sty = false)
    (hnb : isLoweredBoxTy krate sty = false)
    (hnd : isDynMetadataTy krate sty = false)
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } (.Field none 0),
        ty := fty } mp (fuel + 3) = true) :
    ∃ pt_s, mp = .Field (.Deref (.Load (.Local src)) pt_s) 0 ∧ TyLowers krate 8 bundle sty pt_s := by
  unfold checkPlaceLowersAux at hpl
  cases mp with
  | Field mBase idx =>
    dsimp only at hpl
    simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
    cases idx with
    | zero =>
      unfold checkPlaceLowersAux at hpl
      cases mBase with
      | Deref mOp pt_s =>
        cases mOp with
        | Load mLoc =>
          dsimp only at hpl
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl
          rw [gc_placeLowersAux_local hpl.1]
          exact ⟨pt_s, rfl, hpl.2⟩
        | _ => dsimp only at hpl; simp at hpl
      | _ => dsimp only at hpl; simp at hpl
    | succ k =>
      cases k with
      | zero => cases hpl
      | succ _ => simp at hpl
  | _ =>
    dsimp only at hpl
    simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl

private theorem gc_opLowers_copyDerefField0 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src : Nat} {rty sty fty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hnn : isNonNullTy krate sty = false)
    (hnb : isLoweredBoxTy krate sty = false)
    (hnd : isDynMetadataTy krate sty = false)
    (hop : OperandLowers krate 8 bundle
      (.Copy {
        kind := .Projection { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } (.Field none 0),
        ty := fty }) mOp) :
    ∃ pt_s, mOp = .Load (.Field (.Deref (.Load (.Local src)) pt_s) 0) ∧ TyLowers krate 8 bundle sty pt_s := by
  cases mOp with
  | Load mp =>
    obtain ⟨pt_s, hmp, hty⟩ := gc_placeLowers_derefField0 (fuel := 60) hnn hnb hnd hop
    exact ⟨pt_s, congrArg PolyValueExpr.Load hmp, hty⟩
  | _ => cases hop

/-- Reusable `LAstWP` step for `_dst := Copy((*_src).0)` on a shared `&ConstVal` / `&DoubleVal`
    reference (`gcRefShrStructU64Ty` -> `gcStructU64Ty` -> `gcU64Ty`). -/
theorem gc_step_deref_field0_u64 {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    {ctx : AstFunCtx X86_64 GF pc0 sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    (hbundle : pc0.bundle = containersProgBundle) (hprog : pc0.env.prog = containersMonoProg)
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    {dst src : Nat} {rty sty : MiniRust.LLBC.Ty}
    (hnn : isNonNullTy containersCrate sty = false)
    (hnb : isLoweredBoxTy containersCrate sty = false)
    (hnd : isDynMetadataTy containersCrate sty = false)
    (hres_s : checkAllMatchingPolyTysResolve containersCrate containersProgBundle ctx.κ.monoEnv sty gcStructU64Ty = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .U64)) }
        (.Use (.Copy {
          kind := .Projection { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } (.Field none 0),
          ty := .Scalar (.Integer (.Unsigned .U64)) }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst id_src : AllocId) (ba_dst ba_src : Address)
    (dq : DFrac) (pl : MrPlace) (v : UInt64)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hba_pl : 0 < pl.ptr.thin_pointer.addr) (hal_pl : gcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hinb_pl : SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr src id_src ba_src gcRefShrStructU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr pl.ptr) gcRefShrStructU64Ty -∗
    live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty -∗
    live_place_inbounds X86_64 pl gcSz8 -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat v.toNat)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr pl.ptr) gcRefShrStructU64Ty -∗
      live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .U64)) }
          (.Use (.Copy {
            kind := .Projection { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } (.Field none 0),
            ty := .Scalar (.Integer (.Unsigned .U64)) }) true) :: rest) post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hpl #Hinb_pl Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbundle] at hplD hrlR; rw [hbundle, hprog] at hpiD hviR
  have hmD := gc_placeLowers_local hplD; subst hmD
  have hmmD := gc_placeInst_local hpiD; subst hmmD
  obtain ⟨pt_s, rfl, htyl_s⟩ := gc_opLowers_copyDerefField0 hnn hnb hnd hrlR
  have hres_pt := resolvePolyTy_of_tyLowers_check hres_s htyl_s
  have hmmR : mmR = .Load (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) gcStructU64Ty) 0) := by
    cases hviR with
    | load _ mmF hpf =>
      cases hpf with
      | field _ _ mmDr hpdr =>
        cases hpdr with
        | deref _ _ mmL mTy hvl hr_ty =>
          rw [ite_eq_right Bool.false_ne_true] at hr_ty
          have hmTy : mTy = gcStructU64Ty := Except.ok.inj (hr_ty.symm.trans hres_pt)
          subst mTy
          rw [gc_valueInst_loadLocal hvl]; rfl
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st.th fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_s Hpl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hload_wp :
      iprop(localPlace X86_64 fr src id_src ba_src gcRefShrStructU64Ty gcSz8 gcAl8 ∗
        live_place_inbounds X86_64 pl gcSz8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr pl.ptr) gcRefShrStructU64Ty ∗
        live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
          st.th (.Load (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) gcStructU64Ty) 0))
          (fun mv_out ty_out => iprop(⌜mv_out = .Int (Int.ofNat v.toNat) ∧ ty_out = gcU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr pl.ptr) gcRefShrStructU64Ty ∗
            live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th _ _ _ ?_
    refine lplace_field ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th (.Deref (.Load (.Local ⟨mkName src⟩)) gcStructU64Ty) 0 _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName src⟩)) gcStructU64Ty _ _ ?_
    iintro ⟨#Hlp_si, #Hinb_pli, Hp_s, Hpl⟩
    let D_s : IProp GF := iprop(
      live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
      live_place_inbounds X86_64 pl gcSz8)
    ihave Hlv_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := ci.entryMask) st.th fr src id_src ba_src gcRefShrStructU64Ty gcSz8 gcAl8 (.own 1) (.Ptr pl.ptr) D_s
      hcur (hprog ▸ gc_refShrStructU64_wf _)
      (gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env pl dq _ hpl_meta) $$ Hlp_si Hp_s [Hpl]
    · dsimp only [D_s]; iframe Hpl Hinb_pli
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hpl, _⟩; subst hvs htys
    iexists (.Ref .Immutable gcStructU64Pointee), gcStructU64Pointee, pl, dq,
      (.Tuple [.Int (Int.ofNat v.toNat)]), gcStructU64Ty, gcSz8, gcAl8, (.Sized gcSz8 gcAl8), gcAl8
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, rfl, ?_, ?_, gc_structU64_layout, rfl, ?_, hal_pl⟩ <;>
        (rw [hpl_meta]; rfl)
    isplitl [Hpl]; · iexact Hpl
    isplitr; · iexact Hinb_pli
    iintro Hpl
    have hinb_pl0 : SpecInt.inBounds (pl.ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes) .Unsigned
        (Target.ptrSize X86_64) = true := by
      simpa [Size.bytes] using
        specInt_inBounds_unsigned_le (Int.le_of_lt hba_pl) (by omega) hinb_pl
    iexists [({ raw := 0 }, gcU64Ty)], { «end» := gcSz8, align := gcAl8, packed_align := none }, none,
      { raw := 0 }, gcU64Ty, (.Sized gcSz8 gcAl8), gcSz8, (.Sized gcSz8 gcAl8), .discard
    isplitr
    · ipureintro
      exact ⟨rfl, by decide, by decide, rfl, rfl, by rw [hpl_meta]; rfl, Nat.zero_le _, rfl, by decide, hinb_pl0⟩
    isplitr; · (unfold ptr_inbounds_alive; simp [Size.bytes]; itrivial)
    iintro _
    have hpl_off0 :
        ({ pl with
           ptr := if (!(LayoutStrategy.Sized gcSz8 gcAl8).isSized) = true then
             ({ addr := pl.ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes,
                provenance := pl.ptr.thin_pointer.provenance } : MrThinPtr).widen pl.ptr.metadata
           else
             ({ addr := pl.ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes,
                provenance := pl.ptr.thin_pointer.provenance } : MrThinPtr).widen none } : MrPlace) = pl := by
      rcases pl with ⟨⟨tp, md⟩, al⟩; dsimp only at hpl_meta; subst hpl_meta
      simp [LayoutStrategy.isSized, ThinPointer.widen, Size.bytes]
    dsimp only
    rw [hpl_off0]
    have hal_flds : ∀ f ∈ ([({ raw := 0 }, gcU64Ty)] : List (Offset × MiniRust.Ty)),
        ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
          fal.isAligned (pl.ptr.thin_pointer.addr + f.1.bytes) = true := by
      intro f hf fsz fal hfl; simp at hf; rcases hf with ⟨rfl, rfl⟩
      rw [gc_u64_layout] at hfl; cases hfl; simpa [Size.bytes] using hal_pl
    irevert Hpl; unfold gcStructU64Ty; iintro Hpl
    icases live_place_pts_tuple_field_acc_read pc0.env pl dq [.Int (Int.ofNat v.toNat)]
      [({ raw := 0 }, gcU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none }
      0 { raw := 0 } gcU64Ty (hprog ▸ gc_structU64_wf _) hal_flds rfl $$ Hpl with ⟨%v_i, %hvi, Hf0, Hclose⟩
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hvi; subst hvi
    have hoff_pl : placeOffset pl { raw := 0 } = pl := by
      rcases pl with ⟨⟨tp, md⟩, al⟩; dsimp only at hpl_meta hpl_al; subst hpl_meta
      simp [placeOffset, ThinPointer.widen, Size.bytes]
    irevert Hf0 Hclose; rw [hoff_pl]; iintro Hf0 Hclose
    iexists dq, (.Int (Int.ofNat v.toNat))
    isplitr; · (ipureintro; exact ⟨hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩)
    isplitl [Hf0]; · iexact Hf0
    iintro Hf0
    ihave Hpl := Hclose $$ Hf0
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iframe Hp_s Hpl
  ihave Hlw := hload_wp $$ [Hp_s Hpl]; · iframe Hlp_s Hinb_pl Hp_s Hpl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hk] Hlw
  iintro %mv_o %ty_o ⟨⟨%hmv_o, %hty_o⟩, Hp_s, Hpl⟩; subst hmv_o hty_o
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · (iapply (gc_u64_val_valid pc0.env v))
  rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate (.Scalar (.Integer (.Unsigned .U64))))) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hsr'
  iapply Hk $$ Hp_d Hp_s Hpl %st' []; ipureintro; exact hsr'

gc_def_sb constValEvalSb constValEvalFd_body := constValEvalFd

private theorem constValEval_lowered : AstFunLowered containersCrate 8 containersProgBundle constValEvalFd constValEvalPf := by gc_prove_lowered
private theorem constValEval_inst : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl constValEvalPf emptyMonoEnv constValEvalMfn := by
  rw [constValEvalMfn_eq]; gc_prove_inst

private theorem constValEvalGen_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (fd0 : MiniRust.LLBC.FunDecl) (pf0 : PolyFunction) (mfn0 : Function) (hsb0 : fd0.body = some constValEvalSb)
    (hlower0 : AstFunLowered containersCrate 8 containersProgBundle fd0 pf0)
    (hinst0 : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl pf0 emptyMonoEnv mfn0)
    (hmfn_args : mfn0.args = [⟨mkName 1⟩]) (hmfn_ret : mfn0.ret = ⟨mkName 0⟩)
    (hmfn_l0 : mfn0.locals.get ⟨mkName 0⟩ = some gcU64Ty) (hmfn_l1 : mfn0.locals.get ⟨mkName 1⟩ = some gcRefShrStructU64Ty)
    (hsty_nn : isNonNullTy containersCrate (gcSbLocalDerefTy constValEvalSb 1) = false)
    (hsty_nb : isLoweredBoxTy containersCrate (gcSbLocalDerefTy constValEvalSb 1) = false)
    (hsty_nd : isDynMetadataTy containersCrate (gcSbLocalDerefTy constValEvalSb 1) = false)
    (hsty_res : checkAllMatchingPolyTysResolve containersCrate containersProgBundle emptyMonoEnv (gcSbLocalDerefTy constValEvalSb 1) gcStructU64Ty = true)
    (dq : DFrac) (pl : MrPlace) (v : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn0 (constValEvalSpec pc dq pl v) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcProgCtxOf env0 rfl
  let pcOrig : ProgCtx X86_64 :=
    { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  have hspec_eq : constValEvalSpec (GF := GF) pcOrig dq pl v = constValEvalSpec (GF := GF) pc0 dq pl v := rfl
  rw [hspec_eq, lfn_spec_env_eq (pc₁ := pcOrig) (pc₂ := pc0) rfl]
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ containersTbl containersCrate 8 fd0 constValEvalSb pf0 mfn0
      containers_widePtrWf hsb0 hlower0 hinst0
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn (constValEvalSpec pc0 dq pl v)
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun ctx TermPost (constValEvalSpec pc0 dq pl v))
  · intro ci ret_ptr arg_ptrs args hap _
    iintro Hpre
    iunfold constValEvalSpec at Hpre
    icases Hpre with ⟨%⟨heq_args, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl⟩, Hpl, #Hinb_pl⟩
    subst heq_args
    let D : IProp GF := iprop(
      live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
      live_place_inbounds X86_64 pl gcSz8)
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args
        [(.Ptr pl.ptr, gcRefShrStructU64Ty)] := by
      rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]
      exact ⟨gcRefShrStructU64Ty, hmfn_l1, gc_refShrStructU64_wf _, rfl,
        .inr (gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env pl dq _ hpl_meta), trivial⟩
    iexists D
    isplitr; · (ipureintro; exact hDeref)
    isplitl [Hpl]; · (dsimp only [D]; iframe Hpl Hinb_pl)
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hpl, _⟩
    have hap' : arg_ptrs.length = 1 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
    irevert Hargs; rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]; unfold live_frame_args_pts
    dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, _⟩
    have hret_ty_eq : ci.callee_ret_ty = gcU64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcU64Ty by
        rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, gc_u64_layout] at hlay0
    rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = gcRefShrStructU64Ty := by
      have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some gcRefShrStructU64Ty := by rw [hp.2.1]; exact hmfn_l1
      rw [h1] at hfty1; exact (Option.some.inj hfty1).symm
    rw [hfty1', gc_refShrStructU64_layout] at hlay1
    rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hloc0 : fr0.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = ⟨mkName 0⟩ from by rw [hp.2.1]; exact hmfn_ret]; exact hget0
    have hloc1 : fr0.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hget1
    have hperm0 : fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (⟨mkName 1⟩, p1)] := by
      have hpm := hp.2.2.2.2.1; rwa [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args] at hpm
    ast_unfold_body
    -- [0] StorageLive 0
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl)
    iintro %st1 %hst1
    have hst1_th : st1.th =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } :=
      hst1.trans hp.1
    ihave #Hlp0 := gc_localPlace_of_allocInfo fr0 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8
      (by rw [hp.2.1]; exact hmfn_l0) hloc0 $$ Hinfo0
    ihave #Hlp1 := gc_localPlace_of_allocInfo fr0 1 id1 p1.addr gcRefShrStructU64Ty gcSz8 gcAl8
      (by rw [hp.2.1]; exact hmfn_l1) hloc1 $$ Hinfo1
    -- [1] _0 := Copy((*_1).0)
    dsimp only [gcSbLocalDerefTy, gcSbLocalTy, constValEvalSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hsty_nn hsty_nb hsty_nd hsty_res
    iapply (gc_step_deref_field0_u64 (ctx := ctx) rfl rfl rfl rfl hsty_nn hsty_nb hsty_nd hsty_res
      fr0 (by rw [hst1_th, Thread.curFrame_append_singleton]) id0 id1 ret_ptr.addr p1.addr dq pl v
      hpl_al hpl_meta hba_pl hal_pl hinb_pl) $$ Hlp0 Hlp1 Hun0 Hp1 Hpl Hinb_pl
    iintro Hp0 Hp1 Hpl %st2 %hsr2
    rcases gc_sameRuntime_frame hsr2 hst1_th with ⟨fr2, hst2_th, hfn2, hloc2⟩
    -- [2] Return
    iapply (last_return_entry (ctx := ctx) (ci := ci)
      (Post := (constValEvalSpec pc0 dq pl v).Post ci.γt)
      fr2 (by rw [hst2_th]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat v.toNat)) id0 gcSz8 gcAl8
      [(⟨mkName 1⟩, p1)] (hloc2 ▸ hperm0) hprov0
      (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
    isplitl [Htok0]; · iexact Htok0
    isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0)
    isplitl [Htok1 Hp1]
    · dsimp only [listSep]
      isplitl [Htok1 Hp1]
      · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 1⟩ p1 id1 gcSz8 gcAl8
          (.Ptr pl.ptr) gcRefShrStructU64Ty hmfn_l1 gc_refShrStructU64_layout hprov1)
        isplitl [Htok1]; · iexact Htok1
        rw [hp1_eq, gc_stackPlace_widen_eq]; iexact Hp1
      · itrivial
    isplitl [Htok]; · iexact Htok
    iunfold constValEvalSpec
    isplitr; · (ipureintro; rfl)
    iframe Hpl Hinb_pl

/-- Verified structured LLBC AST specification for `<ConstVal as Eval>::eval(&self) -> u64` (`fun[11]`). -/
theorem constValEval_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) (dq : DFrac) (pl : MrPlace) (v : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost constValEvalMfn (constValEvalSpec pc dq pl v) :=
  constValEvalGen_lfn_spec pc hprog TermPost constValEvalFd constValEvalPf constValEvalMfn
    constValEvalFd_body constValEval_lowered constValEval_inst
    (by rw [constValEvalMfn_eq]; gc_kernel_rfl) (by rw [constValEvalMfn_eq]; gc_kernel_rfl)
    (by rw [constValEvalMfn_eq]; gc_kernel_rfl) (by rw [constValEvalMfn_eq]; gc_kernel_rfl)
    (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl)
    (gc_matchingPolyTysResolve_of_unique (target := 285) (fun _ => gc_tyLowers_adt0_eq (by gc_kernel_rfl)) (by gc_kernel_rfl))
    dq pl v

private theorem gc_placeLowers_localField {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {loc idx fuel : Nat} {sty fty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} (hidx : idx = 0 ∨ idx = 1)
    (hnn : isNonNullTy krate sty = false) (hnb : isLoweredBoxTy krate sty = false) (hnd : isDynMetadataTy krate sty = false)
    (hpl : checkPlaceLowersAux krate 8 bundle { kind := .Projection { kind := .Local loc, ty := sty } (.Field none idx), ty := fty } mp (fuel + 2) = true) :
    mp = .Field (.Local loc) idx := by
  unfold checkPlaceLowersAux at hpl
  rcases hidx with rfl | rfl <;> (
    cases mp with
    | Field mBase j =>
      dsimp only at hpl; simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
      cases j with
      | zero => first | (rw [gc_placeLowersAux_local hpl]) | cases hpl
      | succ j' =>
        cases j' with
        | zero => first | (rw [gc_placeLowersAux_local hpl]) | cases hpl
        | succ _ => simp at hpl
    | _ => dsimp only at hpl; simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl)

private theorem gc_opLowers_moveLocalField {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {loc idx : Nat} {sty fty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} (hidx : idx = 0 ∨ idx = 1)
    (hnn : isNonNullTy krate sty = false) (hnb : isLoweredBoxTy krate sty = false) (hnd : isDynMetadataTy krate sty = false)
    (hop : OperandLowers krate 8 bundle (.Move { kind := .Projection { kind := .Local loc, ty := sty } (.Field none idx), ty := fty }) mOp) :
    mOp = .Load (.Field (.Local loc) idx) := by
  cases mOp with
  | Load mp => exact congrArg PolyValueExpr.Load (gc_placeLowers_localField (fuel := 61) hidx hnn hnb hnd hop)
  | _ => cases hop

/-- Reusable `LAstWP` step for the 3-statement checked addition pattern:
    `ov := add_with_overflow(Copy src1, op2)` (`op2 = Copy src2` or `Const y`);
    `Assert(Move(ov.1) == false)`; `dst := Move(ov.0)`, resetting `ov` back to `uninit`. -/
theorem addOverflowU64Mfn_get : containersMonoProg.functions.get addOverflowU64Name = some addOverflowU64Mfn :=
  gc_fastMfn_get addOverflowU64Name_eq addOverflowU64Mfn_eq (by decide +kernel)
theorem addOverflowU64Mfn_wf : Function.Wf X86_64 addOverflowU64Mfn containersMonoProg :=
  (function_wf_of_initOk containersMonoProg_initOk addOverflowU64Mfn_get).1
theorem addOverflowU64Mfn_vsz : Function.localsValidSize X86_64 addOverflowU64Mfn = true :=
  (function_wf_of_initOk containersMonoProg_initOk addOverflowU64Mfn_get).2
theorem addOverflowU64Mfn_cc : addOverflowU64Mfn.calling_convention = .Rust := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_start : addOverflowU64Mfn.start = ⟨mkName 0⟩ := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_ret : addOverflowU64Mfn.ret = ⟨mkName 0⟩ := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_args : addOverflowU64Mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_l0 : addOverflowU64Mfn.locals.get ⟨mkName 0⟩ = some gcTupleU64BoolTy := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_l1 : addOverflowU64Mfn.locals.get ⟨mkName 1⟩ = some gcU64Ty := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_l2 : addOverflowU64Mfn.locals.get ⟨mkName 2⟩ = some gcU64Ty := by rw [addOverflowU64Mfn_eq]; gc_kernel_rfl
theorem addOverflowU64Mfn_bb0 : addOverflowU64Mfn.blocks.get ⟨mkName 0⟩ = some {
    statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true,
      .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))],
    terminator := .Return, kind := .Regular } := by
  rw [addOverflowU64Mfn_eq]; gc_kernel_rfl

theorem gc_step_checked_add (isLiveDst : Bool)
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hbundle : pc0.bundle = containersProgBundle) (hprog : pc0.env.prog = containersMonoProg)
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    (hfn_dom : ∀ fnName func, pc0.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {fp : MiniRust.LLBC.FnPtr} {calleeName : FnName} {calleeMfn : Function}
    (hcallee_chk : checkAllLoweredCalleesResolveTo containersCrate containersProgBundle ctx.tbl ctx.κ.monoEnv fp calleeName = true)
    (hget_callee : containersMonoProg.functions.get calleeName = some calleeMfn)
    (hc_wf : Function.Wf X86_64 calleeMfn containersMonoProg) (hc_vsz : Function.localsValidSize X86_64 calleeMfn = true)
    (hc_notC : checkCallRegularAbi containersCrate fp .C = false) (hc_cc : calleeMfn.calling_convention = .Rust)
    (hc_start : calleeMfn.start = ⟨mkName 0⟩) (hc_ret : calleeMfn.ret = ⟨mkName 0⟩)
    (hc_args : calleeMfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩])
    (hc_l0 : calleeMfn.locals.get ⟨mkName 0⟩ = some gcTupleU64BoolTy)
    (hc_l1 : calleeMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty) (hc_l2 : calleeMfn.locals.get ⟨mkName 2⟩ = some gcU64Ty)
    (hc_bb0 : calleeMfn.blocks.get ⟨mkName 0⟩ = some {
      statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true,
        .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))],
      terminator := .Return, kind := .Regular })
    {dst ov src1 src2 : Nat} {intTy ovTy : MiniRust.LLBC.Ty}
    {op2 : MiniRust.LLBC.Operand} {adata : MiniRust.LLBC.AssertData} {uw1 uw2 : MiniRust.LLBC.Block}
    (x y : UInt64) (hnoov : x.toNat + y.toNat < 2 ^ 64)
    (hintTy : intTy = .Scalar (.Integer (.Unsigned .U64)) ∨ intTy = .Scalar (.Integer (.Unsigned .Usize)))
    (hov_nn : isNonNullTy containersCrate ovTy = false) (hov_nb : isLoweredBoxTy containersCrate ovTy = false)
    (hov_nd : isDynMetadataTy containersCrate ovTy = false)
    (hop2 : op2 = .Copy { kind := .Local src2, ty := intTy } ∨
      ∃ it_c, integerTyToMini 8 it_c = gcU64Int ∧
        op2 = .Const { kind := .Integer { value := Int.ofNat y.toNat, ty := it_c }, ty := intTy })
    (hadata_cond : adata.cond = .Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 1), ty := .Scalar .Bool })
    (hadata_exp : adata.expected = false)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Copy { kind := .Local src1, ty := intTy }, op2] }
          { kind := .Local ov, ty := ovTy } uw1 ::
        .Assert adata uw2 ::
        .Assign { kind := .Local dst, ty := intTy }
          (.Use (.Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 0), ty := intTy }) true) ::
        rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hmfn_ov : ctx.mfn.locals.get ⟨mkName ov⟩ = some gcTupleU64BoolTy)
    (id_dst id_ov id_s1 id_s2 : AllocId) (ba_dst ba_ov ba_s1 ba_s2 : Address)
    (hget_ov : fr.locals.get ⟨mkName ov⟩ = some ⟨ba_ov, some (id_ov, ())⟩)
    (hba_ov : 0 < ba_ov) (hal_ov : gcAl8.isAligned ba_ov = true)
    (hinb_ov : SpecInt.inBounds (ba_ov + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (v_old : MrValue) :
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 -∗
    localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 -∗
    (cond isLiveDst (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcU64Ty)
      (live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty)) -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16 -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular fp, args := [.Copy { kind := .Local src1, ty := intTy }, op2] }
            { kind := .Local ov, ty := ovTy } uw1 ::
          .Assert adata uw2 ::
          .Assign { kind := .Local dst, ty := intTy }
            (.Use (.Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 0), ty := intTy }) true) ::
          rest) post st) := by
  iintro #Hlp_dst #Hlp_ov #Hlp_s1 #Hlp_s2 Hdst Hun_ov #Hinb_ov Hp_s1 Hp_s2 Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  have hlast : ∃ fr' : StackFrame (BasicMem X86_64),
      st.th.stack.getLast? = some fr' ∧ fr'.locals.get ⟨mkName ov⟩ = some ⟨ba_ov, some (id_ov, ())⟩ :=
    ⟨fr, by rw [hst]; exact List.getLast?_concat, hget_ov⟩
  have hdom_fp : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := by
    intro callee fnName hfp_l hci
    rw [hk, hp, hbundle] at hfp_l; rw [hbundle, hprog] at hci
    have hfn_eq := gc_calleeInst_of_fnPtr hcallee_chk hfp_l hci
    rw [hfn_eq]
    exact hfn_dom calleeName calleeMfn (hprog ▸ hget_callee)
  -- Step 1: Call Fun 8 (`add_with_overflow`)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := ov) rfl rfl gcTupleU64BoolTy
    ⟨ba_ov, some (id_ov, ())⟩ hmfn_ov (hprog ▸ gc_tupleU64Bool_wf _) gc_tupleU64Bool_noSafePtrs hlast
    fp rfl (gc_regularDirectCall_of_check ctx hcallee_chk) hdom_fp
    (intWithOverflowSpec (GF := GF) .Add x y) _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp_l, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp_l hcargs; rw [hk] at habi; rw [hbundle, hprog] at hci
  have hfn_eq := gc_calleeInst_of_fnPtr hcallee_chk hfp_l hci
  rw [hfn_eq, hprog, hget_callee] at hfn_prog; injection hfn_prog with hcfn; subst hcfn
  have hcc_rust : cc = .Rust := by
    cases cc with
    | Rust => rfl
    | C => rw [hc_notC] at habi; cases habi
  isplitr
  · iapply (intWithOverflowMfn_lfn_spec pc0 hprog TermPost calleeMfn .Add
      hc_start hc_ret hc_args hc_l0 hc_l1 hc_l2 hc_bb0 x y)
  isplitl [Hun_ov]; · (rw [gc_stackPlace_widen_eq]; iexact Hun_ov)
  -- Invert `cargs` and `mArgs`
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩
  · cases hcargs
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hcargs
    simp only [Bool.and_false] at hcargs; cases hcargs
  · dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hcargs
    obtain ⟨mv1, rfl⟩ : ∃ mv1, ca1 = .ByValue mv1 := by
      cases ca1 with
      | ByValue mv1 => exact ⟨mv1, rfl⟩
      | InPlace _ => simp only [Bool.false_and] at hcargs; cases hcargs
    simp only [Bool.and_eq_true] at hcargs
    have hmv1 := gc_opLowers_copyLocal hcargs.1; subst hmv1
    obtain ⟨mv2, rfl, hlow2⟩ : ∃ mv2, ca2 = .ByValue mv2 ∧
        OperandLowers containersCrate 8 containersProgBundle op2 mv2 := by
      rcases hop2 with rfl | ⟨_, _, rfl⟩ <;>
        (cases ca2 with
         | ByValue mv2 => exact ⟨mv2, rfl, hcargs.2.1⟩
         | InPlace _ => cases hcargs.2.1)
    cases hargs_inst with
    | cons ha1 hrest1 =>
      cases hrest1 with
      | cons ha2 hnil =>
        cases hnil
        cases ha1 with
        | byValue _ mm1 hvi1 =>
          rw [gc_valueInst_loadLocal hvi1]
          rcases ha2 with ⟨_, mm2, hvi2⟩
          -- Evaluate arg 1 (`Load (Local src1)`) and arg 2 (`Load (Local src2)` or `Constant y`)
          have hlv2_ent :
              iprop(localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 ∗
                live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty) ⊢@{IProp GF}
                LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
                  st.th mm2 (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat y.toNat) ∧ t2 = gcU64Ty⌝ ∗
                    live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty)) := by
            rcases hop2 with rfl | ⟨it_c, hit_c, rfl⟩
            · have hmv2 := gc_opLowers_copyLocal hlow2; subst hmv2
              rw [gc_valueInst_loadLocal hvi2]
              iintro ⟨#Hlp_s2i, Hp2⟩
              iapply (lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st.th fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat y.toNat))
                hcur (hprog ▸ gc_u64_wf _) gc_u64_noSafePtrs) $$ Hlp_s2i Hp2
            · obtain ⟨pt_c, hmv2, htyl_c⟩ := gc_opLowers_constInt hlow2; subst hmv2
              have hres_c : resolvePolyTy? X86_64 pc0.bundle ctx.κ.monoEnv pt_c = .ok gcU64Ty := by
                rw [hbundle]
                dsimp only [TyLowers, checkTyLowers] at htyl_c
                rw [checkTyLowersAux.eq_def] at htyl_c
                have hget_c : getPolyTy? containersProgBundle pt_c = .ok (.Int gcU64Int) := by
                  unfold getPolyTy?
                  rcases hintTy with rfl | rfl <;> (
                    cases hp_c : containersProgBundle.polyTypes[pt_c]? with
                    | none => simp [hp_c] at htyl_c
                    | some pd =>
                      rw [hp_c] at htyl_c
                      obtain ⟨hlt_c, hge_c⟩ := Array.getElem?_eq_some_iff.mp hp_c
                      cases pd <;> try (cases htyl_c; done)
                      next mit =>
                        dsimp only at htyl_c; rw [beq_iff_eq] at htyl_c; subst htyl_c
                        simp only [hlt_c, ↓reduceDIte, hge_c]; rfl)
                unfold resolvePolyTy? MiniRust.Poly.resolvePoly?; rw [hget_c]; rfl
              rw [hit_c] at hvi2
              rw [gc_valueInst_constInt (expectedTy := gcU64Ty) hres_c rfl hvi2]
              iintro ⟨#_, Hp2⟩
              ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                (E := ⊤) (F := ci.entryMask) st.th (Int.ofNat y.toNat) gcU64Ty $$ []; · itrivial
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp2] Hc
              iintro %vc %tyc %hvc; isplitr; { ipureintro; exact hvc }; iexact Hp2
          let P_pers_add : IProp GF := iprop(
            localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 ∗
            localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
            localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 ∗
            localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 ∗
            live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16)
          let ArgRes : IProp GF := iprop(P_pers_add ∗
            live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
            live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty ∗
            (cond isLiveDst (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcU64Ty)
              (live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty)) ∗
            ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty -∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
              live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
              live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
              ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
            st.th (.ByValue (.Load (.Local ⟨mkName src1⟩))) [.ByValue mm2] _ ArgRes)
          · iintro ⟨⟨#Hlp_dst, #Hlp_ov, #Hlp_s1, #Hlp_s2, #Hinb_ov⟩, Hp_s1, Hp_s2, Hdst, Hk⟩; iapply larg_byValue
            ihave Hlv1 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              st.th fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat x.toNat)) hcur (hprog ▸ gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_s1 Hp_s1
            iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s2 Hdst Hk] Hlv1
            iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp_s1⟩; subst hv1 ht1
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th (.ByValue mm2) [] _ ArgRes)
            · iintro ⟨⟨#Hlp_dst, #Hlp_ov, #Hlp_s1, #Hlp_s2, #Hinb_ov⟩, Hp_s1, Hp_s2, Hdst, Hk⟩; iapply larg_byValue
              ihave Hlv2 := hlv2_ent $$ [Hp_s2]; · iframe Hlp_s2 Hp_s2
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s1 Hdst Hk] Hlv2
              iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp_s2⟩; subst hv2 ht2
              ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; · itrivial
              iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hp_s1 Hp_s2 Hdst Hk] Hnil
              iintro %restArgs %hrestArgs; subst hrestArgs
              have habi_tup : checkAbiCompatibility gcTupleU64BoolTy gcTupleU64BoolTy = .ret true := by cbv
              have habi_u64 : checkAbiCompatibility gcU64Ty gcU64Ty = .ret true := by cbv
              isplitr
              · ipureintro; refine ⟨hprog ▸ hc_wf, hc_vsz, hcc_rust.trans hc_cc.symm, by rw [hc_ret]; exact hc_l0, habi_tup, by rw [hc_args]; rfl, ?_⟩
                intro loc cval cty hmem; rw [hc_args] at hmem; simp at hmem
                rcases hmem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
                · exact ⟨gcU64Ty, hc_l1, habi_u64, hprog ▸ gc_u64_wf _⟩
                · exact ⟨gcU64Ty, hc_l2, habi_u64, hprog ▸ gc_u64_wf _⟩
              isplitr; · { dsimp only [listSep]; isplitr; { iapply (gc_u64_val_valid pc0.env x) }; { isplitr; { iapply (gc_u64_val_valid pc0.env y) }; { itrivial } } }
              isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
              dsimp only [intWithOverflowSpec]; iintro %ret_val %hrv Hp_ov %st1 %hsr1
              have hraw_eq : ovRaw .Add x y = Int.ofNat (x.toNat + y.toNat) := by simp [ovRaw, ovRawInt, Int.natCast_add]
              have hbib : gcU64Int.bringInBounds (ovRaw .Add x y) = Int.ofNat (x.toNat + y.toNat) := by rw [hraw_eq]; exact gc_u64_bringInBounds_of_lt hnoov
              have hcan : (!gcU64Int.canRepresent (ovRaw .Add x y)) = false := by rw [hraw_eq, gc_u64_canRepresent_of_lt hnoov]; rfl
              rw [hbib, hcan] at hrv; subst hrv; irevert Hp_ov; rw [gc_stackPlace_widen_eq]; iintro Hp_ov
              rcases gc_sameRuntime_frame hsr1 hst with ⟨fr1, hst1_th, hfn1, hloc1⟩
              have hcur1 : st1.th.curFrame = .ret fr1 := by rw [hst1_th, Thread.curFrame_append_singleton]
              have hal_ov_flds : ∀ f ∈ ([({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
                  ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned ((stackPlace id_ov ba_ov).ptr.thin_pointer.addr + f.1.bytes) = true := by
                intro f hf fsz fal hfl; simp at hf; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [gc_u64_layout] at hfl; cases hfl; simpa [stackPlace, ThinPointer.widen, Size.bytes] using hal_ov
                · rw [gc_bool_layout] at hfl; cases hfl; unfold Align.isAligned Align.bytes Align.bytesNat gcAl1
                  simp only [beq_iff_eq]; exact Int.emod_eq_zero_of_dvd (Int.one_dvd _)
              have Hlp_ov1 : localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ⊢@{IProp GF}
                  localPlace X86_64 fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 := by
                unfold localPlace; iintro ⟨%⟨hf, hg⟩, Hi⟩; isplitr; { ipureintro; exact ⟨hfn1 ▸ hf, hloc1 ▸ hg⟩ }; iexact Hi
              ihave #Hlp_ov_1 := Hlp_ov1 $$ Hlp_ov
              -- Step 2: Assert(Move(ov.1) == false)
              iapply last_assert'
              iintro %mCond %mmCond %⟨hcond_l, hcond_i⟩
              rw [hk, hp, hbundle, hadata_cond] at hcond_l; rw [hbundle, hprog] at hcond_i
              have hmCond := gc_opLowers_moveLocalField (Or.inr rfl) hov_nn hov_nb hov_nd hcond_l; subst hmCond
              have hmmCond : mmCond = .Load (.Field (.Local ⟨mkName ov⟩) 1) := by
                cases hcond_i with | load _ mmF hpf => cases hpf with | field _ _ mmL hpl => rw [gc_placeInst_local hpl]; rfl
              subst hmmCond
              have hba_ov' : (0 : Int) < ba_ov := hba_ov
              have hload_f1 : iprop(
                  localPlace X86_64 fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
                  live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1)
                    (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy) ⊢@{IProp GF}
                  LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
                    st1.th (.Load (.Field (.Local ⟨mkName ov⟩) 1))
                    (fun vb tyb => iprop(⌜vb = .Bool false ∧ tyb = .Bool⌝ ∗
                      live_place_pts X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1)
                        (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy)) := by
                refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st1.th _ _ _ ?_
                refine lplace_field ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st1.th (.Local ⟨mkName ov⟩) 1 _ _ ?_
                iintro ⟨#Hlp_ovi, #Hinb_ovi, Hp_ov⟩
                ihave Hpl_ov := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  st1.th fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 hcur1 $$ Hlp_ovi
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_ov] Hpl_ov
                iintro %pov %tyov ⟨%hpov, %htyov⟩; subst hpov htyov
                icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env (stackPlace id_ov ba_ov) (.own 1)
                  (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy gcSz16 gcAl8
                  gc_tupleU64Bool_layout $$ [Hp_ov] with ⟨%dq_ov, Hpi16, Hclose_pi⟩
                · iframe Hp_ov Hinb_ovi
                have hpi16_to_8 : ptr_inbounds_alive X86_64 (stackPlace id_ov ba_ov).ptr.thin_pointer gcSz16.bytes dq_ov ⊢@{IProp GF}
                    ptr_inbounds_alive X86_64 (stackPlace id_ov ba_ov).ptr.thin_pointer ({ raw := 8 } : Offset).bytes dq_ov := by
                  dsimp only [ptr_inbounds_alive, stackPlace, ThinPointer.widen, gcSz16, Size.bytes]
                  rw [ite_eq_right (by decide : ¬(Int.ofNat 16 = 0)), ite_eq_right (by decide : ¬(Int.ofNat 8 = 0))]
                  rw [ite_eq_left (by decide : Int.ofNat 16 > 0), ite_eq_left (by decide : Int.ofNat 8 > 0)]
                  iintro ⟨%id_a, %k_a, %ba_a, %sz_a, %al_a, %⟨h1, h2, h3⟩, #Hi_a, Hal_a⟩
                  iexists id_a, k_a, ba_a, sz_a, al_a
                  isplitr
                  · ipureintro
                    exact ⟨h1, h2, Int.le_trans (Int.add_le_add_left (by decide : (8 : Int) ≤ 16) (ba_ov - ba_a)) h3⟩
                  iframe Hi_a Hal_a
                have hpi8_to_16 : iprop(localPlace X86_64 fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
                    ptr_inbounds_alive X86_64 (stackPlace id_ov ba_ov).ptr.thin_pointer ({ raw := 8 } : Offset).bytes dq_ov) ⊢@{IProp GF}
                    ptr_inbounds_alive X86_64 (stackPlace id_ov ba_ov).ptr.thin_pointer gcSz16.bytes dq_ov := by
                  dsimp only [localPlace, ptr_inbounds_alive, stackPlace, ThinPointer.widen, gcSz16, Size.bytes]
                  rw [ite_eq_right (by decide : ¬(Int.ofNat 8 = 0)), ite_eq_right (by decide : ¬(Int.ofNat 16 = 0))]
                  rw [ite_eq_left (by decide : Int.ofNat 8 > 0), ite_eq_left (by decide : Int.ofNat 16 > 0)]
                  iintro ⟨⟨_, #Hinfo_ov⟩, %id_a, %k_a, %ba_a, %sz_a, %al_a, %⟨h1, _, _⟩, #Hi_a, Hal_a⟩
                  have hid_a : id_a = id_ov := by cases h1; rfl
                  subst id_a
                  ihave %hag := alloc_info_agree (T := X86_64) id_ov .Stack k_a ba_ov ba_a { raw := 16 } sz_a gcAl8 al_a $$ Hinfo_ov Hi_a
                  rcases hag with ⟨hk_a, hba_a, hsz_a, hal_a⟩
                  subst k_a ba_a sz_a al_a
                  iexists id_ov, .Stack, ba_ov, { raw := 16 }, gcAl8
                  isplitr; { ipureintro; exact ⟨rfl, by rw [Int.sub_self]; decide, by rw [Int.sub_self]; decide⟩ }
                  iframe Hi_a Hal_a
                have hinb_ba8 : SpecInt.inBounds ((stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 8 } : Offset).bytes) .Unsigned
                    (Target.ptrSize X86_64) = true := by
                  have hlo8 : (0 : Int) ≤ ba_ov + 8 := Int.add_nonneg (Int.le_of_lt hba_ov) (by decide)
                  have hhi8 : ba_ov + 8 ≤ ba_ov + 16 := Int.add_le_add_left (by decide : (8 : Int) ≤ 16) ba_ov
                  simpa [stackPlace, ThinPointer.widen, Size.bytes] using
                    specInt_inBounds_unsigned_le hlo8 hhi8 hinb_ov
                iexists [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)],
                  { «end» := gcSz16, align := gcAl8, packed_align := none }, none,
                  { raw := 8 }, .Bool, (.Sized gcSz16 gcAl8), gcSz16, (.Sized gcSz1 gcAl1), dq_ov
                isplitr
                · ipureintro; exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb_ba8⟩
                isplitl [Hpi16]; · (iapply hpi16_to_8; iexact Hpi16)
                iintro Hpi8'
                ihave Hpi16' := hpi8_to_16 $$ [Hpi8']; · iframe Hlp_ovi Hpi8'
                ihave Hp_ov := Hclose_pi $$ Hpi16'
                irevert Hp_ov; unfold gcTupleU64BoolTy; iintro Hp_ov
                icases live_place_pts_tuple_field_acc_read pc0.env (stackPlace id_ov ba_ov) (.own 1)
                  [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false] [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)]
                  { «end» := gcSz16, align := gcAl8, packed_align := none } 1 { raw := 8 } .Bool
                  (hprog ▸ gc_tupleU64Bool_wf _) hal_ov_flds rfl $$ Hp_ov with ⟨%vf1, %hvf1, Hf1, Hclose1⟩
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvf1; subst hvf1
                have hov_off8 :
                    ({ (stackPlace id_ov ba_ov) with ptr := if (!(LayoutStrategy.Sized gcSz1 gcAl1).isSized) = true then
                      ({ addr := (stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 8 } : Offset).bytes,
                         provenance := (stackPlace id_ov ba_ov).ptr.thin_pointer.provenance } : MrThinPtr).widen (stackPlace id_ov ba_ov).ptr.metadata
                    else ({ addr := (stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 8 } : Offset).bytes,
                            provenance := (stackPlace id_ov ba_ov).ptr.thin_pointer.provenance } : MrThinPtr).widen none } : MrPlace) =
                    placeOffset (stackPlace id_ov ba_ov) { raw := 8 } := rfl
                dsimp only; rw [hov_off8]; iexists (.own 1), (.Bool false)
                isplitr; · (ipureintro; exact ⟨hprog ▸ gc_bool_wf _, gc_bool_noSafePtrs⟩)
                isplitl [Hf1]; · iexact Hf1
                iintro Hf1; ihave Hp_ov := Hclose1 $$ Hf1; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hp_ov
              ihave Hlf1 := hload_f1 $$ [Hp_ov]; · iframe Hlp_ov_1 Hinb_ov Hp_ov
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s1 Hp_s2 Hdst Hk] Hlf1
              iintro %vb %tyb ⟨⟨%hvb, %htyb⟩, Hp_ov⟩; subst hvb htyb
              iexists false; isplitr; · (ipureintro; exact ⟨rfl, rfl, hadata_exp.symm⟩)
              iintro %st2 %hsr2; rcases gc_sameRuntime_frame hsr2 hst1_th with ⟨fr2, hst2_th, hfn2, hloc2⟩
              have hcur2 : st2.th.curFrame = .ret fr2 := by rw [hst2_th, Thread.curFrame_append_singleton]
              have Hlp_ov2 : localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ⊢@{IProp GF}
                  localPlace X86_64 fr2 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 := by
                unfold localPlace; iintro ⟨%⟨hf, hg⟩, Hi⟩; isplitr; { ipureintro; exact ⟨(hfn2.trans hfn1) ▸ hf, (hloc2.trans hloc1) ▸ hg⟩ }; iexact Hi
              have Hlp_dst2 : localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 ⊢@{IProp GF}
                  localPlace X86_64 fr2 dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 := by
                unfold localPlace; iintro ⟨%⟨hf, hg⟩, Hi⟩; isplitr; { ipureintro; exact ⟨(hfn2.trans hfn1) ▸ hf, (hloc2.trans hloc1) ▸ hg⟩ }; iexact Hi
              ihave #Hlp_ov_2 := Hlp_ov2 $$ Hlp_ov; ihave #Hlp_dst_2 := Hlp_dst2 $$ Hlp_dst
              have hload_f0 : iprop(localPlace X86_64 fr2 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1)
                    (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy) ⊢@{IProp GF}
                  LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
                    st2.th (.Load (.Field (.Local ⟨mkName ov⟩) 0))
                    (fun v0_o ty0_o => iprop(⌜v0_o = .Int (Int.ofNat (x.toNat + y.toNat)) ∧ ty0_o = gcU64Ty⌝ ∗
                      live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy)) := by
                refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th _ _ _ ?_
                refine lplace_field ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th (.Local ⟨mkName ov⟩) 0 _ _ ?_
                iintro ⟨#Hlp_ov2i, Hp_ov⟩
                ihave Hpl_ov := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th fr2 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 hcur2 $$ Hlp_ov2i
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_ov] Hpl_ov
                iintro %pov %tyov ⟨%hpov, %htyov⟩; subst hpov htyov
                have hinb_ba0 : SpecInt.inBounds ((stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true := by
                  have hlo0 : (0 : Int) ≤ ba_ov + 0 := Int.add_nonneg (Int.le_of_lt hba_ov) (by decide)
                  have hhi0 : ba_ov + 0 ≤ ba_ov + 16 := Int.add_le_add_left (by decide : (0 : Int) ≤ 16) ba_ov
                  simpa [stackPlace, ThinPointer.widen, Size.bytes] using specInt_inBounds_unsigned_le hlo0 hhi0 hinb_ov
                iexists [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)], { «end» := gcSz16, align := gcAl8, packed_align := none }, none,
                  { raw := 0 }, gcU64Ty, (.Sized gcSz16 gcAl8), gcSz16, (.Sized gcSz8 gcAl8), .discard
                isplitr; · (ipureintro; exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, Nat.zero_le _, rfl, by decide, hinb_ba0⟩)
                isplitr; · (unfold ptr_inbounds_alive; simp [Size.bytes]; itrivial)
                iintro _; irevert Hp_ov; unfold gcTupleU64BoolTy; iintro Hp_ov
                icases live_place_pts_tuple_field_acc_read pc0.env (stackPlace id_ov ba_ov) (.own 1)
                  [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false] [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)]
                  { «end» := gcSz16, align := gcAl8, packed_align := none } 0 { raw := 0 } gcU64Ty
                  (hprog ▸ gc_tupleU64Bool_wf _) hal_ov_flds rfl $$ Hp_ov with ⟨%vf0, %hvf0, Hf0, Hclose0⟩
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvf0; subst hvf0
                have hov_off0 :
                    ({ (stackPlace id_ov ba_ov) with ptr := if (!(LayoutStrategy.Sized gcSz8 gcAl8).isSized) = true then
                      ({ addr := (stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes,
                         provenance := (stackPlace id_ov ba_ov).ptr.thin_pointer.provenance } : MrThinPtr).widen (stackPlace id_ov ba_ov).ptr.metadata
                    else ({ addr := (stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes,
                            provenance := (stackPlace id_ov ba_ov).ptr.thin_pointer.provenance } : MrThinPtr).widen none } : MrPlace) =
                    placeOffset (stackPlace id_ov ba_ov) { raw := 0 } := rfl
                dsimp only; rw [hov_off0]; iexists (.own 1), (.Int (Int.ofNat (x.toNat + y.toNat)))
                isplitr; · (ipureintro; exact ⟨hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩)
                isplitl [Hf0]; · iexact Hf0
                iintro Hf0; ihave Hp_ov := Hclose0 $$ Hf0
                ihave Hun_ov' := live_place_pts_to_uninit pc0.env (stackPlace id_ov ba_ov) (.own 1) _ _ $$ Hp_ov
                isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hun_ov'
              have hretag_f : ∀ b : Bool, Bool.and b (!tyDefinitelyNoRetag ctx.krate intTy) = false := by
                intro b; rw [hk]; rcases hintTy with rfl | rfl <;> exact Bool.and_false b
              have hv_sum : ⊢@{IProp GF} val_valid X86_64 pc0.env (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty := by
                unfold val_valid gcU64Ty; ipureintro; exact gc_u64_canRepresent_of_lt hnoov
              cases isLiveDst
              · irevert Hdst; dsimp only [cond]; iintro Hdst
                iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by rcases hintTy with rfl | rfl <;> rfl)⟩)
                iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
                rw [hk, hp, hbundle] at hpl3 hrl3; rw [hbundle, hprog] at hpi3 hvi3
                have hmD3 := gc_placeLowers_local hpl3; subst hmD3
                have hmmD3 := gc_placeInst_local hpi3; subst hmmD3
                have hmR3 := gc_opLowers_moveLocalField (Or.inl rfl) hov_nn hov_nb hov_nd hrl3; subst hmR3
                have hmmR3 : mmR3 = .Load (.Field (.Local ⟨mkName ov⟩) 0) := by
                  cases hvi3 with | load _ mmF hpf => cases hpf with | field _ _ mmL hpl => rw [gc_placeInst_local hpl]; rfl
                subst hmmR3
                ihave Hpl_dst := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  st2.th fr2 dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur2 $$ Hlp_dst_2
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                  [Hdst Hp_ov Hp_s1 Hp_s2 Hk] Hpl_dst
                iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
                ihave Hlf0 := hload_f0 $$ [Hp_ov]; · iframe Hlp_ov_2 Hp_ov
                iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                  [Hdst Hp_s1 Hp_s2 Hk] Hlf0
                iintro %v0_o %ty0_o ⟨⟨%hv0_o, %hty0_o⟩, Hun_ov'⟩; subst hv0_o hty0_o
                isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩)
                isplitl [Hdst]; · iexact Hdst
                isplitr; · iapply hv_sum
                rw [hretag_f]; simp only [Bool.false_eq_true, ↓reduceIte]
                iintro Hp_dst %st3 %hsr3
                iapply Hk $$ Hp_dst Hun_ov' Hp_s1 Hp_s2 %st3 []; ipureintro; exact (hsr1.trans hsr2).trans hsr3
              · irevert Hdst; dsimp only [cond]; iintro Hdst
                iapply (last_assign_noSafePtrs_live' ⟨(fun _ h => by cases h), Or.inl (by rcases hintTy with rfl | rfl <;> rfl)⟩)
                iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
                rw [hk, hp, hbundle] at hpl3 hrl3; rw [hbundle, hprog] at hpi3 hvi3
                have hmD3 := gc_placeLowers_local hpl3; subst hmD3
                have hmmD3 := gc_placeInst_local hpi3; subst hmmD3
                have hmR3 := gc_opLowers_moveLocalField (Or.inl rfl) hov_nn hov_nb hov_nd hrl3; subst hmR3
                have hmmR3 : mmR3 = .Load (.Field (.Local ⟨mkName ov⟩) 0) := by
                  cases hvi3 with | load _ mmF hpf => cases hpf with | field _ _ mmL hpl => rw [gc_placeInst_local hpl]; rfl
                subst hmmR3
                ihave Hpl_dst := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                  st2.th fr2 dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur2 $$ Hlp_dst_2
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                  [Hdst Hp_ov Hp_s1 Hp_s2 Hk] Hpl_dst
                iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
                ihave Hlf0 := hload_f0 $$ [Hp_ov]; · iframe Hlp_ov_2 Hp_ov
                iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                  [Hdst Hp_s1 Hp_s2 Hk] Hlf0
                iintro %v0_o %ty0_o ⟨⟨%hv0_o, %hty0_o⟩, Hun_ov'⟩; subst hv0_o hty0_o
                iexists v_old
                isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ gc_u64_wf _, gc_u64_noSafePtrs⟩)
                isplitl [Hdst]; · iexact Hdst
                isplitr; · iapply hv_sum
                rw [hretag_f]; simp only [Bool.false_eq_true, ↓reduceIte]
                iintro Hp_dst %st3 %hsr3
                iapply Hk $$ Hp_dst Hun_ov' Hp_s1 Hp_s2 %st3 []; ipureintro; exact (hsr1.trans hsr2).trans hsr3
            · dsimp only [ArgRes, P_pers_add]; iframe Hlp_dst Hlp_ov Hlp_s1 Hlp_s2 Hinb_ov Hp_s1 Hp_s2 Hdst Hk
          · dsimp only [ArgRes, P_pers_add]; iframe Hlp_dst Hlp_ov Hlp_s1 Hlp_s2 Hinb_ov Hp_s1 Hp_s2 Hdst Hk
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hcargs
    simp only [Bool.and_false] at hcargs; cases hcargs

gc_def_sb doubleValEvalSb doubleValEvalFd_body := doubleValEvalFd

private theorem doubleValEval_lowered : AstFunLowered containersCrate 8 containersProgBundle doubleValEvalFd doubleValEvalPf := by gc_prove_lowered
private theorem doubleValEval_inst : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl doubleValEvalPf emptyMonoEnv doubleValEvalMfn := by
  rw [doubleValEvalMfn_eq]; gc_prove_inst

private theorem doubleValEvalGen_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (fd0 : MiniRust.LLBC.FunDecl) (pf0 : PolyFunction) (mfn0 : Function) (hsb0 : fd0.body = some doubleValEvalSb)
    (hlower0 : AstFunLowered containersCrate 8 containersProgBundle fd0 pf0)
    (hinst0 : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl pf0 emptyMonoEnv mfn0)
    (hmfn_args : mfn0.args = [⟨mkName 1⟩]) (hmfn_ret : mfn0.ret = ⟨mkName 0⟩)
    (hmfn_l0 : mfn0.locals.get ⟨mkName 0⟩ = some gcU64Ty) (hmfn_l1 : mfn0.locals.get ⟨mkName 1⟩ = some gcRefShrStructU64Ty)
    (hmfn_l2 : mfn0.locals.get ⟨mkName 2⟩ = some gcU64Ty) (hmfn_l3 : mfn0.locals.get ⟨mkName 3⟩ = some gcU64Ty)
    (hmfn_l4 : mfn0.locals.get ⟨mkName 4⟩ = some gcTupleU64BoolTy)
    (hsty_nn : isNonNullTy containersCrate (gcSbLocalDerefTy doubleValEvalSb 1) = false)
    (hsty_nb : isLoweredBoxTy containersCrate (gcSbLocalDerefTy doubleValEvalSb 1) = false)
    (hsty_nd : isDynMetadataTy containersCrate (gcSbLocalDerefTy doubleValEvalSb 1) = false)
    (hsty_res : checkAllMatchingPolyTysResolve containersCrate containersProgBundle emptyMonoEnv (gcSbLocalDerefTy doubleValEvalSb 1) gcStructU64Ty = true)
    (hadd_cal : checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersTbl emptyMonoEnv (gcSbCallFp doubleValEvalSb 6) addOverflowU64Name = true)
    (hadd_notC : checkCallRegularAbi containersCrate (gcSbCallFp doubleValEvalSb 6) .C = false)
    (hov_nn : isNonNullTy containersCrate (gcSbLocalTy doubleValEvalSb 4) = false)
    (hov_nb : isLoweredBoxTy containersCrate (gcSbLocalTy doubleValEvalSb 4) = false)
    (hov_nd : isDynMetadataTy containersCrate (gcSbLocalTy doubleValEvalSb 4) = false)
    (dq : DFrac) (pl : MrPlace) (v : UInt64) (hnoov : v.toNat + v.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn0 (doubleValEvalSpec pc dq pl v hnoov) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog hfn_dom; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcProgCtxOf env0 rfl
  let pcOrig : ProgCtx X86_64 :=
    { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  have hspec_eq : doubleValEvalSpec (GF := GF) pcOrig dq pl v hnoov = doubleValEvalSpec (GF := GF) pc0 dq pl v hnoov := rfl
  rw [hspec_eq, lfn_spec_env_eq (pc₁ := pcOrig) (pc₂ := pc0) rfl]
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ containersTbl containersCrate 8 fd0 doubleValEvalSb pf0 mfn0
      containers_widePtrWf hsb0 hlower0 hinst0
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn (doubleValEvalSpec pc0 dq pl v hnoov)
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun ctx TermPost (doubleValEvalSpec pc0 dq pl v hnoov))
  · intro ci ret_ptr arg_ptrs args hap _
    iintro Hpre
    iunfold doubleValEvalSpec at Hpre
    icases Hpre with ⟨%⟨heq_args, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl⟩, Hpl, #Hinb_pl⟩
    subst heq_args
    let D : IProp GF := iprop(
      live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty ∗
      live_place_inbounds X86_64 pl gcSz8)
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args
        [(.Ptr pl.ptr, gcRefShrStructU64Ty)] := by
      rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]
      exact ⟨gcRefShrStructU64Ty, hmfn_l1, gc_refShrStructU64_wf _, rfl,
        .inr (gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env pl dq _ hpl_meta), trivial⟩
    iexists D
    isplitr; · (ipureintro; exact hDeref)
    isplitl [Hpl]; · (dsimp only [D]; iframe Hpl Hinb_pl)
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hpl, _⟩
    have hap' : arg_ptrs.length = 1 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
    irevert Hargs; rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]; unfold live_frame_args_pts
    dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, _⟩
    have hret_ty_eq : ci.callee_ret_ty = gcU64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcU64Ty by
        rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, gc_u64_layout] at hlay0
    rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = gcRefShrStructU64Ty := by
      have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some gcRefShrStructU64Ty := by rw [hp.2.1]; exact hmfn_l1
      rw [h1] at hfty1; exact (Option.some.inj hfty1).symm
    rw [hfty1', gc_refShrStructU64_layout] at hlay1
    rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hperm0 : fr0.locals.entries.Perm
        [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] := by
      have hpm := hp.2.2.2.2.1
      rwa [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args, hret_eq, hp1_eq] at hpm
    have hlocs0 : MainLocals fr0.locals
        [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] :=
      MainLocals.of_perm_sorted hp.2.2.2.2.2.1 hperm0
    ast_unfold_body
    dsimp only [gcSbLocalDerefTy, gcSbLocalTy, gcSbCallFp, doubleValEvalSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hsty_nn hsty_nb hsty_nd hsty_res hadd_cal hadd_notC hov_nn hov_nb hov_nd
    -- [0] StorageLive 0
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl)
    iintro %st1 %hst1
    have hst1_th : st1.th =
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } :=
      hst1.trans hp.1
    -- [1] StorageLive 4 (: (u64, bool))
    iapply (gc_step_sl 4 gcTupleU64BoolTy gcSz16 gcAl8 fr0 hst1_th hp.2.1 hlocs0 rfl
      hmfn_l4 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
    iintro %id4 %ba4 %fr2 %st2 %⟨hba4, hal4, hinb4, hfn2, hlocs2, hst2_th⟩ Htok4 Hun4 #Hinfo4
    ihave #Hinb4 := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id4 .Stack ba4 gcSz16 gcAl8 $$ Hinfo4
    iapply (gc_step_sl 2 gcU64Ty gcSz8 gcAl8 fr2 hst2_th hfn2 hlocs2 rfl hmfn_l2 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id2 %ba2 %fr3 %st3 %⟨_, _, _, hfn3, hlocs3, hst3_th⟩ Htok2 Hun2 #Hinfo2
    ihave #Hlp2_3 := gc_localPlace_of_allocInfo fr3 2 id2 ba2 gcU64Ty gcSz8 gcAl8 (by rw [hfn3]; exact hmfn_l2) (hlocs3.get (by simp)) $$ Hinfo2
    ihave #Hlp1_3 := gc_localPlace_of_allocInfo fr3 1 id1 p1.addr gcRefShrStructU64Ty gcSz8 gcAl8 (by rw [hfn3]; exact hmfn_l1) (hlocs3.get (by simp)) $$ Hinfo1
    iapply (gc_step_deref_field0_u64 (ctx := ctx) rfl rfl rfl rfl hsty_nn hsty_nb hsty_nd hsty_res
      fr3 (by rw [hst3_th, Thread.curFrame_append_singleton]) id2 id1 ba2 p1.addr dq pl v hpl_al hpl_meta hba_pl hal_pl hinb_pl) $$ Hlp2_3 Hlp1_3 Hun2 Hp1 Hpl Hinb_pl
    iintro Hp2 Hp1 Hpl %st4 %hsr4; rcases gc_sameRuntime_frame hsr4 hst3_th with ⟨fr4, hst4_th, hfn4, hloc4⟩
    have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
    iapply (gc_step_sl 3 gcU64Ty gcSz8 gcAl8 fr4 hst4_th (hfn4.trans hfn3) hlocs4 rfl hmfn_l3 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id3 %ba3 %fr5 %st5 %⟨_, _, _, hfn5, hlocs5, hst5_th⟩ Htok3 Hun3 #Hinfo3
    ihave #Hlp3_5 := gc_localPlace_of_allocInfo fr5 3 id3 ba3 gcU64Ty gcSz8 gcAl8 (by rw [hfn5]; exact hmfn_l3) (hlocs5.get (by simp)) $$ Hinfo3
    ihave #Hlp1_5 := gc_localPlace_of_allocInfo fr5 1 id1 p1.addr gcRefShrStructU64Ty gcSz8 gcAl8 (by rw [hfn5]; exact hmfn_l1) (hlocs5.get (by simp)) $$ Hinfo1
    iapply (gc_step_deref_field0_u64 (ctx := ctx) rfl rfl rfl rfl hsty_nn hsty_nb hsty_nd hsty_res
      fr5 (by rw [hst5_th, Thread.curFrame_append_singleton]) id3 id1 ba3 p1.addr dq pl v hpl_al hpl_meta hba_pl hal_pl hinb_pl) $$ Hlp3_5 Hlp1_5 Hun3 Hp1 Hpl Hinb_pl
    iintro Hp3 Hp1 Hpl %st6 %hsr6; rcases gc_sameRuntime_frame hsr6 hst5_th with ⟨fr6, hst6_th, hfn6, hloc6⟩
    have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
    have hfn6_ctx : fr6.func = ctx.mfn := hfn6.trans hfn5
    ihave #Hlp0_6 := gc_localPlace_of_allocInfo fr6 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8 (by rw [hfn6_ctx]; exact hmfn_l0) (hlocs6.get (by simp)) $$ Hinfo0
    ihave #Hlp4_6 := gc_localPlace_of_allocInfo fr6 4 id4 ba4 gcTupleU64BoolTy gcSz16 gcAl8 (by rw [hfn6_ctx]; exact hmfn_l4) (hlocs6.get (by simp)) $$ Hinfo4
    ihave #Hlp2_6 := gc_localPlace_of_allocInfo fr6 2 id2 ba2 gcU64Ty gcSz8 gcAl8 (by rw [hfn6_ctx]; exact hmfn_l2) (hlocs6.get (by simp)) $$ Hinfo2
    ihave #Hlp3_6 := gc_localPlace_of_allocInfo fr6 3 id3 ba3 gcU64Ty gcSz8 gcAl8 (by rw [hfn6_ctx]; exact hmfn_l3) (hlocs6.get (by simp)) $$ Hinfo3
    iapply (gc_step_checked_add false (ctx := ctx) rfl rfl rfl rfl hfn_dom (calleeName := addOverflowU64Name) (calleeMfn := addOverflowU64Mfn) hadd_cal
      addOverflowU64Mfn_get addOverflowU64Mfn_wf addOverflowU64Mfn_vsz hadd_notC addOverflowU64Mfn_cc addOverflowU64Mfn_start addOverflowU64Mfn_ret addOverflowU64Mfn_args
      addOverflowU64Mfn_l0 addOverflowU64Mfn_l1 addOverflowU64Mfn_l2 addOverflowU64Mfn_bb0 v v hnoov (Or.inl rfl) hov_nn hov_nb hov_nd (Or.inl rfl) rfl rfl
      fr6 hst6_th hmfn_l4 id0 id4 id2 id3 ret_ptr.addr ba4 ba2 ba3 (hlocs6.get (by simp)) hba4 hal4 hinb4 unitValue) $$ Hlp0_6 Hlp4_6 Hlp2_6 Hlp3_6 [Hun0] Hun4 [Hinb4] Hp2 Hp3
    · dsimp only [cond]; iexact Hun0
    · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb4
    iintro Hp0 Hun4 Hp2 Hp3 %st9 %hsr9; rcases gc_sameRuntime_frame hsr9 hst6_th with ⟨fr9, hst9_th, hfn9, hloc9⟩
    have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs6
    iapply (gc_step_sd_live 3 gcU64Ty gcSz8 gcAl8 fr9 hst9_th (hfn9.trans hfn6_ctx) hlocs9 rfl hmfn_l3 gc_u64_layout (gc_u64_wf _) id3 ba3 (.Int (Int.ofNat v.toNat)) (by simp))
    isplitl [Htok3]; · iexact Htok3
    isplitl [Hp3]; · iexact Hp3
    iintro %fr10 %st10 %⟨hfn10, hlocs10, hst10_th⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs10
    iapply (gc_step_sd_live 2 gcU64Ty gcSz8 gcAl8 fr10 hst10_th hfn10 hlocs10 rfl hmfn_l2 gc_u64_layout (gc_u64_wf _) id2 ba2 (.Int (Int.ofNat v.toNat)) (by simp))
    isplitl [Htok2]; · iexact Htok2
    isplitl [Hp2]; · iexact Hp2
    iintro %fr11 %st11 %⟨_, hlocs11, hst11_th⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs11
    let ptr4 : ThinPointer (BasicProvenance Unit) := ⟨ba4, some (id4, ())⟩
    let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨p1.addr, some (id1, ())⟩
    have hperm_ret : fr11.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 4⟩, ptr4), (⟨mkName 1⟩, ptr1)]) := by
      rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, hret_eq]; exact hlocs11.perm.trans (List.Perm.swap _ _ _)
    have hv_add : (v + v).toNat = v.toNat + v.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnoov]
    iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := (doubleValEvalSpec pc0 dq pl v hnoov).Post ci.γt)
      fr11 (by rw [hst11_th]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat (v.toNat + v.toNat))) id0 gcSz8 gcAl8
      [(⟨mkName 4⟩, ptr4), (⟨mkName 1⟩, ptr1)] hperm_ret hprov0
      (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
    isplitl [Htok0]; · iexact Htok0
    isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0)
    isplitl [Htok4 Hun4 Htok1 Hp1]
    · dsimp only [listSep]
      isplitl [Htok4 Hun4]
      · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 4⟩ ptr4 id4 gcSz16 gcAl8 gcTupleU64BoolTy hmfn_l4 gc_tupleU64Bool_layout rfl)
        isplitl [Htok4]; · iexact Htok4
        dsimp only [ptr4]; rw [gc_stackPlace_widen_eq]; iexact Hun4
      isplitl [Htok1 Hp1]
      · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 gcSz8 gcAl8 (.Ptr pl.ptr) gcRefShrStructU64Ty hmfn_l1 gc_refShrStructU64_layout rfl)
        isplitl [Htok1]; · iexact Htok1
        dsimp only [ptr1]; rw [gc_stackPlace_widen_eq]; iexact Hp1
      · itrivial
    isplitl [Htok]; · iexact Htok
    iunfold doubleValEvalSpec; rw [hv_add]; isplitr; { ipureintro; rfl }; iframe Hpl Hinb_pl

private def gcSimpleTrEq : ResolvedTraitRef → ResolvedTraitRef → Bool
  | .Builtin t1 [] c1, .Builtin t2 [] c2 => t1 == t2 && c1 == c2
  | .Impl i1 [] [] [], .Impl i2 [] [] [] => i1 == i2
  | .NoopDestruct, .NoopDestruct => true
  | _, _ => false

private theorem gcSimpleTrEq_sound {a b : ResolvedTraitRef} (h : gcSimpleTrEq a b = true) : a = b := by
  unfold gcSimpleTrEq at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · exact congrArg (ResolvedTraitRef.Impl · [] [] []) (beq_iff_eq.mp h)
  · rfl
  · cases h

private def gcSimplePwEq : TraitParentWitness → TraitParentWitness → Bool
  | .empty, .empty => true
  | .mk [(r1, .empty)] [], .mk [(r2, .empty)] [] => gcSimpleTrEq r1 r2
  | _, _ => false

private theorem gcSimplePwEq_sound {a b : TraitParentWitness} (h : gcSimplePwEq a b = true) : a = b := by
  unfold gcSimplePwEq at h; split at h
  · rfl
  · exact congrArg (fun r => TraitParentWitness.mk [(r, .empty)] []) (gcSimpleTrEq_sound h)
  · cases h

private def gcIsU64Rty : ResolvedTy → Bool
  | { ty := .Int ⟨.Unsigned, ⟨s1⟩⟩, pointee := ⟨.Sized ⟨s2⟩ ⟨l2⟩, true, .Sized [], true, true⟩,
      isPointeeOnly := false, nicheTree := .none, isCycleStub := false, poTree := .plain,
      dynAssocs := [], dynAssocDestructs := [], dynAssocArgKeys := [], dynAssocValKeys := [],
      nominalKey := .int ⟨.Unsigned, ⟨s3⟩⟩, rawUnpin? := none, rawUnsafeUnpin? := none } =>
    s1 == 8 && s2 == 8 && l2 == 3 && s3 == 8
  | _ => false

private theorem gcIsU64Rty_eq {a : ResolvedTy} (h : gcIsU64Rty a = true) :
    a = { ty := gcU64Ty, pointee := gcU64Pointee, nominalKey := .int gcU64Int } := by
  unfold gcIsU64Rty at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · cases h

private def gcIsOkMonoEq (r : Except String ResolvedCallee) (k : MonoKey) : Bool :=
  match r, k with
  | .ok (.mono { funId := f1, env := { tyArgs := [t1], constArgs := [], traitArgs := [a1, b1, c1], traitArgParents := [p1, q1, s1], selfTraitRef? := none }, inStaticInit := false, cyclicGids := [], cyclicNoRetagArgs := [] }),
    { funId := f2, env := { tyArgs := [t2], constArgs := [], traitArgs := [a2, b2, c2], traitArgParents := [p2, q2, s2], selfTraitRef? := none }, inStaticInit := false, cyclicGids := [], cyclicNoRetagArgs := [] } =>
    f1 == f2 && gcIsU64Rty t1 && gcIsU64Rty t2 && gcSimpleTrEq a1 a2 && gcSimpleTrEq b1 b2 && gcSimpleTrEq c1 c2 &&
    gcSimplePwEq p1 p2 && gcSimplePwEq q1 q2 && gcSimplePwEq s1 s2
  | _, _ => false

private theorem gcIsOkMonoEq_sound {r : Except String ResolvedCallee} {k : MonoKey}
    (h : gcIsOkMonoEq r k = true) : r = .ok (.mono k) := by
  unfold gcIsOkMonoEq at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, ht1⟩, ht2⟩, ha⟩, hb⟩, hc⟩, hp⟩, hq⟩, hs⟩
    rw [gcIsU64Rty_eq ht1, gcIsU64Rty_eq ht2, gcSimpleTrEq_sound ha, gcSimpleTrEq_sound hb,
      gcSimpleTrEq_sound hc, gcSimplePwEq_sound hp, gcSimplePwEq_sound hq, gcSimplePwEq_sound hs]
  · cases h

/-- Verified structured LLBC AST specification for `<DoubleVal as Eval>::eval(&self) -> u64` (`fun[12]`). -/
theorem doubleValEval_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (pl : MrPlace) (v : UInt64) (hnoov : v.toNat + v.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost doubleValEvalMfn (doubleValEvalSpec pc dq pl v hnoov) :=
  doubleValEvalGen_lfn_spec pc hprog TermPost hfn_dom doubleValEvalFd doubleValEvalPf doubleValEvalMfn
    doubleValEvalFd_body doubleValEval_lowered doubleValEval_inst
    (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl) (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl)
    (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl) (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl)
    (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl) (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl)
    (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl)
    (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl)
    (gc_matchingPolyTysResolve_of_unique (target := 286) (fun _ => gc_tyLowers_adt0_eq (by gc_kernel_rfl)) (by gc_kernel_rfl))
    (by
      rw [addOverflowU64Name_eq]
      exact gc_calleesResolve_1ty_3tr (pt0 := 0) (id0 := 8) (id1 := 147) (id2 := 4) (key0 := addOverflowU64Key)
        (fun _ => gc_tyLowers_u64_eq)
        (fun _ => gc_traitRefLowers_builtin_eq (by gc_kernel_rfl))
        (fun _ => gc_traitRefLowers_impl0_eq (by gc_kernel_rfl))
        (fun _ => gc_traitRefLowers_builtin_eq (by gc_kernel_rfl))
        (gcIsOkMonoEq_sound (by gc_kernel_cbv)) (gc_some_of_getD_ne addOverflowU64Name_eq (by decide)))
    (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl) dq pl v hnoov

noncomputable def gcDynEvalPointee : PointeeInfo :=
  match gcRefShrDynEvalTy with | .Ptr (.Ref _ p) => p | _ => gcStructU64Pointee

theorem gcRefShrDynEvalTy_eq : gcRefShrDynEvalTy = .Ptr (.Ref .Immutable gcDynEvalPointee) := by
  unfold gcDynEvalPointee; rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl
theorem gcDynEvalPointee_layout : gcDynEvalPointee.layout = .TraitObject gcDynEvalTraitName := by
  unfold gcDynEvalPointee; rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl
theorem gcDynEvalPointee_inhabited : gcDynEvalPointee.inhabited = true := by
  unfold gcDynEvalPointee; rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl
theorem gcRefShrDynEval_layout : gcRefShrDynEvalTy.layout? X86_64 = some (.Sized gcSz16 gcAl8) := by
  rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl

theorem gcRefShrDynEval_wf : gcRefShrDynEvalTy.Wf X86_64 containersMonoProg := by
  rw [gcRefShrDynEvalTy_fast]
  exact MiniRust.Poly.checkTyWfFuel_sound X86_64 containersMonoProg gcRefShrDynEvalTyFast 128 (by gc_kernel_cbv)

omit [LLBCBaseGS GF] in
theorem gc_iwp_checkValueDeref_ptr_dynEval
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (pl : MrPlace) (dq : DFrac) (v : MrValue)
    (vtPtr : MrThinPtr) (vt : VTable)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hvt_sz : vt.size = gcSz8) :
    let widePtr := pl.ptr.thin_pointer.widen (some (.VTablePointer vtPtr))
    iprop(live_place_pts X86_64 env pl dq v gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr widePtr) gcRefShrDynEvalTy).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts X86_64 env pl dq v gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8) }} := by
  intro widePtr
  have hvtl : env.vtableLookup vtPtr = .ret vt := vtableLookup_of_vtableFromPtr env vtPtr vt hfrom
  have hcomp_sz : env.computeSize gcDynEvalPointee.layout widePtr.metadata = .ret gcSz8 := by
    dsimp only [widePtr, ThinPointer.widen]; unfold GlobalEnv.computeSize
    rw [gcDynEvalPointee_layout]; unfold LayoutStrategy.computeSizeAndAlign
    rw [hvtl]; dsimp only [bind, Monad.toBind, ITree.bind, Pure.pure]; rw [hvt_sz]; rfl
  have hvs : iprop(live_place_pts X86_64 env pl dq v gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8) ⊢@{IProp GF}
      |={⊤, ⊤}=> ∃ dq_a : DFrac, ptr_inbounds_alive X86_64 widePtr.thin_pointer gcSz8.bytes dq_a ∗
        (ptr_inbounds_alive X86_64 widePtr.thin_pointer gcSz8.bytes dq_a ={⊤, ⊤}=∗
          iprop(live_place_pts X86_64 env pl dq v gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8)) := by
    have htp : widePtr.thin_pointer = pl.ptr.thin_pointer := rfl
    rw [htp]
    exact live_place_inbounds_vs_direct env pl dq v gcStructU64Ty gcSz8 gcAl8 gc_structU64_layout
  rw [gcRefShrDynEvalTy_eq]
  exact iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP env TermPost) NoErrPost tid env widePtr
    (.Ref .Immutable gcDynEvalPointee) gcDynEvalPointee gcSz8 _ _ rfl hcomp_sz hvs

noncomputable def vtShimSpec (pc : ProgCtx X86_64) (dq : DFrac) (pl : MrPlace)
    (vtPtr : MrThinPtr) (vt : VTable) (inVal outVal : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr (pl.ptr.thin_pointer.widen (some (.VTablePointer vtPtr))), gcRefShrDynEvalTy)] ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
      vt.trait_name = gcDynEvalTraitName ∧ vt.size = gcSz8 ∧ vt.align = gcAl8⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat outVal.toNat)⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)

private theorem gc_thin_ptr_transmute_refStructU64 (tp : MrThinPtr)
    (hinb : SpecInt.inBounds tp.addr .Unsigned (Target.ptrSize X86_64) = true) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      Ty.encode X86_64 (.Ptr (.Raw .None)) (.Ptr (tp.widen none)) = .ret bs ∧
      OptionT.run (@Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd gcRefShrStructU64Ty bs) =
        .ret (some (.Ptr (tp.widen none))) := by
  obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret X86_64 tp hinb
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (tp.provenance.map fun p => ⟨p, i⟩)
  have henc : Ty.encode X86_64 (.Ptr (.Raw .None)) (.Ptr (tp.widen none)) = .ret bs := by
    unfold Ty.encode
    have hwp : (PtrType.Raw .None).asWidePair X86_64 = .ret none := rfl
    simp only [hwp, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]
    exact henc_raw
  have hdec_ptr : OptionT.run (@decodePtr X86_64 _ (BasicProvenance Unit) instBEqProd bs) = .ret (some tp) :=
    decodePtr_encodePtr_ret X86_64 tp bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec : OptionT.run (@Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd gcRefShrStructU64Ty bs) =
      .ret (some (.Ptr (tp.widen none))) := by
    unfold gcRefShrStructU64Ty Ty.decode
    have hwp : (PtrType.Ref .Immutable gcStructU64Pointee).asWidePair X86_64 = .ret none := rfl
    simp only [OptionT.run_bind, hwp]
    change OptionT.run (do let ptr ← @decodePtr X86_64 _ (BasicProvenance Unit) instBEqProd bs; return Value.Ptr (ptr.widen none)) = _
    simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
  exact ⟨bs, henc, hdec⟩

/-- Parametric structured LLBC AST proof for Charon's 5-statement `VTableMethod` shims
    (`fun[38]` `ConstVal::eval::VTableMethod` and `fun[40]` `DoubleVal::eval::VTableMethod`). -/
private theorem vtShimGen_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (shimFd : MiniRust.LLBC.FunDecl) (shimSb : MiniRust.LLBC.StructuredBody) (shimPf : PolyFunction) (shimMfn : Function)
    (innerFp : MiniRust.LLBC.FnPtr) (innerName : FnName) (innerMfn : Function)
    (refConcTy refDynTy : MiniRust.LLBC.Ty) (uwCall : MiniRust.LLBC.Block)
    (hsb : shimFd.body = some shimSb) (hargc : shimSb.argCount = 1)
    (hstmts : shimSb.body.statements = [
      .StorageLive 0, .StorageLive 2,
      .Assign { kind := .Local 2, ty := refConcTy } (.UnaryOp (.Cast (.Concretize refConcTy [])) (.Move { kind := .Local 1, ty := refDynTy })),
      .Call { func := .Regular innerFp, args := [.Move { kind := .Local 2, ty := refConcTy }] } { kind := .Local 0, ty := .Scalar (.Integer (.Unsigned .U64)) } uwCall,
      .Return])
    (hlower : AstFunLowered containersCrate 8 containersProgBundle shimFd shimPf)
    (hstd : StandardFunInst X86_64 containersProgBundle containersMonoProg containersTbl shimPf emptyMonoEnv shimMfn)
    (hnoDrop : ∀ bid pbb, (bid, pbb) ∈ shimPf.blocks → isPolyDropTerm pbb.terminator = false)
    (hmfn_args : shimMfn.args = [⟨mkName 1⟩]) (hmfn_ret : shimMfn.ret = ⟨mkName 0⟩)
    (hmfn_l0 : shimMfn.locals.get ⟨mkName 0⟩ = some gcU64Ty) (hmfn_l1 : shimMfn.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy)
    (hmfn_l2 : shimMfn.locals.get ⟨mkName 2⟩ = some gcRefShrStructU64Ty)
    (hleaf_src : isLeafPtrTy containersCrate refDynTy = true) (hleaf_dst : isLeafPtrTy containersCrate refConcTy = true)
    (hnwrap_src : needsRawPtrWrap containersCrate refDynTy = false) (hnb_dst : isLoweredBoxTy containersCrate refConcTy = false)
    (hres_dst : checkAllMatchingPolyTysResolve containersCrate containersProgBundle emptyMonoEnv refConcTy gcRefShrStructU64Ty = true)
    (hcal_chk : checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersTbl emptyMonoEnv innerFp innerName = true)
    (hget_in : containersMonoProg.functions.get innerName = some innerMfn)
    (hin_wf : Function.Wf X86_64 innerMfn containersMonoProg) (hin_vsz : Function.localsValidSize X86_64 innerMfn = true)
    (hin_notC : checkCallRegularAbi containersCrate innerFp .C = false) (hin_cc : innerMfn.calling_convention = .Rust)
    (hin_ret : innerMfn.locals.get innerMfn.ret = some gcU64Ty) (hin_args : innerMfn.args = [⟨mkName 1⟩])
    (hin_l1 : innerMfn.locals.get ⟨mkName 1⟩ = some gcRefShrStructU64Ty)
    (dq : DFrac) (pl : MrPlace) (vtPtr : MrThinPtr) (vt : VTable) (inVal outVal : UInt64)
    (Hinner : ⊢@{IProp GF} lfn_spec pc TermPost innerMfn
      { Pre := fun _ args => iprop(
          ⌜args = [(.Ptr pl.ptr, gcRefShrStructU64Ty)] ∧
            pl.aligned = true ∧ pl.ptr.metadata = none ∧
            0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
          live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
          live_place_inbounds X86_64 pl gcSz8)
        Post := fun _ rv => iprop(
          ⌜rv = .Int (Int.ofNat outVal.toNat)⌝ ∗
          live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
          live_place_inbounds X86_64 pl gcSz8) }) :
    ⊢@{IProp GF} lfn_spec pc TermPost shimMfn (vtShimSpec pc dq pl vtPtr vt inVal outVal) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog hfn_dom Hinner; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcProgCtxOf env0 rfl
  rw [lfn_spec_env_eq (pc₁ := { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }) (pc₂ := pc0) rfl] at Hinner ⊢
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.ofStandard κ containersTbl containersCrate 8 shimFd shimSb shimPf shimMfn
      containers_widePtrWf hsb hlower hstd hnoDrop
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn (vtShimSpec pc0 dq pl vtPtr vt inVal outVal)
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun ctx TermPost (vtShimSpec pc0 dq pl vtPtr vt inVal outVal))
  intro ci ret_ptr arg_ptrs args hap _
  iintro Hpre
  iunfold vtShimSpec at Hpre
  icases Hpre with ⟨%⟨heq_args, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl, hinb_vt, hfrom, hvt_tr, hvt_sz, hvt_al⟩, Hpl, #Hinb_pl⟩
  subst heq_args
  let widePtr := pl.ptr.thin_pointer.widen (some (.VTablePointer vtPtr))
  let D : IProp GF := iprop(
    live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 pl gcSz8)
  have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args
      [(.Ptr widePtr, gcRefShrDynEvalTy)] := by
    rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]
    exact ⟨gcRefShrDynEvalTy, hmfn_l1, gcRefShrDynEval_wf, rfl,
      .inr (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz), trivial⟩
  iexists D
  isplitr; · (ipureintro; exact hDeref)
  isplitl [Hpl]; · (dsimp only [D]; iframe Hpl Hinb_pl)
  iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hpl, _⟩
  have hap' : arg_ptrs.length = 1 := hap.trans hargc
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
  irevert Hargs; rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]; unfold live_frame_args_pts
  dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, _⟩
  have hret_ty_eq : ci.callee_ret_ty = gcU64Ty :=
    Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcU64Ty by
      rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [hret_ty_eq, gc_u64_layout] at hlay0
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  iunfold live_frame_arg_pts at Ha1
  icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  have hfty1' : ty1' = gcRefShrDynEvalTy := by
    have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy := by rw [hp.2.1]; exact hmfn_l1
    rw [h1] at hfty1; exact (Option.some.inj hfty1).symm
  rw [hfty1', gcRefShrDynEval_layout] at hlay1
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
  irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
  icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz16 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hperm0 : fr0.locals.entries.Perm
      [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] := by
    have hpm := hp.2.2.2.2.1
    rwa [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args, hret_eq, hp1_eq] at hpm
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] :=
    MainLocals.of_perm_sorted hp.2.2.2.2.2.1 hperm0
  have hsb_eq : ctx.sb.body.statements = _ := hstmts
  have hcast_st : ∀ (s1 s2 : List MiniRust.LLBC.Statement), s1 = s2 → ∀ (st_a : AstState X86_64 ctx ci s1),
      (∀ st_b : AstState X86_64 ctx ci s2, ⌜st_b.th = st_a.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask s2 LAstPost.empty st_b) ⊢@{IProp GF}
        LAstWP ctx ci TermPost ci.entryMask s1 LAstPost.empty st_a := by
    intro s1 s2 heq st_a; subst heq; iintro H; iapply H $$ %st_a []; ipureintro; rfl
  iapply (hcast_st _ _ hsb_eq st0); iintro %st0' %hst0'
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0') (loc := 0) rfl)
  iintro %st1 %hst1
  have hst1_th : st1.th =
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } :=
    hst1.trans (hst0'.trans hp.1)
  -- [1] StorageLive 2 (: gcRefShrStructU64Ty)
  iapply (gc_step_sl 2 gcRefShrStructU64Ty gcSz8 gcAl8 fr0 hst1_th hp.2.1 hlocs0
    (by change Bool.or (2 == 0) (decide (2 ≤ shimSb.argCount)) = false; rw [hargc]; decide) hmfn_l2
    gc_refShrStructU64_layout (gc_refShrStructU64_wf _) rfl)
  iintro %id2 %ba2 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2_th⟩ Htok2 Hun2 #Hinfo2
  have hcur2 : st2.th.curFrame = .ret fr2 := by rw [hst2_th, Thread.curFrame_append_singleton]
  ihave #Hlp2_2 := gc_localPlace_of_allocInfo fr2 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8
    (hfn2 ▸ hmfn_l2) (hlocs2.get (by simp)) $$ Hinfo2
  ihave #Hlp1_2 := gc_localPlace_of_allocInfo fr2 1 id1 p1.addr gcRefShrDynEvalTy gcSz16 gcAl8
    (hfn2 ▸ hmfn_l1) (hlocs2.get (by simp)) $$ Hinfo1
  -- [2] _2 := Cast.Concretize(Move _1)
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inl hnb_dst⟩)
  iintro %mD2 %mR2 %mmD2 %mmR2 %⟨hpl2, hrl2, hpi2, hvi2⟩
  have hmD2 := gc_placeLowers_local hpl2; subst hmD2
  have hmmD2 := gc_placeInst_local hpi2; subst hmmD2
  obtain ⟨pt_dst, rfl, htyl_dst⟩ : ∃ pt_dst,
      mR2 = .UnOp (.Cast (.Transmute pt_dst)) (.UnOp .GetThinPointer (.Load (.Local 1))) ∧
      TyLowers containersCrate 8 containersProgBundle refConcTy pt_dst := by
    change RvalueLowers containersCrate 8 containersProgBundle _ _ _ at hrl2
    dsimp only [RvalueLowers, checkRvalueLowers, checkCastLowers, operandTy] at hrl2
    simp only [List.isEmpty_nil, hleaf_src, hleaf_dst, hnwrap_src, Bool.not_false, Bool.true_and, Bool.and_self, ↓reduceIte] at hrl2
    cases mR2 with
    | UnOp u1 e1 =>
      cases u1 with
      | Cast c1 =>
        cases c1 with
        | Transmute pt_d =>
          cases e1 with
          | UnOp u2 e2 =>
            cases u2 with
            | GetThinPointer =>
              dsimp only at hrl2; simp only [Bool.and_eq_true] at hrl2
              rw [gc_opLowers_moveLocal hrl2.2]; exact ⟨pt_d, rfl, hrl2.1⟩
            | _ => cases hrl2
          | _ => cases hrl2
        | _ => cases hrl2
      | _ => cases hrl2
    | _ => cases hrl2
  have hres_pt_dst : resolvePolyTy? X86_64 pc0.bundle ctx.κ.monoEnv pt_dst = .ok gcRefShrStructU64Ty :=
    resolvePolyTy_of_tyLowers_check hres_dst htyl_dst
  ihave Hpl2_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st2.th fr2 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8 hcur2 $$ Hlp2_2
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hun2 Hp1 Hpl Htok0 Htok1 Htok2 Htok] Hpl2_wp
  iintro %pd2 %tyd2 ⟨%hpd2, %htyd2⟩; subst hpd2 htyd2
  have hinb_tp : SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hba_pl) (by omega) hinb_pl
  have hpl_ptr_eq : pl.ptr.thin_pointer.widen none = pl.ptr := by
    rcases pl with ⟨⟨tp, md⟩, al⟩; dsimp only at hpl_meta; subst hpl_meta; rfl
  have hpv_conc : ⊢@{IProp GF} val_valid X86_64 pc0.env (.Ptr pl.ptr) gcRefShrStructU64Ty := by
    unfold val_valid gcRefShrStructU64Ty ptr_valid PtrType.metaKind PtrType.safePointee
    isplitr; · (ipureintro; exact hinb_tp)
    isplitr; · (ipureintro; simp [gcStructU64Pointee, LayoutStrategy.metaKind, hpl_meta])
    iexists gcSz8, gcAl8; ipureintro
    exact ⟨by rw [hpl_meta]; rfl, by rw [hpl_meta]; rfl, by decide, Int.ne_of_gt hba_pl, hal_pl, rfl⟩
  have hconc_wp :
      iprop(localPlace X86_64 fr2 1 id1 p1.addr gcRefShrDynEvalTy gcSz16 gcAl8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st2.th mmR2
          (fun mv_o ty_o => iprop(⌜mv_o = .Ptr pl.ptr ∧ ty_o = gcRefShrStructU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D)) := by
    refine lval_valueInst_unOp_cast_transmute ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th hvi2 hres_pt_dst _ _ ?_
    intro mOp1 hvi_gtp
    refine lval_valueInst_unOp_getThinPointer ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th hvi_gtp _ _ ?_
    intro mOp0 hvi_ld; rw [gc_valueInst_loadLocal hvi_ld]; iintro ⟨#Hlp1_2i, Hp1, HD⟩
    ihave Hlv1 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st2.th fr2 1 id1 p1.addr gcRefShrDynEvalTy gcSz16 gcAl8 (.own 1) (.Ptr widePtr) D hcur2 gcRefShrDynEval_wf
      (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz) $$ Hlp1_2i Hp1 HD
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv1
    iintro %v1 %ty1 ⟨⟨%hv1, %hty1⟩, Hp1, HD⟩; subst hv1
    iexists widePtr, (.Ref .Immutable gcDynEvalPointee)
    isplitr; · (ipureintro; exact ⟨rfl, hty1.trans gcRefShrDynEvalTy_eq⟩)
    obtain ⟨bs, henc, hdec⟩ := gc_thin_ptr_transmute_refStructU64 pl.ptr.thin_pointer hinb_tp
    have hwide_tp : widePtr.thin_pointer = pl.ptr.thin_pointer := rfl
    rw [hwide_tp]; rw [hpl_ptr_eq] at hdec
    iexists gcAl8, gcAl8, gcSz8, bs, (.Ptr pl.ptr), D
    isplitr; · (ipureintro; exact ⟨rfl, rfl, henc, hdec, gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env pl dq _ hpl_meta⟩)
    isplitr; · iapply hpv_conc
    isplitl [HD]; · iexact HD
    iintro ⟨_, HD⟩; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp1 HD
  ihave Hcwp := hconc_wp $$ [Hp1 Hpl]; · (dsimp only [D]; iframe Hlp1_2 Hp1 Hpl Hinb_pl)
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun0 Hun2 Htok0 Htok1 Htok2 Htok] Hcwp
  iintro %mv2 %ty2 ⟨⟨%hmv2, %hty2⟩, Hp1, HD⟩; subst hmv2; rw [hty2]
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_refShrStructU64_wf _⟩)
  isplitl [Hun2]; · iexact Hun2
  isplitr; · iapply hpv_conc
  have htail3 : ∀ (st3 : AstState X86_64 ctx ci _), Thread.SameRuntime st2.th st3.th →
      alloc_info (T := X86_64) id2 .Stack ba2 gcSz8 gcAl8 -∗ stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) gcU64Ty -∗
      stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
      stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr pl.ptr) gcRefShrStructU64Ty -∗
      D -∗ AstRetToken ctx ci TermPost ((vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt) -∗
      LAstWP ctx ci TermPost ci.entryMask
        [.Call { func := .Regular innerFp, args := [.Move { kind := .Local 2, ty := refConcTy }] }
          { kind := .Local 0, ty := .Scalar (.Integer (.Unsigned .U64)) } uwCall, .Return] LAstPost.empty st3 := by
    intro st3 hsr3
    iintro #Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok
    rcases gc_sameRuntime_frame hsr3 hst2_th with ⟨fr3, hst3_th, hfn3, hloc3⟩
    have hlocs3 : MainLocals fr3.locals _ := hloc3 ▸ hlocs2
    have hcur3 : st3.th.curFrame = .ret fr3 := by rw [hst3_th, Thread.curFrame_append_singleton]
    have hlast3 : ∃ fr' : StackFrame (BasicMem X86_64),
        st3.th.stack.getLast? = some fr' ∧ fr'.locals.get ⟨mkName 0⟩ = some ⟨ret_ptr.addr, some (id0, ())⟩ :=
      ⟨fr3, by rw [hst3_th]; exact List.getLast?_concat, hlocs3.get (by simp)⟩
    have hdom_in : ∀ callee fnName,
        FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle innerFp callee →
        CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
        ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := by
      intro callee fnName hfp_l hci
      have hfn_eq := gc_calleeInst_of_fnPtr hcal_chk hfp_l hci; subst fnName
      exact hfn_dom innerName innerMfn hget_in
    ihave #Hlp2_3 := gc_localPlace_of_allocInfo fr3 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8
      ((hfn3.trans hfn2) ▸ hmfn_l2) (hlocs3.get (by simp)) $$ Hinfo2
    -- [3] Call innerFp ([Move _2]) -> _0
    let innerSpec : LFnSpec GF :=
      { Pre := fun _ args => iprop(
          ⌜args = [(.Ptr pl.ptr, gcRefShrStructU64Ty)] ∧
            pl.aligned = true ∧ pl.ptr.metadata = none ∧
            0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
          live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
          live_place_inbounds X86_64 pl gcSz8)
        Post := fun _ rv => iprop(
          ⌜rv = .Int (Int.ofNat outVal.toNat)⌝ ∗
          live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗
          live_place_inbounds X86_64 pl gcSz8) }
    iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := 0) rfl rfl gcU64Ty
      ⟨ret_ptr.addr, some (id0, ())⟩ hmfn_l0 (gc_u64_wf _) gc_u64_noSafePtrs hlast3
      innerFp rfl (gc_regularDirectCall_of_check ctx hcal_chk) hdom_in innerSpec _ (.refl _)))
    iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp_l, habi, hcargs, hci, hfn_prog, hargs_inst⟩
    have hfn_eq := gc_calleeInst_of_fnPtr hcal_chk hfp_l hci; subst fnName
    change containersMonoProg.functions.get innerName = some callee_fn at hfn_prog
    rw [hget_in] at hfn_prog; injection hfn_prog with hcfn; subst callee_fn
    have hcc_rust : cc = .Rust := by
      cases cc with
      | Rust => rfl
      | C =>
        change checkCallRegularAbi containersCrate innerFp .C = true at habi
        rw [hin_notC] at habi; cases habi
    isplitr; · iapply Hinner
    isplitl [Hun0]; · (rw [gc_stackPlace_widen_eq]; iexact Hun0)
    change CallArgsLowers containersCrate 8 containersProgBundle [.Move { kind := .Local 2, ty := refConcTy }] cargs at hcargs
    rcases cargs with _ | ⟨ca1, _ | _⟩
    · cases hcargs
    · dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hcargs
      have hca1 : ca1 = .InPlace (.Local 2) := by
        cases ca1 with
        | InPlace mp =>
          dsimp only at hcargs; simp only [Bool.and_eq_true] at hcargs
          exact congrArg PolyArgumentExpr.InPlace (gc_placeLowers_local hcargs.1.2)
        | ByValue _ =>
          dsimp only [packedSubsliceInfoAny?] at hcargs
          cases hcargs
      subst hca1
      cases hargs_inst with
      | cons ha1 hnil =>
        cases hnil
        cases ha1 with
        | inPlace _ mmP2 hpi_a1 =>
          rw [gc_placeInst_local hpi_a1]
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
            st3.th (.InPlace (.Local ⟨mkName 2⟩)) [] _
            iprop(localPlace X86_64 fr3 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8 ∗
              live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr pl.ptr) gcRefShrStructU64Ty ∗ D ∗
              stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗
              stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 ∗
              live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗
              stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 ∗
              AstRetToken ctx ci TermPost ((vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt)))
          · refine larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              st3.th (.Local ⟨mkName 2⟩) _ _ ?_
            iintro ⟨#Hlp2_3, Hp2, HD, Htok0, Htok1, Hp1, Htok2, Htok⟩
            ihave Hpl2' := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              st3.th fr3 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8 hcur3 $$ Hlp2_3
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
              [Hp2 HD Htok0 Htok1 Hp1 Htok2 Htok] Hpl2'
            iintro %p2' %ty2' ⟨%hp2', %hty2'⟩; subst hp2' hty2'
            iexists (.Ptr pl.ptr), D
            isplitr
            · ipureintro
              exact ⟨gc_refShrStructU64_wf _, gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env pl dq _ hpl_meta⟩
            isplitl [Hp2]; · iexact Hp2
            isplitl [HD]; · iexact HD
            iintro ⟨Hun2', #Hv2, HD⟩
            ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st3.th $$ []; · itrivial
            iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$
              [Hun2' HD Htok0 Htok1 Hp1 Htok2 Htok] Hnil
            iintro %restA %hrestA; subst hrestA
            isplitr
            · ipureintro
              refine ⟨hin_wf, hin_vsz, hcc_rust.trans hin_cc.symm, hin_ret, by cbv, by rw [hin_args]; rfl, ?_⟩
              intro loc cval cty hmem
              rw [hin_args] at hmem; simp at hmem; rcases hmem with ⟨rfl, _, rfl⟩
              exact ⟨gcRefShrStructU64Ty, hin_l1, by cbv, gc_refShrStructU64_wf _⟩
            isplitr; · { dsimp only [listSep]; isplitr; { iexact Hv2 }; { itrivial } }
            isplitl [HD]
            · dsimp only [innerSpec]
              icases HD with ⟨Hpl, #Hinb_pl⟩
              isplitr; · (ipureintro; exact ⟨rfl, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl⟩)
              iframe Hpl Hinb_pl
            iintro %rv ⟨%hrv, Hpl, #Hinb_pl⟩ Hp0 %st4 %hsr4; subst hrv
            irevert Hp0; rw [gc_stackPlace_widen_eq]; iintro Hp0
            rcases gc_sameRuntime_frame hsr4 hst3_th with ⟨fr4, hst4_th, _, hloc4⟩
            have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
            -- [4] Return
            let ptr2 : ThinPointer (BasicProvenance Unit) := ⟨ba2, some (id2, ())⟩
            let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨p1.addr, some (id1, ())⟩
            have hperm_ret : fr4.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 2⟩, ptr2), (⟨mkName 1⟩, ptr1)]) := by
              rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, hret_eq]
              exact hlocs4.perm.trans (List.Perm.swap _ _ _)
            iapply (last_return_entry (ctx := ctx) (ci := ci)
              (Post := (vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt)
              fr4 (by rw [hst4_th]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat outVal.toNat)) id0 gcSz8 gcAl8
              [(⟨mkName 2⟩, ptr2), (⟨mkName 1⟩, ptr1)] hperm_ret hprov0
              (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
            isplitl [Htok0]; · iexact Htok0
            isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0)
            isplitl [Htok2 Hun2' Htok1 Hp1]
            · dsimp only [listSep]
              isplitl [Htok2 Hun2']
              · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 2⟩ ptr2 id2 gcSz8 gcAl8
                  gcRefShrStructU64Ty hmfn_l2 gc_refShrStructU64_layout rfl)
                isplitl [Htok2]; · iexact Htok2
                dsimp only [ptr2]; rw [gc_stackPlace_widen_eq]; iexact Hun2'
              isplitl [Htok1 Hp1]
              · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 gcSz16 gcAl8
                  (.Ptr widePtr) gcRefShrDynEvalTy hmfn_l1 gcRefShrDynEval_layout rfl)
                isplitl [Htok1]; · iexact Htok1
                dsimp only [ptr1]; rw [gc_stackPlace_widen_eq]; iexact Hp1
              · itrivial
            isplitl [Htok]; · iexact Htok
            iunfold vtShimSpec
            isplitr; · (ipureintro; rfl)
            iframe Hpl Hinb_pl
          · iframe Hlp2_3 Hp2 HD Htok0 Htok1 Hp1 Htok2 Htok
    · dsimp only [CallArgsLowers, checkCallArgsLowers] at hcargs
      simp only [Bool.and_false] at hcargs; cases hcargs
  split
  · iexists D
    isplitr; · (ipureintro; exact gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env pl dq _ hpl_meta)
    isplitl [HD]; · iexact HD
    iintro Hp2 HD
    isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩
      have hmmDV := gc_placeInst_local hpiDV; subst hmmDV
      rcases gc_sameRuntime_frame hsrV hst2_th with ⟨frV, hstV_th, hfnV, hlocV⟩
      ihave #Hlp2_V := gc_localPlace_of_allocInfo frV 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8
        ((hfnV.trans hfn2) ▸ hmfn_l2) (hlocV ▸ hlocs2.get (by simp)) $$ Hinfo2
      ihave Hpl2_V := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        thV frV 2 id2 ba2 gcRefShrStructU64Ty gcSz8 gcAl8 (by rw [hstV_th, Thread.curFrame_append_singleton]) $$ Hlp2_V
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
        [Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok] Hpl2_V
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      isplitl [Hp2]; · iexact Hp2
      isplitl [HD]; · iexact HD
      iintro Hp2 HD %st3 %hsr3
      iapply (htail3 st3 hsr3) $$ Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok
    · iintro %_ %_ %_ %st3 %hsr3
      iapply (htail3 st3 hsr3) $$ Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok
  · iintro Hp2 %st3 %hsr3
    iapply (htail3 st3 hsr3) $$ Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok

gc_def_sb constValVtShimSb constValVtShimFd_body := constValVtShimFd

private theorem constValVtShim_lowered :
    AstFunLowered containersCrate 8 containersProgBundle constValVtShimFd constValVtShimPf := by
  gc_prove_lowered

theorem constValVtShim_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (pl : MrPlace) (vtPtr : MrThinPtr) (vt : VTable) (v : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost constValVtShimMfn (vtShimSpec pc dq pl vtPtr vt v v) := by
  have hno : ∀ bid pbb, (bid, pbb) ∈ constValVtShimPf.blocks → isPolyDropTerm pbb.terminator = false := fun bid pbb hm => by
    have hall : constValVtShimPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := by decide +kernel
    simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm
  have hget_in : containersMonoProg.functions.get constValEvalName = some constValEvalMfn :=
    gc_fastMfn_get constValEvalName_eq constValEvalMfn_eq (by decide +kernel)
  have ⟨hin_wf, hin_vsz⟩ := function_wf_of_initOk containersMonoProg_initOk hget_in
  exact vtShimGen_lfn_spec pc hprog TermPost hfn_dom constValVtShimFd constValVtShimSb constValVtShimPf constValVtShimMfn
    (gcSbCallFp constValVtShimSb 3) constValEvalName constValEvalMfn
    (gcSbLocalTy constValVtShimSb 2) (gcSbLocalTy constValVtShimSb 1) (gcSbCallUw constValVtShimSb 3)
    constValVtShimFd_body rfl (by dsimp only [gcSbCallFp, gcSbLocalTy, gcSbCallUw, constValVtShimSb, List.getElem?_cons_succ, List.getElem?_cons_zero]) constValVtShim_lowered
    (by rw [constValVtShimMfn_eq]; exact checkStandardFunInst_sound X86_64 (cert := {}) (by gc_kernel_cbv)) hno
    (by rw [constValVtShimMfn_eq]; gc_kernel_rfl) (by rw [constValVtShimMfn_eq]; gc_kernel_rfl)
    (by rw [constValVtShimMfn_eq]; gc_kernel_rfl)
    (by rw [constValVtShimMfn_eq, gcRefShrDynEvalTy_fast]; gc_kernel_rfl)
    (by rw [constValVtShimMfn_eq]; gc_kernel_rfl)
    (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl)
    (gc_matchingPolyTysResolve_of_unique (target := 563)
      (fun _ => gc_tyLowers_refShr_eq (subTarget := 285) (by gc_kernel_rfl) (fun _ => gc_tyLowers_adt0_eq (by gc_kernel_rfl)) (by gc_kernel_rfl))
      (by gc_kernel_rfl))
    (by
      rw [constValEvalName_eq]
      exact gc_calleesResolve_0gen (by gc_kernel_rfl) (gc_some_of_getD_ne constValEvalName_eq (by decide)))
    hget_in hin_wf hin_vsz (by gc_kernel_rfl)
    (by rw [constValEvalMfn_eq]; gc_kernel_rfl) (by rw [constValEvalMfn_eq]; gc_kernel_rfl)
    (by rw [constValEvalMfn_eq]; gc_kernel_rfl) (by rw [constValEvalMfn_eq]; gc_kernel_rfl)
    dq pl vtPtr vt v v (constValEval_lfn_spec pc hprog TermPost dq pl v)

def doubleValVtShimRealName : FnName := ⟨mkName 15⟩
noncomputable def doubleValVtShimRealMfn : Function :=
  (containersMonoProg.functions.get doubleValVtShimRealName).getD mainMfn

gc_def_sb doubleValVtShimSb doubleValVtShimFd_body := doubleValVtShimFd
private theorem doubleValVtShim_lowered : AstFunLowered containersCrate 8 containersProgBundle doubleValVtShimFd doubleValVtShimPf := by gc_prove_lowered

theorem doubleValVtShim_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (pl : MrPlace) (vtPtr : MrThinPtr) (vt : VTable) (v : UInt64) (hnoov : v.toNat + v.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost doubleValVtShimRealMfn (vtShimSpec pc dq pl vtPtr vt v (v + v)) := by
  have hno : ∀ bid pbb, (bid, pbb) ∈ doubleValVtShimPf.blocks → isPolyDropTerm pbb.terminator = false := fun bid pbb hm => by
    have hall : doubleValVtShimPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := by decide +kernel
    simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm
  have hget_in : containersMonoProg.functions.get doubleValEvalName = some doubleValEvalMfn :=
    gc_fastMfn_get doubleValEvalName_eq doubleValEvalMfn_eq (by decide +kernel)
  have ⟨hin_wf, hin_vsz⟩ := function_wf_of_initOk containersMonoProg_initOk hget_in
  exact vtShimGen_lfn_spec pc hprog TermPost hfn_dom doubleValVtShimFd doubleValVtShimSb doubleValVtShimPf doubleValVtShimRealMfn
    (gcSbCallFp doubleValVtShimSb 3) doubleValEvalName doubleValEvalMfn
    (gcSbLocalTy doubleValVtShimSb 2) (gcSbLocalTy doubleValVtShimSb 1) (gcSbCallUw doubleValVtShimSb 3)
    doubleValVtShimFd_body rfl (by dsimp only [gcSbCallFp, gcSbLocalTy, gcSbCallUw, doubleValVtShimSb, List.getElem?_cons_succ, List.getElem?_cons_zero]) doubleValVtShim_lowered
    (checkStandardFunInst_sound X86_64 (cert := {}) (by gc_kernel_cbv)) hno
    (by decide) (by decide) (by gc_kernel_rfl)
    (by rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl) (by gc_kernel_rfl)
    (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl) (by gc_kernel_rfl)
    (gc_matchingPolyTysResolve_of_unique (target := 564)
      (fun _ => gc_tyLowers_refShr_eq (subTarget := 286) (by gc_kernel_rfl) (fun _ => gc_tyLowers_adt0_eq (by gc_kernel_rfl)) (by gc_kernel_rfl))
      (by gc_kernel_rfl))
    (by
      rw [doubleValEvalName_eq]
      exact gc_calleesResolve_0gen (by gc_kernel_rfl) (gc_some_of_getD_ne doubleValEvalName_eq (by decide)))
    hget_in hin_wf hin_vsz (by gc_kernel_rfl)
    (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl) (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl)
    (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl) (by rw [doubleValEvalMfn_eq]; gc_kernel_rfl)
    dq pl vtPtr vt v (v + v) (doubleValEval_lfn_spec pc hprog TermPost hfn_dom dq pl v hnoov)

/-- `GetUserMetadata` rule on `&dyn Trait` when `destTy` is raw `*const ...` (`.Ptr (.Raw .None)`),
    which lowers directly to `.UnOp .GetMetadata` (`Monomorphize.lean:7238-7242`). -/
private theorem lval_valueInst_unOp_getUserMetadata_vtable_raw
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem X86_64))
    {tbl : MonoTables} {destPty : PolyTyId} {destTy : MiniRust.Ty}
    {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.GetUserMetadata destPty) operand) res)
    (hdest : resolvePolyTy? X86_64 pc.bundle κ.monoEnv destPty = .ok destTy)
    (hne : destTy ≠ .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
    (Φ : MrValue → MiniRust.Ty → IProp GF) (P : IProp GF)
    (hop : ∀ mOperand,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand →
      P ⊢@{IProp GF}
        LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self mOperand
          (fun v ty => iprop(∃ ptr ptr_ty traitName vtPtr vt,
            ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
              ptr_ty.metaKind = .VTablePointer traitName ∧
              ptr.metadata = some (.VTablePointer vtPtr) ∧
              SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
              (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
              vt.trait_name = traitName⌝ ∗
            (val_valid X86_64 pc.env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)) -∗
              Φ (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName)))))) :
    P ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self res Φ := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hdest] at hlow
    have hbf : (destTy == MiniRust.Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) = false := by
      simp [hne]
    simp only [Bind.bind, Except.bind, hbf, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, Except.pure, Except.ok.injEq] at hlow
    subst hlow
    exact lval_getMetadata_vtable κ γt γf SpawnOblig TermPost tid self mOperand Φ P (hop mOperand hvi)

gc_def_sb evalDynSb evalDynFd_body := evalDynFd

private theorem evalDyn_lowered : AstFunLowered containersCrate 8 containersProgBundle evalDynFd evalDynPf := by gc_prove_lowered
private theorem evalDyn_inst : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl evalDynPf emptyMonoEnv evalDynMfn := by
  rw [evalDynMfn_eq]; gc_prove_inst

@[reducible] private def gcListDrop {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => gcListDrop n xs

@[reducible] private def gcSbStmt4Rv (sb : MiniRust.LLBC.StructuredBody) : MiniRust.LLBC.Rvalue :=
  match sb.body.statements[4]? with | some (MiniRust.LLBC.Statement.Assign _ rv) => rv | _ => .Use (.Const { kind := .Bool false, ty := .Never }) false
@[reducible] private def gcSbStmt4DstTy (sb : MiniRust.LLBC.StructuredBody) : MiniRust.LLBC.Ty :=
  match sb.body.statements[4]? with | some (MiniRust.LLBC.Statement.Assign dst _) => dst.ty | _ => .Never
@[reducible] private def gcSbStmt4UnOpArg (sb : MiniRust.LLBC.StructuredBody) : MiniRust.LLBC.Operand :=
  match sb.body.statements[4]? with | some (MiniRust.LLBC.Statement.Assign _ (.UnaryOp _ op)) => op | _ => .Const { kind := .Bool false, ty := .Never }

private theorem gc_evalDyn_stmt4_rvalue (expr : PolyValueExpr) :
    checkRvalueLowers containersCrate 8 containersProgBundle
      (gcSbStmt4Rv evalDynSb) (gcSbStmt4DstTy evalDynSb) expr =
    (match expr with
     | .UnOp (.VTableMethodLookup midx) vtExpr =>
       midx == 3 && checkOperandLowers containersCrate 8 containersProgBundle (gcSbStmt4UnOpArg evalDynSb) vtExpr
     | _ => false) := by
  cases expr with
  | UnOp u _ => cases u <;> gc_kernel_rfl
  | _ => gc_kernel_rfl

private theorem evalDynGen_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (fd0 : MiniRust.LLBC.FunDecl) (pf0 : PolyFunction) (mfn0 : Function) (hsb0 : fd0.body = some evalDynSb)
    (hlower0 : AstFunLowered containersCrate 8 containersProgBundle fd0 pf0)
    (hinst0 : AstFunInst X86_64 containersProgBundle containersMonoProg containersTbl pf0 emptyMonoEnv mfn0)
    (hmfn_args : mfn0.args = [⟨mkName 1⟩]) (hmfn_ret : mfn0.ret = ⟨mkName 0⟩)
    (hmfn_l0 : mfn0.locals.get ⟨mkName 0⟩ = some gcU64Ty) (hmfn_l1 : mfn0.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy)
    (hmfn_l2 : mfn0.locals.get ⟨mkName 2⟩ = some gcRefShrDynEvalTy) (hmfn_l3 : mfn0.locals.get ⟨mkName 3⟩ = some (.Ptr .FnPtr))
    (hchk_d0 : ∀ pt, checkTyLowers containersCrate 8 containersProgBundle (gcSbLocalDerefTy evalDynSb 1) pt = true →
      (resolvePoly? X86_64 containersProgBundle emptyMonoEnv pt true).map (·.ty) = .ok (.TraitObject gcDynEvalTraitName))
    (hchk_ref_pt0 : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv 556 = .ok gcRefShrDynEvalTy)
    (hchk_m0 : checkAllMatchingPolyTysResolve containersCrate containersProgBundle emptyMonoEnv (gcSbAssignCopyTy evalDynSb 4) (.Ptr (.VTablePtr gcDynEvalTraitName)) = true)
    (shimName : FnName) (shimMfn : Function) (fnPtr : MrThinPtr)
    (hshim_wf : Function.Wf X86_64 shimMfn containersMonoProg) (hshim_vsz : Function.localsValidSize X86_64 shimMfn = true)
    (hshim_cc : shimMfn.calling_convention = .Rust) (hshim_ret : shimMfn.locals.get shimMfn.ret = some gcU64Ty)
    (hshim_args : shimMfn.args = [⟨mkName 1⟩]) (hshim_l1 : shimMfn.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy)
    (hget_fp : pc.env.fn_ptrs.get shimName = some fnPtr)
    (hinb_fp : SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize X86_64) = true) (hnz_fp : fnPtr.addr ≠ 0)
    (hfrom_fp : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok shimMfn))
    (dq : DFrac) (pl : MrPlace) (vtPtr : MrThinPtr) (vt : VTable) (inVal outVal : UInt64)
    (hvt_m0 : vt.methods.get ⟨mkName 3⟩ = some shimName)
    (Hshim : ⊢@{IProp GF} lfn_spec pc TermPost shimMfn (vtShimSpec pc dq pl vtPtr vt inVal outVal)) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn0 (vtShimSpec pc dq pl vtPtr vt inVal outVal) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog hget_fp hfrom_fp Hshim; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) := { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcProgCtxOf env0 rfl
  rw [lfn_spec_env_eq (pc₁ := { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }) (pc₂ := pc0) rfl] at Hshim ⊢
  change ⊢@{IProp GF} lfn_spec pc0 TermPost shimMfn (vtShimSpec pc0 dq pl vtPtr vt inVal outVal) at Hshim
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty := AstFunCtx.mk κ containersTbl containersCrate 8 fd0 evalDynSb pf0 mfn0 containers_widePtrWf hsb0 hlower0 hinst0
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn (vtShimSpec pc0 dq pl vtPtr vt inVal outVal)
  apply (lfn_spec_of_AstFun ctx); apply (lfn_wp_of_AstFun ctx TermPost (vtShimSpec pc0 dq pl vtPtr vt inVal outVal))
  · intro ci ret_ptr arg_ptrs args hap _; iintro Hpre; iunfold vtShimSpec at Hpre
    icases Hpre with ⟨%⟨heq_args, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl, hinb_vt, hfrom, hvt_tr, hvt_sz, hvt_al⟩, Hpl, #Hinb_pl⟩
    subst heq_args
    let widePtr := pl.ptr.thin_pointer.widen (some (.VTablePointer vtPtr))
    let D : IProp GF := iprop(live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty ∗ live_place_inbounds X86_64 pl gcSz8)
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args [(.Ptr widePtr, gcRefShrDynEvalTy)] := by
      rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]
      exact ⟨gcRefShrDynEvalTy, hmfn_l1, gcRefShrDynEval_wf, rfl, .inr (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz), trivial⟩
    iexists D; isplitr; { ipureintro; exact hDeref }; isplitl [Hpl]; { dsimp only [D]; iframe Hpl Hinb_pl }
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hpl, _⟩
    have hap' : arg_ptrs.length = 1 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
    irevert Hargs; rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]; unfold live_frame_args_pts
    dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, _⟩
    have hret_ty_eq : ci.callee_ret_ty = gcU64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcU64Ty by rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, gc_u64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = gcRefShrDynEvalTy := by
      have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy := by rw [hp.2.1]; exact hmfn_l1
      rw [h1] at hfty1; exact (Option.some.inj hfty1).symm
    rw [hfty1', gcRefShrDynEval_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz16 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hperm0 : fr0.locals.entries.Perm [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] := by
      have hpm := hp.2.2.2.2.1
      rwa [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args, hret_eq, hp1_eq] at hpm
    have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] :=
      MainLocals.of_perm_sorted hp.2.2.2.2.2.1 hperm0
    have hinb_tp : SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
      specInt_inBounds_unsigned_le (Int.le_of_lt hba_pl) (by omega) hinb_pl
    have hvtl : pc0.env.vtableLookup vtPtr = .ret vt := vtableLookup_of_vtableFromPtr pc0.env vtPtr vt hfrom
    have hcomp_sz : pc0.env.computeSize gcDynEvalPointee.layout (some (.VTablePointer vtPtr)) = .ret gcSz8 := by
      unfold GlobalEnv.computeSize; rw [gcDynEvalPointee_layout]; unfold LayoutStrategy.computeSizeAndAlign
      rw [hvtl]; dsimp only [bind, Monad.toBind, ITree.bind, Pure.pure]; rw [hvt_sz]; rfl
    have hcomp_al : pc0.env.computeAlign gcDynEvalPointee.layout (some (.VTablePointer vtPtr)) = .ret gcAl8 := by
      unfold GlobalEnv.computeAlign; rw [gcDynEvalPointee_layout]; unfold LayoutStrategy.computeSizeAndAlign
      rw [hvtl]; dsimp only [bind, Monad.toBind, ITree.bind, Pure.pure]; rw [hvt_al]; rfl
    have hpv_dyn : ⊢@{IProp GF} val_valid X86_64 pc0.env (.Ptr widePtr) gcRefShrDynEvalTy := by
      rw [gcRefShrDynEvalTy_eq]; unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee; dsimp only
      rw [gcDynEvalPointee_layout]; dsimp only [LayoutStrategy.metaKind, widePtr, ThinPointer.widen]
      isplitr; { ipureintro; exact hinb_tp }; isplitr; { ipureintro; exact ⟨hinb_vt, vt, hfrom, hvt_tr⟩ }
      iexists gcSz8, gcAl8; ipureintro
      exact ⟨gcDynEvalPointee_layout ▸ hcomp_sz, gcDynEvalPointee_layout ▸ hcomp_al, by decide, Int.ne_of_gt hba_pl, hal_pl, gcDynEvalPointee_inhabited⟩
    ast_unfold_body
    dsimp only [gcSbLocalDerefTy, gcSbAssignCopyTy, evalDynSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hchk_d0 hchk_m0
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := hst1.trans hp.1
    iapply (gc_step_sl 2 gcRefShrDynEvalTy gcSz16 gcAl8 fr0 hst1_th hp.2.1 hlocs0 rfl hmfn_l2 gcRefShrDynEval_layout gcRefShrDynEval_wf rfl)
    iintro %id2 %ba2 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2_th⟩ Htok2 Hun2 #Hinfo2
    have hcur2 : st2.th.curFrame = .ret fr2 := by rw [hst2_th, Thread.curFrame_append_singleton]
    ihave #Hlp2_2 := gc_localPlace_of_allocInfo fr2 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hfn2]; exact hmfn_l2) (hlocs2.get (by simp)) $$ Hinfo2
    ihave #Hlp1_2 := gc_localPlace_of_allocInfo fr2 1 id1 p1.addr gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hfn2]; exact hmfn_l1) (hlocs2.get (by simp)) $$ Hinfo1
    iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mD2 %mR2 %mmD2 %mmR2 %⟨hpl2, hrl2, hpi2, hvi2⟩
    have hmD2 := gc_placeLowers_local hpl2; subst hmD2; have hmmD2 := gc_placeInst_local hpi2; subst hmmD2
    have hmmR2 : mmR2 = .AddrOf (.Deref (.Load (.Local ⟨mkName 1⟩)) (.TraitObject gcDynEvalTraitName)) (.Ref .Immutable gcDynEvalPointee) := by
      dsimp only [RvalueLowers, checkRvalueLowers] at hrl2
      cases mR2 with
      | AddrOf mTgt ptrTy =>
        dsimp only at hrl2; simp only [Bool.and_eq_true] at hrl2; rcases hrl2 with ⟨hpl_t, href_pt⟩
        dsimp only [PlaceLowers, checkPlaceLowers] at hpl_t; unfold checkPlaceLowersAux at hpl_t
        cases mTgt with
        | Deref mBase pt_d =>
          cases mBase with
          | Load mLoc =>
            dsimp only at hpl_t; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl_t
            rw [gc_placeLowersAux_local hpl_t.1] at hvi2
            have hres_d : (resolvePoly? X86_64 containersProgBundle emptyMonoEnv pt_d true).map (·.ty) = .ok (.TraitObject gcDynEvalTraitName) :=
              hchk_d0 pt_d hpl_t.2
            have hres_ptr : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv ptrTy = .ok gcRefShrDynEvalTy := by
              cases hptr_d : pc0.bundle.polyTypes[ptrTy]? with
              | none => rw [hptr_d] at href_pt; cases href_pt
              | some pd =>
                rw [hptr_d] at href_pt; cases pd <;> try (cases href_pt; done)
                rename_i mrk sub; dsimp only at href_pt; simp only [Bool.and_eq_true, beq_iff_eq] at href_pt
                have hsub555 : sub = 555 := gc_tyLowers_dyn0_eq href_pt.2
                have hptr556 : ptrTy = 556 := gc_eq_of_collectIdx_singleton
                  (p := fun | .Ref .Immutable s => s == 555 | _ => false) (by gc_kernel_rfl) hptr_d (by simp [href_pt.1, hsub555])
                subst hptr556; exact hchk_ref_pt0
            cases hvi2 with
            | addrOf _ _ mmTgt mPtrTy hpi_t hres_p =>
              have hptr_inj : ∀ {p1 p2 : PtrType}, (Except.ok (Ty.Ptr p1) : Except String MiniRust.Ty) = .ok (.Ptr p2) → p1 = p2 :=
                fun h => by cases h; rfl
              have hmp' := hptr_inj (hres_p.symm.trans (hres_ptr.trans (congrArg Except.ok gcRefShrDynEvalTy_eq)))
              subst hmp'
              cases hpi_t with
              | deref _ _ mmOp mTy hvl hr_d =>
                rw [ite_eq_left rfl] at hr_d
                have hty_inj : ∀ {t1 t2 : MiniRust.Ty}, (Except.ok t1 : Except String MiniRust.Ty) = .ok t2 → t1 = t2 :=
                  fun h => by cases h; rfl
                have hm : mTy = .TraitObject gcDynEvalTraitName := hty_inj (hr_d.symm.trans hres_d)
                subst hm; rw [gc_valueInst_loadLocal hvl]
          | _ => dsimp only at hpl_t; simp at hpl_t
        | _ => dsimp only at hpl_t; simp at hpl_t
      | _ => cases hrl2
    subst hmmR2
    ihave Hpl2_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st2.th fr2 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 hcur2 $$ Hlp2_2
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hun2 Hp1 Hpl Htok0 Htok1 Htok2 Htok] Hpl2_wp
    iintro %pd2 %tyd2 ⟨%hpd2, %htyd2⟩; subst hpd2; rw [htyd2]
    have hreborrow_wp :
        iprop(localPlace X86_64 fr2 1 id1 p1.addr gcRefShrDynEvalTy gcSz16 gcAl8 ∗
          live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D) ⊢@{IProp GF}
          LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
            st2.th (.AddrOf (.Deref (.Load (.Local ⟨mkName 1⟩)) (.TraitObject gcDynEvalTraitName))
              (.Ref .Immutable gcDynEvalPointee))
            (fun mv_o ty_o => iprop(⌜mv_o = .Ptr widePtr ∧ ty_o = gcRefShrDynEvalTy⌝ ∗
              live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D)) := by
      refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st2.th _ (.Ref .Immutable gcDynEvalPointee) gcDynEvalPointee rfl _ _ ?_
      refine lplace_deref_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st2.th (.Load (.Local ⟨mkName 1⟩)) (.TraitObject gcDynEvalTraitName) _ _ ?_
      iintro ⟨#Hlp1_2i, Hp1, HD⟩
      ihave Hlv1 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st2.th fr2 1 id1 p1.addr gcRefShrDynEvalTy gcSz16 gcAl8 (.own 1) (.Ptr widePtr) D hcur2 gcRefShrDynEval_wf
        (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz) $$ Hlp1_2i Hp1 HD
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv1
      iintro %v1 %ty1 ⟨⟨%hv1, %hty1⟩, Hp1, Hpl_pts, #Hinb_pli⟩; subst hv1
      icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env pl dq
        (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty gcSz8 gcAl8 gc_structU64_layout $$ [Hpl_pts] with
        ⟨%dq_a, Hpi, Hclose_pi⟩
      · iframe Hpl_pts Hinb_pli
      iexists widePtr, (.Ref .Immutable gcDynEvalPointee), gcDynEvalPointee, gcAl8, gcSz8,
        (.TraitObject gcDynEvalTraitName), gcAl8, dq_a
      isplitr
      · ipureintro
        exact ⟨rfl, hty1.trans gcRefShrDynEvalTy_eq, rfl, hcomp_al, hal_pl, hcomp_sz, rfl,
          by unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; dsimp only [widePtr, ThinPointer.widen]; rw [hvtl]; dsimp only [bind, Monad.toBind, ITree.bind, Pure.pure]; rw [hvt_al]; rfl⟩
      isplitl [Hpi]; · (dsimp only [widePtr, ThinPointer.widen]; iexact Hpi)
      iintro Hpi
      iexists gcSz8, gcAl8, dq_a
      isplitr
      · ipureintro
        refine ⟨by rw [hst2_th]; simp, hinb_tp, ?_, hcomp_sz, hcomp_al, by decide,
          Int.ne_of_gt hba_pl, hal_pl, gcDynEvalPointee_inhabited⟩
        simp [PtrType.metaKind, gcDynEvalPointee_layout, LayoutStrategy.metaKind, widePtr, ThinPointer.widen]
        exact ⟨hinb_vt, vt, hfrom, hvt_tr⟩
      isplitl [Hpi]; · iexact Hpi
      iintro Hpi; irevert Hpi; dsimp only [widePtr, ThinPointer.widen]; iintro Hpi
      ihave Hpl_pts := Hclose_pi $$ Hpi
      isplitr; · (ipureintro; exact ⟨rfl, gcRefShrDynEvalTy_eq.symm⟩)
      dsimp only [D]; iframe Hp1 Hpl_pts Hinb_pli
    ihave Hrb := hreborrow_wp $$ [Hp1 Hpl]; · (dsimp only [D]; iframe Hlp1_2 Hp1 Hpl Hinb_pl)
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hun2 Htok0 Htok1 Htok2 Htok] Hrb
    iintro %mv2 %ty2 ⟨⟨%hmv2, %hty2⟩, Hp1, HD⟩; subst hmv2; rw [hty2]
    isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gcRefShrDynEval_wf⟩)
    isplitl [Hun2]; · iexact Hun2
    isplitr; · iapply hpv_dyn
    have htail3 : ∀ (st3 : AstState X86_64 ctx ci _), Thread.SameRuntime st2.th st3.th →
        alloc_info (T := X86_64) id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗ alloc_info (T := X86_64) id2 .Stack ba2 gcSz16 gcAl8 -∗
        stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗
        live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) gcU64Ty -∗
        stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 -∗
        live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
        stackSlotTok X86_64 id2 .Stack ba2 gcSz16 gcAl8 -∗
        live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
        D -∗ AstRetToken ctx ci TermPost ((vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt) -∗
        LAstWP ctx ci TermPost ci.entryMask (gcListDrop 3 evalDynSb.body.statements) LAstPost.empty st3 := by
      dsimp -zeta only [gcListDrop, evalDynSb]
      intro st3 hsr3; iintro #Hinfo0 #Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok
      rcases gc_sameRuntime_frame hsr3 hst2_th with ⟨fr3, hst3_th, hfn3, hloc3⟩
      have hlocs3 : MainLocals fr3.locals _ := hloc3 ▸ hlocs2
      iapply (gc_step_sl 3 (.Ptr .FnPtr) gcSz8 gcAl8 fr3 hst3_th (hfn3.trans hfn2) hlocs3 rfl hmfn_l3 (by decide) (by unfold Ty.Wf; cbv) rfl)
      iintro %id3 %ba3 %fr4 %st4 %⟨_, _, _, hfn4, hlocs4, hst4_th⟩ Htok3 Hun3 #Hinfo3
      have hcur4 : st4.th.curFrame = .ret fr4 := by rw [hst4_th, Thread.curFrame_append_singleton]
      ihave #Hlp3_4 := gc_localPlace_of_allocInfo fr4 3 id3 ba3 (.Ptr .FnPtr) gcSz8 gcAl8 (by rw [hfn4]; exact hmfn_l3) (hlocs4.get (by simp)) $$ Hinfo3
      ihave #Hlp2_4 := gc_localPlace_of_allocInfo fr4 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hfn4]; exact hmfn_l2) (hlocs4.get (by simp)) $$ Hinfo2
      iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
      iintro %mD4 %mR4 %mmD4 %mmR4 %⟨hpl4, hrl4, hpi4, hvi4⟩
      have hmD4 := gc_placeLowers_local hpl4; subst hmD4; have hmmD4 := gc_placeInst_local hpi4; subst hmmD4
      obtain ⟨pt_meta, rfl, hres_meta⟩ : ∃ pt_meta,
          mR4 = .UnOp (.VTableMethodLookup 3) (.UnOp (.GetUserMetadata pt_meta) (.Load (.Local 2))) ∧
          resolvePolyTy? X86_64 pc0.bundle ctx.κ.monoEnv pt_meta = .ok (.Ptr (.VTablePtr gcDynEvalTraitName)) := by
        have hrl4' : checkRvalueLowers containersCrate 8 containersProgBundle
            (gcSbStmt4Rv evalDynSb) (gcSbStmt4DstTy evalDynSb) mR4 = true := hrl4
        rw [gc_evalDyn_stmt4_rvalue mR4] at hrl4'
        cases mR4 with
        | UnOp u1 e1 =>
          cases u1 with
          | VTableMethodLookup midx =>
            dsimp only at hrl4'; simp only [Bool.and_eq_true, beq_iff_eq] at hrl4'; rcases hrl4' with ⟨rfl, hop_m⟩
            dsimp only [checkOperandLowers, gcSbStmt4UnOpArg, evalDynSb, List.getElem?_cons_succ, List.getElem?_cons_zero] at hop_m
            rw [checkOperandLowersAux.eq_def] at hop_m; dsimp only [packedSubsliceInfoAny?] at hop_m
            cases e1 with
            | UnOp u2 e2 =>
              cases u2 with
              | GetUserMetadata dpt =>
                dsimp only at hop_m; simp only [Bool.and_eq_true] at hop_m
                rcases hop_m with ⟨hdpt_low, hop_ptr⟩
                cases e2 with
                | Load mBase =>
                  dsimp only at hop_ptr; simp only [Bool.and_eq_true] at hop_ptr
                  rw [gc_placeLowersAux_local hop_ptr.1]; exact ⟨dpt, rfl, resolvePolyTy_of_tyLowers_check hchk_m0 hdpt_low⟩
                | UnOp u3 e3 =>
                  dsimp only [checkCoerceMetadataPtr] at hop_ptr
                  rcases u3 with _ | _ | ⟨_ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> try (cases hop_ptr; done)
                  cases e3 <;> try (cases hop_ptr; done)
                  change (_ && false) = true at hop_ptr; rw [Bool.and_false] at hop_ptr; cases hop_ptr
                | _ => cases hop_ptr
              | _ => dsimp only at hop_m; cases hop_m
            | _ => dsimp only at hop_m; cases hop_m
          | _ => cases hrl4'
        | _ => cases hrl4'
      ihave Hpl3_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th fr4 3 id3 ba3 (.Ptr .FnPtr) gcSz8 gcAl8 hcur4 $$ Hlp3_4
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun0 Hun3 Hp1 Hp2 HD Htok0 Htok1 Htok2 Htok3 Htok] Hpl3_wp
      iintro %pd4 %tyd4 ⟨%hpd4, %htyd4⟩; subst hpd4 htyd4
      have hvtl_wp :
          iprop(localPlace X86_64 fr4 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 ∗
            live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D) ⊢@{IProp GF}
            LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st4.th mmR4
              (fun mv_f ty_f => iprop(⌜mv_f = .Ptr (fnPtr.widen none) ∧ ty_f = .Ptr .FnPtr⌝ ∗
                val_valid X86_64 pc0.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) ∗
                live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D)) := by
        refine lval_valueInst_unOp_vtableMethodLookup_of_vtableFromPtr ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th hvi4 _ _ ?_
        intro mOp_gm hvi_gm
        refine lval_valueInst_unOp_getUserMetadata_vtable_raw ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st4.th hvi_gm hres_meta (by intro h; cases h) _ _ ?_
        intro mOp_ld hvi_ld; rw [gc_valueInst_loadLocal hvi_ld]; iintro ⟨#Hlp2_4i, Hp2, HD⟩
        ihave Hlv2 := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st4.th fr4 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 (.own 1) (.Ptr widePtr) D hcur4 gcRefShrDynEval_wf
          (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz) $$ Hlp2_4i Hp2 HD
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv2
        iintro %v2 %ty2 ⟨⟨%hv2, %hty2⟩, Hp2, HD⟩; subst hv2
        iexists widePtr, (.Ref .Immutable gcDynEvalPointee), gcDynEvalTraitName, vtPtr, vt
        isplitr; · (ipureintro; exact ⟨rfl, hty2.trans gcRefShrDynEvalTy_eq, by simp [PtrType.metaKind, gcDynEvalPointee_layout, LayoutStrategy.metaKind], rfl, hinb_vt, hfrom, hvt_tr⟩)
        iintro #_; iexists (vtPtr.widen none), (.VTablePtr gcDynEvalTraitName), vt, shimName, fnPtr
        isplitr; · (ipureintro; exact ⟨rfl, rfl, hfrom, hvt_m0, hget_fp, hinb_fp, hnz_fp⟩)
        iintro #Hvv_fp; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hvv_fp Hp2 HD
      ihave Hvtl := hvtl_wp $$ [Hp2 HD]; · iframe Hlp2_4 Hp2 HD
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun0 Hun3 Hp1 Htok0 Htok1 Htok2 Htok3 Htok] Hvtl
      iintro %mv4 %ty4 ⟨⟨%hmv4, %hty4⟩, #Hvv_fp, Hp2, HD⟩; subst hmv4 hty4
      isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, by unfold Ty.Wf; cbv, checkNoSafePtrsFuel_sound 4 (.Ptr .FnPtr) rfl⟩)
      isplitl [Hun3]; · iexact Hun3
      isplitr; · iexact Hvv_fp
      have htail5 : ∀ (st5 : AstState X86_64 ctx ci _), Thread.SameRuntime st4.th st5.th →
          alloc_info (T := X86_64) id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗ alloc_info (T := X86_64) id2 .Stack ba2 gcSz16 gcAl8 -∗
          alloc_info (T := X86_64) id3 .Stack ba3 gcSz8 gcAl8 -∗ stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗
          live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) gcU64Ty -∗
          stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 -∗
          live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
          stackSlotTok X86_64 id2 .Stack ba2 gcSz16 gcAl8 -∗
          live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
          stackSlotTok X86_64 id3 .Stack ba3 gcSz8 gcAl8 -∗
          live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
          D -∗ AstRetToken ctx ci TermPost ((vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt) -∗
          LAstWP ctx ci TermPost ci.entryMask (gcListDrop 5 evalDynSb.body.statements) LAstPost.empty st5 := by
        dsimp -zeta only [gcListDrop, evalDynSb]
        intro st5 hsr5; iintro #Hinfo0 #Hinfo2 #Hinfo3 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HD Htok
        rcases gc_sameRuntime_frame hsr5 hst4_th with ⟨fr5, hst5_th, hfn5, hloc5⟩
        have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4
        have hcur5 : st5.th.curFrame = .ret fr5 := by rw [hst5_th, Thread.curFrame_append_singleton]
        ihave #Hlp0_5 := gc_localPlace_of_allocInfo fr5 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8 (by rw [hfn5, hfn4]; exact hmfn_l0) (hlocs5.get (by simp)) $$ Hinfo0
        ihave #Hlp2_5 := gc_localPlace_of_allocInfo fr5 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hfn5, hfn4]; exact hmfn_l2) (hlocs5.get (by simp)) $$ Hinfo2
        ihave #Hlp3_5 := gc_localPlace_of_allocInfo fr5 3 id3 ba3 (.Ptr .FnPtr) gcSz8 gcAl8 (by rw [hfn5, hfn4]; exact hmfn_l3) (hlocs5.get (by simp)) $$ Hinfo3
        iapply (Iris.BI.later_intro.trans (last_call_indirect_uninit (ctx := ctx) (ci := ci)
          rfl (Or.inl ⟨_, rfl⟩) shimMfn (vtShimSpec pc0 dq pl vtPtr vt inVal outVal) _ (.refl _)))
        iintro %fnVal %cc %cargs %mDest %mFn %mArgs %mmDest %⟨hfn_low, habi_ind, hcargs, hdest_low, hfn_vi, hargs_rel, hdest_pi⟩
        have hmDest := gc_placeLowers_local hdest_low; subst hmDest; rw [gc_placeInst_local hdest_pi]
        have hmFn : mFn = .Load (.Local ⟨mkName 3⟩) := by
          rcases hfn_low with ⟨p_f, mp_f, hmv_eq, hpl_f, rfl⟩ | ⟨_, hc_eq, _⟩
          · have hpk : p_f.kind = .Local 3 := (congrArg (fun | .Move p => p.kind | _ => .Local 0) hmv_eq).symm
            rcases p_f with ⟨pk_f, pty_f⟩; dsimp only at hpk; subst hpk
            rw [gc_placeLowers_local hpl_f] at hfn_vi; exact gc_valueInst_loadLocal hfn_vi
          · cases hc_eq
        subst hmFn
        have hcc_rust : cc = .Rust := by cases cc with | Rust => rfl | C => exfalso; revert habi_ind; cbv; intro h; cases h
        subst hcc_rust
        change CallArgsLowers containersCrate 8 containersProgBundle [_] cargs at hcargs
        rcases cargs with _ | ⟨ca1, _ | _⟩
        · cases hcargs
        · dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hcargs
          have hca1 : ca1 = .InPlace (.Local 2) := by
            cases ca1 with
            | InPlace mp => dsimp only at hcargs; simp only [Bool.and_eq_true] at hcargs; exact congrArg PolyArgumentExpr.InPlace (gc_placeLowers_local hcargs.1.2)
            | ByValue _ => dsimp only [packedSubsliceInfoAny?] at hcargs; cases hcargs
          subst hca1
          cases hargs_rel with
          | cons ha1 hnil =>
            cases hnil; cases ha1 with
            | inPlace _ mmP2 hpi_a1 =>
              rw [gc_placeInst_local hpi_a1]
              ihave Hpl0_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th fr5 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8 hcur5 $$ Hlp0_5
              iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun0 Hp1 Hp2 Hp3 HD Htok0 Htok1 Htok2 Htok3 Htok] Hpl0_wp
              iintro %rp0 %rt0 ⟨%hrp0, %hrt0⟩; subst hrp0 hrt0
              isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
              isplitl [Hun0]; · iexact Hun0
              ihave Hlv3 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st5.th fr5 3 id3 ba3 (.Ptr .FnPtr) gcSz8 gcAl8 (.own 1) (.Ptr (fnPtr.widen none)) hcur5 (by unfold Ty.Wf; cbv) (checkNoSafePtrsFuel_sound 4 (.Ptr .FnPtr) rfl) $$ Hlp3_5 Hp3
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp1 Hp2 HD Htok0 Htok1 Htok2 Htok3 Htok] Hlv3
              iintro %cfv %cft ⟨⟨%hcfv, %hcft⟩, Hp3⟩; subst hcfv hcft
              isplitr; · (ipureintro; exact hfrom_fp)
              iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
                st5.th (.InPlace (.Local ⟨mkName 2⟩)) [] _
                iprop(localPlace X86_64 fr5 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 ∗ alloc_info (T := X86_64) id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗ D ∗
                  stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗ stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy ∗
                  stackSlotTok X86_64 id2 .Stack ba2 gcSz16 gcAl8 ∗ stackSlotTok X86_64 id3 .Stack ba3 gcSz8 gcAl8 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) ∗
                  AstRetToken ctx ci TermPost ((vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt)))
              · refine larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th (.Local ⟨mkName 2⟩) _ _ ?_
                iintro ⟨#Hlp2_5, #Hinfo0, Hp2, HD, Htok0, Htok1, Hp1, Htok2, Htok3, Hp3, Htok⟩
                ihave Hpl2' := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st5.th fr5 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 hcur5 $$ Hlp2_5
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp2 HD Htok0 Htok1 Hp1 Htok2 Htok3 Hp3 Htok] Hpl2'
                iintro %p2' %ty2' ⟨%hp2', %hty2'⟩; subst hp2'; rw [hty2']
                iexists (.Ptr widePtr), D
                isplitr; · (ipureintro; exact ⟨gcRefShrDynEval_wf, gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz⟩)
                isplitl [Hp2]; · iexact Hp2
                isplitl [HD]; · iexact HD
                iintro ⟨Hun2', #Hv2, HD⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st5.th $$ []; · itrivial
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun2' HD Htok0 Htok1 Hp1 Htok2 Htok3 Hp3 Htok] Hnil
                iintro %restA %hrestA; subst hrestA; iexists gcU64Ty
                isplitr
                · ipureintro; refine ⟨hshim_wf, hshim_vsz, hshim_cc.symm, hshim_ret, by cbv, by rw [hshim_args]; rfl, ?_⟩
                  intro loc cval cty hmem
                  rw [hshim_args, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
                  have hloc_eq := congrArg Prod.fst hmem
                  have hcty_eq := congrArg (fun p : LocalName × MrValue × MiniRust.Ty => p.2.2) hmem
                  dsimp only at hloc_eq hcty_eq; rw [hloc_eq, hcty_eq]
                  exact ⟨gcRefShrDynEvalTy, hshim_l1, by rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl, gcRefShrDynEval_wf⟩
                isplitr; · { dsimp only [listSep]; isplitr; { iexact Hv2 }; { itrivial } }
                isplitr; · iapply Hshim
                isplitl [HD]
                · iunfold vtShimSpec; icases HD with ⟨Hpl, #Hinb_pl⟩
                  isplitr; · (ipureintro; exact ⟨rfl, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl, hinb_vt, hfrom, hvt_tr, hvt_sz, hvt_al⟩)
                  iframe Hpl Hinb_pl
                iintro %rv Hpost_s Hp0; iunfold vtShimSpec at Hpost_s; icases Hpost_s with ⟨%hrv, Hpl, #Hinb_pl⟩; subst hrv
                have htail6 : ∀ (st6 : AstState X86_64 ctx ci _), Thread.SameRuntime st5.th st6.th →
                    live_place_inbounds X86_64 pl gcSz8 -∗ stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 -∗
                    live_place_pts X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Int (Int.ofNat outVal.toNat)) gcU64Ty -∗
                    stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 -∗
                    live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
                    stackSlotTok X86_64 id2 .Stack ba2 gcSz16 gcAl8 -∗
                    live_place_pts_uninit X86_64 pc0.env (stackPlace id2 ba2) (.own 1) gcRefShrDynEvalTy -∗
                    stackSlotTok X86_64 id3 .Stack ba3 gcSz8 gcAl8 -∗
                    live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
                    live_place_pts X86_64 pc0.env pl dq (.Tuple [.Int (Int.ofNat inVal.toNat)]) gcStructU64Ty -∗
                    AstRetToken ctx ci TermPost ((vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt) -∗
                    LAstWP ctx ci TermPost ci.entryMask (gcListDrop 6 evalDynSb.body.statements) LAstPost.empty st6 := by
                  dsimp -zeta only [gcListDrop, evalDynSb]
                  intro st6 hsr6; iintro #Hinb_pl Htok0 Hp0 Htok1 Hp1 Htok2 Hun2' Htok3 Hp3 Hpl Htok
                  rcases gc_sameRuntime_frame hsr6 hst5_th with ⟨fr6, hst6_th, hfn6, hloc6⟩
                  have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
                  iapply (gc_step_sd_uninit 2 gcRefShrDynEvalTy gcSz16 gcAl8 fr6 hst6_th
                    (hfn6.trans (hfn5.trans hfn4)) hlocs6 rfl hmfn_l2 gcRefShrDynEval_layout gcRefShrDynEval_wf id2 ba2 (by simp))
                  isplitl [Htok2]; · iexact Htok2
                  isplitl [Hun2']; · iexact Hun2'
                  iintro %fr7 %st7 %⟨hfn7, hlocs7, hst7_th⟩
                  let ptr3 : ThinPointer (BasicProvenance Unit) := ⟨ba3, some (id3, ())⟩
                  let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨p1.addr, some (id1, ())⟩
                  have hperm_ret : fr7.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 3⟩, ptr3), (⟨mkName 1⟩, ptr1)]) := by
                    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, hret_eq]; exact hlocs7.perm.trans (List.Perm.swap _ _ _)
                  iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := (vtShimSpec pc0 dq pl vtPtr vt inVal outVal).Post ci.γt)
                    fr7 (by rw [hst7_th]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat outVal.toNat))
                    id0 gcSz8 gcAl8 [(⟨mkName 3⟩, ptr3), (⟨mkName 1⟩, ptr1)] hperm_ret hprov0
                    (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
                  isplitl [Htok0]; · iexact Htok0
                  isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0)
                  isplitl [Htok3 Hp3 Htok1 Hp1]
                  · dsimp only [listSep]
                    isplitl [Htok3 Hp3]
                    · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 3⟩ ptr3 id3 gcSz8 gcAl8 (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) hmfn_l3 (by decide) rfl)
                      isplitl [Htok3]; · iexact Htok3
                      dsimp only [ptr3]; rw [gc_stackPlace_widen_eq]; iexact Hp3
                    isplitl [Htok1 Hp1]
                    · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 gcSz16 gcAl8 (.Ptr widePtr) gcRefShrDynEvalTy hmfn_l1 gcRefShrDynEval_layout rfl)
                      isplitl [Htok1]; · iexact Htok1
                      dsimp only [ptr1]; rw [gc_stackPlace_widen_eq]; iexact Hp1
                    · itrivial
                  isplitl [Htok]; · iexact Htok
                  iunfold vtShimSpec; isplitr; { ipureintro; rfl }; iframe Hpl Hinb_pl
                dsimp -zeta only [gcListDrop, evalDynSb] at htail6
                isplit
                · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
                  rcases gc_sameRuntime_frame hsrV hst5_th with ⟨frV, hstV_th, hfnV, hlocV⟩
                  ihave #Hlp0_V := gc_localPlace_of_allocInfo frV 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8
                    (by rw [hfnV, hfn5, hfn4]; exact hmfn_l0) (hlocV ▸ hlocs5.get (by simp)) $$ Hinfo0
                  iapply (lstmt_validate_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV (.Local ⟨mkName 0⟩) false _ _ .rfl)
                  ihave Hpl0_V := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                    thV frV 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8 (by rw [hstV_th, Thread.curFrame_append_singleton]) $$ Hlp0_V
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Htok0 Hp0 Htok1 Hp1 Htok2 Hun2' Htok3 Hp3 Hpl Htok] Hpl0_V
                  iintro %pv0 %tv0 ⟨%hpv0, %htv0⟩; subst hpv0 htv0; iexists (.Int (Int.ofNat outVal.toNat))
                  isplitr; · (ipureintro; exact ⟨gc_u64_wf _, containers_widePtrWf, gc_u64_noSafePtrs, ⟨ci.callers ++ [ci.caller_fr], frV, congrArg Thread.stack hstV_th⟩⟩)
                  isplitl [Hp0]; · iexact Hp0
                  iintro Hp0; isplitr; { ipureintro; rfl }; iintro %st6 %hsr6
                  iapply (htail6 st6 hsr6) $$ Hinb_pl Htok0 Hp0 Htok1 Hp1 Htok2 Hun2' Htok3 Hp3 Hpl Htok
                · iintro %_ %_ %_ %st6 %hsr6
                  iapply (htail6 st6 hsr6) $$ Hinb_pl Htok0 Hp0 Htok1 Hp1 Htok2 Hun2' Htok3 Hp3 Hpl Htok
              · iframe Hlp2_5 Hinfo0 Hp2 HD Htok0 Htok1 Hp1 Htok2 Htok3 Hp3 Htok
        · dsimp only [CallArgsLowers, checkCallArgsLowers] at hcargs; simp only [Bool.and_false] at hcargs; cases hcargs
      dsimp -zeta only [gcListDrop, evalDynSb] at htail5
      split
      · iintro Hp3; isplit
        · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
          rcases gc_sameRuntime_frame hsrV hst4_th with ⟨frV, hstV_th, hfnV, hlocV⟩
          ihave #Hlp3_V := gc_localPlace_of_allocInfo frV 3 id3 ba3 (.Ptr .FnPtr) gcSz8 gcAl8 (by rw [hfnV, hfn4]; exact hmfn_l3) (hlocV ▸ hlocs4.get (by simp)) $$ Hinfo3
          ihave Hpl3_V := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
            thV frV 3 id3 ba3 (.Ptr .FnPtr) gcSz8 gcAl8 (by rw [hstV_th, Thread.curFrame_append_singleton]) $$ Hlp3_V
          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HD Htok] Hpl3_V
          iintro %pv3 %tv3 ⟨%hpv3, %htv3⟩; subst hpv3 htv3; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
          isplitl [Hp3]; · iexact Hp3
          iintro Hp3 %st5 %hsr5; iapply (htail5 st5 hsr5) $$ Hinfo0 Hinfo2 Hinfo3 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HD Htok
        · iintro %_ %_ %_ %st5 %hsr5; iapply (htail5 st5 hsr5) $$ Hinfo0 Hinfo2 Hinfo3 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HD Htok
      · iintro Hp3 %st5 %hsr5; iapply (htail5 st5 hsr5) $$ Hinfo0 Hinfo2 Hinfo3 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 HD Htok
    dsimp -zeta only [gcListDrop, evalDynSb] at htail3
    split
    · iexists D; isplitr; · (ipureintro; exact gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env pl dq _ vtPtr vt hfrom hvt_sz)
      isplitl [HD]; · iexact HD
      iintro Hp2 HD; isplit
      · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
        rcases gc_sameRuntime_frame hsrV hst2_th with ⟨frV, hstV_th, hfnV, hlocV⟩
        ihave #Hlp2_V := gc_localPlace_of_allocInfo frV 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hfnV, hfn2]; exact hmfn_l2) (hlocV ▸ hlocs2.get (by simp)) $$ Hinfo2
        ihave Hpl2_V := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          thV frV 2 id2 ba2 gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hstV_th, Thread.curFrame_append_singleton]) $$ Hlp2_V
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok] Hpl2_V
        iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV; rw [htyV]; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        isplitl [Hp2]; · iexact Hp2
        isplitl [HD]; · iexact HD
        iintro Hp2 HD %st3 %hsr3; iapply (htail3 st3 hsr3) $$ Hinfo0 Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok
      · iintro %_ %_ %_ %st3 %hsr3; iapply (htail3 st3 hsr3) $$ Hinfo0 Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok
    · iintro Hp2 %st3 %hsr3; iapply (htail3 st3 hsr3) $$ Hinfo0 Hinfo2 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 HD Htok

/-- Verified structured LLBC AST specification for `eval_dyn(e: &dyn Eval) -> u64` (`fun[4]`),
    performing vtable method lookup and dynamic indirect dispatch to any verified `VTableMethod` shim. -/
theorem evalDyn_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (shimName : FnName) (shimMfn : Function) (fnPtr : MrThinPtr)
    (_hget_shim : containersMonoProg.functions.get shimName = some shimMfn)
    (hshim_wf : Function.Wf X86_64 shimMfn containersMonoProg) (hshim_vsz : Function.localsValidSize X86_64 shimMfn = true)
    (hshim_cc : shimMfn.calling_convention = .Rust) (hshim_ret : shimMfn.locals.get shimMfn.ret = some gcU64Ty)
    (hshim_args : shimMfn.args = [⟨mkName 1⟩]) (hshim_l1 : shimMfn.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy)
    (hget_fp : pc.env.fn_ptrs.get shimName = some fnPtr)
    (hinb_fp : SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize X86_64) = true) (hnz_fp : fnPtr.addr ≠ 0)
    (hfrom_fp : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok shimMfn))
    (dq : DFrac) (pl : MrPlace) (vtPtr : MrThinPtr) (vt : VTable) (inVal outVal : UInt64)
    (hvt_m0 : vt.methods.get ⟨mkName 3⟩ = some shimName)
    (Hshim : ⊢@{IProp GF} lfn_spec pc TermPost shimMfn (vtShimSpec pc dq pl vtPtr vt inVal outVal)) :
    ⊢@{IProp GF} lfn_spec pc TermPost evalDynMfn (vtShimSpec pc dq pl vtPtr vt inVal outVal) :=
  evalDynGen_lfn_spec pc hprog TermPost evalDynFd evalDynPf evalDynMfn evalDynFd_body evalDyn_lowered evalDyn_inst
    (by rw [evalDynMfn_eq]; gc_kernel_rfl) (by rw [evalDynMfn_eq]; gc_kernel_rfl) (by rw [evalDynMfn_eq]; gc_kernel_rfl)
    (by rw [evalDynMfn_eq, gcRefShrDynEvalTy_fast]; gc_kernel_rfl) (by rw [evalDynMfn_eq, gcRefShrDynEvalTy_fast]; gc_kernel_rfl)
    (by rw [evalDynMfn_eq]; gc_kernel_rfl) (fun _ h => gc_tyLowers_dyn0_eq h ▸ (by gc_kernel_rfl)) (by rw [gcRefShrDynEvalTy_fast]; gc_kernel_rfl)
    (gc_matchingPolyTysResolve_of_unique (target := 557)
      (fun _ => gc_tyLowers_rawPtrVt0_eq (by gc_kernel_rfl)) (by gc_kernel_rfl))
    shimName shimMfn fnPtr hshim_wf hshim_vsz hshim_cc hshim_ret hshim_args hshim_l1
    hget_fp hinb_fp hnz_fp hfrom_fp dq pl vtPtr vt inVal outVal hvt_m0 Hshim

end EvalTraitAndDyn

end LLBC.Showcases.GenericsAndContainers
