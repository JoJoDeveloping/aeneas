/-
  Wave-5B Shared Crate Lowering, Monomorphization Certificate Helpers, & 1-Call Adequacy Wrapper
  (`Aeneas.Showcases.ShowcaseCertHelpers`, companion to `M80..M83` `*Defs.lean` & `*Main.lean`).

  Factors out crate-independent C++ `Kernel.whnf` / `cbv` tactics (`aeneas_kernel_cbv`,
  `aeneas_kernel_rfl`, `aeneas_prove_lowered`, `aeneas_prove_inst`), computable `ProgCtx`
  checkers (`checkBundlePolyTysWfBool_sound`, `oracleNoCycleStubs_of_all`, and generalized
  `checkBundleOracleExactBool_sound` supporting `.Ref`, nested `.Adt`, and `.TraitType` → `.Adt`
  for `SpinMutexGuard`, `Atomic`, `Arc`, `Vec`, `Node`, `Option`, and `Tuple`), syntactic
  `MonoEnv` equality checkers (`isEmptyMonoEnv`, `strictMonoEnvEq`), and the 1-call whole-crate
  operational adequacy wrapper `linked_charon_crate_adequacy_x86_64` combining
  `CrateLoweringAndMonoCerts X86_64`, `LinkedCharonCrate`, and `aeneas_imported_crate_adequacy_x86_64`.
-/
import LLBC.Import.Meta
import Proofs.LLBC.AstTactics
import Proofs.Aeneas.LinkedCrate
import Proofs.Aeneas.AeneasAdequacy

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.IrisWP

/-! ## Section 1: C++ `Kernel.whnf` + Localized `cbv` Tactics & AST Certificate Tactics -/

private theorem sc_boolRec_eq_true.{u} {R : Sort u} {c : Bool} (hc : c = true) (fB tB : R) :
    @Bool.rec (fun _ => R) fB tB c = tB := by rw [hc]

private theorem sc_boolRec_eq_false.{u} {R : Sort u} {c : Bool} (hc : c = false) (fB tB : R) :
    @Bool.rec (fun _ => R) fB tB c = fB := by rw [hc]

private theorem sc_decRec4_pos.{u} {R : Sort u} {p : Prop} (hp : p)
    (mkB : (b : Bool) → b.Reflects p → R) (d : Decidable p) :
    @Decidable.rec p (fun _ => R) mkB d = mkB true hp := by
  cases d with
  | isFalse h => exact False.elim (h hp)
  | isTrue _ => rfl

private theorem sc_decRec4_neg.{u} {R : Sort u} {p : Prop} (hnp : ¬p)
    (mkB : (b : Bool) → b.Reflects p → R) (d : Decidable p) :
    @Decidable.rec p (fun _ => R) mkB d = mkB false hnp := by
  cases d with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnp h)

private theorem sc_decDecide_pos {p : Prop} (hp : p) (d : Decidable p) :
    @Decidable.decide p d = true := by
  cases d with
  | isFalse h => exact False.elim (h hp)
  | isTrue _ => rfl

private theorem sc_decDecide_neg {p : Prop} (hnp : ¬p) (d : Decidable p) :
    @Decidable.decide p d = false := by
  cases d with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hnp h)

private theorem sc_not_eq_true_of_eq_false {c : Bool} (hc : c = false) : ¬(c = true) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem sc_not_eq_false_of_true {c : Bool} (hc : c = true) : ¬(c = false) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem sc_congrFunDep.{u, v} {α : Sort u} {β : α → Sort v}
    {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a :=
  h ▸ rfl

section KernelCbvTactic

open Lean Meta Elab Tactic

structure AeneasWfBoolTmpl where
  fnName : Lean.Name
  isUnary : Bool
  fixFn : Expr
  arity : Nat
  arg5Pat : Expr
  arg6Pat? : Option Expr
  xId : FVarId
  yId : FVarId

def aeneasBuildWfBoolTmpls : MetaM (Array AeneasWfBoolTmpl) := do
  let env ← getEnv
  let cands : Array Lean.Name := #[
    ``MiniRust.Ty.beq, ``MiniRust.Variant.beq, ``MiniRust.Ty.beqFields,
    ``MiniRust.Ty.beqOpt, ``MiniRust.Ty.beqVariantEntries,
    ``MiniRust.Discriminator.beq, ``MiniRust.Discriminator.beqChildren,
    ``MiniRust.Poly.PointeeOnlyTree.beq, ``MiniRust.Poly.PointeeOnlyTree.beqList,
    ``MiniRust.Poly.PointeeOnlyTree.beqVarList,
    ``MiniRust.Poly.ReprCNicheTree.beq,
    ``MiniRust.Poly.NominalTyKey.beq, ``MiniRust.Poly.NominalTyKey.beqOpt,
    ``MiniRust.Poly.NominalTyKey.beqList,
    ``MiniRust.Poly.DynAssocVal.beq, ``MiniRust.Poly.DynAssocVal.beqList,
    ``MiniRust.Poly.DynAssocVal.beqExact, ``MiniRust.Poly.DynAssocVal.beqListExact,
    ``MiniRust.Poly.ResolvedTraitRef.beq, ``MiniRust.Poly.ResolvedTraitRef.beqList,
    ``MiniRust.Poly.ResolvedTraitRef.beqExact, ``MiniRust.Poly.ResolvedTraitRef.beqListExact,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompat,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompatList,
    ``MiniRust.Poly.TraitParentWitness.beqExact,
    ``MiniRust.Poly.TraitParentWitness.beqBuiltinList, ``MiniRust.Poly.TraitParentWitness.beqListExact,
    ``MiniRust.Poly.TraitParentWitness.isEmpty, ``MiniRust.Poly.TraitParentWitness.listIsEmpty,
    ``LLBC.Poly.dynAssocValRawEqBool, ``LLBC.Poly.dynAssocValOptRawEqBool,
    ``LLBC.Poly.dynAssocValListRawEqBool,
    ``MiniRust.ValueExpr.beq, ``MiniRust.PlaceExpr.beq, ``MiniRust.ValueExpr.beqList
  ]
  let mut out : Array AeneasWfBoolTmpl := #[]
  for fnName in cands do
    if let some ci := env.find? fnName then
      if ci.levelParams.isEmpty then
        let tmpl? ← forallBoundedTelescope ci.type (some 2) fun xs retTy => do
          if (Bool.or (xs.size == 1) (xs.size == 2)) && retTy.isConstOf ``Bool then
            let isUnary := xs.size == 1
            let lctx ← getLCtx
            match Lean.Kernel.whnf env lctx (mkAppN (mkConst fnName) xs) with
            | .ok w =>
              if w.getAppFn.isConstOf ``WellFounded.fix && w.getAppArgs.size ≥ 6 then
                let args := w.getAppArgs
                return some {
                  fnName
                  isUnary
                  fixFn := args[4]!
                  arity := args.size
                  arg5Pat := args[5]!
                  arg6Pat? := if args.size > 6 then some args[6]! else none
                  xId := xs[0]!.fvarId!
                  yId := if isUnary then xs[0]!.fvarId! else xs[1]!.fvarId!
                }
              else return none
            | .error _ => return none
          else return none
        if let some t := tmpl? then
          out := out.push t
  return out

private def aeneasMatchWfPatAux (env : Environment) :
    Nat → Expr → Expr → FVarId → FVarId → Option Expr × Option Expr →
      Option (Option Expr × Option Expr)
  | 0, _, _, _, _, _ => none
  | fuel + 1, pat, actual, xId, yId, acc => do
    if pat.isFVar then
      if pat.fvarId! == xId then return (some actual, acc.2)
      else if pat.fvarId! == yId then return (acc.1, some actual)
      else return acc
    if !pat.hasFVar then
      return acc
    let pFn := pat.getAppFn
    if pFn.isConst && (env.find? pFn.constName!).any (·.isCtor) then
      let actW ← match Lean.Kernel.whnf env {} actual with
        | .ok w => some w
        | .error _ => none
      if !actW.getAppFn.isConstOf pFn.constName! then failure
      let pArgs := pat.getAppArgs
      let aArgs := actW.getAppArgs
      if pArgs.size != aArgs.size then failure
      let mut cur := acc
      for i in [0 : pArgs.size] do
        if pArgs[i]!.hasFVar then
          cur ← aeneasMatchWfPatAux env fuel pArgs[i]! aArgs[i]! xId yId cur
      return cur
    else
      failure

private def aeneasMatchWfPat (env : Environment) (pat actual : Expr)
    (xId yId : FVarId) (acc : Option Expr × Option Expr) :
    Option (Option Expr × Option Expr) :=
  aeneasMatchWfPatAux env 32 pat actual xId yId acc

private def aeneasKernelNormCtorTree (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "aeneas_kernel_cbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← aeneasKernelNormCtorTree env fuel args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def aeneasApplyExtraArgs (env : Environment) (retTy lhs0 rhs0 h0 : Expr)
    (extraArgs : Array Expr) : MetaM (Expr × Expr) := do
  let mut curTy := retTy
  let mut curL := lhs0
  let mut curR := rhs0
  let mut curH := h0
  for a in extraArgs do
    let tyW ← match Lean.Kernel.whnf env {} curTy with
      | .ok w => pure w
      | .error err => throwError "aeneas_kernel_cbv: Kernel.whnf on type failed: {err.toMessageData (← getOptions)}"
    let .forallE nm dom body bi := tyW
      | throwError "aeneas_kernel_cbv: expected forall type for extra arg, got {tyW}"
    let u ← getLevel dom
    let v ← withLocalDecl nm bi dom fun x => getLevel (body.instantiate1 x)
    let β := Lean.mkLambda nm bi dom body
    curH := mkApp6 (mkConst ``sc_congrFunDep [u, v]) dom β curL curR curH a
    curL := mkApp curL a
    curR := mkApp curR a
    curTy := body.instantiate1 a
  return (curR, curH)

private def aeneasTryProveEqByCbv (eqTy : Expr) : TacticM (Option Expr) :=
  observing? do
    let m ← mkFreshExprMVar (some eqTy)
    let rem ← Elab.Tactic.run m.mvarId! (Elab.Tactic.evalTactic (← `(tactic| (cbv; try rfl))))
    if !rem.isEmpty then
      throwError "cbv left open goals"
    instantiateMVars m

def aeneasEvalClosedBool (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) : Nat → Expr → TacticM (Bool × Expr)
  | 0, e => throwError "aeneas_kernel_cbv: fuel exhausted on:\n{e}"
  | fuel' + 1, e => do
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "aeneas_kernel_cbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if w.isConstOf ``Bool.true then
      return (true, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    if w.isConstOf ``Bool.false then
      return (false, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
    let evalDecProp (p : Expr) : TacticM (Bool × Expr) := do
      let pW ← match Lean.Kernel.whnf env {} p with
        | .ok pw => pure pw
        | .error err => throwError "aeneas_kernel_cbv: Kernel.whnf on prop failed: {err.toMessageData (← getOptions)}"
      if pW.isAppOfArity ``Eq 3 && pW.getAppArgs[0]!.isConstOf ``Bool then
        let eqArgs := pW.getAppArgs
        let lhsC := eqArgs[1]!
        let rhsC := eqArgs[2]!
        let rhsW ← match Lean.Kernel.whnf env {} rhsC with | .ok rw => pure rw | .error _ => pure rhsC
        if rhsW.isConstOf ``Bool.true then
          let (bC, pfC) ← aeneasEvalClosedBool tmpls cache fuel' lhsC
          if bC then return (true, pfC)
          else return (false, mkApp2 (mkConst ``sc_not_eq_true_of_eq_false) lhsC pfC)
        else if rhsW.isConstOf ``Bool.false then
          let (bC, pfC) ← aeneasEvalClosedBool tmpls cache fuel' lhsC
          if !bC then return (true, pfC)
          else return (false, mkApp2 (mkConst ``sc_not_eq_false_of_true) lhsC pfC)
        else
          throwError "aeneas_kernel_cbv: unsupported Bool equality prop: {pW}"
      else
        throwError "aeneas_kernel_cbv: unsupported Decidable prop: {pW}"
    if let .proj ``Decidable 0 d := w then
      let dTy ← inferType d
      let dTyW ← match Lean.Kernel.whnf env {} dTy with | .ok tw => pure tw | .error _ => pure dTy
      if !dTyW.isAppOfArity ``Decidable 1 then
        throwError "aeneas_kernel_cbv: expected Decidable type on proj, got {dTyW}"
      let p := dTyW.appArg!
      let (isPos, pfProp) ← evalDecProp p
      let pf := mkApp3 (mkConst (if isPos then ``sc_decDecide_pos else ``sc_decDecide_neg)) p pfProp d
      return (isPos, pf)
    let fn := w.getAppFn
    let args := w.getAppArgs
    if fn.isConstOf ``Decidable.decide && args.size == 2 then
      let p := args[0]!
      let d := args[1]!
      let (isPos, pfProp) ← evalDecProp p
      let pf := mkApp3 (mkConst (if isPos then ``sc_decDecide_pos else ``sc_decDecide_neg)) p pfProp d
      return (isPos, pf)
    if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
      let u := fn.constLevels![0]!
      let motive := args[0]!
      let fB := args[1]!
      let tB := args[2]!
      let scrut := args[3]!
      let extra := args.extract 4 args.size
      if Bool.or (!motive.isLambda) (motive.bindingBody!.hasLooseBVar 0) then
        throwError "aeneas_kernel_cbv: dependent Bool.rec motive unsupported: {motive}"
      let R := motive.bindingBody!
      let (bScrut, pfScrut) ← aeneasEvalClosedBool tmpls cache fuel' scrut
      let headL := mkApp4 fn motive fB tB scrut
      let headR := if bScrut then tB else fB
      let headH :=
        if bScrut then mkApp5 (mkConst ``sc_boolRec_eq_true [u]) R scrut pfScrut fB tB
        else mkApp5 (mkConst ``sc_boolRec_eq_false [u]) R scrut pfScrut fB tB
      let (nextExpr, pfStep) ← aeneasApplyExtraArgs env R headL headR headH extra
      let (bRest, pfRest) ← aeneasEvalClosedBool tmpls cache fuel' nextExpr
      let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Bool)
        e nextExpr (toExpr bRest) pfStep pfRest
      return (bRest, pfTotal)
    if fn.isConstOf ``Decidable.rec && args.size ≥ 4 then
      let u := fn.constLevels![0]!
      let p := args[0]!
      let motive := args[1]!
      let mkB := args[2]!
      let decInst := args[3]!
      let extra := args.extract 4 args.size
      if Bool.or (!motive.isLambda) (motive.bindingBody!.hasLooseBVar 0) then
        throwError "aeneas_kernel_cbv: dependent Decidable.rec motive unsupported: {motive}"
      let R := motive.bindingBody!
      let (isPos, pfProp) ← evalDecProp p
      let headL := mkApp4 fn p motive mkB decInst
      let headR := mkApp2 mkB (toExpr isPos) pfProp
      let headH :=
        if isPos then mkApp5 (mkConst ``sc_decRec4_pos [u]) R p pfProp mkB decInst
        else mkApp5 (mkConst ``sc_decRec4_neg [u]) R p pfProp mkB decInst
      let (nextExpr, pfStep) ← aeneasApplyExtraArgs env R headL headR headH extra
      let (bRest, pfRest) ← aeneasEvalClosedBool tmpls cache fuel' nextExpr
      let pfTotal := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Bool)
        e nextExpr (toExpr bRest) pfStep pfRest
      return (bRest, pfTotal)
    if fn.isConstOf ``WellFounded.fix && args.size ≥ 6 then
      for t in tmpls do
        if args.size == t.arity && args[4]! == t.fixFn then
          let m1 := aeneasMatchWfPat env t.arg5Pat args[5]! t.xId t.yId (none, none)
          let m2 := match m1, t.arg6Pat? with
            | some cur, some p6 => aeneasMatchWfPat env p6 args[6]! t.xId t.yId cur
            | cur, none => cur
            | none, _ => none
          let origCall? : Option Expr ←
            if t.isUnary then
              match m2 with
              | some (some rawX, _) =>
                let xNorm ← aeneasKernelNormCtorTree env 64 rawX
                pure (some (mkApp (mkConst t.fnName) xNorm))
              | _ => pure none
            else
              match m2 with
              | some (some rawX, some rawY) =>
                let xNorm ← aeneasKernelNormCtorTree env 64 rawX
                let yNorm ← aeneasKernelNormCtorTree env 64 rawY
                pure (some (mkApp2 (mkConst t.fnName) xNorm yNorm))
              | _ => pure none
          if let some origCall := origCall? then
            if let some res := (← cache.get)[origCall]? then
              return res
            let eqTrue := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) origCall (mkConst ``Bool.true)
            if let some pfT ← aeneasTryProveEqByCbv eqTrue then
              cache.modify (·.insert origCall (true, pfT))
              return (true, pfT)
            let eqFalse := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) origCall (mkConst ``Bool.false)
            if let some pfF ← aeneasTryProveEqByCbv eqFalse then
              cache.modify (·.insert origCall (false, pfF))
              return (false, pfF)
            throwError "aeneas_kernel_cbv: cbv could not decide {origCall}"
    throwError "aeneas_kernel_cbv: stuck on unrecognized Bool WHNF head `{fn}` (arity {args.size}):\n{w}"

/-- Hybrid C++ `Kernel.whnf` + localized `cbv` Bool equality solver for `import_llbc` bundles. -/
elab "aeneas_kernel_cbv" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !(goal.isAppOfArity ``Eq 3 && goal.getAppArgs[0]!.isConstOf ``Bool) then
    throwError "aeneas_kernel_cbv: expected goal `lhs = true` or `lhs = false` on Bool, got:\n{goal}"
  let gArgs := goal.getAppArgs
  let lhs ← Meta.zetaReduce gArgs[1]!
  let rhs ← Meta.zetaReduce gArgs[2]!
  let expBool ←
    if rhs.isConstOf ``Bool.true then pure true
    else if rhs.isConstOf ``Bool.false then pure false
    else throwError "aeneas_kernel_cbv: RHS must be `true` or `false`, got {rhs}"
  let tmpls ← aeneasBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  let (actualBool, pf) ← aeneasEvalClosedBool tmpls cache 4096 lhs
  if actualBool != expBool then
    throwError "aeneas_kernel_cbv: expression evaluated to `{actualBool}`, expected `{expBool}`"
  let auxName ← mkAuxDeclName `_aeneas_kcbv
  let closedGoal := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs rhs
  addDecl (.thmDecl {
    name := auxName
    levelParams := []
    type := closedGoal
    value := pf
  })
  closeMainGoal `aeneas_kernel_cbv (mkConst auxName)

/-- Close `lhs = rhs` directly via C++ `Kernel.isDefEq` (bypassing `Meta.isDefEq` recursion depth). -/
elab "aeneas_kernel_rfl" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !goal.isAppOfArity ``Eq 3 then
    throwError "aeneas_kernel_rfl: expected equality goal, got {goal}"
  let args := goal.getAppArgs
  let u := goal.getAppFn.constLevels![0]!
  closeMainGoal `aeneas_kernel_rfl (mkApp2 (mkConst ``Eq.refl [u]) args[0]! args[1]!)

set_option Elab.async false in
private theorem _aeneas_warm_cbv_eqns :
    MiniRust.Ty.beq .Bool .Bool = true ∧
    MiniRust.Poly.NominalTyKey.beq .bool .bool = true ∧
    MiniRust.Poly.PointeeOnlyTree.beq .plain .plain = true ∧
    MiniRust.Poly.ReprCNicheTree.beq .none .none = true ∧
    MiniRust.Poly.ResolvedTraitRef.beq .NoopDestruct .NoopDestruct = true ∧
    MiniRust.Poly.ResolvedTraitRef.destructCompat .NoopDestruct .NoopDestruct = true ∧
    MiniRust.Poly.TraitParentWitness.listIsEmpty [] = true ∧
    LLBC.Poly.dynAssocValListRawEqBool [] [] = true := by
  cbv

private def aeneasReduceCertInput (e : Expr) : MetaM Expr := do
  let e ← Meta.zetaReduce (← instantiateMVars e)
  let unfoldNames : List Lean.Name :=
    [``LLBC.InstCtx.monoEnv, ``LLBC.ProgCtx.bundle, ``LLBC.ProgCtx.env, ``MiniRust.GlobalEnv.prog]
  Meta.transform e (pre := fun sub => do
    if let .proj _ _ _ := sub then
      if let some r ← Meta.reduceProj? sub then
        return .visit r
    let fn := sub.getAppFn
    if let .const n _ := fn then
      let env ← getEnv
      if Bool.or (env.isProjectionFn n) (unfoldNames.contains n) then
        if let some r ← Meta.unfoldDefinition? sub then
          return .visit r.headBeta
    if fn.isLambda && sub.isApp then
      return .visit sub.headBeta
    return .continue)

private def aeneasReduceMonoEnvAux : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    let e ← aeneasReduceCertInput e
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
        let mut args' := args
        for i in [0 : args.size] do
          if args[i]!.hasFVar then
            let a' ← aeneasReduceMonoEnvAux fuel args[i]!
            args' := args'.set! i a'
        return mkAppN fn args'
    return e

private def aeneasReduceMonoEnv (e : Expr) : MetaM Expr :=
  aeneasReduceMonoEnvAux 64 e

private def aeneasStepDataHead (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (e0 : Expr) : TacticM Expr := do
  let env ← getEnv
  let mut cur := e0
  for _ in [:2048] do
    if Bool.or cur.isLit (Bool.or cur.isSort cur.isBVar) then
      return cur
    let w ← match Lean.Kernel.whnf env {} cur with
      | .ok w => pure w
      | .error err => throwError "aeneasEvalDataWithKernelCbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then
      return w
    let fn := w.getAppFn
    let args := w.getAppArgs
    if fn.isConstOf ``Bool.rec && args.size ≥ 4 then
      let (b, _) ← aeneasEvalClosedBool tmpls cache 2048 args[3]!
      cur := mkAppN (if b then args[2]! else args[1]!) (args.extract 4 args.size)
    else if fn.isConstOf ``Decidable.rec && args.size ≥ 4 then
      let pW ← match Lean.Kernel.whnf env {} args[0]! with | .ok pw => pure pw | .error _ => pure args[0]!
      if pW.isAppOfArity ``Eq 3 && pW.getAppArgs[0]!.isConstOf ``Bool then
        let eqArgs := pW.getAppArgs
        let (bL, pfL) ← aeneasEvalClosedBool tmpls cache 2048 eqArgs[1]!
        let (bR, _) ← aeneasEvalClosedBool tmpls cache 2048 eqArgs[2]!
        let isPos := bL == bR
        let pfProp :=
          if bR then
            if bL then pfL else mkApp2 (mkConst ``sc_not_eq_true_of_eq_false) eqArgs[1]! pfL
          else
            if !bL then pfL else mkApp2 (mkConst ``sc_not_eq_false_of_true) eqArgs[1]! pfL
        cur := mkAppN (mkApp2 args[2]! (toExpr isPos) pfProp) (args.extract 4 args.size)
      else
        return w
    else
      return w
  return cur

private def aeneasEvalDataWithKernelCbv (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) : Nat → Expr → TacticM Expr
  | 0, e => return e
  | fuel' + 1, e => do
    let w ← aeneasStepDataHead tmpls cache e
    if Bool.or w.isLit (Bool.or w.isSort w.isBVar) then return w
    let env ← getEnv
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← aeneasEvalDataWithKernelCbv tmpls cache fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

elab "aeneas_prove_lowered" : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  if !goalType.isAppOfArity ``LLBC.AstFunLowered 5 then
    throwError "aeneas_prove_lowered: expected `AstFunLowered krate ptrSize bundle fd pf`, got:\n{goalType}"
  let args := goalType.getAppArgs
  let krate ← aeneasReduceCertInput args[0]!
  let ptrSize ← aeneasReduceCertInput args[1]!
  let bundle ← aeneasReduceCertInput args[2]!
  let fd ← aeneasReduceCertInput args[3]!
  let pf ← aeneasReduceCertInput args[4]!
  let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunCert?)
    #[krate, ptrSize, bundle, fd, pf, mkNatLit 1024]
  let tmpls ← aeneasBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  let optCertExpr ← aeneasEvalDataWithKernelCbv tmpls cache 4096 synthExpr
  if !optCertExpr.isAppOfArity ``Option.some 2 then
    throwError "aeneas_prove_lowered: `buildAstFunCert?` did not reduce to `some cert`:\n{optCertExpr}"
  let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
  evalTactic (← `(tactic| exact LLBC.checkAstFunLowers_sound (cert := $certStx) (by aeneas_kernel_cbv)))

elab "aeneas_prove_inst" : tactic => withMainContext do
  let goalType ← whnfR (← instantiateMVars (← getMainTarget))
  let args := goalType.getAppArgs
  let tmpls ← aeneasBuildWfBoolTmpls
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
  if goalType.isAppOfArity ``LLBC.AstFunInst 8 then
    let T ← aeneasReduceCertInput args[0]!
    let instT ← aeneasReduceCertInput args[1]!
    let bundle ← aeneasReduceCertInput args[2]!
    let prog ← aeneasReduceCertInput args[3]!
    let tbl ← aeneasReduceCertInput args[4]!
    let pf ← aeneasReduceCertInput args[5]!
    let env ← aeneasReduceMonoEnv args[6]!
    let mfn ← aeneasReduceCertInput args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildAstFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let optCertExpr ← aeneasEvalDataWithKernelCbv tmpls cache 4096 synthExpr
    if !optCertExpr.isAppOfArity ``Option.some 2 then
      throwError "aeneas_prove_inst: `buildAstFunInstCert?` did not reduce to `some cert`:\n{optCertExpr}"
    let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
    evalTactic (← `(tactic| exact LLBC.checkAstFunInst_sound _ (cert := $certStx) (by aeneas_kernel_cbv)))
  else if goalType.isAppOfArity ``LLBC.Poly.StandardFunInst 8 then
    let T ← aeneasReduceCertInput args[0]!
    let instT ← aeneasReduceCertInput args[1]!
    let bundle ← aeneasReduceCertInput args[2]!
    let prog ← aeneasReduceCertInput args[3]!
    let tbl ← aeneasReduceCertInput args[4]!
    let pf ← aeneasReduceCertInput args[5]!
    let env ← aeneasReduceMonoEnv args[6]!
    let mfn ← aeneasReduceCertInput args[7]!
    let synthExpr := mkAppN (mkConst ``LLBC.buildStandardFunInstCert?)
      #[T, instT, bundle, prog, tbl, pf, env, mfn]
    let optCertExpr ← aeneasEvalDataWithKernelCbv tmpls cache 4096 synthExpr
    if !optCertExpr.isAppOfArity ``Option.some 2 then
      throwError "aeneas_prove_inst: `buildStandardFunInstCert?` did not reduce to `some cert`:\n{optCertExpr}"
    let certStx ← Term.exprToSyntax (optCertExpr.getAppArgs[1]!)
    evalTactic (← `(tactic| exact LLBC.checkStandardFunInst_sound _ (cert := $certStx) (by aeneas_kernel_cbv)))
  else
    throwError "aeneas_prove_inst: expected `AstFunInst ...` or `StandardFunInst ...`, got:\n{goalType}"

end KernelCbvTactic

/-! ## Section 2: Computable `BundlePolyTysWf`, `OracleNoCycleStubs`, & `MonoEnv` Checkers -/

section BundleAndEnvCheckers

def emptyMonoEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }

def isEmptyMonoEnv (env : MonoEnv) : Bool :=
  env.tyArgs.isEmpty && env.constArgs.isEmpty && env.traitArgs.isEmpty &&
  env.selfTraitRef?.isNone && env.traitArgParents.isEmpty

theorem isEmptyMonoEnv_eq_true {env : MonoEnv} (h : isEmptyMonoEnv env = true) :
    env = emptyMonoEnv := by
  rcases env with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
    simp [isEmptyMonoEnv, emptyMonoEnv] at h ⊢

def strictListEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && strictListEq eq xs ys
  | _, _ => false

theorem strictListEq_eq {α : Type} {eq : α → α → Bool}
    (heq : ∀ a b, eq a b = true → a = b) :
    ∀ {xs ys : List α}, strictListEq eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [strictListEq, Bool.and_eq_true] at h
    rw [heq x y h.1, strictListEq_eq heq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

def strictResolvedTyEq (a b : ResolvedTy) : Bool :=
  a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
  a.nicheTree == b.nicheTree && a.isCycleStub == b.isCycleStub && a.poTree == b.poTree &&
  a.dynAssocs.isEmpty && b.dynAssocs.isEmpty &&
  a.dynAssocDestructs.isEmpty && b.dynAssocDestructs.isEmpty &&
  a.dynAssocArgKeys.isEmpty && b.dynAssocArgKeys.isEmpty &&
  a.dynAssocValKeys.isEmpty && b.dynAssocValKeys.isEmpty &&
  a.nominalKey == b.nominalKey &&
  a.rawUnpin? == b.rawUnpin? && a.rawUnsafeUnpin? == b.rawUnsafeUnpin?

theorem strictResolvedTyEq_eq (a b : ResolvedTy) (h : strictResolvedTyEq a b = true) :
    a = b := by
  rcases a with ⟨ty₁, pt₁, po₁, nt₁, cs₁, pot₁, da₁, dad₁, dak₁, dav₁, nk₁, ru₁, ruu₁⟩
  rcases b with ⟨ty₂, pt₂, po₂, nt₂, cs₂, pot₂, da₂, dad₂, dak₂, dav₂, nk₂, ru₂, ruu₂⟩
  unfold strictResolvedTyEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hpt⟩, hpo⟩, hnt⟩, hcs⟩, hpot⟩, hda₁⟩, hda₂⟩, hdad₁⟩, hdad₂⟩,
    hdak₁⟩, hdak₂⟩, hdav₁⟩, hdav₂⟩, hnk⟩, hru⟩, hruu⟩
  subst hty hpt hpo hnt hcs hpot hda₁ hda₂ hdad₁ hdad₂ hdak₁ hdak₂ hdav₁ hdav₂ hnk hru hruu
  rfl

def strictTraitRefEq (a b : ResolvedTraitRef) : Bool :=
  match a, b with
  | .NoopDestruct, .NoopDestruct => true
  | .UnknownDestruct, .UnknownDestruct => true
  | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
    id1 == id2 && ts1.isEmpty && cs1.isEmpty && trs1.isEmpty &&
    ts2.isEmpty && cs2.isEmpty && trs2.isEmpty
  | _, _ => false

theorem strictTraitRefEq_eq (a b : ResolvedTraitRef) (h : strictTraitRefEq a b = true) :
    a = b := by
  cases a <;> cases b <;> try (cases h; done)
  · simp only [strictTraitRefEq, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hid, hts1⟩, hcs1⟩, htrs1⟩, hts2⟩, hcs2⟩, htrs2⟩
    rw [hid, hts1, hcs1, htrs1, hts2, hcs2, htrs2]
  · rfl
  · rfl

def strictMonoEnvEq (a b : MonoEnv) : Bool :=
  strictListEq strictResolvedTyEq a.tyArgs b.tyArgs &&
  a.constArgs == b.constArgs &&
  strictListEq strictTraitRefEq a.traitArgs b.traitArgs &&
  a.selfTraitRef?.isNone && b.selfTraitRef?.isNone &&
  a.traitArgParents.isEmpty && b.traitArgParents.isEmpty

theorem strictMonoEnvEq_eq {a b : MonoEnv} (h : strictMonoEnvEq a b = true) :
    a = b := by
  rcases a with ⟨tys₁, cs₁, trs₁, self₁, par₁⟩
  rcases b with ⟨tys₂, cs₂, trs₂, self₂, par₂⟩
  unfold strictMonoEnvEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨htys, hcs⟩, htrs⟩, hself₁⟩, hself₂⟩, hpar₁⟩, hpar₂⟩
  rw [strictListEq_eq strictResolvedTyEq_eq htys, hcs,
      strictListEq_eq strictTraitRefEq_eq htrs, hself₁, hself₂, hpar₁, hpar₂]

theorem oracleNoCycleStubs_of_all {bundle : PolyBundle}
    (hall : bundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true) :
    OracleNoCycleStubs bundle := by
  intro e he
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem sc_except_ite_throw_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : (if c = true then match (throw msg : Except String Unit) with
            | .error err => .error err
            | .ok _ => k
          else k) = .ok x) : k = .ok x := by
  cases c
  · simpa using h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem sc_except_missing_oracle_after_if_ne_ok {α : Type}
    {u1 : Except String PUnit} {fuel : Nat}
    {branch₁ tail₂ : Except String α} {r : α}
    (h : (Except.bind u1 fun _ =>
            if fuel ≥ 61 then branch₁ else tail₂) = .ok r)
    (hb₁ : branch₁ = .ok r → False)
    (ht₂ : tail₂ = .ok r → False) : False := by
  cases u1 with
  | error _ => cases h
  | ok _ =>
    dsimp only [Except.bind] at h
    by_cases hf : fuel ≥ 61 <;> simp only [hf, ↓reduceIte] at h
    · exact hb₁ h
    · exact ht₂ h

private theorem sc_except_missing_oracle_ne_ok {α : Type}
    {c : Bool} {m0 : String}
    {u1 : Except String PUnit} {fuel : Nat}
    {branch₁ tail₂ : Except String α} {r : α}
    (h : (if c = true then
            Except.bind (throw m0 : Except String Unit) fun _ =>
              Except.bind u1 fun _ =>
                if fuel ≥ 61 then branch₁ else tail₂
          else
            Except.bind u1 fun _ =>
              if fuel ≥ 61 then branch₁ else tail₂) = .ok r)
    (hb₁ : branch₁ = .ok r → False)
    (ht₂ : tail₂ = .ok r → False) : False := by
  cases c
  · exact sc_except_missing_oracle_after_if_ne_ok h hb₁ ht₂
  · cases h

private theorem sc_forIn_list_except_ok_yield {ε α β : Type} (xs : List α) (init : β) (f : α → β → β) :
    (forIn xs init (fun x acc => Except.ok (ForInStep.yield (f x acc))) : Except ε β) =
    .ok (xs.foldl (fun acc x => f x acc) init) := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil, Pure.pure, Except.pure, List.foldl_nil]
  | cons x xs ih =>
    simp only [List.forIn_cons, bind, Except.bind, List.foldl_cons]
    exact ih (f x init)

private theorem if_throw_eq_ok {c : Bool} {ε α : Type} {e : ε} {rest : Except ε α} {r : α}
    (h : (if c then Except.error e else rest) = .ok r) : rest = .ok r := by
  cases c with
  | true => cases h
  | false => exact h

private theorem ite_eq_ok {P : Prop} [Decidable P] {ε α : Type} {a b : Except ε α} {r : α}
    (h : (if P then a else b) = .ok r) : a = .ok r ∨ b = .ok r := by
  cases ‹Decidable P› with
  | isFalse hp => simp only [hp, ite_false] at h; exact Or.inr h
  | isTrue hp => simp only [hp, ite_true] at h; exact Or.inl h

private theorem except_isOk_eq_ok_unit {x : Except String Unit} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | error _ => cases h
  | ok u => cases u; rfl

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (match x with | Except.error e => Except.error e | Except.ok a => f a) = Except.ok b) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem scalarResolved_eq_ok (T : Type) [Target T] (ty : MiniRust.Ty) (inh : Bool) {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy) = .ok r) :
    ∃ layout, ty.layout? T = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr; exact ⟨lay, rfl, hr.symm⟩

def checkBundlePolyTysWfBool (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Bool :=
  let tys := bundle.polyTypes.toList
  TargetBasicWf T &&
  tys.all (fun p =>
    match p with
    | .Int i => Target.validSize T i.size
    | .DynTrait tid .. => prog.traits.containsKey ⟨mkName tid⟩
    | .VTablePtr tid => prog.traits.containsKey ⟨mkName tid⟩
    | .Pattern base patOpt =>
      match patOpt with
      | none => true
      | some pat =>
        match tys[base]? with
        | none => false
        | some bdef =>
          match bdef with
          | .Int it => (checkPatternCompat (.Int it) pat).isOk
          | .RawPtr _ => pat == .PatternedPtrNonNull
          | _ => false
    | _ => true) &&
  bundle.adts.toList.all (fun a =>
    match a.ptrMetadata with
    | some pm =>
      match pm with
      | .VTable tid => prog.traits.containsKey ⟨mkName tid⟩
      | _ => true
    | none => true)

private theorem resolvePoly?_int_ty_eq {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {base : PolyTyId} {it : IntType} {allowPo : Bool} {fuel : Nat}
    {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.Int it))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel needSelfTrees needNicheTree = .ok r) :
    r.ty = .Int it := by
  cases fuel with
  | zero => unfold MiniRust.Poly.resolvePoly? at hr; cases hr
  | succ f' =>
    unfold MiniRust.Poly.resolvePoly? at hr
    rw [hget] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨v, hsr, hv⟩ := except_bind_ok hr
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Int it) true hsr
    injection hv with hv'; rw [← hv']

private theorem resolvePoly?_rawPtr_ty_exists {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {base inner : PolyTyId} {allowPo : Bool} {fuel : Nat}
    {needSelfTrees needNicheTree : Bool} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.RawPtr inner))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel needSelfTrees needNicheTree = .ok r) :
    ∃ mk, r.ty = .Ptr (.Raw mk) := by
  cases fuel with
  | zero => unfold MiniRust.Poly.resolvePoly? at hr; cases hr
  | succ f' =>
    unfold MiniRust.Poly.resolvePoly? at hr
    rw [hget] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨mk, _, hr'⟩ := except_bind_ok hr
    obtain ⟨v, hsr, hv⟩ := except_bind_ok hr'
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Raw mk)) true hsr
    injection hv with hv'; rw [← hv']; exact ⟨mk, rfl⟩

private theorem getPolyTy?_of_toList_some {b : PolyBundle} {id : PolyTyId} {d : PolyTyDef}
    (h : b.polyTypes.toList[id]? = some d) : getPolyTy? b id = .ok d := by
  have ha : b.polyTypes[id]? = some d := Array.getElem?_toList.symm.trans h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp ha
  simp [getPolyTy?, hlt, hget, Pure.pure, Except.pure]

theorem checkBundlePolyTysWfBool_sound {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (h : checkBundlePolyTysWfBool T prog bundle = true) :
    BundlePolyTysWf T prog bundle := by
  unfold checkBundlePolyTysWfBool at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨htgt, hpoly⟩, hadts⟩
  refine ⟨htgt, ?_, ?_, ?_, ?_, ?_⟩
  · intro it hit; exact hpoly (.Int it) hit
  · intro tid assocs isF isU assocT hmem; exact hpoly (.DynTrait tid assocs isF isU assocT) hmem
  · intro tid hmem; exact hpoly (.VTablePtr tid) hmem
  · intro adt tid hmem hpm; have ha := hadts adt hmem; rw [hpm] at ha; exact ha
  · intro base pat hmem env allowPo fuel needSelfTrees r _ hr _
    have hp := hpoly (.Pattern base (some pat)) hmem
    simp only at hp
    cases hgb : bundle.polyTypes.toList[base]? with
    | none => rw [hgb] at hp; cases hp
    | some bdef =>
      have hgb' := getPolyTy?_of_toList_some hgb
      rw [hgb] at hp
      cases bdef with
      | Int it => rw [resolvePoly?_int_ty_eq hgb' hr]; exact except_isOk_eq_ok_unit hp
      | RawPtr inner =>
        simp only [beq_iff_eq] at hp; subst hp
        obtain ⟨mk, hmk⟩ := resolvePoly?_rawPtr_ty_exists hgb' hr
        rw [hmk]; rfl
      | _ => cases hp

end BundleAndEnvCheckers

/-! ## Section 3: Generalized Computable `OracleDeclExactNonLegacy` Checker -/

section OracleExactChecker

def checkResolvedTyWfSimple (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Bool :=
  MiniRust.Poly.checkTyWfFuel T prog r.ty 128 &&
  (r.ty.layout? T == some r.pointee.layout) &&
  MiniRust.Poly.checkPointeeInfoWfFuel T prog r.pointee 128 &&
  r.dynAssocs.isEmpty

private theorem checkResolvedTyWfSimple_sound {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : checkResolvedTyWfSimple T prog r = true) :
    ResolvedTyWf T prog r := by
  unfold checkResolvedTyWfSimple at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨MiniRust.Poly.checkTyWfFuel_sound T prog r.ty 128 h1, h2,
    MiniRust.Poly.checkPointeeInfoWfFuel_sound T prog r.pointee 128 h3, ?_⟩
  rw [h4]; trivial

def checkResolvedTraitRefWfFuel (T : Type) [Target T] (prog : Program) :
    Nat → ResolvedTraitRef → Bool
  | 0, _ => false
  | _ + 1, .NoopDestruct
  | _ + 1, .UnknownDestruct
  | _ + 1, .UnsupportedDynAssocBound _ => true
  | _ + 1, .Builtin _ assocs _ =>
    assocs.all fun p => checkResolvedTyWfSimple T prog p.2
  | fuel + 1, .Impl _ tys _ trs =>
    tys.all (checkResolvedTyWfSimple T prog) &&
    trs.all (checkResolvedTraitRefWfFuel T prog fuel)
  | _ + 1, .Dyn _ tys _ dynAssocs _ _ _ _ _ =>
    tys.all (checkResolvedTyWfSimple T prog) &&
    dynAssocs.all fun p =>
      match p.2.2.2 with
      | none => true
      | some r => checkResolvedTyWfSimple T prog r

private theorem checkResolvedTraitRefWfFuel_sound {T : Type} [Target T] {prog : Program} :
    ∀ (fuel : Nat) (tr : ResolvedTraitRef),
      checkResolvedTraitRefWfFuel T prog fuel tr = true →
      ResolvedTraitRefWf T prog tr
  | 0, _, h => by cases h
  | _ + 1, .NoopDestruct, _ => by unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
  | _ + 1, .UnknownDestruct, _ => by unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
  | _ + 1, .UnsupportedDynAssocBound _, _ => by unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
  | _ + 1, .Builtin _ assocs _, h => by
    simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
    unfold ResolvedTraitRefWf ResolvedTraitRefAll
    exact fun p hp => checkResolvedTyWfSimple_sound (h p hp)
  | fuel + 1, .Impl _ tys _ trs, h => by
    simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact ⟨fun r hr => checkResolvedTyWfSimple_sound (h.1 r hr),
      fun sub hsub => checkResolvedTraitRefWfFuel_sound fuel sub (h.2 sub hsub)⟩
  | _ + 1, .Dyn _ tys _ dynAssocs _ _ _ _ _, h => by
    simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    refine ⟨fun r hr => checkResolvedTyWfSimple_sound (h.1 r hr), fun p hp r hr => ?_⟩
    have hd := h.2 p hp; rw [hr] at hd; exact checkResolvedTyWfSimple_sound hd

def isScalarPolyTyDef : PolyTyDef → Bool
  | .Bool | .Char | .Int _ | .RawByte | .Never | .FnDef | .FnPtr => true
  | _ => false

def isAliasAdtKind : PolyAdtKind → Bool
  | .Alias _ => true
  | _ => false

def isRawScalarPolyTy (bundle : PolyBundle) (q : PolyTyId) : Bool :=
  match getPolyTy? bundle q with
  | .error _ => false
  | .ok qdef => isScalarPolyTyDef qdef

def isPatternBaseClosed (bundle : PolyBundle) (p : PolyTyId) : Bool :=
  match getPolyTy? bundle p with
  | .error _ => false
  | .ok pb =>
    if isScalarPolyTyDef pb then true
    else match pb with
      | .RawPtr q => isRawScalarPolyTy bundle q
      | _ => false

def checkSubAdtEntriesUnique (bundle : PolyBundle) (subDecl : Nat) (subMonoTys : List MiniRust.Ty) : Bool :=
  match bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) with
  | [] => true
  | e0 :: rest => rest.all fun e => e.monoTy == e0.monoTy && e.pointeeInfo == e0.pointeeInfo

/-- Closed scalar / 0-arg ADT / 1-arg scalar-parameterized ADT (`Align4<u32>`, `Align8<usize>`, etc.)
    whose `resolvePoly?` `(ty, pointee)` output is completely independent of `env`! -/
def polyTySimpleClosed (bundle : PolyBundle) (_fuel : Nat) (id : PolyTyId) : Bool :=
  match getPolyTy? bundle id with
  | .error _ => false
  | .ok pdef =>
    if isScalarPolyTyDef pdef then true
    else match pdef with
      | .VTablePtr _ => true
      | .RawPtr q => isRawScalarPolyTy bundle q
      | .Pattern p _ => isPatternBaseClosed bundle p
      | .Adt declId ts cs trs =>
        cs.isEmpty &&
        match findAdt? bundle declId with
        | .ok adt =>
          !isAliasAdtKind adt.kind &&
          if ts.isEmpty && trs.isEmpty then true
          else
            ts.all (fun t => match getPolyTy? bundle t with | .ok d => isScalarPolyTyDef d | .error _ => false) &&
            trs.all (fun trId =>
              match getTraitRefDef? bundle trId with
              | .ok (.BuiltinOrAuto _ _ [] [] _ _) => true
              | .ok (.TraitImpl _ _ [] [] []) => true
              | _ => false) &&
            match ts.mapM (fun t =>
                (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv t true 4 false false).toOption.map (·.ty)) with
            | some subMonoTys => checkSubAdtEntriesUnique bundle declId subMonoTys
            | none => false
        | .error _ => false
      | _ => false

/-- Fueled sub-ADT argument resolver supporting `TypeVar 0 idx`, closed ground types
    (`polyTySimpleClosed`), 0-arg `TraitType` projections (`<T as AtomicPrimitive>::Storage`),
    and nested concrete/generic ADTs (`NonNull<ArcInner<T>>`). -/
def resolveSubAdtArgMonoTy? : Nat → PolyBundle → OracleEntry → PolyTyId → Option MiniRust.Ty
  | 0, _, _, _ => none
  | fuel + 1, bundle, entry, t =>
    if polyTySimpleClosed bundle 4 t then
      (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv t true 8 false false).toOption.map (·.ty)
    else
      match getPolyTy? bundle t with
      | .ok (.TypeVar d idx) =>
        if d == 0 then entry.typeArgs[idx]? else none
      | .ok (.TraitType trId assocId ts cs trs) =>
        if ts.isEmpty && cs.isEmpty && trs.isEmpty then
          match getTraitRefDef? bundle trId with
          | .ok trDef =>
            match trDef with
            | .Clause d cid _ =>
              if d == 0 then
                match entry.resolvedTraitArgs[cid]? with
                | some rtr =>
                  match rtr with
                  | .Impl implId itys iconsts itrs =>
                    if itys.isEmpty && iconsts.isEmpty && itrs.isEmpty then
                      match findTraitImpl? bundle implId with
                      | .ok timpl =>
                        match timpl.types.find? (·.1 == assocId) with
                        | some (_, assocPty) =>
                          if polyTySimpleClosed bundle 4 assocPty then
                            (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv assocPty true 8 false false).toOption.map (·.ty)
                          else none
                        | none => none
                      | .error _ => none
                    else none
                  | _ => none
                | none => none
              else none
            | _ => none
          | .error _ => none
        else none
      | .ok (.Adt subDecl subTys [] _) =>
        match findAdt? bundle subDecl with
        | .ok subAdt =>
          if !isAliasAdtKind subAdt.kind then
            match subTys.mapM (resolveSubAdtArgMonoTy? fuel bundle entry) with
            | some subMonoTys =>
              if checkSubAdtEntriesUnique bundle subDecl subMonoTys then
                match bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) with
                | e0 :: _ => some e0.monoTy
                | [] => none
              else none
            | none => none
          else none
        | .error _ => none
      | _ => none

/-- Generalized computable field-coherence check for `OracleDeclExactNonLegacy` supporting
    `.TypeVar`, `.RawPtr`, `.Pattern`, `.Ref` (`SpinMutexGuard`), `.TraitType` (`Atomic`),
    and nested `.Adt` (`Arc`, `Vec`, `Node`, `Option`, `Tuple`). -/
def checkOracleFieldCoherent (bundle : PolyBundle) (entry : OracleEntry) : Nat → PolyTyId → Bool
  | 0 => fun _ => false
  | fuel + 1 => fun fid =>
    if polyTySimpleClosed bundle 4 fid then true
    else match getPolyTy? bundle fid with
      | .error _ => false
      | .ok pdef =>
        match pdef with
        | .TypeVar d idx => d == 0 && decide (idx < entry.typeArgs.length)
        | .RawPtr inner =>
          match getPolyTy? bundle inner with
          | .error _ => false
          | .ok idef =>
            match idef with
            | .TypeVar d idx => d == 0 && decide (idx < entry.typeArgs.length)
            | _ => false
        | .Pattern base _ => checkOracleFieldCoherent bundle entry fuel base
        | .Ref _ inner => checkOracleFieldCoherent bundle entry fuel inner
        | .TraitType trId assocId ts cs trs =>
          ts.isEmpty && cs.isEmpty && trs.isEmpty &&
          match getTraitRefDef? bundle trId with
          | .error _ => false
          | .ok trDef =>
            match trDef with
            | .Clause d cid _ =>
              d == 0 &&
              match entry.resolvedTraitArgs[cid]? with
              | none => false
              | some rtr =>
                match rtr with
                | .Impl implId itys iconsts itrs =>
                  itys.isEmpty && iconsts.isEmpty && itrs.isEmpty &&
                  match findTraitImpl? bundle implId with
                  | .error _ => false
                  | .ok timpl =>
                    match timpl.types.find? (·.1 == assocId) with
                    | some (_, assocPty) => polyTySimpleClosed bundle 4 assocPty
                    | none => false
                | _ => false
            | _ => false
        | .Adt subDecl subTys cs _ =>
          cs.isEmpty &&
          match findAdt? bundle subDecl with
          | .ok subAdt =>
            !isAliasAdtKind subAdt.kind &&
            match subTys.mapM (resolveSubAdtArgMonoTy? 4 bundle entry) with
            | some subMonoTys => checkSubAdtEntriesUnique bundle subDecl subMonoTys
            | none => false
          | .error _ => false
        | _ => false

def checkAllPolyAdtClausesBool (bundle : PolyBundle) : Bool :=
  bundle.polyTypes.toList.all fun p =>
    match p with
    | .Adt d _ _ trs =>
      match findAdt? bundle d with
      | .ok adt => trs.length == adt.numTraitClauses
      | .error _ => true
    | _ => true

def checkOracleEntriesExactBool (prog : Program) (bundle : PolyBundle) : Bool :=
  bundle.oracle.entries.all fun entry =>
    match findAdt? bundle entry.declId with
    | .error _ => false
    | .ok adt =>
      entry.typeArgPointees.length == entry.typeArgs.length &&
      entry.typeArgPointeeOnly.length == entry.typeArgs.length &&
      entry.resolvedTraitArgs.length == adt.numTraitClauses &&
      checkOracleEntryParentsCoherent X86_64 bundle adt entry &&
      entry.resolvedTraitArgs.all (checkResolvedTraitRefWfFuel X86_64 prog 16) &&
      entry.typeArgDynAssocs.all List.isEmpty &&
      (match adt.kind with
       | .Struct fs | .Union fs => fs.all (checkOracleFieldCoherent bundle entry 8)
       | .Enum vs => vs.all fun (_, _, fs) => fs.all (checkOracleFieldCoherent bundle entry 8)
       | .Opaque | .Alias _ => true)

private theorem lookup?_mem_decl_typeArgs {oracle : LayoutOracle} {declId : Nat}
    {mTys : List MiniRust.Ty} {mConsts : List Int} {mPts : List PointeeInfo}
    {rTraits : List ResolvedTraitRef} {mPo : List Bool} {mNt : List ReprCNicheTree}
    {mDa : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {mDak : List (List (Option DynTraitArgKey))} {mDav : List (List NominalTyKey)}
    {mNom : List NominalTyKey} {mRaw : List (Option (Bool × Bool))} {e : OracleEntry}
    (hl : oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw = some e) :
    e ∈ oracle.entries ∧ e.declId = declId ∧ e.typeArgs = mTys := by
  unfold LayoutOracle.lookup? at hl
  cases hf : oracle.entries.find? (fun x => x.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw) with
  | some x =>
    rw [hf] at hl; injection hl with hx; subst hx
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    unfold OracleEntry.matchesKey at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hmem, hp.1.1.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.1.1.2⟩
  | none =>
    rw [hf] at hl; dsimp only at hl
    cases hflt : oracle.entries.filter (fun x => x.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw) with
    | nil => rw [hflt] at hl; cases hl
    | cons x xs =>
      rw [hflt] at hl; dsimp only at hl
      have hxe : x = e := by
        cases hxp : x.pointeeInfo <;> rw [hxp] at hl <;> dsimp only at hl <;>
          (split at hl; { injection hl }; { cases hl })
      subst hxe
      have hx : x ∈ oracle.entries.filter (fun y => y.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDak mDav mNom mRaw) := by
        rw [hflt]; exact List.mem_cons_self ..
      rw [List.mem_filter] at hx
      have hpair : x.declId = declId ∧ x.typeArgs = mTys := by
        unfold OracleEntry.matchesKeyDestructCompat at hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        exact hx.2.1.1.1.1.1.1.1.1.1.1
      exact ⟨hx.1, hpair.1, hpair.2⟩

private theorem checkSubAdtEntriesUnique_agree {bundle : PolyBundle} {subDecl : Nat}
    {subMonoTys : List MiniRust.Ty} {e₁ e₂ : OracleEntry}
    (hu : checkSubAdtEntriesUnique bundle subDecl subMonoTys = true)
    (hm₁ : e₁ ∈ bundle.oracle.entries ∧ e₁.declId = subDecl ∧ e₁.typeArgs = subMonoTys)
    (hm₂ : e₂ ∈ bundle.oracle.entries ∧ e₂.declId = subDecl ∧ e₂.typeArgs = subMonoTys) :
    e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo := by
  unfold checkSubAdtEntriesUnique at hu
  have hf₁ : e₁ ∈ bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) := by
    rw [List.mem_filter]; exact ⟨hm₁.1, by simp [hm₁.2.1, hm₁.2.2]⟩
  have hf₂ : e₂ ∈ bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) := by
    rw [List.mem_filter]; exact ⟨hm₂.1, by simp [hm₂.2.1, hm₂.2.2]⟩
  cases hflt : bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) with
  | nil => rw [hflt] at hf₁; cases hf₁
  | cons e0 rest =>
    rw [hflt] at hu hf₁ hf₂; dsimp only at hu
    rw [List.all_eq_true] at hu
    have h1 : e₁.monoTy = e0.monoTy ∧ e₁.pointeeInfo = e0.pointeeInfo := by
      rcases List.mem_cons.mp hf₁ with rfl | hmem
      · exact ⟨rfl, rfl⟩
      · have h := hu e₁ hmem; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
    have h2 : e₂.monoTy = e0.monoTy ∧ e₂.pointeeInfo = e0.pointeeInfo := by
      rcases List.mem_cons.mp hf₂ with rfl | hmem
      · exact ⟨rfl, rfl⟩
      · have h := hu e₂ hmem; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

private theorem sc_forIn_yield_append_ok {α β : Type}
    (g : α → Except String β)
    (step : α → List β → Except String (ForInStep (List β)))
    (h_ok : ∀ x s b, g x = .ok b → step x s = .ok (.yield (s ++ [b])))
    (h_err : ∀ x s e v, g x = .error e → step x s ≠ .ok v) :
    ∀ (xs : List α) (acc rs : List β),
      forIn xs acc step = .ok rs →
      ∃ ys, xs.mapM g = .ok ys ∧ rs = acc ++ ys := by
  intro xs
  induction xs with
  | nil =>
    intro acc rs h
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], rfl, by rw [← h, List.append_nil]⟩
  | cons x xs ih =>
    intro acc rs h
    simp only [List.forIn_cons] at h
    cases hgx : g x with
    | error e =>
      cases hst : step x acc with
      | error _ => rw [hst] at h; cases h
      | ok v => exact False.elim (h_err x acc e v hgx hst)
    | ok b =>
      rw [h_ok x acc b hgx] at h
      dsimp only [bind, Except.bind] at h
      obtain ⟨ys, hmap, hrs⟩ := ih (acc ++ [b]) rs h
      refine ⟨b :: ys, ?_, by rw [hrs, List.append_assoc]; rfl⟩
      simp only [List.mapM_cons, hgx, hmap, bind, Except.bind, Pure.pure, Except.pure]

private theorem isScalarPolyTyDef_cases {pdef : PolyTyDef} (h : isScalarPolyTyDef pdef = true) :
    pdef = .Bool ∨ pdef = .Char ∨ (∃ it, pdef = .Int it) ∨ pdef = .RawByte ∨
      pdef = .Never ∨ pdef = .FnDef ∨ pdef = .FnPtr := by
  cases pdef <;> simp [isScalarPolyTyDef] at h ⊢

private theorem resolvePoly?_scalar_ty_pointee_eq {bundle : PolyBundle}
    {env₁ env₂ : MonoEnv} {id : PolyTyId} {pdef : PolyTyDef} {allowPo₁ allowPo₂ : Bool}
    {f₁ f₂ : Nat} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok pdef)
    (hp : pdef = .Bool ∨ pdef = .Char ∨ (∃ it, pdef = .Int it) ∨ pdef = .RawByte ∨
      pdef = .Never ∨ pdef = .FnDef ∨ pdef = .FnPtr ∨ (∃ tid, pdef = .VTablePtr tid))
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ id allowPo₁ (f₁ + 1) nst₁ nnt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ id allowPo₂ (f₂ + 1) nst₂ nnt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
  rw [hget] at hr₁ hr₂
  rcases hp with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl | ⟨tid, rfl⟩
  all_goals
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
    have heq := hr₁.symm.trans hr₂
    injection heq with h; rw [h]; exact ⟨rfl, rfl⟩

private theorem resolvePoly?_rawPtr_scalar_ty_pointee_eq {bundle : PolyBundle}
    {env₁ env₂ : MonoEnv} {id q : PolyTyId} {qdef : PolyTyDef} {allowPo₁ allowPo₂ : Bool}
    {f₁ f₂ : Nat} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy}
    (hget : getPolyTy? bundle id = .ok (.RawPtr q))
    (hq : getPolyTy? bundle q = .ok qdef)
    (hp : qdef = .Bool ∨ qdef = .Char ∨ (∃ it, qdef = .Int it) ∨ qdef = .RawByte ∨
      qdef = .Never ∨ qdef = .FnDef ∨ qdef = .FnPtr)
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ id allowPo₁ (f₁ + 2) nst₁ nnt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ id allowPo₂ (f₂ + 2) nst₂ nnt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
  rw [hget] at hr₁ hr₂
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
  have hmk_eq : MiniRust.Poly.resolveMetaKind? X86_64 bundle env₁ q (f₁ + 1) =
      MiniRust.Poly.resolveMetaKind? X86_64 bundle env₂ q (f₂ + 1) := by
    unfold MiniRust.Poly.resolveMetaKind?
    rw [hq]
    rcases hp with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
  rw [← hmk_eq] at hr₂
  cases hm : MiniRust.Poly.resolveMetaKind? X86_64 bundle env₁ q (f₁ + 1) with
  | error _ => rw [hm] at hr₁; cases hr₁
  | ok mk =>
    rw [hm] at hr₁ hr₂; dsimp only at hr₁ hr₂
    obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
    obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
    obtain ⟨lay₁, hlay₁, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw mk)) true hsr₁
    obtain ⟨lay₂, hlay₂, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw mk)) true hsr₂
    have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
    subst hlay_eq
    injection hv₁ with hv₁'; injection hv₂ with hv₂'
    rw [← hv₁', ← hv₂']; exact ⟨rfl, rfl⟩

private theorem resolvePoly?_adt_lookup_ty_pt {bundle : PolyBundle} {env : MonoEnv}
    {id subDecl : Nat} {subTys : List PolyTyId} {subTrs : List TraitRefId}
    {subAdt : PolyAdtDecl} {allowPo nst nnt : Bool} {f : Nat} {r : ResolvedTy}
    {ys : List ResolvedTy}
    (hg : getPolyTy? bundle id = .ok (.Adt subDecl subTys [] subTrs))
    (hsa : findAdt? bundle subDecl = .ok subAdt)
    (hna : !isAliasAdtKind subAdt.kind = true)
    (hys : (subTys.zipIdx 0).mapM (fun (t, idx) =>
        MiniRust.Poly.resolvePoly? X86_64 bundle env t
          (allowPo || !adtUsesTypeVarByValue bundle subAdt idx) f
          (nst && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt idx (includeZeroArray := true)) true) = .ok ys)
    (hr : MiniRust.Poly.resolvePoly? X86_64 bundle env id allowPo (f + 1) nst nnt = .ok r) :
    ∃ subE pi,
      (subE ∈ bundle.oracle.entries ∧ subE.declId = subDecl ∧ subE.typeArgs = ys.map (·.ty)) ∧
      subE.pointeeInfo = some pi ∧ r.ty = subE.monoTy ∧ r.pointee = pi := by
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hg] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  rw [hsa] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  obtain ⟨subRs, hfor, hr⟩ := except_bind_ok hr
  obtain ⟨ys', hs', hys'⟩ := sc_forIn_yield_append_ok
    (fun (p : PolyTyId × Nat) =>
      MiniRust.Poly.resolvePoly? X86_64 bundle env p.1
        (allowPo || !adtUsesTypeVarByValue bundle subAdt p.2) f
        (nst && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt p.2 (includeZeroArray := true)) true) _
    (fun x s b hgx => by change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx; rw [hgx])
    (fun x s e v hgx hbad => by
      change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
      rw [hgx] at hbad; dsimp only at hbad
      split at hbad; { split at hbad <;> cases hbad }; { cases hbad })
    subTys.zipIdx [] subRs hfor
  rw [List.nil_append] at hys'
  have hys_eq : ys' = ys := by rw [hys] at hs'; exact Except.ok.inj hs'.symm
  cases hys_eq; cases hys'
  dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr
  obtain ⟨trp, _, hr⟩ := except_bind_ok hr
  cases hsk : subAdt.kind with
  | Alias _ => rw [hsk] at hna; cases hna
  | Struct _ | Union _ | Enum _ | Opaque =>
    rw [hsk] at hr; dsimp only at hr
    have hr := sc_except_ite_throw_ok hr
    cases hlk : bundle.oracle.lookup? subDecl (ys.map (·.ty)) [] (ys.map (·.pointee)) trp.1
        (ys.map (·.isPointeeOnly)) (normNicheTrees (ys.map (·.nicheTree)))
        (normDynAssocs (ys.map (·.dynAssocs))) (normDynAssocArgKeysList (ys.map (·.dynAssocArgKeys)))
        (ys.map (·.dynAssocValKeys)) (ys.map (·.nominalKey)) (normRawMarkers (ys.map ResolvedTy.rawMarkersOpt)) with
    | none =>
      rw [hlk] at hr; dsimp only [bind, Except.bind] at hr
      exact False.elim (sc_except_missing_oracle_ne_ok hr
        (fun hb => by
          first
            | (obtain ⟨_, _, hb⟩ := except_bind_ok hb
               split at hb <;> simp [throw, throwThe, MonadExceptOf.throw] at hb)
            | (simp only [List.forIn_nil, Pure.pure, Except.pure] at hb
               split at hb <;> simp [throw, throwThe, MonadExceptOf.throw] at hb))
        (fun hb => by split at hb <;> simp [throw, throwThe, MonadExceptOf.throw] at hb))
    | some subE =>
      rw [hlk] at hr; dsimp only at hr
      cases hcond : (subE.pointeeOnly && !allowPo) with
      | true =>
        simp only [hcond, ite_true] at hr
        change Except.error _ = Except.ok r at hr; cases hr
      | false =>
        simp only [hcond, Bool.false_eq_true, ite_false] at hr
        cases hpi : subE.pointeeInfo with
        | none =>
          rw [hpi] at hr; dsimp only at hr
          change Except.error _ = Except.ok r at hr; cases hr
        | some pi =>
          rw [hpi] at hr
          simp only [sc_forIn_list_except_ok_yield] at hr
          have hout : r.ty = subE.monoTy ∧ r.pointee = pi := by
            cases hnst : nst <;>
              simp only [hnst, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at hr
            · simp only [Except.ok.injEq] at hr; rw [← hr]; exact ⟨rfl, rfl⟩
            · cases hpo2 : subE.pointeeOnly <;>
                simp only [hpo2, Bool.false_eq_true, ite_true, ite_false] at hr
              · cases hpoCond : ((bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains subDecl) ||
                    (ys.zipIdx).any fun (r, idx) =>
                      adtUsesTypeVarByValue bundle subAdt idx (includeZeroArray := true) &&
                      (r.isPointeeOnly || r.poTree != PointeeOnlyTree.plain)) <;>
                  simp only [hpoCond, Bool.false_eq_true, ite_true, ite_false] at hr
                · simp only [Except.ok.injEq] at hr; rw [← hr]; exact ⟨rfl, rfl⟩
                · split at hr
                  · cases hhd : ys.head? <;> simp only [hhd] at hr <;>
                      (simp only [Except.ok.injEq] at hr; rw [← hr]; exact ⟨rfl, rfl⟩)
                  · simp only [Except.ok.injEq] at hr; rw [← hr]; exact ⟨rfl, rfl⟩
              · simp only [Except.ok.injEq] at hr; rw [← hr]; exact ⟨rfl, rfl⟩
          exact ⟨subE, pi, lookup?_mem_decl_typeArgs hlk, hpi, hout.1, hout.2⟩

private theorem resolvePoly?_simpleClosed_ty_pointee_eq {bundle : PolyBundle}
    {env₁ env₂ : MonoEnv} {id : PolyTyId} {allowPo₁ allowPo₂ : Bool}
    {f₁ f₂ : Nat} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy}
    (hcl : polyTySimpleClosed bundle 4 id = true)
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 bundle env₁ id allowPo₁ (f₁ + 3) nst₁ nnt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 bundle env₂ id allowPo₂ (f₂ + 3) nst₂ nnt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold polyTySimpleClosed at hcl
  cases hg : getPolyTy? bundle id with
  | error _ => rw [hg] at hcl; cases hcl
  | ok pdef =>
    rw [hg] at hcl; dsimp only at hcl
    by_cases hsc : isScalarPolyTyDef pdef = true
    · rcases isScalarPolyTyDef_cases hsc with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inl rfl) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inl rfl)) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inl ⟨it, rfl⟩))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hr₁ hr₂
      · exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hr₁ hr₂
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hcl
      cases pdef with
      | VTablePtr tid =>
        exact resolvePoly?_scalar_ty_pointee_eq hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨tid, rfl⟩))))))) hr₁ hr₂
      | RawPtr q =>
        dsimp only at hcl; unfold isRawScalarPolyTy at hcl
        cases hq : getPolyTy? bundle q with
        | error _ => rw [hq] at hcl; cases hcl
        | ok qdef => rw [hq] at hcl; exact resolvePoly?_rawPtr_scalar_ty_pointee_eq hg hq (isScalarPolyTyDef_cases hcl) hr₁ hr₂
      | Pattern p patOpt =>
        dsimp only at hcl; unfold isPatternBaseClosed at hcl
        have hp_eq : ∀ {rb₁ rb₂ : ResolvedTy},
            MiniRust.Poly.resolvePoly? X86_64 bundle env₁ p allowPo₁ (f₁ + 2) nst₁ nnt₁ = .ok rb₁ →
            MiniRust.Poly.resolvePoly? X86_64 bundle env₂ p allowPo₂ (f₂ + 2) nst₂ nnt₂ = .ok rb₂ →
            rb₁.ty = rb₂.ty ∧ rb₁.pointee = rb₂.pointee := by
          intro rb₁ rb₂ h1 h2
          cases hp : getPolyTy? bundle p with
          | error _ => rw [hp] at hcl; cases hcl
          | ok pb =>
            rw [hp] at hcl; dsimp only at hcl
            by_cases hpb : isScalarPolyTyDef pb = true
            · rcases isScalarPolyTyDef_cases hpb with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inl rfl) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inl rfl)) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inl ⟨it, rfl⟩))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h1 h2
              · exact resolvePoly?_scalar_ty_pointee_eq hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h1 h2
            · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hcl
              cases pb with
              | RawPtr q =>
                dsimp only at hcl; unfold isRawScalarPolyTy at hcl
                cases hq : getPolyTy? bundle q with
                | error _ => rw [hq] at hcl; cases hcl
                | ok qdef => rw [hq] at hcl; exact resolvePoly?_rawPtr_scalar_ty_pointee_eq hp hq (isScalarPolyTyDef_cases hcl) h1 h2
              | _ => cases hcl
        unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
        rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
        obtain ⟨rb₁, hrb₁, hr₁⟩ := except_bind_ok hr₁
        obtain ⟨rb₂, hrb₂, hr₂⟩ := except_bind_ok hr₂
        have hrb := hp_eq hrb₁ hrb₂
        cases patOpt <;> (injection hr₁ with h1; injection hr₂ with h2; rw [← h1, ← h2]; simp [hrb.1, hrb.2])
      | Adt declId ts cs trs =>
        dsimp only at hcl
        cases cs <;> try (cases hcl; done)
        simp only [List.isEmpty_nil, Bool.true_and] at hcl
        cases hadt : findAdt? bundle declId with
        | error _ => rw [hadt] at hcl; cases hcl
        | ok adt =>
          rw [hadt] at hcl; dsimp only at hcl
          simp only [Bool.and_eq_true] at hcl
          rcases hcl with ⟨hna, hrest⟩
          by_cases hemp : (ts.isEmpty && trs.isEmpty) = true
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
            rcases hemp with ⟨rfl, rfl⟩
            unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
            rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
            rw [hadt] at hr₁ hr₂
            dsimp only [List.zipIdx_nil, List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure,
              resolveTraitRefsWithParents?] at hr₁ hr₂
            cases hsk : adt.kind with
            | Alias _ => rw [hsk] at hna; cases hna
            | Struct _ | Union _ | Enum _ | Opaque =>
              rw [hsk] at hr₁ hr₂; dsimp only [List.map] at hr₁ hr₂
              have hr₁ := if_throw_eq_ok hr₁
              have hr₂ := if_throw_eq_ok hr₂
              cases hlk : bundle.oracle.lookup? declId [] [] [] [] [] (normNicheTrees [])
                  (normDynAssocs []) (normDynAssocArgKeysList []) [] [] (normRawMarkers []) with
              | none =>
                rw [hlk] at hr₁; dsimp only at hr₁
                have hr₁ := if_throw_eq_ok hr₁
                rcases ite_eq_ok hr₁ with hr₁ | hr₁
                · first
                  | (obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁; split at hr₁ <;> cases hr₁)
                  | (dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure] at hr₁; split at hr₁ <;> cases hr₁)
                · split at hr₁ <;> cases hr₁
              | some e0 =>
                rw [hlk] at hr₁ hr₂; dsimp only at hr₁ hr₂
                have hr₁ := if_throw_eq_ok hr₁
                have hr₂ := if_throw_eq_ok hr₂
                cases hpi0 : e0.pointeeInfo with
                | none => rw [hpi0] at hr₁; cases hr₁
                | some pi0 =>
                  rw [hpi0] at hr₁ hr₂; dsimp only [List.head?] at hr₁ hr₂
                  have h1 : r₁.ty = e0.monoTy ∧ r₁.pointee = pi0 := by
                    rcases ite_eq_ok hr₁ with hr₁ | hr₁
                    · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                    · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                      · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                      · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                        · rcases ite_eq_ok hr₁ with hr₁ | hr₁
                          · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                          · first
                              | (obtain ⟨_, _, hr₁⟩ := except_bind_ok hr₁; injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                              | (injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                        · injection hr₁ with h; rw [← h]; exact ⟨rfl, rfl⟩
                  have h2 : r₂.ty = e0.monoTy ∧ r₂.pointee = pi0 := by
                    rcases ite_eq_ok hr₂ with hr₂ | hr₂
                    · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                    · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                      · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                      · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                        · rcases ite_eq_ok hr₂ with hr₂ | hr₂
                          · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                          · first
                              | (obtain ⟨_, _, hr₂⟩ := except_bind_ok hr₂; injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                              | (injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩)
                        · injection hr₂ with h; rw [← h]; exact ⟨rfl, rfl⟩
                  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
          · have hemp' : ¬(ts.isEmpty = true ∧ trs.isEmpty = true) := by rwa [← Bool.and_eq_true]
            simp only [hemp', ↓reduceIte, Bool.and_eq_true] at hrest
            rcases hrest with ⟨⟨hts_sc, _⟩, hm_opt⟩
            cases hsubM : ts.mapM (fun t =>
                (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv t true 4 false false).toOption.map (·.ty)) with
            | none => rw [hsubM] at hm_opt; cases hm_opt
            | some subMonoTys =>
              rw [hsubM] at hm_opt
              have hmap_scalar : ∀ (env0 : MonoEnv) (f0 : Nat) (allow0 nst0 : Bool)
                  (xs : List PolyTyId) (off : Nat) (mtys : List MiniRust.Ty),
                  (∀ x ∈ xs, (match getPolyTy? bundle x with | .ok d => isScalarPolyTyDef d | .error _ => false) = true) →
                  xs.mapM (fun t => (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv t true 4 false false).toOption.map (·.ty)) = some mtys →
                  ∀ ys, (xs.zipIdx off).mapM (fun (t, idx) =>
                    MiniRust.Poly.resolvePoly? X86_64 bundle env0 t
                      (allow0 || !adtUsesTypeVarByValue bundle adt idx) (f0 + 1)
                      (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true) = .ok ys →
                    ys.map (·.ty) = mtys := by
                intro env0 f0 allow0 nst0 xs
                induction xs with
                | nil =>
                  intro _ mtys _ hm ys hys
                  simp only [List.mapM_nil, List.zipIdx_nil, Pure.pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hm hys
                  rw [← hm, ← hys]; rfl
                | cons x xs' ih_xs =>
                  intro off mtys hall hm ys hys
                  cases hm0 : (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv x true 4 false false).toOption.map (·.ty) with
                  | none => simp [List.mapM_cons, hm0, bind, Option.bind] at hm
                  | some m0 =>
                    cases hms' : xs'.mapM (fun t => (MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv t true 4 false false).toOption.map (·.ty)) with
                    | none => simp [List.mapM_cons, hm0, hms', bind, Option.bind] at hm
                    | some ms' =>
                      simp only [List.mapM_cons, hm0, hms', bind, Option.bind, Pure.pure, Option.some.injEq] at hm
                      subst hm
                      simp only [List.zipIdx_cons, List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hys
                      obtain ⟨rArg, hrArg, hys⟩ := except_bind_ok hys
                      obtain ⟨rs', hrs', hys_eq⟩ := except_bind_ok hys
                      injection hys_eq with hys_eq'; subst hys_eq'
                      simp only [List.map_cons,
                        ih_xs (off + 1) ms' (fun z hz => hall z (.tail _ hz)) hms' rs' hrs',
                        List.cons.injEq, _root_.and_true]
                      have hx_sc := hall x (.head _)
                      cases hgx : getPolyTy? bundle x with
                      | error _ => rw [hgx] at hx_sc; cases hx_sc
                      | ok xdef =>
                        rw [hgx] at hx_sc
                        cases hrEmp : MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv x true 4 false false with
                        | error _ => rw [hrEmp] at hm0; cases hm0
                        | ok rEmp =>
                          rw [hrEmp] at hm0; injection hm0 with hm0_eq; subst hm0_eq
                          rcases isScalarPolyTyDef_cases hx_sc with rfl | rfl | ⟨it, rfl⟩ | rfl | rfl | rfl | rfl
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inl rfl) hrArg hrEmp).1
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inr (Or.inl rfl)) hrArg hrEmp).1
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inr (Or.inr (Or.inl ⟨it, rfl⟩))) hrArg hrEmp).1
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hrArg hrEmp).1
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hrArg hrEmp).1
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hrArg hrEmp).1
                          · exact (resolvePoly?_scalar_ty_pointee_eq (f₂ := 3) hgx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hrArg hrEmp).1
              have hextract_ys : ∀ (env0 : MonoEnv) (f0 : Nat) (allow0 nst0 nnt0 : Bool) {r0 : ResolvedTy},
                  MiniRust.Poly.resolvePoly? X86_64 bundle env0 id allow0 ((f0 + 1) + 1) nst0 nnt0 = .ok r0 →
                  ∃ ys, (ts.zipIdx 0).mapM (fun (t, idx) =>
                    MiniRust.Poly.resolvePoly? X86_64 bundle env0 t
                      (allow0 || !adtUsesTypeVarByValue bundle adt idx) (f0 + 1)
                      (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)) true) = .ok ys := by
                intro env0 f0 allow0 nst0 nnt0 r0 hr0
                unfold MiniRust.Poly.resolvePoly? at hr0
                rw [hg] at hr0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr0
                rw [hadt] at hr0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr0
                obtain ⟨subRs, hfor, _⟩ := except_bind_ok hr0
                obtain ⟨ys, hmap, _⟩ := sc_forIn_yield_append_ok
                  (fun (p : PolyTyId × Nat) =>
                    MiniRust.Poly.resolvePoly? X86_64 bundle env0 p.1
                      (allow0 || !adtUsesTypeVarByValue bundle adt p.2) (f0 + 1)
                      (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true) _
                  (fun x s b hgx => by change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx; rw [hgx])
                  (fun x s e v hgx hbad => by
                    change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                    rw [hgx] at hbad; dsimp only at hbad
                    split at hbad; { split at hbad <;> cases hbad }; { cases hbad })
                  ts.zipIdx [] subRs hfor
                exact ⟨ys, hmap⟩
              have hf₁ : f₁ + 3 = ((f₁ + 1) + 1) + 1 := by omega
              have hf₂ : f₂ + 3 = ((f₂ + 1) + 1) + 1 := by omega
              rw [hf₁] at hr₁; rw [hf₂] at hr₂
              obtain ⟨ys₁, hys₁⟩ := hextract_ys env₁ (f₁ + 1) allowPo₁ nst₁ nnt₁ hr₁
              obtain ⟨ys₂, hys₂⟩ := hextract_ys env₂ (f₂ + 1) allowPo₂ nst₂ nnt₂ hr₂
              obtain ⟨e₁, pi₁, hm₁, hpi₁, hty₁, hpt₁⟩ := resolvePoly?_adt_lookup_ty_pt hg hadt hna hys₁ hr₁
              obtain ⟨e₂, pi₂, hm₂, hpi₂, hty₂, hpt₂⟩ := resolvePoly?_adt_lookup_ty_pt hg hadt hna hys₂ hr₂
              have hmTys₁ := hmap_scalar env₁ (f₁ + 1) allowPo₁ nst₁ ts 0 subMonoTys (List.all_eq_true.mp hts_sc) hsubM ys₁ hys₁
              have hmTys₂ := hmap_scalar env₂ (f₂ + 1) allowPo₂ nst₂ ts 0 subMonoTys (List.all_eq_true.mp hts_sc) hsubM ys₂ hys₂
              rw [hmTys₁] at hm₁; rw [hmTys₂] at hm₂
              obtain ⟨hmono, hpi_eq⟩ := checkSubAdtEntriesUnique_agree hm_opt hm₁ hm₂
              have hpi_inj : pi₁ = pi₂ := Option.some.inj (hpi₁.symm.trans (hpi_eq.trans hpi₂))
              exact ⟨hty₁.trans (hmono.trans hty₂.symm), hpt₁.trans (hpi_inj.trans hpt₂.symm)⟩
      | _ => cases hcl

private theorem resolvePoly?_typeVar0_ty_pt {bundle : PolyBundle} {env : MonoEnv}
    {id idx : Nat} {allowPo : Bool} {f : Nat} {nst nnt : Bool} {r arg : ResolvedTy}
    (hg : getPolyTy? bundle id = .ok (.TypeVar 0 idx))
    (harg : env.tyArgs[idx]? = some arg)
    (hr : MiniRust.Poly.resolvePoly? X86_64 bundle env id allowPo (f + 1) nst nnt = .ok r) :
    r.ty = arg.ty ∧ r.pointee = arg.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hg] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  have hd0 : ((0 : Nat) != 0) = false := rfl
  rw [hd0] at hr; simp only [Bool.false_eq_true, ↓reduceIte, harg] at hr
  cases hpo : arg.isPointeeOnly <;> cases hap : allowPo <;>
    simp [hpo, hap, Bool.false_eq_true, throw, throwThe, MonadExceptOf.throw] at hr
  all_goals (rw [← hr]; exact ⟨rfl, rfl⟩)

private theorem destructCompatList_getElem? {xs bs : List ResolvedTraitRef} {i : Nat} {a : ResolvedTraitRef}
    (h : ResolvedTraitRef.destructCompatList xs bs = true)
    (ha : xs[i]? = some a) :
    ∃ b, bs[i]? = some b ∧ a.destructCompat b = true := by
  induction xs generalizing bs i with
  | nil => simp at ha
  | cons a0 xs' ih =>
    cases bs with
    | nil => cases h
    | cons b0 bs' =>
      unfold ResolvedTraitRef.destructCompatList at h
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
        exact ⟨b0, rfl, h.1⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at ha ⊢
        exact ih h.2 ha

private theorem resolveSubAdtArgMonoTy?_sound {bundle : PolyBundle} {entry : OracleEntry}
    {rTys : List ResolvedTy} (htys_eq : entry.typeArgs = rTys.map (·.ty)) :
    ∀ (afuel : Nat) (env0 : MonoEnv)
      (_henv_ty : ∀ idx (hi : idx < rTys.length), ∃ arg, env0.tyArgs[idx]? = some arg ∧ arg.ty = (rTys[idx]'hi).ty)
      (_henv_tr : env0.traitArgs = entry.resolvedTraitArgs ∨
        ResolvedTraitRef.destructCompatList entry.resolvedTraitArgs env0.traitArgs = true)
      {k : Nat} {t : PolyTyId} {allow0 nst0 nnt0 : Bool} {m0 : MiniRust.Ty} {rArg : ResolvedTy},
      resolveSubAdtArgMonoTy? afuel bundle entry t = some m0 →
      MiniRust.Poly.resolvePoly? X86_64 bundle env0 t allow0 (k + afuel + 4) nst0 nnt0 = .ok rArg →
      rArg.ty = m0 := by
  intro afuel
  induction afuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hm _; cases hm
  | succ afuel ih =>
    intro env0 henv_ty henv_tr k t allow0 nst0 nnt0 m0 rArg hm hrArg
    unfold resolveSubAdtArgMonoTy? at hm
    by_cases hsc : polyTySimpleClosed bundle 4 t = true
    · simp only [hsc, ↓reduceIte] at hm
      cases hrEmp : MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv t true 8 false false with
      | error _ => rw [hrEmp] at hm; cases hm
      | ok rEmp =>
        rw [hrEmp] at hm; injection hm with hm_eq; subst hm_eq
        have hf : k + (afuel + 1) + 4 = (k + afuel + 2) + 3 := by omega
        rw [hf] at hrArg
        exact (resolvePoly?_simpleClosed_ty_pointee_eq (f₂ := 5) hsc hrArg hrEmp).1
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hm
      cases hgt : getPolyTy? bundle t with
      | error _ => rw [hgt] at hm; cases hm
      | ok pdef =>
        rw [hgt] at hm
        cases pdef with
        | TypeVar d idx =>
          dsimp only at hm
          cases d with
          | succ _ => cases hm
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte] at hm
            have hlt : idx < rTys.length := by
              obtain ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hm
              rwa [htys_eq, List.length_map] at hlt0
            obtain ⟨arg, harg, harg_ty⟩ := henv_ty idx hlt
            have hm0_eq : m0 = (rTys[idx]'hlt).ty := by
              rw [htys_eq, List.getElem?_map, List.getElem?_eq_getElem hlt] at hm
              exact (Option.some.inj hm).symm
            have hf : k + (afuel + 1) + 4 = (k + afuel + 4) + 1 := by omega
            rw [hf] at hrArg
            exact (resolvePoly?_typeVar0_ty_pt hgt harg hrArg).1.trans (harg_ty.trans hm0_eq.symm)
        | TraitType trId assocId extraTys extraConsts extraTrs =>
          dsimp only at hm
          cases extraTys <;> try (cases hm; done)
          cases extraConsts <;> try (cases hm; done)
          cases extraTrs <;> try (cases hm; done)
          simp only [List.isEmpty_nil, Bool.true_and, ↓reduceIte] at hm
          cases hgtr : getTraitRefDef? bundle trId with
          | error _ => rw [hgtr] at hm; cases hm
          | ok trDef =>
            rw [hgtr] at hm; dsimp only at hm
            cases trDef <;> try (cases hm; done)
            next d cid _ =>
              cases d with
              | succ _ => cases hm
              | zero =>
                simp only [beq_self_eq_true, ↓reduceIte] at hm
                cases hcid : entry.resolvedTraitArgs[cid]? with
                | none => rw [hcid] at hm; cases hm
                | some rtr =>
                  rw [hcid] at hm; dsimp only at hm
                  cases rtr <;> try (cases hm; done)
                  next implId itys iconsts itrs =>
                    cases itys <;> try (cases hm; done)
                    cases iconsts <;> try (cases hm; done)
                    cases itrs <;> try (cases hm; done)
                    simp only [List.isEmpty_nil, Bool.true_and, ↓reduceIte] at hm
                    cases hti : findTraitImpl? bundle implId with
                    | error _ => rw [hti] at hm; cases hm
                    | ok timpl =>
                      rw [hti] at hm; dsimp only at hm
                      cases hfa : timpl.types.find? (·.1 == assocId) with
                      | none => rw [hfa] at hm; cases hm
                      | some ap =>
                        rw [hfa] at hm; rcases ap with ⟨_, assocPty⟩; dsimp only at hm
                        by_cases hasc : polyTySimpleClosed bundle 4 assocPty = true
                        · simp only [hasc, ↓reduceIte] at hm
                          cases hrEmp : MiniRust.Poly.resolvePoly? X86_64 bundle emptyMonoEnv assocPty true 8 false false with
                          | error _ => rw [hrEmp] at hm; cases hm
                          | ok rEmp =>
                            rw [hrEmp] at hm; injection hm with hm_eq; subst hm_eq
                            have hbtr_ex : ∃ trs2, env0.traitArgs[cid]? = some (.Impl implId [] [] trs2) ∨
                                (env0.traitArgs[cid]? = some .NoopDestruct ∨
                                 env0.traitArgs[cid]? = some .UnknownDestruct ∨
                                 ∃ tid, env0.traitArgs[cid]? = some (.UnsupportedDynAssocBound tid)) := by
                              rcases henv_tr with heq | hdc
                              · exact ⟨[], Or.inl (heq ▸ hcid)⟩
                              · obtain ⟨btr, hbtr_get, hbtr_dc⟩ := destructCompatList_getElem? hdc hcid
                                cases btr with
                                | NoopDestruct => exact ⟨[], Or.inr (Or.inl hbtr_get)⟩
                                | UnknownDestruct => exact ⟨[], Or.inr (Or.inr (Or.inl hbtr_get))⟩
                                | UnsupportedDynAssocBound tid => exact ⟨[], Or.inr (Or.inr (Or.inr ⟨tid, hbtr_get⟩))⟩
                                | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ =>
                                  unfold ResolvedTraitRef.destructCompat at hbtr_dc; simp [BEq.beq, ResolvedTraitRef.beq] at hbtr_dc
                                | Impl id2 ts2 cs2 trs2 =>
                                  unfold ResolvedTraitRef.destructCompat at hbtr_dc
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hbtr_dc
                                  rcases hbtr_dc with ⟨⟨⟨hid2, hts2⟩, hcs2⟩, _⟩
                                  subst hid2
                                  cases ts2 <;> try (cases hts2; done)
                                  cases cs2 <;> try (cases hcs2; done)
                                  exact ⟨trs2, Or.inl hbtr_get⟩
                            have hf : k + (afuel + 1) + 4 = ((k + afuel + 3) + 1) + 1 := by omega
                            rw [hf] at hrArg
                            unfold MiniRust.Poly.resolvePoly? at hrArg
                            rw [hgt] at hrArg; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrArg
                            unfold MiniRust.Poly.resolveTraitRef? MiniRust.Poly.resolveTraitRefWithParents? at hrArg
                            rw [hgtr] at hrArg; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrArg
                            have hd0 : ((0 : Nat) != 0) = false := rfl
                            rw [hd0] at hrArg; simp only [Bool.false_eq_true, ↓reduceIte] at hrArg
                            rcases hbtr_ex with ⟨trs2, hget_impl | (hget_nd | hget_ud | ⟨tid, hget_unsup⟩)⟩
                            · rw [hget_impl] at hrArg; dsimp only at hrArg
                              rw [hti] at hrArg; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrArg
                              rw [hfa] at hrArg; simp only [List.forIn_nil, Pure.pure, Except.pure] at hrArg
                              have hf3 : k + afuel + 3 + 1 = (k + afuel + 1) + 3 := by omega
                              rw [hf3] at hrArg
                              exact (resolvePoly?_simpleClosed_ty_pointee_eq (f₂ := 5) hasc hrArg hrEmp).1
                            · rw [hget_nd] at hrArg; simp [throw, throwThe, MonadExceptOf.throw] at hrArg
                            · rw [hget_ud] at hrArg; simp [throw, throwThe, MonadExceptOf.throw] at hrArg
                            · rw [hget_unsup] at hrArg; simp [throw, throwThe, MonadExceptOf.throw] at hrArg
                        · simp only [hasc] at hm; cases hm
        | Adt subDecl subTys subConsts subTrs =>
          cases subConsts <;> try (cases hm; done)
          dsimp only at hm
          cases hsa : findAdt? bundle subDecl with
          | error _ => rw [hsa] at hm; cases hm
          | ok subAdt =>
            rw [hsa] at hm; dsimp only at hm
            by_cases hna : (!isAliasAdtKind subAdt.kind) = true
            · simp only [hna, ↓reduceIte] at hm
              cases hsubM : subTys.mapM (resolveSubAdtArgMonoTy? afuel bundle entry) with
              | none => rw [hsubM] at hm; cases hm
              | some subMonoTys =>
                rw [hsubM] at hm; dsimp only at hm
                by_cases huniq : checkSubAdtEntriesUnique bundle subDecl subMonoTys = true
                · simp only [huniq, ↓reduceIte] at hm
                  cases hflt : bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) with
                  | nil => rw [hflt] at hm; cases hm
                  | cons e0 rest =>
                    rw [hflt] at hm; injection hm with hm_eq; subst hm_eq
                    have he0_mem : e0 ∈ bundle.oracle.entries.filter (fun e => e.declId == subDecl && e.typeArgs == subMonoTys) := by
                      rw [hflt]; exact List.mem_cons_self ..
                    rw [List.mem_filter] at he0_mem
                    simp only [Bool.and_eq_true, beq_iff_eq] at he0_mem
                    have hf : k + (afuel + 1) + 4 = (k + afuel + 4) + 1 := by omega
                    rw [hf] at hrArg
                    have hextract : ∃ ys, (subTys.zipIdx 0).mapM (fun (t, idx) =>
                        MiniRust.Poly.resolvePoly? X86_64 bundle env0 t
                          (allow0 || !adtUsesTypeVarByValue bundle subAdt idx) (k + afuel + 4)
                          (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt idx (includeZeroArray := true)) true) = .ok ys := by
                      have hr0 := hrArg
                      unfold MiniRust.Poly.resolvePoly? at hr0
                      rw [hgt] at hr0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr0
                      rw [hsa] at hr0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr0
                      obtain ⟨subRs, hfor, _⟩ := except_bind_ok hr0
                      obtain ⟨ys, hmap, _⟩ := sc_forIn_yield_append_ok
                        (fun (p : PolyTyId × Nat) =>
                          MiniRust.Poly.resolvePoly? X86_64 bundle env0 p.1
                            (allow0 || !adtUsesTypeVarByValue bundle subAdt p.2) (k + afuel + 4)
                            (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt p.2 (includeZeroArray := true)) true) _
                        (fun x s b hgx => by change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx; rw [hgx])
                        (fun x s e v hgx hbad => by
                          change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                          rw [hgx] at hbad; dsimp only at hbad
                          split at hbad; { split at hbad <;> cases hbad }; { cases hbad })
                        subTys.zipIdx [] subRs hfor
                      exact ⟨ys, hmap⟩
                    obtain ⟨ys, hys⟩ := hextract
                    obtain ⟨subE, _, hsubE_mem, _, hty_subE, _⟩ :=
                      resolvePoly?_adt_lookup_ty_pt hgt hsa hna hys hrArg
                    have hys_tys : ∀ (xs : List PolyTyId) (off : Nat) (mtys : List MiniRust.Ty) (rs : List ResolvedTy),
                        xs.mapM (resolveSubAdtArgMonoTy? afuel bundle entry) = some mtys →
                        (xs.zipIdx off).mapM (fun (t, idx) =>
                          MiniRust.Poly.resolvePoly? X86_64 bundle env0 t
                            (allow0 || !adtUsesTypeVarByValue bundle subAdt idx) (k + afuel + 4)
                            (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt idx (includeZeroArray := true)) true) = .ok rs →
                        rs.map (·.ty) = mtys := by
                      intro xs
                      induction xs with
                      | nil =>
                        intro _ mtys rs hm' hrs'
                        simp only [List.mapM_nil, List.zipIdx_nil, Pure.pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hm' hrs'
                        rw [← hm', ← hrs']; rfl
                      | cons x xs' ih_xs =>
                        intro off mtys rs hm' hrs'
                        cases hm1 : resolveSubAdtArgMonoTy? afuel bundle entry x with
                        | none => simp [List.mapM_cons, hm1, bind, Option.bind] at hm'
                        | some m1 =>
                          cases hms' : xs'.mapM (resolveSubAdtArgMonoTy? afuel bundle entry) with
                          | none => simp [List.mapM_cons, hm1, hms', bind, Option.bind] at hm'
                          | some ms' =>
                            simp only [List.mapM_cons, hm1, hms', bind, Option.bind, Pure.pure, Option.some.injEq] at hm'
                            subst hm'
                            simp only [List.zipIdx_cons, List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hrs'
                            obtain ⟨rx, hrx, hrs'⟩ := except_bind_ok hrs'
                            obtain ⟨rs0, hrs0, hrs_eq⟩ := except_bind_ok hrs'
                            injection hrs_eq with hrs_eq'; subst hrs_eq'
                            simp only [List.map_cons, ih_xs (off + 1) ms' rs0 hms' hrs0, List.cons.injEq, _root_.and_true]
                            exact ih env0 henv_ty henv_tr hm1 hrx
                    have hm_ys := hys_tys subTys 0 subMonoTys ys hsubM hys
                    rw [hm_ys] at hsubE_mem
                    exact hty_subE.trans (checkSubAdtEntriesUnique_agree huniq hsubE_mem ⟨he0_mem.1, he0_mem.2.1, he0_mem.2.2⟩).1
                · simp only [huniq] at hm; cases hm
            · simp only [hna] at hm; cases hm
        | _ => cases hm

private theorem checkOracleFieldCoherent_sound {bundle : PolyBundle} {entry : OracleEntry}
    {rTys rTys' : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (htys_eq : entry.typeArgs = rTys.map (·.ty))
    (_hpts_eq : entry.typeArgPointees = rTys.map (·.pointee))
    (hprime_len : rTys'.length = rTys.length)
    (hprime_ty : ∀ i (hi : i < rTys.length), (rTys'[i]'(hprime_len ▸ hi)).ty = (rTys[i]'hi).ty ∧
      (rTys'[i]'(hprime_len ▸ hi)).pointee = (rTys[i]'hi).pointee)
    (htrs_compat : ResolvedTraitRef.destructCompatList entry.resolvedTraitArgs rTraits = true) :
    ∀ (cfuel : Nat) (k : Nat) (fid : PolyTyId) {allowPo : Bool} {nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy},
      checkOracleFieldCoherent bundle entry cfuel fid = true →
      MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }
        fid allowPo (k + cfuel + 8) nst₁ nnt₁ = .ok r₁ →
      MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
        fid allowPo (k + cfuel + 8) nst₂ nnt₂ = .ok r₂ →
      r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  intro cfuel
  induction cfuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hchk _ _; cases hchk
  | succ cfuel ih =>
    intro k fid allowPo nst₁ nnt₁ nst₂ nnt₂ r₁ r₂ hchk hr₁ hr₂
    have hfuel_eq : k + (cfuel + 1) + 8 = (k + cfuel + 8) + 1 := by omega
    rw [hfuel_eq] at hr₁ hr₂
    unfold checkOracleFieldCoherent at hchk
    by_cases hsc : polyTySimpleClosed bundle 4 fid = true
    · have hf3 : (k + cfuel + 8) + 1 = (k + cfuel + 6) + 3 := by omega
      rw [hf3] at hr₁ hr₂
      exact resolvePoly?_simpleClosed_ty_pointee_eq hsc hr₁ hr₂
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hg : getPolyTy? bundle fid with
      | error _ => rw [hg] at hchk; cases hchk
      | ok pdef =>
        rw [hg] at hchk; dsimp only at hchk
        cases pdef with
        | TypeVar d idx =>
          cases d with
          | succ _ => cases hchk
          | zero =>
            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hchk
            have hlt : idx < rTys.length := by rw [htys_eq, List.length_map] at hchk; exact hchk
            have hlt' : idx < rTys'.length := hprime_len ▸ hlt
            obtain ⟨ht1, hp1⟩ := resolvePoly?_typeVar0_ty_pt hg (List.getElem?_eq_getElem hlt') hr₁
            obtain ⟨ht2, hp2⟩ := resolvePoly?_typeVar0_ty_pt hg (List.getElem?_eq_getElem hlt) hr₂
            obtain ⟨hte, hpe⟩ := hprime_ty idx hlt
            exact ⟨ht1.trans (hte.trans ht2.symm), hp1.trans (hpe.trans hp2.symm)⟩
        | RawPtr inner =>
          dsimp only at hchk
          cases hgi : getPolyTy? bundle inner with
          | error _ => rw [hgi] at hchk; cases hchk
          | ok idef =>
            rw [hgi] at hchk; dsimp only at hchk
            cases idef with
            | TypeVar d idx =>
              cases d with
              | succ _ => cases hchk
              | zero =>
                simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hchk
                have hlt : idx < rTys.length := by rw [htys_eq, List.length_map] at hchk; exact hchk
                have hlt' : idx < rTys'.length := hprime_len ▸ hlt
                unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
                rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                unfold MiniRust.Poly.resolveMetaKind? at hr₁ hr₂
                rw [hgi] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                simp only [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt,
                  (hprime_ty idx hlt).2] at hr₁ hr₂
                obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
                obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
                obtain ⟨lay₁, hlay₁, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw (rTys[idx]'hlt).pointee.layout.metaKind)) true hsr₁
                obtain ⟨lay₂, hlay₂, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Raw (rTys[idx]'hlt).pointee.layout.metaKind)) true hsr₂
                have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
                subst hlay_eq
                simp only [Except.ok.injEq] at hv₁ hv₂
                rw [← hv₁, ← hv₂]; exact ⟨rfl, rfl⟩
            | _ => dsimp only at hchk; cases hchk
        | Pattern base patOpt =>
          dsimp only at hchk
          unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
          rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
          cases hb₁ : MiniRust.Poly.resolvePoly? X86_64 bundle _ base allowPo (k + cfuel + 8) nst₁ nnt₁ with
          | error _ => rw [hb₁] at hr₁; cases hr₁
          | ok rb₁ =>
            cases hb₂ : MiniRust.Poly.resolvePoly? X86_64 bundle _ base allowPo (k + cfuel + 8) nst₂ nnt₂ with
            | error _ => rw [hb₂] at hr₂; cases hr₂
            | ok rb₂ =>
              rw [hb₁] at hr₁; rw [hb₂] at hr₂
              have hrb := ih k base hchk hb₁ hb₂
              cases patOpt <;> (
                dsimp only at hr₁ hr₂
                injection hr₁ with h1; injection hr₂ with h2
                rw [← h1, ← h2]; simp [hrb.1, hrb.2])
        | Ref mutbl inner =>
          dsimp only at hchk
          unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
          rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
          obtain ⟨rPt₁, hrPt₁, hr₁⟩ := except_bind_ok hr₁
          obtain ⟨rPt₂, hrPt₂, hr₂⟩ := except_bind_ok hr₂
          have hpt := (ih k inner hchk hrPt₁ hrPt₂).2
          rw [← hpt] at hr₂
          obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
          obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
          obtain ⟨lay₁, hlay₁, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Ref mutbl rPt₁.pointee)) rPt₁.pointee.inhabited hsr₁
          obtain ⟨lay₂, hlay₂, rfl⟩ := scalarResolved_eq_ok X86_64 (.Ptr (.Ref mutbl rPt₁.pointee)) rPt₁.pointee.inhabited hsr₂
          have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
          subst hlay_eq
          injection hv₁ with hv₁'; injection hv₂ with hv₂'
          rw [← hv₁', ← hv₂']; exact ⟨rfl, rfl⟩
        | TraitType trId assocId extraTys extraConsts extraTrs =>
          cases extraTys <;> try (cases hchk; done)
          cases extraConsts <;> try (cases hchk; done)
          cases extraTrs <;> try (cases hchk; done)
          simp only [List.isEmpty_nil, Bool.true_and] at hchk
          cases hgtr : getTraitRefDef? bundle trId with
          | error _ => rw [hgtr] at hchk; cases hchk
          | ok trDef =>
            rw [hgtr] at hchk; dsimp only at hchk
            cases trDef <;> try (cases hchk; done)
            next d cid _ =>
              cases d <;> try (cases hchk; done)
              simp only [beq_self_eq_true, Bool.true_and] at hchk
              cases hcid : entry.resolvedTraitArgs[cid]? with
              | none => rw [hcid] at hchk; cases hchk
              | some rtr =>
                rw [hcid] at hchk; dsimp only at hchk
                cases rtr <;> try (cases hchk; done)
                next implId itys iconsts itrs =>
                  cases itys <;> try (cases hchk; done)
                  cases iconsts <;> try (cases hchk; done)
                  cases itrs <;> try (cases hchk; done)
                  simp only [List.isEmpty_nil, Bool.true_and] at hchk
                  cases hti : findTraitImpl? bundle implId with
                  | error _ => rw [hti] at hchk; cases hchk
                  | ok timpl =>
                    rw [hti] at hchk; dsimp only at hchk
                    cases hfa : timpl.types.find? (·.1 == assocId) with
                    | none => rw [hfa] at hchk; cases hchk
                    | some ap =>
                      rw [hfa] at hchk; rcases ap with ⟨_, assocPty⟩; dsimp only at hchk
                      obtain ⟨btr, hbtr_get, hbtr_dc⟩ := destructCompatList_getElem? htrs_compat hcid
                      unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
                      rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                      have hf1 : k + cfuel + 8 = (k + cfuel + 7) + 1 := by omega
                      rw [hf1] at hr₁ hr₂
                      unfold MiniRust.Poly.resolveTraitRef? MiniRust.Poly.resolveTraitRefWithParents? at hr₁ hr₂
                      rw [hgtr] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                      have hd0 : ((0 : Nat) != 0) = false := rfl
                      rw [hd0] at hr₁ hr₂; simp only [Bool.false_eq_true, ↓reduceIte, hcid, hbtr_get] at hr₁ hr₂
                      cases btr with
                      | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
                        simp [throw, throwThe, MonadExceptOf.throw] at hr₂
                      | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ =>
                        unfold ResolvedTraitRef.destructCompat at hbtr_dc; simp [BEq.beq, ResolvedTraitRef.beq] at hbtr_dc
                      | Impl id2 ts2 cs2 trs2 =>
                        unfold ResolvedTraitRef.destructCompat at hbtr_dc
                        simp only [Bool.and_eq_true, beq_iff_eq] at hbtr_dc
                        rcases hbtr_dc with ⟨⟨⟨hid2, hts2⟩, hcs2⟩, _⟩
                        subst hid2
                        cases ts2 <;> try (cases hts2; done)
                        cases cs2 <;> try (cases hcs2; done)
                        dsimp only at hr₁ hr₂
                        rw [hti] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
                        rw [hfa] at hr₁ hr₂; simp only [List.forIn_nil, Pure.pure, Except.pure] at hr₁ hr₂
                        have hf3 : (k + cfuel + 7) + 1 = (k + cfuel + 5) + 3 := by omega
                        rw [hf3] at hr₁ hr₂
                        exact resolvePoly?_simpleClosed_ty_pointee_eq hchk hr₁ hr₂
        | Adt subDecl subTys subConsts subTrs =>
          dsimp only at hchk
          cases subConsts <;> try (cases hchk; done)
          simp only [List.isEmpty_nil, Bool.true_and] at hchk
          cases hsa : findAdt? bundle subDecl with
          | error _ => rw [hsa] at hchk; cases hchk
          | ok subAdt =>
            rw [hsa] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true] at hchk
            rcases hchk with ⟨hnotAlias, hmap_ok⟩
            cases hsubM : subTys.mapM (resolveSubAdtArgMonoTy? 4 bundle entry) with
            | none => rw [hsubM] at hmap_ok; cases hmap_ok
            | some subMonoTys =>
              rw [hsubM] at hmap_ok
              let rawResolve (env0 : MonoEnv) (nst0 : Bool) (p : PolyTyId × Nat) : Except String ResolvedTy :=
                MiniRust.Poly.resolvePoly? X86_64 bundle env0 p.1
                  (allowPo || !adtUsesTypeVarByValue bundle subAdt p.2) (k + cfuel + 8)
                  (nst0 && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle subAdt p.2 (includeZeroArray := true)) true
              have hextract_ys : ∀ (env0 : MonoEnv) (nst0 nnt0 : Bool) {r0 : ResolvedTy},
                  MiniRust.Poly.resolvePoly? X86_64 bundle env0 fid allowPo ((k + cfuel + 8) + 1) nst0 nnt0 = .ok r0 →
                  ∃ ys, (subTys.zipIdx 0).mapM (rawResolve env0 nst0) = .ok ys := by
                intro env0 nst0 nnt0 r0 hr0
                unfold MiniRust.Poly.resolvePoly? at hr0
                rw [hg] at hr0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr0
                rw [hsa] at hr0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr0
                obtain ⟨subRs, hfor, _⟩ := except_bind_ok hr0
                obtain ⟨ys, hmap, _⟩ := sc_forIn_yield_append_ok (rawResolve env0 nst0) _
                  (fun x s b hgx => by change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx; rw [hgx])
                  (fun x s e v hgx hbad => by
                    change MiniRust.Poly.resolvePoly? _ _ _ _ _ _ _ _ = _ at hgx
                    rw [hgx] at hbad; dsimp only at hbad
                    split at hbad; { split at hbad <;> cases hbad }; { cases hbad })
                  subTys.zipIdx [] subRs hfor
                exact ⟨ys, hmap⟩
              obtain ⟨ys₁, hys₁⟩ := hextract_ys _ nst₁ nnt₁ hr₁
              obtain ⟨ys₂, hys₂⟩ := hextract_ys _ nst₂ nnt₂ hr₂
              obtain ⟨subE₁, pi₁, hm₁, hpi₁, hty₁, hpt₁⟩ := resolvePoly?_adt_lookup_ty_pt hg hsa hnotAlias hys₁ hr₁
              obtain ⟨subE₂, pi₂, hm₂, hpi₂, hty₂, hpt₂⟩ := resolvePoly?_adt_lookup_ty_pt hg hsa hnotAlias hys₂ hr₂
              have hstep_ty : ∀ (env0 : MonoEnv) (nst0 : Bool),
                  (∀ idx (hi : idx < rTys.length), ∃ arg, env0.tyArgs[idx]? = some arg ∧ arg.ty = (rTys[idx]'hi).ty) →
                  (env0.traitArgs = entry.resolvedTraitArgs ∨
                    ResolvedTraitRef.destructCompatList entry.resolvedTraitArgs env0.traitArgs = true) →
                  ∀ (ts : List PolyTyId) (off : Nat) (mtys : List MiniRust.Ty) (rs : List ResolvedTy),
                    ts.mapM (resolveSubAdtArgMonoTy? 4 bundle entry) = some mtys →
                    (ts.zipIdx off).mapM (rawResolve env0 nst0) = .ok rs →
                    rs.map (·.ty) = mtys := by
                intro env0 nst0 henv_ty henv_tr ts
                induction ts with
                | nil =>
                  intro _ mtys rs hm hrs
                  simp only [List.mapM_nil, List.zipIdx_nil, Pure.pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hm hrs
                  rw [← hm, ← hrs]; rfl
                | cons t ts' ih_ts =>
                  intro off mtys rs hm hrs
                  cases hm0 : resolveSubAdtArgMonoTy? 4 bundle entry t with
                  | none => simp [List.mapM_cons, hm0, bind, Option.bind] at hm
                  | some m0 =>
                    cases hms' : ts'.mapM (resolveSubAdtArgMonoTy? 4 bundle entry) with
                    | none => simp [List.mapM_cons, hm0, hms', bind, Option.bind] at hm
                    | some ms' =>
                      simp only [List.mapM_cons, hm0, hms', bind, Option.bind, Pure.pure, Option.some.injEq] at hm
                      subst hm
                      simp only [List.zipIdx_cons, List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hrs
                      obtain ⟨rArg, hrt, hrs'⟩ := except_bind_ok hrs
                      obtain ⟨rs0, hrs0, hrs_eq⟩ := except_bind_ok hrs'
                      injection hrs_eq with hrs_eq'; subst hrs_eq'
                      simp only [List.map_cons, ih_ts (off + 1) ms' rs0 hms' hrs0, List.cons.injEq, _root_.and_true]
                      dsimp only [rawResolve] at hrt
                      have hf_t : k + cfuel + 8 = (k + cfuel) + 4 + 4 := by omega
                      rw [hf_t] at hrt
                      exact resolveSubAdtArgMonoTy?_sound htys_eq 4 env0 henv_ty henv_tr hm0 hrt
              have hmTys₁ : ys₁.map (·.ty) = subMonoTys :=
                hstep_ty _ _ (fun idx hi => ⟨rTys'[idx]'(hprime_len ▸ hi), List.getElem?_eq_getElem (hprime_len ▸ hi), (hprime_ty idx hi).1⟩)
                  (Or.inl rfl) subTys 0 subMonoTys ys₁ hsubM hys₁
              have hmTys₂ : ys₂.map (·.ty) = subMonoTys :=
                hstep_ty _ _ (fun idx hi => ⟨rTys[idx]'hi, List.getElem?_eq_getElem hi, rfl⟩)
                  (Or.inr htrs_compat) subTys 0 subMonoTys ys₂ hsubM hys₂
              rw [hmTys₁] at hm₁; rw [hmTys₂] at hm₂
              obtain ⟨hmono, hpi_eq⟩ := checkSubAdtEntriesUnique_agree hmap_ok hm₁ hm₂
              have hpi_inj : pi₁ = pi₂ := Option.some.inj (hpi₁.symm.trans (hpi_eq.trans hpi₂))
              exact ⟨hty₁.trans (hmono.trans hty₂.symm), hpt₁.trans (hpi_inj.trans hpt₂.symm)⟩
        | _ => cases hchk

private theorem zip_all_destructCompat_to_list :
    ∀ {xs ys : List ResolvedTraitRef},
      xs.length = ys.length →
      (xs.zip ys).all (fun (a, b) => a.destructCompat b) = true →
      ResolvedTraitRef.destructCompatList xs ys = true
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    unfold ResolvedTraitRef.destructCompatList
    rw [Bool.and_eq_true]
    exact ⟨hall.1, zip_all_destructCompat_to_list (Nat.succ.inj hlen) hall.2⟩
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by cases hlen

theorem checkBundleOracleExactBool_sound {prog : Program} {bundle : PolyBundle}
    (hfresh : bundle.withFreshClosures = bundle)
    (hclauses : checkAllPolyAdtClausesBool bundle = true)
    (hexact : checkOracleEntriesExactBool prog bundle = true) :
    ∀ declId, OracleDeclExactNonLegacy X86_64 prog bundle declId := by
  intro declId adt hadt
  refine ⟨?_, ?_⟩
  · intro tArgs cArgs trArgs hmem
    unfold checkAllPolyAdtClausesBool at hclauses
    rw [List.all_eq_true] at hclauses
    have hp := hclauses (.Adt declId tArgs cArgs trArgs) hmem
    dsimp only at hp; rw [hadt] at hp
    exact beq_iff_eq.mp hp
  · intro entry hentry hdecl
    unfold checkOracleEntriesExactBool at hexact
    rw [List.all_eq_true] at hexact
    have he := hexact entry hentry
    rw [hdecl, hadt] at he; dsimp only at he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
    rcases he with ⟨⟨⟨⟨⟨⟨hpt_len, hpo_len⟩, htr_len0⟩, hpar_coh⟩, htr_wf⟩, hda_empty⟩, hf_coh⟩
    refine ⟨hpt_len, hpo_len, htr_len0, ?_, ?_, ?_, ?_⟩
    · rw [hfresh]; exact checkOracleEntryParentsCoherent_sound hpar_coh
    · intro tr htr; exact checkResolvedTraitRefWfFuel_sound 16 tr (htr_wf tr htr)
    · intro da hda; rw [List.isEmpty_iff.mp (hda_empty da hda)]; trivial
    · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
      rw [hfresh] at hr₁
      unfold OracleEntry.matchesKeyDestructCompat at hcompat
      simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      have htys_eq : entry.typeArgs = rTys.map (·.ty) := hcompat.1.1.1.1.1.1.1.1.1.1.2
      have hpts_eq : entry.typeArgPointees = rTys.map (·.pointee) := hcompat.1.1.1.1.1.1.1.1.2
      have htr_len : entry.resolvedTraitArgs.length = rTraits.length := hcompat.1.1.1.1.1.1.1.2.1
      have htr_zip : (entry.resolvedTraitArgs.zip rTraits).all (fun (a, b) => a.destructCompat b) = true :=
        hcompat.1.1.1.1.1.1.1.2.2
      have htrs_compat := zip_all_destructCompat_to_list htr_len htr_zip
      have hprime_len : rTys'.length = rTys.length := by dsimp only [rTys']; simp
      have hprime_ty : ∀ i (hi : i < rTys.length),
          (rTys'[i]'(hprime_len ▸ hi)).ty = (rTys[i]'hi).ty ∧
          (rTys'[i]'(hprime_len ▸ hi)).pointee = (rTys[i]'hi).pointee := by
        intro i hi; dsimp only [rTys']; simp only [List.getElem_map, List.getElem_zipIdx]
        exact ⟨trivial, trivial⟩
      have hfid_coh : checkOracleFieldCoherent bundle entry 8 fid = true := by
        cases hk : adt.kind with
        | Struct fs | Union fs =>
          rw [hk] at hf_coh hfid; dsimp only at hf_coh
          rw [List.all_eq_true] at hf_coh; exact hf_coh fid hfid
        | Enum vs =>
          rw [hk] at hf_coh hfid; dsimp only at hf_coh
          simp only [List.all_eq_true] at hf_coh
          rcases hfid with ⟨vn, vd, fs, hmem_v, hmem_f⟩
          exact hf_coh (vn, vd, fs) hmem_v fid hmem_f
        | Opaque | Alias _ =>
          rw [hk] at hfid; exact False.elim hfid
      -- `64 = 48 + 8 + 8` matches `OracleDeclExactNonLegacy` fuel `64`
      exact checkOracleFieldCoherent_sound htys_eq hpts_eq hprime_len hprime_ty htrs_compat
        8 48 fid hfid_coh hr₁ hr₂

end OracleExactChecker

/-! ## Section 4: `PolyFunction` / `FunDecl` / `MonoKey` Lookup Utilities -/

section LookupUtils

def scDummyFd : MiniRust.LLBC.FunDecl :=
  { id := 0
    itemMeta := { name := "", shortName := "" }
    generics := {}
    signature := { output := .Never } }

def scDummyPf : PolyFunction :=
  { id := 0, name := "", safety := .Safe, numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
    locals := [], args := [], ret := 0, callingConvention := .Rust, implicitWrites := false,
    blocks := [], start := 0 }

def scDummyMfn : Function := makeStartFunction ⟨mkName 0⟩

def findCrateFunDecl (krate : MiniRust.LLBC.Crate) (fid : Nat) : MiniRust.LLBC.FunDecl :=
  ((krate.funDecls.toList[fid]?).join).getD scDummyFd

def findBundleFun (bundle : PolyBundle) (fid : Nat) (prefixBound : Nat := 64) : PolyFunction :=
  ((bundle.functions.toList.take prefixBound).find? (·.id == fid)).getD scDummyPf

def smallLookupBundle (bundle : PolyBundle) (prefixBound : Nat := 256) : PolyBundle :=
  { bundle with
    functions := Array.mk (bundle.functions.toList.take prefixBound) }

def findAllCalleesInFun (pf : PolyFunction) (targetFunId : Nat) : List PolyCallee :=
  pf.blocks.filterMap fun (_, bb) =>
    match bb.terminator with
    | .Call (.Fun c) .. => if c.funId == targetFunId then some (.Fun c) else none
    | _ => none

def resolveMonoKeyFromCallNth (bundle : PolyBundle) (callerEnv : MonoEnv)
    (pf : PolyFunction) (targetFunId : Nat) (occIdx : Nat := 0) : MonoKey :=
  match (findAllCalleesInFun pf targetFunId)[occIdx]? with
  | some callee =>
    match resolveCalleeFull? X86_64 (smallLookupBundle bundle) callerEnv callee with
    | .ok (.mono k) => k
    | _ => { funId := targetFunId, env := emptyMonoEnv }
  | none => { funId := targetFunId, env := emptyMonoEnv }

theorem prog_functions_get_eq_of_some {prog : Program} {nm : FnName} {expected actual : Function}
    (hexp : prog.functions.get nm = some expected)
    (hact : prog.functions.get nm = some actual) :
    actual = expected :=
  Option.some.inj (hact.symm.trans hexp)

end LookupUtils

/-! ## Section 5: 1-Call `LinkedCharonCrate` Operational Adequacy Wrapper (`M78 + M79 → M80..M83`) -/

section LinkedCrateAdequacyWrapper

/-- **1-Call Whole-Crate Operational Adequacy (`linked_charon_crate_adequacy_x86_64`)**:
    Connects a crate's `CrateLoweringAndMonoCerts X86_64` (`*Defs.lean`), its `LinkedCharonCrate`
    instance (`LinkedCrate.lean`), and `wpWith` on `main_itree ()` directly to the closed
    `AeneasGF` `X86_64` operational adequacy guarantee (`aeneas_imported_crate_adequacy_x86_64`). -/
theorem linked_charon_crate_adequacy_x86_64
    {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Crate)
    (bundle : PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId)
    (certs : CrateLoweringAndMonoCerts X86_64 krate bundle prog safeFunIds)
    (hInit : prog.InitOk X86_64 = true)
    (hwide : Target.WidePtrWf X86_64)
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (main_itree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (Hlink : ∀ [InvGS AeneasGF] [BasicMemGS X86_64 AeneasGF] [OutputGS AeneasGF]
        [ThreadStatusGS AeneasGF] [ParLockGS AeneasGF]
        (γt : LLBCThreadId) (pc : ProgCtx X86_64),
      pc.bundle = bundle → pc.env.prog = prog →
      pc.env.stdout = .Stdout → pc.env.stderr = .Stderr →
      ⊢ NaPool γt (↑unsyncN) -∗
        GlobalAndFnInitResources X86_64 pc.env prog -∗
        thread_count 1 -∗ par_lock_count 0 -∗
        output_is .Stdout "" -∗ output_is .Stderr "" -∗
        |={⊤}=> ∃ (MSpecs : LLBCThreadId → MagicSpecs AeneasGF Eff)
            (sglob : StaticGlobalEnv X86_64 AeneasGF Eff pc)
            (lc : LinkedCharonCrate X86_64 AeneasGF Eff pc sglob certs.tbl
              (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO)
              MSpecs krate safeFunIds),
          ⌜lc.mainEntry.funId = certs.mainFunId ∧ lc.main_itree = main_itree⌝ ∗
          sglob.inv ∗
          NaPool γt (↑unsyncN) ∗
          wpWith (MSpecs γt) ⊤ (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO)
            (main_itree ())
            (fun () => iprop(aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MachineStop ∧
              aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine aeneas_imported_crate_adequacy_x86_64 prog hInit hwide certs.mainName certs.mainFn
    certs.hStartWrap certs.hMainFn certs.mainAbiOk bundle certs.oracleValid certs.polyTysWf
    certs.oracleExact certs.noCycleStubs allowAbort ExpectedIO main_itree ?_
  intro _ _ _ _ _ γt pc hpc_bundle hpc_prog hpc_out hpc_err
  iintro Hpool Hinit Hth Hpar Hout Herr
  ihave Hlnk := Hlink γt pc hpc_bundle hpc_prog hpc_out hpc_err
    $$ Hpool Hinit Hth Hpar Hout Herr
  imod Hlnk with ⟨%MSpecs, %sglob, %lc, %hmain_eq, Hsglob, Hpool, Hwp⟩
  rcases hmain_eq with ⟨hmain_id, hmain_tree⟩
  have hkey :
      certs.tbl.fnOfKey
        { funId := lc.mainEntry.funId, env := lc.hmain_valid.hvalid.hκ.monoEnv } =
      some certs.mainName := by
    rw [hmain_id, lc.hmain_valid.hmono_emp]
    exact certs.hMainKey
  have hfn : pc.env.prog.functions.get certs.mainName = some certs.mainFn := by
    rw [hpc_prog]
    exact certs.hMainFn
  rw [← hmain_tree]
  ihave ⟨Hspec, Hpre, Hpost⟩ := lc.main_pre_and_spec hkey hfn γt $$ [Hsglob Hpool Hwp]
  · isplitl [Hsglob]; · iexact Hsglob
    isplitl [Hpool]; · iexact Hpool
    iexact Hwp
  imodintro
  iexists MSpecs, _
  isplitl [Hspec]; · iexact Hspec
  isplitl [Hpre]; · iexact Hpre
  iexact Hpost

end LinkedCrateAdequacyWrapper

end Aeneas.Showcases
