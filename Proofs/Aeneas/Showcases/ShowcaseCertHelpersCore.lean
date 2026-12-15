/-
  Pure (`0` `IrisWP`, `0` `LinkedCrate`, `0` `AeneasAdequacy`) Showcase Lowering &
  Monomorphization Certificate Helpers (`Aeneas.Showcases.ShowcaseCertHelpersCore`).

  Companion core to `ShowcaseCertHelpers.lean` allowing `*Defs.lean` showcases to compile
  directly atop `Tools.ImportMeta` + `Proofs.LLBC.AstTactics` without waiting on the full
  `IrisWP` / `AeneasAdequacy` stack:
  1. C++ `Kernel.whnf` + localized `cbv` tactics (`aeneas_kernel_cbv`, `aeneas_kernel_rfl`,
     `aeneas_prove_lowered`, `aeneas_prove_inst`).
  2. Computable `BundlePolyTysWf`, `OracleNoCycleStubs`, and `MonoEnv` equality checkers.
  3. Computable `c1f2ac7` `OracleDeclExactNonLegacy` checker (`checkOracleDeclExactBool_sound`).
  4. `PolyFunction` / `FunDecl` / `MonoKey` lookup utilities & pure `CrateLoweringAndMonoCertsCore`.
-/
import Tools.ImportMeta
import Tools.LlbcRegSyntax
import Proofs.LLBC.Adequacy
import Proofs.LLBC.AstTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Showcases

open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly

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
    ``MiniRust.Poly.PolyConst.beq, ``MiniRust.Poly.PolyConst.beqList,
    ``MiniRust.Poly.FnDefKey.beq,
    ``MiniRust.Poly.NominalTyKey.beq, ``MiniRust.Poly.NominalTyKey.beqOpt,
    ``MiniRust.Poly.NominalTyKey.beqList, ``MiniRust.Poly.NominalTyKey.beqAssocList,
    ``MiniRust.Poly.NominalTyKey.beqAssocTraitArgs,
    ``MiniRust.Poly.TraitArgKey.beq, ``MiniRust.Poly.TraitArgKey.beqOpt,
    ``MiniRust.Poly.TraitArgKey.beqOptList,
    ``MiniRust.Poly.ResolvedTraitRef.beq, ``MiniRust.Poly.ResolvedTraitRef.beqList,
    ``MiniRust.Poly.ResolvedTraitRef.beqExact, ``MiniRust.Poly.ResolvedTraitRef.beqListExact,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompat,
    ``MiniRust.Poly.ResolvedTraitRef.destructCompatList,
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
    MiniRust.Poly.TraitArgKey.beqOpt none none = true ∧
    MiniRust.Poly.ResolvedTraitRef.beq .NoopDestruct .NoopDestruct = true ∧
    MiniRust.Poly.ResolvedTraitRef.destructCompat .NoopDestruct .NoopDestruct = true := by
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
  env.selfTraitRef?.isNone

theorem isEmptyMonoEnv_eq_true {env : MonoEnv} (h : isEmptyMonoEnv env = true) :
    env = emptyMonoEnv := by
  rcases env with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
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
  a.isCycleStub == b.isCycleStub &&
  a.dynAssocs.isEmpty && b.dynAssocs.isEmpty &&
  a.dynAssocDestructs.isEmpty && b.dynAssocDestructs.isEmpty &&
  a.dynAssocTraitArgs.isEmpty && b.dynAssocTraitArgs.isEmpty &&
  a.nominalKey == b.nominalKey &&
  a.rawUnpin? == b.rawUnpin? && a.rawUnsafeUnpin? == b.rawUnsafeUnpin?

theorem strictResolvedTyEq_eq (a b : ResolvedTy) (h : strictResolvedTyEq a b = true) :
    a = b := by
  rcases a with ⟨ty₁, pt₁, po₁, cs₁, da₁, dad₁, dat₁, nk₁, ru₁, ruu₁⟩
  rcases b with ⟨ty₂, pt₂, po₂, cs₂, da₂, dad₂, dat₂, nk₂, ru₂, ruu₂⟩
  unfold strictResolvedTyEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hpt⟩, hpo⟩, hcs⟩, hda₁⟩, hda₂⟩, hdad₁⟩, hdad₂⟩,
    hdat₁⟩, hdat₂⟩, hnk⟩, hru⟩, hruu⟩
  subst hty hpt hpo hcs hda₁ hda₂ hdad₁ hdad₂ hdat₁ hdat₂ hnk hru hruu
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
  a.selfTraitRef?.isNone && b.selfTraitRef?.isNone

theorem strictMonoEnvEq_eq {a b : MonoEnv} (h : strictMonoEnvEq a b = true) :
    a = b := by
  rcases a with ⟨tys₁, cs₁, trs₁, self₁⟩
  rcases b with ⟨tys₂, cs₂, trs₂, self₂⟩
  unfold strictMonoEnvEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  rcases h with ⟨⟨⟨⟨htys, hcs⟩, htrs⟩, hself₁⟩, hself₂⟩
  rw [strictListEq_eq strictResolvedTyEq_eq htys, hcs,
      strictListEq_eq strictTraitRefEq_eq htrs, hself₁, hself₂]

theorem oracleNoCycleStubs_of_all {bundle : PolyBundle}
    (hall : bundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true) :
    OracleNoCycleStubs bundle := by
  intro e he
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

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
    | .Int i _ => Target.validSize T i.size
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
          | .Int it _ => (checkPatternCompat (.Int it) pat).isOk
          | .RawPtr _ _ => pat == .PatternedPtrNonNull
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
    {env : MonoEnv} {base : PolyTyId} {it : IntType} {isPtrSized : Bool}
    {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.Int it isPtrSized))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel = .ok r) :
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
    {env : MonoEnv} {base : PolyTyId} {mutbl : Specr.Mutability} {inner : PolyTyId}
    {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle base = .ok (.RawPtr mutbl inner))
    (hr : MiniRust.Poly.resolvePoly? T bundle env base allowPo fuel = .ok r) :
    ∃ mk, r.ty = .Ptr (.Raw mk) := by
  cases fuel with
  | zero => unfold MiniRust.Poly.resolvePoly? at hr; cases hr
  | succ f' =>
    unfold MiniRust.Poly.resolvePoly? at hr
    rw [hget] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
    obtain ⟨mk, _, hr'⟩ := except_bind_ok hr
    obtain ⟨v, hsr, hv⟩ := except_bind_ok hr'
    obtain ⟨_, _, rfl⟩ := scalarResolved_eq_ok T (.Ptr (.Raw mk)) true hsr
    obtain ⟨_, _, hv'⟩ := except_bind_ok hv
    injection hv' with hv''; rw [← hv'']; exact ⟨mk, rfl⟩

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
  · intro it isPtrSized hit; exact hpoly (.Int it isPtrSized) hit
  · intro tid assocs isF isU assocT rawU rawUU autoIds hmem
    exact hpoly (.DynTrait tid assocs isF isU assocT rawU rawUU autoIds) hmem
  · intro tid hmem; exact hpoly (.VTablePtr tid) hmem
  · intro adt tid hmem hpm; have ha := hadts adt hmem; rw [hpm] at ha; exact ha
  · intro base pat hmem env allowPo fuel r _ hr _
    have hp := hpoly (.Pattern base (some pat)) hmem
    simp only at hp
    cases hgb : bundle.polyTypes.toList[base]? with
    | none => rw [hgb] at hp; cases hp
    | some bdef =>
      have hgb' := getPolyTy?_of_toList_some hgb
      rw [hgb] at hp
      cases bdef with
      | Int it isPtrSized =>
        rw [resolvePoly?_int_ty_eq hgb' hr]; exact except_isOk_eq_ok_unit hp
      | RawPtr mutbl inner =>
        simp only [beq_iff_eq] at hp; subst hp
        obtain ⟨mk, hmk⟩ := resolvePoly?_rawPtr_ty_exists hgb' hr
        rw [hmk]; rfl
      | _ => cases hp

end BundleAndEnvCheckers

/-! ## Section 3: Computable `c1f2ac7` `OracleDeclExactNonLegacy` Checker -/

section OracleExactChecker

def checkResolvedTyWfSimple (T : Type) [Target T] (prog : Program) (r : ResolvedTy) : Bool :=
  MiniRust.Poly.checkTyWfFuel T prog r.ty 128 &&
  (r.ty.layout? T == some r.pointee.layout) &&
  MiniRust.Poly.checkPointeeInfoWfFuel T prog r.pointee 128

private theorem checkResolvedTyWfSimple_sound {T : Type} [Target T] {prog : Program} {r : ResolvedTy}
    (h : checkResolvedTyWfSimple T prog r = true) :
    ResolvedTyWf T prog r := by
  unfold checkResolvedTyWfSimple at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨MiniRust.Poly.checkTyWfFuel_sound T prog r.ty 128 h1, h2,
    MiniRust.Poly.checkPointeeInfoWfFuel_sound T prog r.pointee 128 h3, dynAssocListAll_true _⟩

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
  | _ + 1, .Dyn _ tys _ _ _ _ _ _ =>
    tys.all (checkResolvedTyWfSimple T prog)

private theorem checkResolvedTraitRefWfFuel_sound {T : Type} [Target T] {prog : Program} :
    ∀ (fuel : Nat) (tr : ResolvedTraitRef),
      checkResolvedTraitRefWfFuel T prog fuel tr = true →
      ResolvedTraitRefWf T prog tr
  | 0, _, h => by cases h
  | _ + 1, .NoopDestruct, _ => by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ + 1, .UnknownDestruct, _ => by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ + 1, .UnsupportedDynAssocBound _, _ => by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ + 1, .Builtin _ assocs _, h => by
    simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact fun p hp => checkResolvedTyWfSimple_sound (h p hp)
  | fuel + 1, .Impl _ tys _ trs, h => by
    simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact ⟨fun r hr => checkResolvedTyWfSimple_sound (h.1 r hr),
      fun sub hsub => checkResolvedTraitRefWfFuel_sound fuel sub (h.2 sub hsub)⟩
  | _ + 1, .Dyn _ tys _ _ _ _ _ _, h => by
    simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact fun r hr => checkResolvedTyWfSimple_sound (h r hr)

def checkMonoEnvWfBool (T : Type) [Target T] (prog : Program) (env : MonoEnv) : Bool :=
  env.tyArgs.all (checkResolvedTyWfSimple T prog) &&
  env.traitArgs.all (checkResolvedTraitRefWfFuel T prog 16) &&
  match env.selfTraitRef? with
  | none => true
  | some tr => checkResolvedTraitRefWfFuel T prog 16 tr

theorem checkMonoEnvWfBool_sound {T : Type} [Target T] {prog : Program} {env : MonoEnv}
    (h : checkMonoEnvWfBool T prog env = true) :
    MonoEnvWf T prog env := by
  unfold checkMonoEnvWfBool at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  rw [List.all_eq_true] at h1 h2
  refine ⟨fun r hr => checkResolvedTyWfSimple_sound (h1 r hr),
    fun tr htr => checkResolvedTraitRefWfFuel_sound 16 tr (h2 tr htr), ?_⟩
  intro tr hself
  rw [hself] at h3
  exact checkResolvedTraitRefWfFuel_sound 16 tr h3

def checkAllPolyAdtClausesBool (bundle : PolyBundle) : Bool :=
  bundle.polyTypes.toList.all fun p =>
    match p with
    | .Adt d _ _ trs =>
      match findAdt? bundle d with
      | .ok adt => trs.length == adt.numTraitClauses
      | .error _ => true
    | _ => true

def checkOracleEntriesExactBool (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Bool :=
  bundle.oracle.entries.all fun entry =>
    match findAdt? bundle entry.declId with
    | .error _ => true
    | .ok adt =>
      (entry.typeArgKeys.length == adt.numTypeVars) &&
      (entry.constArgs.length == adt.numConstVars) &&
      if entry.pointeeOnly then true
      else
        match buildEntryEnv? T bundle entry with
        | .error _ => true
        | .ok entryEnv =>
          checkMonoEnvWfBool T prog entryEnv &&
          entryEnv.tyArgs.all (fun x => !x.isCycleStub)

def checkOracleDeclExactBool (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Bool :=
  checkAllPolyAdtClausesBool bundle &&
  checkOracleEntriesExactBool T prog bundle

theorem checkBundleOracleExactBool_sound {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (hclauses : checkAllPolyAdtClausesBool bundle = true)
    (hexact : checkOracleEntriesExactBool T prog bundle = true) :
    ∀ declId, OracleDeclExactNonLegacy T prog bundle declId := by
  unfold checkAllPolyAdtClausesBool at hclauses
  unfold checkOracleEntriesExactBool at hexact
  rw [List.all_eq_true] at hclauses hexact
  intro declId adt hadt
  refine ⟨?_, ?_⟩
  · intro tArgs cArgs trArgs hmem
    have hp := hclauses (.Adt declId tArgs cArgs trArgs) hmem
    dsimp only at hp; rw [hadt] at hp
    exact beq_iff_eq.mp hp
  · intro entry hmem hdecl
    have he := hexact entry hmem
    rw [hdecl, hadt] at he
    dsimp only at he
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    rcases he with ⟨⟨hlenT, hlenC⟩, hpo⟩
    refine ⟨beq_iff_eq.mp hlenT, beq_iff_eq.mp hlenC, ?_⟩
    intro hpoFalse entryEnv henv
    rw [hpoFalse] at hpo
    simp only [Bool.false_eq_true, ↓reduceIte] at hpo
    rw [henv] at hpo
    dsimp only at hpo
    rw [Bool.and_eq_true, List.all_eq_true] at hpo
    exact ⟨checkMonoEnvWfBool_sound hpo.1,
      fun x hx => by simpa only [Bool.not_eq_true'] using hpo.2 x hx⟩

theorem checkOracleDeclExactBool_sound {T : Type} [Target T] {prog : Program} {bundle : PolyBundle}
    (h : checkOracleDeclExactBool T prog bundle = true) :
    ∀ declId, OracleDeclExactNonLegacy T prog bundle declId := by
  unfold checkOracleDeclExactBool at h
  rw [Bool.and_eq_true] at h
  exact checkBundleOracleExactBool_sound h.1 h.2

end OracleExactChecker

/-! ## Section 4: `PolyFunction` / `FunDecl` / `MonoKey` Lookup Utilities & Pure Cert Bundle -/

section LookupUtils

def scDummyFd : MiniRust.LLBC.FunDecl :=
  { id := 0
    itemMeta := { name := "", shortName := "" }
    generics := {}
    signature := { output := .Never } }

def scDummyRegFd : MiniRust.LLBC.Reg.FunDecl :=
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

def findRegCrateFunDecl (krate : MiniRust.LLBC.Reg.Crate) (fid : Nat) : MiniRust.LLBC.Reg.FunDecl :=
  ((krate.funDecls.toList[fid]?).join).getD scDummyRegFd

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

/-- Pure (`0` `IrisWP` dependency) crate-level LLBC → `PolyBundle` → `Program` lowering and
    monomorphization certificate bundle, field-for-field identical to
    `Aeneas.IrisWP.CrateLoweringAndMonoCerts` over `MiniRust.LLBC.Reg.Crate`. -/
structure CrateLoweringAndMonoCertsCore (T : Type) [Target T]
    (krate : MiniRust.LLBC.Reg.Crate)
    (bundle : MiniRust.Poly.PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId) where
  oracleValid    : MiniRust.Poly.OracleValid T prog bundle
  polyTysWf      : LLBC.Poly.BundlePolyTysWf T prog bundle
  oracleExact    : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy T prog bundle declId
  noCycleStubs   : LLBC.Poly.OracleNoCycleStubs bundle
  tbl            : MiniRust.Poly.MonoTables
  mainFunId      : MiniRust.LLBC.FunDeclId
  mainName       : FnName
  mainFn         : MiniRust.Function
  monoInst?      : Option (PLift (MiniRust.Poly.MonoInstWith T bundle prog tbl mainFunId mainName)) := none
  hEntry         : krate.entryPoint? = some mainFunId
  hMainKey       : tbl.fnOfKey
                     { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
                   some mainName
  hStartWrap     : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName)
  hMainFn        : prog.functions.get mainName = some mainFn
  mainAbiOk      : MainFnAbiOk mainFn
  safeFunLowered : ∀ fid ∈ safeFunIds, ∃ fd pf,
    krate.funDecls[fid]? = some (some fd) ∧
    AstFunLowered krate.erase (Target.ptrSize T).bytesNat bundle fd.erase pf ∧
    ∀ env fnName mfn,
      tbl.fnOfKey { funId := fid, env } = some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.AstFunInst T bundle prog tbl pf env mfn

/-- Erased-crate companion bundle when a showcase constructs its focused witness over
    `MiniRust.LLBC.Crate` directly (bridges cleanly to `CrateLoweringAndMonoCertsCore`
    via `regCrate.erase = krate`). -/
structure CrateLoweringAndMonoCertsErased (T : Type) [Target T]
    (krate : MiniRust.LLBC.Crate)
    (bundle : MiniRust.Poly.PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId) where
  oracleValid    : MiniRust.Poly.OracleValid T prog bundle
  polyTysWf      : LLBC.Poly.BundlePolyTysWf T prog bundle
  oracleExact    : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy T prog bundle declId
  noCycleStubs   : LLBC.Poly.OracleNoCycleStubs bundle
  tbl            : MiniRust.Poly.MonoTables
  mainFunId      : MiniRust.LLBC.FunDeclId
  mainName       : FnName
  mainFn         : MiniRust.Function
  monoInst?      : Option (PLift (MiniRust.Poly.MonoInstWith T bundle prog tbl mainFunId mainName)) := none
  hEntry         : krate.entryPoint? = some mainFunId
  hMainKey       : tbl.fnOfKey
                     { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
                   some mainName
  hStartWrap     : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName)
  hMainFn        : prog.functions.get mainName = some mainFn
  mainAbiOk      : MainFnAbiOk mainFn
  safeFunLowered : ∀ fid ∈ safeFunIds, ∃ fd pf,
    krate.funDecls[fid]? = some (some fd) ∧
    AstFunLowered krate (Target.ptrSize T).bytesNat bundle fd pf ∧
    ∀ env fnName mfn,
      tbl.fnOfKey { funId := fid, env } = some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.AstFunInst T bundle prog tbl pf env mfn

end LookupUtils

end Aeneas.Showcases
