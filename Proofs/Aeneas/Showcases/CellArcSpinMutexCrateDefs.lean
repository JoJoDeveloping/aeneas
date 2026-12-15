/-
  Wave-5B Showcase #4 (`M83`): `CellArcSpinMutexCrateDefs`
  (`Aeneas.Showcases.CellArcSpinMutexCrate`).

  Isolates `import_llbc` for `Proofs/Aeneas/Showcases/rust_cell_arc_mutex/cell_arc_mutex.llbc`
  (extracted by Charon `0.1.341` with `--extract-opaque-bodies --consts bytes`) and discharges
  `cellArcSpinMutexCerts : CrateLoweringAndMonoCerts X86_64 cellArcMutexProgCrate cellArcMutexProgBundle cell_arc_mutexMonoProg [2, 3, 4, 5, 6]`
  (`cell_alias_sum`, `arc_pure_sum`, `mutex_bump_static`, `mutex_local_into_inner`, `main`)
  with `0` `sorry`, `0` `bv_decide`, and `0` `native_decide`.
-/
import Proofs.Aeneas.Showcases.ShowcaseCertHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option compiler.extract_closed false

local stepindex Nat

namespace Aeneas.Showcases.CellArcSpinMutexCrate

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.IrisWP _root_.Aeneas.Showcases

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true)
  "Proofs/Aeneas/Showcases/rust_cell_arc_mutex/cell_arc_mutex.llbc" as cell_arc_mutex

set_option Elab.async false

def isCmU8NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 1 } } => true
  | _ => false

def isCmU32NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 4 } } => true
  | _ => false

def isCmU64NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 8 } } => true
  | _ => false

def isCmGlobalNomKey : NominalTyKey → Bool
  | .adt 15 [] [] => true
  | _ => false

def isCmAlign4U32NomKey : NominalTyKey → Bool
  | .adt 17 [t] [] => isCmU32NomKey t
  | _ => false

def isCmAlign8UsizeNomKey : NominalTyKey → Bool
  | .adt 32 [t] [] => isCmU64NomKey t
  | _ => false

def isCmArcInnerU64NomKey : NominalTyKey → Bool
  | .adt 19 [t] [] => isCmU64NomKey t
  | _ => false

def isCellArcMutexProgOracleEntry (e : OracleEntry) : Bool :=
  !e.pointeeOnly &&
  (e.typeArgNominalKeys.length == e.typeArgs.length) &&
  match e.declId, e.typeArgNominalKeys with
  | 0, [] | 8, [] | 15, [] => true
  | 1, [t] | 2, [t] | 13, [t] | 19, [t] | 32, [t] => isCmU64NomKey t
  | 17, [t] => isCmU32NomKey t
  | 3, [t] => Bool.or (isCmU32NomKey t) (isCmU64NomKey t)
  | 4, [t] => Bool.or (isCmU64NomKey t) (Bool.or (isCmAlign4U32NomKey t) (isCmAlign8UsizeNomKey t))
  | 7, [t, e'] => isCmU32NomKey t && isCmU32NomKey e'
  | 14, [t, a] => isCmU64NomKey t && isCmGlobalNomKey a
  | 18, [t] | 20, [t] | 31, [t] => isCmArcInnerU64NomKey t
  | 24, [t, a] => isCmArcInnerU64NomKey t && isCmGlobalNomKey a
  | _, _ => false

section SmallWitnessElab
open Lean Elab Command Meta

private def cmCollectListElems (root : Expr) : Array Expr := Id.run do
  let mut stack : Array Expr := #[root]
  let mut out : Array Expr := #[]
  for _ in [:131072] do
    if h : stack.size > 0 then
      let cur := stack[stack.size - 1]
      stack := stack.pop
      if cur.isAppOfArity ``List.append 3 then
        stack := stack.push (cur.getArg! 2)
        stack := stack.push (cur.getArg! 1)
      else if cur.isAppOfArity ``List.cons 3 then
        out := out.push (cur.getArg! 1)
        stack := stack.push (cur.getArg! 2)
    else
      return out
  return out

private def cmMkBalancedListAux : Nat → Expr → Array Expr → Nat → Nat → Expr
  | 0, ty, _, _, _ => mkApp (mkConst ``List.nil [Level.zero]) ty
  | fuel + 1, ty, elems, lo, hi =>
    let len := hi - lo
    if len <= 32 then
      let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
      Id.run do
        let mut acc := nil
        for k in [:len] do
          let idx := hi - 1 - k
          acc := mkApp3 (mkConst ``List.cons [Level.zero]) ty elems[idx]! acc
        return acc
    else
      let mid := lo + len / 2
      mkApp3 (mkConst ``List.append [Level.zero]) ty
        (cmMkBalancedListAux fuel ty elems lo mid)
        (cmMkBalancedListAux fuel ty elems mid hi)

private def cmMkBalancedList (ty : Expr) (elems : Array Expr) (lo hi : Nat) : Expr :=
  cmMkBalancedListAux 64 ty elems lo hi

private def cmExtractNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => e.getAppArgs.findSome? fun a => match a with | .lit (.natVal n) => some n | _ => none

private def cmFilterByFirstIdField (arrExpr : Expr) (allowed : Array Nat) : MetaM Expr := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "cmFilterByFirstIdField: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := cmCollectListElems (arrExpr.getArg! 1)
  let kept := elems.filter fun x =>
    match x.getAppArgs[0]?.bind cmExtractNatLit? with
    | some id => allowed.contains id
    | none => true
  return mkApp2 (mkConst ``Array.mk [Level.zero]) ty (cmMkBalancedList ty kept 0 kept.size)

private def cmMaxIdxLt (bound : Nat) : Expr → Nat
  | .lit (.natVal n) => if n < bound then n else 0
  | .app f a => Nat.max (cmMaxIdxLt bound f) (cmMaxIdxLt bound a)
  | _ => 0

private def cmAllowedAdtArr : Array Nat :=
  #[0, 1, 2, 3, 4, 7, 8, 13, 14, 15, 17, 18, 19, 20, 24, 31, 32]
private def cmAllowedFnArr : Array Nat :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 32, 56]

private def cmSliceArrayExpr (arrExpr : Expr) (maxLen : Nat) : MetaM Expr := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "cmSliceArrayExpr: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := cmCollectListElems (arrExpr.getArg! 1)
  let sliced := elems.extract 0 (Nat.min maxLen elems.size)
  return mkApp2 (mkConst ``Array.mk [Level.zero]) ty (cmMkBalancedList ty sliced 0 sliced.size)

private def cmFilterNatArrayLt (arrExpr : Expr) (bound : Nat) : MetaM (Expr × Bool) := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "cmFilterNatArrayLt: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := cmCollectListElems (arrExpr.getArg! 1)
  let kept := elems.filter fun x => match cmExtractNatLit? x with | some n => n < bound | none => false
  return (mkApp2 (mkConst ``Array.mk [Level.zero]) ty (cmMkBalancedList ty kept 0 kept.size), !kept.isEmpty)

private def cmKernelNormCtorTree (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel' + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "cmKernelNormCtorTree: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← cmKernelNormCtorTree env fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def cmAddSmallDecl (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : CommandElabM Unit := do
  liftTermElabM do
    let env ← getEnv
    let height := valExpr.foldConsts 0 fun c h =>
      match env.find? c with
      | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
      | _ => h
    addDecl (.defnDecl {
      name := declName, levelParams := [], type := tyExpr, value := valExpr,
      hints := .regular height, safety := .safe
    })
    modifyEnv (Lean.addNoncomputable · declName)
    addDeclarationRangesFromSyntax declName stx

elab stx:"define_cm_small_witnesses" : command => do
  let ns ← getCurrNamespace
  modifyEnv fun e =>
    [ns ++ `cell_arc_mutexCrate, ns ++ `cell_arc_mutexRustcBundle,
     ns ++ `cell_arc_mutexBundle, ns ++ `cell_arc_mutexMonoProg].foldl
      Lean.addNoncomputable e
  let env ← getEnv
  let some (.defnInfo bInfo) := env.find? (ns ++ `cell_arc_mutexBundle)
    | throwError "define_cm_small_witnesses: missing cell_arc_mutexBundle"
  let bVal ← liftTermElabM do
    if bInfo.value.getAppFn.isConstOf ``MiniRust.Poly.PolyBundle.mk then
      return bInfo.value
    else
      match Lean.Kernel.whnf env {} bInfo.value with
      | .ok w => return w
      | .error err => throwError "define_cm_small_witnesses: whnf bundle failed: {err.toMessageData (← getOptions)}"
  let bArgs := bVal.getAppArgs
  let oListExpr := bArgs[7]!.getArg! 0
  let oTy := mkConst ``MiniRust.Poly.OracleEntry
  let nilTr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``MiniRust.Poly.TraitRefId)
  let predConst := mkConst (ns ++ `isCellArcMutexProgOracleEntry)
  let mut keptOracle : Array Expr := #[]
  for e in cmCollectListElems oListExpr do
    let keep ← liftTermElabM do
      match Lean.Kernel.whnf env {} (mkApp predConst e) with
      | .ok w => return w.isConstOf ``Bool.true
      | .error _ => return false
    if keep then
      let eArgs := e.getAppArgs
      let e' :=
        if !eArgs[13]!.isAppOfArity ``List.nil 1 then
          mkAppN e.getAppFn (eArgs.set! 12 nilTr)
        else e
      keptOracle := keptOracle.push e'
  let progOracleName := ns ++ `cellArcMutexProgOracle
  let progOracleExpr := mkApp (mkConst ``MiniRust.Poly.LayoutOracle.mk)
    (cmMkBalancedList oTy keptOracle 0 keptOracle.size)
  cmAddSmallDecl stx progOracleName (mkConst ``MiniRust.Poly.LayoutOracle) progOracleExpr

  let (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, rc17, hasRc, po19, noop20) ← liftTermElabM do
    let fn13 ← cmFilterByFirstIdField bArgs[13]! cmAllowedFnArr
    let adt8 ← cmFilterByFirstIdField bArgs[8]! cmAllowedAdtArr
    let impl10 ← cmSliceArrayExpr bArgs[10]! 64
    let gl11 ← cmSliceArrayExpr bArgs[11]! 64
    let trt9 ← cmSliceArrayExpr bArgs[9]! 64
    let pBound := (cmCollectListElems (bArgs[4]!.getArg! 1)).size + 1
    let maxPty :=
      Nat.max 1800
        (Nat.max (cmMaxIdxLt pBound fn13)
          (Nat.max (cmMaxIdxLt pBound adt8)
            (Nat.max (cmMaxIdxLt pBound impl10) (cmMaxIdxLt pBound gl11)))) + 128
    let poly4 ← cmSliceArrayExpr bArgs[4]! maxPty
    let tr6 ← cmSliceArrayExpr bArgs[6]! maxPty
    let mono5 ← cmSliceArrayExpr bArgs[5]! 0
    let vt12 ← cmSliceArrayExpr bArgs[12]! 0
    let sk14 ← cmSliceArrayExpr bArgs[14]! 0
    let envNow ← getEnv
    let rcRaw := mkApp2 (mkConst ``MiniRust.Poly.computeReprCEnumClosure) poly4 adt8
    let rc17 ← cmKernelNormCtorTree envNow 128 rcRaw
    let hasRcB ← match Lean.Kernel.whnf envNow {} (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst ``Array.isEmpty [Level.zero]) (mkConst ``Nat) rc17)) with
      | .ok w => pure (w.isConstOf ``Bool.true)
      | .error _ => pure false
    let po19 ← cmSliceArrayExpr bArgs[19]! 0
    let (noop20, _) ← cmFilterNatArrayLt bArgs[20]! 64
    return (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, rc17, hasRcB, po19, noop20)
  let mut newBArgs := bArgs
  newBArgs := newBArgs.set! 4 poly4 |>.set! 5 mono5 |>.set! 6 tr6
    |>.set! 7 (mkConst progOracleName) |>.set! 8 adt8 |>.set! 9 trt9 |>.set! 10 impl10
    |>.set! 11 gl11 |>.set! 12 vt12 |>.set! 13 fn13 |>.set! 14 sk14
    |>.set! 16 (mkConst (if hasRc then ``true else ``false)) |>.set! 17 rc17
    |>.set! 18 (mkConst ``false) |>.set! 19 po19 |>.set! 20 noop20
  let progBundleExpr := mkAppN bVal.getAppFn newBArgs
  cmAddSmallDecl stx (ns ++ `cellArcMutexProgBundle) (mkConst ``MiniRust.Poly.PolyBundle) progBundleExpr

  let some (.defnInfo cInfo) := (← getEnv).find? (ns ++ `cell_arc_mutexCrate)
    | throwError "define_cm_small_witnesses: missing cell_arc_mutexCrate"
  let cArgs := cInfo.value.getAppArgs
  let (cTys5, cFns6, cGls7, cTrs8, cImp9) ← liftTermElabM do
    let t5 ← cmSliceArrayExpr cArgs[5]! 64
    let f6 ← cmSliceArrayExpr cArgs[6]! 64
    let g7 ← cmSliceArrayExpr cArgs[7]! 64
    let tr8 ← cmSliceArrayExpr cArgs[8]! 64
    let im9 ← cmSliceArrayExpr cArgs[9]! 64
    return (t5, f6, g7, tr8, im9)
  let newCArgs := cArgs.set! 5 cTys5 |>.set! 6 cFns6 |>.set! 7 cGls7 |>.set! 8 cTrs8 |>.set! 9 cImp9
  cmAddSmallDecl stx (ns ++ `cellArcMutexProgCrate) (mkConst ``MiniRust.LLBC.Crate)
    (mkAppN cInfo.value.getAppFn newCArgs)
  let fdOptElems := cmCollectListElems (cFns6.getArg! 1)
  let fdSpecs : List (Nat × Lean.Name) :=
    [(0, `tryAcquireLockFd), (1, `releaseLockFd),
     (2, `cellAliasSumFd), (3, `arcPureSumFd), (4, `mutexBumpStaticFd),
     (5, `mutexLocalIntoInnerFd), (6, `mainFd), (7, `printFd),
     (10, `spinMutexNewFd), (11, `spinMutexLockFd), (12, `spinMutexIntoInnerFd),
     (13, `spinMutexGuardDerefFd), (14, `spinMutexGuardDerefMutFd), (15, `spinMutexGuardDropFd),
     (18, `cellSetFd), (19, `cellGetFd),
     (20, `arcNewFd), (21, `arcCloneFd), (22, `arcDerefFd),
     (23, `cellNewFd), (24, `spinMutexDropGlueFd),
     (32, `spinMutexGuardDropGlueFd), (56, `arcDropGlueFd)]
  for (idx, nm) in fdSpecs do
    let optE := fdOptElems[idx]!
    if !optE.isAppOfArity ``Option.some 2 then
      throwError "define_cm_small_witnesses: funDecls[{idx}] is not `some fd`"
    cmAddSmallDecl stx (ns ++ nm) (mkConst ``MiniRust.LLBC.FunDecl) (optE.getArg! 1)

  let pfElems := cmCollectListElems (fn13.getArg! 1)
  let pfSpecs : List (Nat × Lean.Name) :=
    [(0, `tryAcquireLockPf), (1, `releaseLockPf),
     (2, `cellAliasSumPf), (3, `arcPureSumPf), (4, `mutexBumpStaticPf),
     (5, `mutexLocalIntoInnerPf), (6, `mainPf),
     (10, `spinMutexNewPf), (11, `spinMutexLockPf), (12, `spinMutexIntoInnerPf),
     (13, `spinMutexGuardDerefPf), (14, `spinMutexGuardDerefMutPf), (15, `spinMutexGuardDropPf),
     (18, `cellSetPf), (19, `cellGetPf),
     (20, `arcNewPf), (21, `arcClonePf), (22, `arcDerefPf),
     (23, `cellNewPf), (24, `spinMutexDropGluePf),
     (32, `spinMutexGuardDropGluePf), (56, `arcDropGluePf)]
  for (fid, nm) in pfSpecs do
    let envCur ← getEnv
    let mut found? : Option Expr := none
    for pfE in pfElems do
      if found?.isNone then
        let idE := pfE.getAppArgs[0]!
        if cmExtractNatLit? idE == some fid then
          found? := some pfE
        else
          if let .ok (.lit (.natVal n)) := Lean.Kernel.whnf envCur {} idE then
            if n == fid then found? := some pfE
    let some pfExpr := found?
      | throwError "define_cm_small_witnesses: missing PolyFunction {fid}"
    cmAddSmallDecl stx (ns ++ nm) (mkConst ``MiniRust.Poly.PolyFunction) pfExpr

elab stx:"cm_def_kernel_fn_name " id:ident " := " optTerm:term : command =>
  Command.liftTermElabM do
    let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.FnName)
    let optE ← Term.elabTerm optTerm (some optTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let optE ← instantiateMVars optE
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} optE with
      | .ok w => pure w
      | .error err => throwError "cm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if !w.isAppOfArity ``Option.some 2 then
      throwError "cm_def_kernel_fn_name: `{optTerm}` did not reduce to `some fnName`"
    let fnW ← match Lean.Kernel.whnf env {} (w.getAppArgs[1]!) with
      | .ok fw => pure fw
      | .error err => throwError "cm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let nmW ← match Lean.Kernel.whnf env {} fnW.appArg! with
      | .ok nw => pure nw
      | .error err => throwError "cm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let natW ← match Lean.Kernel.whnf env {} (mkApp (mkConst ``UInt32.toNat) nmW.appArg!) with
      | .ok nw => pure nw
      | .error err => throwError "cm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let .lit (.natVal n) := natW
      | throwError "cm_def_kernel_fn_name: expected Nat literal, got {natW}"
    let valExpr := mkApp (mkConst ``MiniRust.FnName.mk)
      (mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n))
    let fullName := (← getCurrNamespace) ++ id.getId
    addDecl (.defnDecl
      { name := fullName, levelParams := [], type := mkConst ``MiniRust.FnName,
        value := valExpr, hints := .abbrev, safety := .safe })
    modifyEnv (Lean.addNoncomputable · fullName)
    addDeclarationRangesFromSyntax fullName stx

end SmallWitnessElab

define_cm_small_witnesses

noncomputable section

/-! ## Section 1: Focused `cellArcMutexProgBundle`, `InitOk`, `OracleValid`, & `ProgCtx` -/

private def cmCheckInitOkRest (T : Type) [Target T] (prog : Program) : Bool :=
  !(Target.ptrSize T).isZero &&
  Target.validSize T Size.ZERO &&
  prog.globals.entries.all (fun (_, g) => Target.validSize T ⟨g.bytes.length⟩) &&
  mapEntriesUnique prog.globals.entries &&
  mapEntriesUnique prog.functions.entries &&
  mapEntriesUnique prog.vtables.entries &&
  match prog.functions.get prog.start with
  | some fn =>
    match fn.locals.get fn.ret with
    | some ret_ty => runPanic (checkAbiCompatibility MiniRust.unitTy ret_ty) == .ok true
    | none => false
  | none => false

private theorem cm_initOk_of_wfFuel (prog : Program)
    (h1 : MiniRust.Poly.checkProgramWfFuel X86_64 prog 128 = true)
    (h2 : cmCheckInitOkRest X86_64 prog = true) :
    prog.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (prog.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 prog 128 h1, Bool.true_and]
  exact h2

theorem cell_arc_mutexMonoProg_initOk : cell_arc_mutexMonoProg.InitOk X86_64 = true :=
  cm_initOk_of_wfFuel cell_arc_mutexMonoProg (by decide +kernel) (by decide +kernel)

theorem cellArcMutexProgBundle_withFreshClosures_eq :
    cellArcMutexProgBundle.withFreshClosures = cellArcMutexProgBundle := by
  have hpo : computePointeeOnlyClosure cellArcMutexProgBundle.polyTypes cellArcMutexProgBundle.adts
      cellArcMutexProgBundle.oracle = cellArcMutexProgBundle.pointeeOnlyClosure := by decide +kernel
  have hrc : computeReprCEnumClosure cellArcMutexProgBundle.polyTypes cellArcMutexProgBundle.adts =
      cellArcMutexProgBundle.reprCEnumClosure := by decide +kernel
  have hpoB : (!cellArcMutexProgBundle.pointeeOnlyClosure.isEmpty) =
      cellArcMutexProgBundle.hasPointeeOnly := by decide +kernel
  have hrcB : (!cellArcMutexProgBundle.reprCEnumClosure.isEmpty) =
      cellArcMutexProgBundle.hasReprCEnum := by decide +kernel
  unfold PolyBundle.withFreshClosures
  dsimp only
  rw [hpo, hrc, hpoB, hrcB]

theorem cellArcMutexProgBundle_oracleValid :
    OracleValid X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    dsimp only
    rw [cellArcMutexProgBundle_withFreshClosures_eq, Bool.and_eq_true]
    exact ⟨by aeneas_kernel_cbv, by aeneas_kernel_cbv⟩)

theorem cellArcMutexProgBundle_polyTysWf :
    BundlePolyTysWf X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle :=
  @checkBundlePolyTysWfBool_sound X86_64 _ cell_arc_mutexMonoProg cellArcMutexProgBundle (by decide +kernel)
theorem cellArcMutexProgBundle_noCycleStubs : OracleNoCycleStubs cellArcMutexProgBundle :=
  @oracleNoCycleStubs_of_all cellArcMutexProgBundle (by decide +kernel)
private theorem cellArcMutexProgBundle_allPolyAdtClauses :
    checkAllPolyAdtClausesBool cellArcMutexProgBundle = true := by decide +kernel
section OracleExactM83

private def cmCheckAllDeclEntriesSame (bundle : PolyBundle) (subDecl : Nat) : Bool :=
  match bundle.oracle.entries.filter (·.declId == subDecl) with
  | [] => true
  | e0 :: rest => rest.all fun e => e.monoTy == e0.monoTy && e.pointeeInfo == e0.pointeeInfo

private theorem cm_allDeclEntriesSame_agree {bundle : PolyBundle} {subDecl : Nat} {e₁ e₂ : OracleEntry}
    (hu : cmCheckAllDeclEntriesSame bundle subDecl = true)
    (hm₁ : e₁ ∈ bundle.oracle.entries ∧ e₁.declId = subDecl)
    (hm₂ : e₂ ∈ bundle.oracle.entries ∧ e₂.declId = subDecl) :
    e₁.monoTy = e₂.monoTy ∧ e₁.pointeeInfo = e₂.pointeeInfo := by
  unfold cmCheckAllDeclEntriesSame at hu
  have hf₁ : e₁ ∈ bundle.oracle.entries.filter (·.declId == subDecl) :=
    List.mem_filter.mpr ⟨hm₁.1, beq_iff_eq.mpr hm₁.2⟩
  have hf₂ : e₂ ∈ bundle.oracle.entries.filter (·.declId == subDecl) :=
    List.mem_filter.mpr ⟨hm₂.1, beq_iff_eq.mpr hm₂.2⟩
  cases hflt : bundle.oracle.entries.filter (·.declId == subDecl) with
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

private theorem cm_subAdtEntriesUnique_agree {bundle : PolyBundle} {subDecl : Nat}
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

private theorem cm_oracle_lookup?_mem {oracle : LayoutOracle} {declId : Nat}
    {typeArgs : List MiniRust.Ty} {constArgs : List Int} {typeArgPointees : List PointeeInfo}
    {traitArgs : List ResolvedTraitRef} {typeArgPointeeOnly : List Bool}
    {typeArgNicheTrees : List ReprCNicheTree}
    {typeArgDynAssocs : List (List (Nat × Nat × List Nat × Option DynAssocVal))}
    {typeArgDynAssocArgKeys : List (List (Option DynTraitArgKey))}
    {typeArgDynAssocValKeys : List (List NominalTyKey)}
    {typeArgNominalKeys : List NominalTyKey}
    {typeArgRawMarkers : List (Option (Bool × Bool))} {entryOut : OracleEntry}
    (hl : oracle.lookup? declId typeArgs constArgs typeArgPointees traitArgs typeArgPointeeOnly
      typeArgNicheTrees typeArgDynAssocs typeArgDynAssocArgKeys typeArgDynAssocValKeys
      typeArgNominalKeys typeArgRawMarkers = some entryOut) :
    entryOut ∈ oracle.entries ∧ entryOut.declId = declId ∧ entryOut.typeArgs = typeArgs := by
  unfold LayoutOracle.lookup? at hl
  cases hf : oracle.entries.find? (fun x => x.matchesKey declId typeArgs constArgs typeArgPointees
      traitArgs typeArgPointeeOnly typeArgNicheTrees typeArgDynAssocs typeArgDynAssocArgKeys
      typeArgDynAssocValKeys typeArgNominalKeys typeArgRawMarkers) with
  | some e0 =>
    rw [hf] at hl; injection hl with h_eq; subst h_eq
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    unfold OracleEntry.matchesKey at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨hm, hk.1.1.1.1.1.1.1.1.1.1.1, hk.1.1.1.1.1.1.1.1.1.1.2⟩
  | none =>
    rw [hf] at hl; dsimp only at hl
    cases hc : oracle.entries.filter (fun x => x.matchesKeyDestructCompat declId typeArgs constArgs
        typeArgPointees traitArgs typeArgPointeeOnly typeArgNicheTrees typeArgDynAssocs
        typeArgDynAssocArgKeys typeArgDynAssocValKeys typeArgNominalKeys typeArgRawMarkers) with
    | nil => rw [hc] at hl; cases hl
    | cons e0 rest =>
      rw [hc] at hl; simp only [] at hl
      have heq_out : e0 = entryOut := by
        revert hl; generalize (rest.all _) = okAll; intro hl
        cases okAll <;> simp at hl; exact hl
      have hm0 : e0 ∈ e0 :: rest := List.mem_cons_self ..
      rw [← hc] at hm0
      obtain ⟨hm, hk⟩ := List.mem_filter.mp hm0
      unfold OracleEntry.matchesKeyDestructCompat at hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [← heq_out]
      exact ⟨hm, hk.1.1.1.1.1.1.1.1.1.1.1, hk.1.1.1.1.1.1.1.1.1.1.2⟩

private theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = .ok v) : ∃ a, m = .ok a ∧ f a = .ok v := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem cm_except_ite_throw_ok {ε α : Type} {c : Bool} {msg : ε} {k : Except ε α} {v : α}
    (h : (if c then Except.error msg else k) = .ok v) : k = .ok v := by
  cases c with | true => cases h | false => exact h

private theorem cm_except_ite_cases_ok {ε α : Type} {c : Prop} [Decidable c] {t f : Except ε α} {v : α}
    (h : (if c then t else f) = .ok v) : t = .ok v ∨ f = .ok v := by
  split at h; { exact Or.inl h }; { exact Or.inr h }

private theorem cm_scalarResolved_ok {ty : MiniRust.Ty} {inh : Bool} {r : ResolvedTy}
    (hr : ((do
      let some layout := ty.layout? X86_64 | throw s!"cannot compute layout for {repr ty}"
      return ({ ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy)) : Except String ResolvedTy) = .ok r) :
    ∃ layout, ty.layout? X86_64 = some layout ∧
      r = { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } := by
  cases hlay : ty.layout? X86_64 with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay => simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr; exact ⟨lay, rfl, hr.symm⟩

private theorem cm_resolvePoly?_typeVar0_eq {b : PolyBundle}
    {env : MonoEnv} {fid idx : Nat} {allowPo needSt needNt : Bool} {fuel : Nat} {rArg r : ResolvedTy}
    (hgp : getPolyTy? b fid = .ok (.TypeVar 0 idx))
    (harg : env.tyArgs[idx]? = some rArg)
    (hr : MiniRust.Poly.resolvePoly? X86_64 b env fid allowPo (fuel + 1) needSt needNt = .ok r) :
    r.ty = rArg.ty ∧ r.pointee = rArg.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hgp] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  have hd0 : ((0 : Nat) != 0) = false := rfl
  rw [hd0] at hr; simp only [Bool.false_eq_true, ↓reduceIte, harg] at hr
  cases hpo : (rArg.isPointeeOnly && !allowPo) <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at hr
  cases hr; exact ⟨rfl, rfl⟩

private theorem cm_resolvePoly?_rawPtr_same_mk {b : PolyBundle}
    {env₁ env₂ : MonoEnv} {fid inner : Nat} {mk : PointerMetaKind}
    {allowPo needSt₁ needNt₁ needSt₂ needNt₂ : Bool} {fuel : Nat} {r₁ r₂ : ResolvedTy}
    (hgp : getPolyTy? b fid = .ok (.RawPtr inner))
    (hmk₁ : MiniRust.Poly.resolveMetaKind? X86_64 b env₁ inner fuel = .ok mk)
    (hmk₂ : MiniRust.Poly.resolveMetaKind? X86_64 b env₂ inner fuel = .ok mk)
    (hr₁ : MiniRust.Poly.resolvePoly? X86_64 b env₁ fid allowPo (fuel + 1) needSt₁ needNt₁ = .ok r₁)
    (hr₂ : MiniRust.Poly.resolvePoly? X86_64 b env₂ fid allowPo (fuel + 1) needSt₂ needNt₂ = .ok r₂) :
    r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
  rw [hgp] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
  rw [hmk₁] at hr₁; rw [hmk₂] at hr₂
  obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
  obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
  obtain ⟨lay₁, hlay₁, rfl⟩ := cm_scalarResolved_ok hsr₁
  obtain ⟨lay₂, hlay₂, rfl⟩ := cm_scalarResolved_ok hsr₂
  have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
  subst hlay_eq
  injection hv₁ with hv₁'; injection hv₂ with hv₂'
  rw [← hv₁', ← hv₂']; exact ⟨rfl, rfl⟩

private theorem cm_resolvePoly?_adt1_oracle_entry {b : PolyBundle}
    {env : MonoEnv} {fid subId t0 : Nat}
    {trArgs : List TraitRefId} {subAdt : PolyAdtDecl} {allowPo needSt needNt : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (hgp : getPolyTy? b fid = .ok (.Adt subId [t0] [] trArgs))
    (hadt : findAdt? b subId = .ok subAdt)
    (hnotAlias : !isAliasAdtKind subAdt.kind = true)
    (hr : MiniRust.Poly.resolvePoly? X86_64 b env fid allowPo (fuel + 1) needSt needNt = .ok r) :
    ∃ e pi rArg, e ∈ b.oracle.entries ∧ e.declId = subId ∧ e.pointeeInfo = some pi ∧
      MiniRust.Poly.resolvePoly? X86_64 b env t0 (allowPo || !adtUsesTypeVarByValue b subAdt 0) fuel
        (needSt && b.hasPointeeOnly && adtUsesTypeVarByValue b subAdt 0 (includeZeroArray := true)) true = .ok rArg ∧
      e.typeArgs = [rArg.ty] ∧ r.ty = e.monoTy ∧ r.pointee = pi := by
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hgp] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  rw [hadt] at hr
  have hzip1 : ([t0] : List PolyTyId).zipIdx = [(t0, 0)] := rfl
  rw [hzip1] at hr
  simp only [forIn, List.forIn'_cons, List.forIn'_nil, bind, Except.bind, Pure.pure, Except.pure] at hr
  cases hrArg : MiniRust.Poly.resolvePoly? X86_64 b env t0 (allowPo || !adtUsesTypeVarByValue b subAdt 0) fuel
      (needSt && b.hasPointeeOnly && adtUsesTypeVarByValue b subAdt 0 (includeZeroArray := true)) true with
  | error _ =>
    rw [hrArg] at hr; dsimp only at hr
    obtain ⟨_, hbad, _⟩ := except_bind_ok hr
    obtain ⟨_, hbad, _⟩ := except_bind_ok hbad
    rcases cm_except_ite_cases_ok hbad with h1 | h1
    · revert h1; split <;> (intro h2; cases h2)
    · cases h1
  | ok rArg =>
    rw [hrArg] at hr; simp only [List.nil_append] at hr
    obtain ⟨_, _, hr⟩ := except_bind_ok hr
    cases hk : subAdt.kind with
    | Alias _ => rw [hk] at hnotAlias; cases hnotAlias
    | Struct _ | Union _ | Enum _ | Opaque =>
      rw [hk] at hr; dsimp only [List.map] at hr
      have hr1 := cm_except_ite_throw_ok hr
      cases hl : b.oracle.lookup? subId [rArg.ty] [] [rArg.pointee] _ [rArg.isPointeeOnly]
          (normNicheTrees [rArg.nicheTree]) (normDynAssocs [rArg.dynAssocs])
          (normDynAssocArgKeysList [rArg.dynAssocArgKeys]) [rArg.dynAssocValKeys]
          [rArg.nominalKey] (normRawMarkers [rArg.rawMarkersOpt]) with
      | some e =>
        rw [hl] at hr1; dsimp only at hr1
        obtain ⟨hmem, hdecl, hta⟩ := cm_oracle_lookup?_mem hl
        have hr2 := cm_except_ite_throw_ok hr1
        cases hpi : e.pointeeInfo with
        | none => rw [hpi] at hr2; cases hr2
        | some pi =>
          rw [hpi] at hr2
          have hgoal : r.ty = e.monoTy ∧ r.pointee = pi := by
            rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
            · injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
            · rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
              · injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
              · rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
                · rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
                  · simp only [List.head?_cons] at hr2; injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
                  · first
                    | (obtain ⟨_, _, hr3⟩ := except_bind_ok hr2; injection hr3 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩)
                    | (injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩)
                · injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
          exact ⟨e, pi, rArg, hmem, hdecl, hpi, rfl, hta, hgoal.1, hgoal.2⟩
      | none =>
        rw [hl] at hr1; dsimp only at hr1
        have hr2 := cm_except_ite_throw_ok hr1
        obtain ⟨_, _, hr3⟩ := except_bind_ok hr2
        rcases cm_except_ite_cases_ok hr3 with h4 | h4
        · first
          | (obtain ⟨_, _, h4⟩ := except_bind_ok h4; revert h4; split <;> (intro h5; cases h5))
          | (unfold Except.map.match_1 at h4; dsimp only [forIn, List.forIn', List.forIn'.loop, Pure.pure, Except.pure] at h4; revert h4; split <;> (intro h5; cases h5))
        · revert h4; split <;> (intro h5; cases h5)

private theorem cm_resolvePoly?_adt_any_oracle_entry {b : PolyBundle}
    {env : MonoEnv} {fid subId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {subAdt : PolyAdtDecl} {allowPo needSt needNt : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (hgp : getPolyTy? b fid = .ok (.Adt subId tArgs cArgs trArgs))
    (hadt : findAdt? b subId = .ok subAdt)
    (hnotAlias : !isAliasAdtKind subAdt.kind = true)
    (hr : MiniRust.Poly.resolvePoly? X86_64 b env fid allowPo (fuel + 1) needSt needNt = .ok r) :
    ∃ e pi, e ∈ b.oracle.entries ∧ e.declId = subId ∧ e.pointeeInfo = some pi ∧
      r.ty = e.monoTy ∧ r.pointee = pi := by
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hgp] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  rw [hadt] at hr
  obtain ⟨rTys, _, hr⟩ := except_bind_ok hr
  obtain ⟨mConsts, _, hr⟩ := except_bind_ok hr
  obtain ⟨trp, _, hr⟩ := except_bind_ok hr
  cases hk : subAdt.kind with
  | Alias _ => rw [hk] at hnotAlias; cases hnotAlias
  | Struct _ | Union _ | Enum _ | Opaque =>
    rw [hk] at hr; dsimp only [List.map] at hr
    have hr1 := cm_except_ite_throw_ok hr
    cases hl : b.oracle.lookup? subId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) trp.1
        (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
        (normDynAssocs (rTys.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
        (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
        (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
    | some e =>
      rw [hl] at hr1; dsimp only at hr1
      obtain ⟨hmem, hdecl, _⟩ := cm_oracle_lookup?_mem hl
      have hr2 := cm_except_ite_throw_ok hr1
      cases hpi : e.pointeeInfo with
      | none => rw [hpi] at hr2; cases hr2
      | some pi =>
        rw [hpi] at hr2
        have hgoal : r.ty = e.monoTy ∧ r.pointee = pi := by
          rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
          · injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
          · rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
            · injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
            · rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
              · rcases cm_except_ite_cases_ok hr2 with hr2 | hr2
                · cases hhd : rTys.head? <;> simp only [hhd] at hr2 <;>
                    (injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩)
                · first
                  | (obtain ⟨_, _, hr3⟩ := except_bind_ok hr2; injection hr3 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩)
                  | (injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩)
              · injection hr2 with hr'; rw [← hr']; exact ⟨rfl, rfl⟩
        exact ⟨e, pi, hmem, hdecl, hpi, hgoal.1, hgoal.2⟩
    | none =>
      rw [hl] at hr1; dsimp only at hr1
      have hr2 := cm_except_ite_throw_ok hr1
      obtain ⟨_, _, hr3⟩ := except_bind_ok hr2
      rcases cm_except_ite_cases_ok hr3 with h4 | h4
      · first
        | (obtain ⟨_, _, h4⟩ := except_bind_ok h4; revert h4; split <;> (intro h5; cases h5))
        | (unfold Except.map.match_1 at h4; dsimp only [forIn, List.forIn', List.forIn'.loop, Pure.pure, Except.pure] at h4; revert h4; split <;> (intro h5; cases h5))
      · revert h4; split <;> (intro h5; cases h5)

private theorem cm_destructCompat_impl_left {id1 : Nat} {ts1 : List ResolvedTy}
    {cs1 : List Int} {trs1 : List ResolvedTraitRef} {b : ResolvedTraitRef}
    (h : (ResolvedTraitRef.Impl id1 ts1 cs1 trs1).destructCompat b = true) :
    b = .NoopDestruct ∨ b = .UnknownDestruct ∨
      ∃ ts2 cs2 trs2, b = .Impl id1 ts2 cs2 trs2 := by
  cases b with
  | NoopDestruct => exact Or.inl rfl
  | UnknownDestruct => exact Or.inr (Or.inl rfl)
  | Impl id2 ts2 cs2 trs2 =>
    unfold ResolvedTraitRef.destructCompat at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1.1.1]
    exact Or.inr (Or.inr ⟨ts2, cs2, trs2, rfl⟩)
  | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ | UnsupportedDynAssocBound _ =>
    unfold ResolvedTraitRef.destructCompat at h
    simp [BEq.beq, ResolvedTraitRef.beq] at h

private theorem cm_resolvePoly?_traitType_impl_oracle_entry {b : PolyBundle}
    {env : MonoEnv} {fid trId assocId cid ptid implId0 assocPolyTy subId : Nat}
    {tA : List PolyTyId} {cA : List PolyConst} {trA : List TraitRefId}
    {ts0 : List ResolvedTy} {cs0 : List Int} {trs0 : List ResolvedTraitRef}
    {timpl : PolyTraitImpl} {subAdt : PolyAdtDecl}
    {allowPo needSt needNt : Bool} {fuel : Nat} {r : ResolvedTy}
    (hgp : getPolyTy? b fid = .ok (.TraitType trId assocId [] [] []))
    (hclause : getTraitRefDef? b trId = .ok (.Clause 0 cid ptid))
    (hcompat : env.traitArgs[cid]? = some (.Impl implId0 ts0 cs0 trs0) ∨
      ∃ rtr, env.traitArgs[cid]? = some rtr ∧
        (ResolvedTraitRef.Impl implId0 ts0 cs0 trs0).destructCompat rtr = true)
    (himpl : findTraitImpl? b implId0 = .ok timpl)
    (hassoc : timpl.types.find? (fun p => p.1 == assocId) = some (assocId, assocPolyTy))
    (hgp_ap : getPolyTy? b assocPolyTy = .ok (.Adt subId tA cA trA))
    (hadt : findAdt? b subId = .ok subAdt)
    (hnotAlias : !isAliasAdtKind subAdt.kind = true)
    (hr : MiniRust.Poly.resolvePoly? X86_64 b env fid allowPo (fuel + 2) needSt needNt = .ok r) :
    ∃ e pi, e ∈ b.oracle.entries ∧ e.declId = subId ∧ e.pointeeInfo = some pi ∧
      r.ty = e.monoTy ∧ r.pointee = pi := by
  have ⟨rtr, hget, hcase⟩ : ∃ rtr, env.traitArgs[cid]? = some rtr ∧
      (rtr = .NoopDestruct ∨ rtr = .UnknownDestruct ∨ ∃ ts2 cs2 trs2, rtr = .Impl implId0 ts2 cs2 trs2) := by
    rcases hcompat with hget | ⟨rtr, hget, hdc⟩
    · exact ⟨_, hget, Or.inr (Or.inr ⟨ts0, cs0, trs0, rfl⟩)⟩
    · exact ⟨rtr, hget, cm_destructCompat_impl_left hdc⟩
  unfold MiniRust.Poly.resolvePoly? at hr
  rw [hgp] at hr; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr
  have htr : MiniRust.Poly.resolveTraitRef? X86_64 b env trId (fuel + 1) = .ok rtr := by
    unfold MiniRust.Poly.resolveTraitRef? MiniRust.Poly.resolveTraitRefWithParents?
    rw [hclause]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    have hd0 : ((0 : Nat) != 0) = false := rfl
    rw [hd0]; simp only [Bool.false_eq_true, ↓reduceIte, hget]
  rw [htr] at hr; dsimp only at hr
  rcases hcase with rfl | rfl | ⟨ts2, cs2, trs2, rfl⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at hr
  · simp [throw, throwThe, MonadExceptOf.throw] at hr
  · dsimp only at hr
    rw [himpl] at hr; dsimp only [bind, Except.bind] at hr
    rw [hassoc] at hr
    dsimp only [forIn, List.forIn', List.forIn'.loop, List.forIn_nil, Pure.pure, Except.pure, bind, Except.bind] at hr
    exact cm_resolvePoly?_adt_any_oracle_entry hgp_ap hadt hnotAlias hr

private def cmCheckFieldCoherent (bundle : PolyBundle) (entry : OracleEntry) : Nat → PolyTyId → Bool
  | 0 => fun _ => false
  | fuel + 1 => fun fid =>
    match getPolyTy? bundle fid with
    | .error _ => false
    | .ok pdef =>
      match pdef with
      | .TypeVar d idx => d == 0 && decide (idx < entry.typeArgs.length)
      | .Pattern base _ => cmCheckFieldCoherent bundle entry fuel base
      | .Ref _ inner => cmCheckFieldCoherent bundle entry fuel inner
      | .RawPtr inner =>
        match getPolyTy? bundle inner with
        | .ok (.TypeVar d idx) => d == 0 && decide (idx < entry.typeArgs.length)
        | .ok (.Adt subId sTys _ _) =>
          match findAdt? bundle subId with
          | .ok subAdt =>
            match subAdt.ptrMetadata with
            | some .None => true
            | some (.InheritFrom inhTy) =>
              match getPolyTy? bundle inhTy with
              | .ok (.TypeVar d0 vid) =>
                d0 == 0 &&
                match sTys[vid]? with
                | some argId =>
                  match getPolyTy? bundle argId with
                  | .ok (.TypeVar d idx) => d == 0 && decide (idx < entry.typeArgs.length)
                  | _ => false
                | none => false
              | _ => false
            | _ => false
          | .error _ => false
        | _ => false
      | .Adt subId subTys cs _ =>
        cs.isEmpty &&
        match findAdt? bundle subId with
        | .error _ => false
        | .ok subAdt =>
          !isAliasAdtKind subAdt.kind &&
          (cmCheckAllDeclEntriesSame bundle subId ||
           match subTys with
           | [t0] =>
             match getPolyTy? bundle t0 with
             | .ok (.Int it) => checkSubAdtEntriesUnique bundle subId [.Int it]
             | .ok (.TypeVar d idx) =>
               d == 0 && match entry.typeArgs[idx]? with
               | some mTy => checkSubAdtEntriesUnique bundle subId [mTy]
               | none => false
             | .ok (.TraitType trId assocId extraTys extraConsts extraTrs) =>
               extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty &&
               match getTraitRefDef? bundle trId with
               | .ok (.Clause d cid _) =>
                 d == 0 &&
                 match entry.resolvedTraitArgs[cid]? with
                 | some (.Impl implId _ _ _) =>
                   match findTraitImpl? bundle implId with
                   | .ok timpl =>
                     match timpl.types.find? (·.1 == assocId) with
                     | some ap =>
                       match getPolyTy? bundle ap.2 with
                       | .ok (.Adt aId _ _ _) =>
                         match findAdt? bundle aId with
                         | .ok aAdt =>
                           !isAliasAdtKind aAdt.kind && cmCheckAllDeclEntriesSame bundle aId &&
                           match bundle.oracle.entries.filter (·.declId == aId) with
                           | eA :: _ => checkSubAdtEntriesUnique bundle subId [eA.monoTy]
                           | [] => false
                         | .error _ => false
                       | _ => false
                     | none => false
                   | .error _ => false
                 | _ => false
               | _ => false
             | _ => false
           | _ => false)
      | _ => false

private def cmCheckOracleEntriesExactBool (prog : Program) (bundle : PolyBundle) : Bool :=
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
       | .Struct fs | .Union fs => fs.all (cmCheckFieldCoherent bundle entry 6)
       | .Enum vs => vs.all fun (_, _, fs) => fs.all (cmCheckFieldCoherent bundle entry 6)
       | .Opaque | .Alias _ => true)

private theorem cm_checkResolvedTyWfSimple_sound {prog : Program} {r : ResolvedTy}
    (h : checkResolvedTyWfSimple X86_64 prog r = true) :
    ResolvedTyWf X86_64 prog r := by
  unfold checkResolvedTyWfSimple at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨MiniRust.Poly.checkTyWfFuel_sound X86_64 prog r.ty 128 h1, h2,
    MiniRust.Poly.checkPointeeInfoWfFuel_sound X86_64 prog r.pointee 128 h3, ?_⟩
  rw [h4]; trivial

private theorem cm_checkResolvedTraitRefWfFuel_sound {prog : Program} :
    ∀ (fuel : Nat) (tr : ResolvedTraitRef),
      checkResolvedTraitRefWfFuel X86_64 prog fuel tr = true →
      ResolvedTraitRefWf X86_64 prog tr
  | 0, _, h => by cases h
  | _ + 1, .NoopDestruct, _ => by unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
  | _ + 1, .UnknownDestruct, _ => by unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
  | _ + 1, .UnsupportedDynAssocBound _, _ => by unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
  | _ + 1, .Builtin _ assocs _, h => by
    simp only [checkResolvedTraitRefWfFuel, List.all_eq_true] at h
    unfold ResolvedTraitRefWf ResolvedTraitRefAll
    exact fun p hp => cm_checkResolvedTyWfSimple_sound (h p hp)
  | fuel + 1, .Impl _ tys _ trs, h => by
    simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    exact ⟨fun r hr => cm_checkResolvedTyWfSimple_sound (h.1 r hr),
      fun sub hsub => cm_checkResolvedTraitRefWfFuel_sound fuel sub (h.2 sub hsub)⟩
  | _ + 1, .Dyn _ tys _ dynAssocs _ _ _ _ _, h => by
    simp only [checkResolvedTraitRefWfFuel, Bool.and_eq_true, List.all_eq_true] at h
    unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]
    refine ⟨fun r hr => cm_checkResolvedTyWfSimple_sound (h.1 r hr), fun p hp r hr => ?_⟩
    have hd := h.2 p hp; rw [hr] at hd; exact cm_checkResolvedTyWfSimple_sound hd

private theorem cm_list_getElem?_zip_of_some {α β : Type} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β},
      xs[i]? = some a → ys[i]? = some b → (xs.zip ys)[i]? = some (a, b)
  | [], _, _, _, _, hx, _ => by simp at hx
  | _, [], _, _, _, _, hy => by simp at hy
  | _ :: _, _ :: _, 0, _, _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; simp [hx, hy]
  | _ :: _, _ :: _, _ + 1, _, _, hx, hy => by
    simp only [List.getElem?_cons_succ] at hx hy
    simpa [List.zip_cons_cons] using cm_list_getElem?_zip_of_some hx hy

private theorem cmCheckFieldCoherent_sound {bundle : PolyBundle} {entry : OracleEntry}
    {rTys rTys' : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (htys_eq : entry.typeArgs = rTys.map (·.ty))
    (hprime_len : rTys'.length = rTys.length)
    (hprime_ty : ∀ i (hi : i < rTys.length), (rTys'[i]'(hprime_len ▸ hi)).ty = (rTys[i]'hi).ty ∧
      (rTys'[i]'(hprime_len ▸ hi)).pointee = (rTys[i]'hi).pointee)
    (htr_len : entry.resolvedTraitArgs.length = rTraits.length)
    (htr_zip : (entry.resolvedTraitArgs.zip rTraits).all (fun (a, b) => a.destructCompat b) = true) :
    ∀ (cfuel : Nat) (k : Nat) (fid : PolyTyId) {allowPo nst₁ nnt₁ nst₂ nnt₂ : Bool} {r₁ r₂ : ResolvedTy},
      cmCheckFieldCoherent bundle entry cfuel fid = true →
      MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs }
        fid allowPo (k + cfuel + 8) nst₁ nnt₁ = .ok r₁ →
      MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
        fid allowPo (k + cfuel + 8) nst₂ nnt₂ = .ok r₂ →
      r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee := by
  intro cfuel
  induction cfuel with
  | zero => simp [cmCheckFieldCoherent]
  | succ cfuel ih =>
    intro k fid allowPo nst₁ nnt₁ nst₂ nnt₂ r₁ r₂ hchk hr₁ hr₂
    have hfuel_eq : k + (cfuel + 1) + 8 = (k + cfuel + 8) + 1 := by omega
    rw [hfuel_eq] at hr₁ hr₂
    unfold cmCheckFieldCoherent at hchk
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
          obtain ⟨ht1, hp1⟩ := cm_resolvePoly?_typeVar0_eq hg (List.getElem?_eq_getElem hlt') hr₁
          obtain ⟨ht2, hp2⟩ := cm_resolvePoly?_typeVar0_eq hg (List.getElem?_eq_getElem hlt) hr₂
          obtain ⟨hte, hpe⟩ := hprime_ty idx hlt
          exact ⟨ht1.trans (hte.trans ht2.symm), hp1.trans (hpe.trans hp2.symm)⟩
      | Pattern base patOpt =>
        unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
        rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
        obtain ⟨rb₁, hrb₁, hr₁⟩ := except_bind_ok hr₁
        obtain ⟨rb₂, hrb₂, hr₂⟩ := except_bind_ok hr₂
        have hrb := ih k base hchk hrb₁ hrb₂
        cases patOpt <;> (injection hr₁ with h1; injection hr₂ with h2; rw [← h1, ← h2]; simp [hrb.1, hrb.2])
      | Ref mutbl inner =>
        unfold MiniRust.Poly.resolvePoly? at hr₁ hr₂
        rw [hg] at hr₁ hr₂; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hr₁ hr₂
        obtain ⟨rPt₁, hrPt₁, hr₁⟩ := except_bind_ok hr₁
        obtain ⟨rPt₂, hrPt₂, hr₂⟩ := except_bind_ok hr₂
        have hpt := (ih k inner hchk hrPt₁ hrPt₂).2
        rw [← hpt] at hr₂
        obtain ⟨sr₁, hsr₁, hv₁⟩ := except_bind_ok hr₁
        obtain ⟨sr₂, hsr₂, hv₂⟩ := except_bind_ok hr₂
        obtain ⟨lay₁, hlay₁, rfl⟩ := cm_scalarResolved_ok hsr₁
        obtain ⟨lay₂, hlay₂, rfl⟩ := cm_scalarResolved_ok hsr₂
        have hlay_eq : lay₁ = lay₂ := Option.some.inj (hlay₁.symm.trans hlay₂)
        subst hlay_eq
        injection hv₁ with hv₁'; injection hv₂ with hv₂'
        rw [← hv₁', ← hv₂']; exact ⟨rfl, rfl⟩
      | RawPtr inner =>
        dsimp only at hchk
        cases hgi : getPolyTy? bundle inner with
        | error _ => rw [hgi] at hchk; cases hchk
        | ok idef =>
          rw [hgi] at hchk
          cases idef with
          | TypeVar d idx =>
            dsimp only at hchk
            cases d with
            | succ _ => cases hchk
            | zero =>
              simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hchk
              have hlt : idx < rTys.length := by rw [htys_eq, List.length_map] at hchk; exact hchk
              have hlt' : idx < rTys'.length := hprime_len ▸ hlt
              have hf1 : k + cfuel + 8 = (k + cfuel + 7) + 1 := by omega
              rw [hf1] at hr₁ hr₂
              have hmk1 : MiniRust.Poly.resolveMetaKind? X86_64 bundle { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } inner ((k + cfuel + 7) + 1) =
                  .ok (rTys[idx]'hlt).pointee.layout.metaKind := by
                unfold MiniRust.Poly.resolveMetaKind?; rw [hgi]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                simp [List.getElem?_eq_getElem hlt', (hprime_ty idx hlt).2]
              have hmk2 : MiniRust.Poly.resolveMetaKind? X86_64 bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner ((k + cfuel + 7) + 1) =
                  .ok (rTys[idx]'hlt).pointee.layout.metaKind := by
                unfold MiniRust.Poly.resolveMetaKind?; rw [hgi]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                simp [List.getElem?_eq_getElem hlt]
              exact cm_resolvePoly?_rawPtr_same_mk hg hmk1 hmk2 hr₁ hr₂
          | Adt subId sTys sCs sTrs =>
            dsimp only at hchk
            cases hsa : findAdt? bundle subId with
            | error _ => rw [hsa] at hchk; cases hchk
            | ok subAdt =>
              rw [hsa] at hchk; dsimp only at hchk
              cases hpm : subAdt.ptrMetadata with
              | none => rw [hpm] at hchk; cases hchk
              | some pm =>
                rw [hpm] at hchk
                cases pm with
                | None =>
                  have hf1 : k + cfuel + 8 = (k + cfuel + 7) + 1 := by omega
                  rw [hf1] at hr₁ hr₂
                  have hmk1 : MiniRust.Poly.resolveMetaKind? X86_64 bundle { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } inner ((k + cfuel + 7) + 1) = .ok .None := by
                    unfold MiniRust.Poly.resolveMetaKind?; rw [hgi]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                    rw [hsa]; dsimp only []; rw [hpm]
                  have hmk2 : MiniRust.Poly.resolveMetaKind? X86_64 bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner ((k + cfuel + 7) + 1) = .ok .None := by
                    unfold MiniRust.Poly.resolveMetaKind?; rw [hgi]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                    rw [hsa]; dsimp only []; rw [hpm]
                  exact cm_resolvePoly?_rawPtr_same_mk hg hmk1 hmk2 hr₁ hr₂
                | Length | VTable _ => cases hchk
                | InheritFrom inhTy =>
                  dsimp only at hchk
                  cases hginh : getPolyTy? bundle inhTy with
                  | error _ => rw [hginh] at hchk; cases hchk
                  | ok inhDef =>
                    rw [hginh] at hchk
                    cases inhDef <;> try (cases hchk; done)
                    next d0 vid =>
                      cases d0 <;> try (cases hchk; done)
                      simp only [beq_self_eq_true, Bool.true_and] at hchk
                      cases hvid : sTys[vid]? with
                      | none => rw [hvid] at hchk; cases hchk
                      | some argId =>
                        rw [hvid] at hchk; dsimp only at hchk
                        cases hgarg : getPolyTy? bundle argId with
                        | error _ => rw [hgarg] at hchk; cases hchk
                        | ok argDef =>
                          rw [hgarg] at hchk
                          cases argDef <;> try (cases hchk; done)
                          next d idx =>
                            cases d <;> try (cases hchk; done)
                            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hchk
                            have hlt : idx < rTys.length := by rw [htys_eq, List.length_map] at hchk; exact hchk
                            have hlt' : idx < rTys'.length := hprime_len ▸ hlt
                            have hf2 : k + cfuel + 8 = ((k + cfuel + 6) + 1) + 1 := by omega
                            rw [hf2] at hr₁ hr₂
                            have hmk1 : MiniRust.Poly.resolveMetaKind? X86_64 bundle { tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } inner (((k + cfuel + 6) + 1) + 1) =
                                .ok (rTys[idx]'hlt).pointee.layout.metaKind := by
                              unfold MiniRust.Poly.resolveMetaKind?; rw [hgi]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                              rw [hsa]; dsimp only []; rw [hpm]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                              simp only [hginh, hvid]
                              unfold MiniRust.Poly.resolveMetaKind?; rw [hgarg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                              simp [List.getElem?_eq_getElem hlt', (hprime_ty idx hlt).2]
                            have hmk2 : MiniRust.Poly.resolveMetaKind? X86_64 bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner (((k + cfuel + 6) + 1) + 1) =
                                .ok (rTys[idx]'hlt).pointee.layout.metaKind := by
                              unfold MiniRust.Poly.resolveMetaKind?; rw [hgi]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                              rw [hsa]; dsimp only []; rw [hpm]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                              simp only [hginh, hvid]
                              unfold MiniRust.Poly.resolveMetaKind?; rw [hgarg]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
                              simp [List.getElem?_eq_getElem hlt]
                            exact cm_resolvePoly?_rawPtr_same_mk hg hmk1 hmk2 hr₁ hr₂
          | _ => cases hchk
      | Adt subId subTys cs subTrs =>
        cases cs <;> try (cases hchk; done)
        simp only [List.isEmpty_nil, Bool.true_and] at hchk
        cases hsa : findAdt? bundle subId with
        | error _ => rw [hsa] at hchk; cases hchk
        | ok subAdt =>
          rw [hsa] at hchk; dsimp only at hchk
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
          rcases hchk with ⟨hna, hsame | hsub1⟩
          · obtain ⟨e1, pi1, hm1, hd1, hp1, hr1_ty, hr1_pi⟩ := cm_resolvePoly?_adt_any_oracle_entry hg hsa hna hr₁
            obtain ⟨e2, pi2, hm2, hd2, hp2, hr2_ty, hr2_pi⟩ := cm_resolvePoly?_adt_any_oracle_entry hg hsa hna hr₂
            obtain ⟨hmty, hpi_eq⟩ := cm_allDeclEntriesSame_agree hsame ⟨hm1, hd1⟩ ⟨hm2, hd2⟩
            have hpi_inj : pi1 = pi2 := Option.some.inj (hp1.symm.trans (hpi_eq.trans hp2))
            exact ⟨hr1_ty.trans (hmty.trans hr2_ty.symm), hr1_pi.trans (hpi_inj.trans hr2_pi.symm)⟩
          · cases subTys with
            | nil => cases hsub1
            | cons t0 tsRest =>
              cases tsRest with
              | cons _ _ => cases hsub1
              | nil =>
                dsimp only at hsub1
                obtain ⟨e1, pi1, rArg1, hm1, hd1, hp1, hrArg1, hta1, hr1_ty, hr1_pi⟩ :=
                  cm_resolvePoly?_adt1_oracle_entry hg hsa hna hr₁
                obtain ⟨e2, pi2, rArg2, hm2, hd2, hp2, hrArg2, hta2, hr2_ty, hr2_pi⟩ :=
                  cm_resolvePoly?_adt1_oracle_entry hg hsa hna hr₂
                cases hgt0 : getPolyTy? bundle t0 with
                | error _ => rw [hgt0] at hsub1; cases hsub1
                | ok t0def =>
                  rw [hgt0] at hsub1
                  cases t0def with
                  | Int it =>
                    have hf1 : k + cfuel + 8 = (k + cfuel + 7) + 1 := by omega
                    rw [hf1] at hrArg1 hrArg2
                    have hi1 : rArg1.ty = .Int it := by
                      unfold MiniRust.Poly.resolvePoly? at hrArg1; rw [hgt0] at hrArg1
                      dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrArg1
                      obtain ⟨v, hsr, hv⟩ := except_bind_ok hrArg1
                      obtain ⟨_, _, rfl⟩ := cm_scalarResolved_ok hsr
                      injection hv with hv'; rw [← hv']
                    have hi2 : rArg2.ty = .Int it := by
                      unfold MiniRust.Poly.resolvePoly? at hrArg2; rw [hgt0] at hrArg2
                      dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrArg2
                      obtain ⟨v, hsr, hv⟩ := except_bind_ok hrArg2
                      obtain ⟨_, _, rfl⟩ := cm_scalarResolved_ok hsr
                      injection hv with hv'; rw [← hv']
                    rw [hi1] at hta1; rw [hi2] at hta2
                    obtain ⟨hmty, hpi_eq⟩ := cm_subAdtEntriesUnique_agree hsub1 ⟨hm1, hd1, hta1⟩ ⟨hm2, hd2, hta2⟩
                    have hpi_inj : pi1 = pi2 := Option.some.inj (hp1.symm.trans (hpi_eq.trans hp2))
                    exact ⟨hr1_ty.trans (hmty.trans hr2_ty.symm), hr1_pi.trans (hpi_inj.trans hr2_pi.symm)⟩
                  | TypeVar d idx =>
                    cases d with
                    | succ _ => cases hsub1
                    | zero =>
                      simp only [beq_self_eq_true, Bool.true_and] at hsub1
                      cases hem : entry.typeArgs[idx]? with
                      | none => rw [hem] at hsub1; cases hsub1
                      | some mTy =>
                        rw [hem] at hsub1
                        have hlt : idx < rTys.length := by
                          have ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hem
                          rwa [htys_eq, List.length_map] at hlt0
                        have hlt' : idx < rTys'.length := hprime_len ▸ hlt
                        have hmTy_eq : (rTys[idx]'hlt).ty = mTy := by
                          rw [htys_eq, List.getElem?_map, List.getElem?_eq_getElem hlt] at hem
                          exact Option.some.inj hem
                        have hf1 : k + cfuel + 8 = (k + cfuel + 7) + 1 := by omega
                        rw [hf1] at hrArg1 hrArg2
                        have ha1 := (cm_resolvePoly?_typeVar0_eq hgt0 (List.getElem?_eq_getElem hlt') hrArg1).1.trans
                          ((hprime_ty idx hlt).1.trans hmTy_eq)
                        have ha2 := (cm_resolvePoly?_typeVar0_eq hgt0 (List.getElem?_eq_getElem hlt) hrArg2).1.trans hmTy_eq
                        rw [ha1] at hta1; rw [ha2] at hta2
                        obtain ⟨hmty, hpi_eq⟩ := cm_subAdtEntriesUnique_agree hsub1 ⟨hm1, hd1, hta1⟩ ⟨hm2, hd2, hta2⟩
                        have hpi_inj : pi1 = pi2 := Option.some.inj (hp1.symm.trans (hpi_eq.trans hp2))
                        exact ⟨hr1_ty.trans (hmty.trans hr2_ty.symm), hr1_pi.trans (hpi_inj.trans hr2_pi.symm)⟩
                  | TraitType trId assocId extraTys extraConsts extraTrs =>
                    cases extraTys <;> try (cases hsub1; done)
                    cases extraConsts <;> try (cases hsub1; done)
                    cases extraTrs <;> try (cases hsub1; done)
                    simp only [List.isEmpty_nil, Bool.true_and] at hsub1
                    cases hgtr : getTraitRefDef? bundle trId with
                    | error _ => rw [hgtr] at hsub1; cases hsub1
                    | ok trDef =>
                      rw [hgtr] at hsub1
                      cases trDef <;> try (cases hsub1; done)
                      next d cid ptid =>
                        cases d <;> try (cases hsub1; done)
                        simp only [beq_self_eq_true, Bool.true_and] at hsub1
                        cases hcid : entry.resolvedTraitArgs[cid]? with
                        | none => rw [hcid] at hsub1; cases hsub1
                        | some rtr =>
                          rw [hcid] at hsub1
                          cases rtr <;> try (cases hsub1; done)
                          next implId ts0 cs0 trs0 =>
                            dsimp only at hsub1
                            cases hti : findTraitImpl? bundle implId with
                            | error _ => rw [hti] at hsub1; cases hsub1
                            | ok timpl =>
                              rw [hti] at hsub1; dsimp only at hsub1
                              cases hfa : timpl.types.find? (·.1 == assocId) with
                              | none => rw [hfa] at hsub1; cases hsub1
                              | some ap =>
                                rw [hfa] at hsub1; rcases ap with ⟨aKey, assocPty⟩; dsimp only at hsub1
                                have haKey : aKey = assocId := by
                                  have hf := List.find?_some hfa; simp only [beq_iff_eq] at hf; exact hf
                                subst haKey
                                cases hgap : getPolyTy? bundle assocPty with
                                | error _ => rw [hgap] at hsub1; cases hsub1
                                | ok apdef =>
                                  rw [hgap] at hsub1
                                  cases apdef <;> try (cases hsub1; done)
                                  next aId aTys aCs aTrs =>
                                    dsimp only at hsub1
                                    cases haAdt : findAdt? bundle aId with
                                    | error _ => rw [haAdt] at hsub1; cases hsub1
                                    | ok aAdt =>
                                      rw [haAdt] at hsub1; dsimp only at hsub1
                                      simp only [Bool.and_eq_true] at hsub1
                                      rcases hsub1 with ⟨⟨hnaA, hsameA⟩, hfltOk⟩
                                      cases hfltA : bundle.oracle.entries.filter (·.declId == aId) with
                                      | nil => rw [hfltA] at hfltOk; cases hfltOk
                                      | cons eA restA =>
                                        rw [hfltA] at hfltOk
                                        have heA_mem : eA ∈ bundle.oracle.entries ∧ eA.declId = aId := by
                                          have hm : eA ∈ bundle.oracle.entries.filter (·.declId == aId) := by
                                            rw [hfltA]; exact List.mem_cons_self ..
                                          obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
                                          exact ⟨hm1, beq_iff_eq.mp hm2⟩
                                        have hcompat_ent : ({ tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } : MonoEnv).traitArgs[cid]? =
                                            some (.Impl implId ts0 cs0 trs0) ∨
                                            ∃ rtr, ({ tyArgs := rTys', constArgs := mConsts, traitArgs := entry.resolvedTraitArgs } : MonoEnv).traitArgs[cid]? = some rtr ∧
                                              (ResolvedTraitRef.Impl implId ts0 cs0 trs0).destructCompat rtr = true :=
                                          Or.inl hcid
                                        have hcompat_adt : ({ tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } : MonoEnv).traitArgs[cid]? =
                                            some (.Impl implId ts0 cs0 trs0) ∨
                                            ∃ rtr, ({ tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } : MonoEnv).traitArgs[cid]? = some rtr ∧
                                              (ResolvedTraitRef.Impl implId ts0 cs0 trs0).destructCompat rtr = true := by
                                          right
                                          have hcid_lt : cid < entry.resolvedTraitArgs.length := (List.getElem?_eq_some_iff.mp hcid).1
                                          have hcid_lt' : cid < rTraits.length := htr_len ▸ hcid_lt
                                          let rtr2 := rTraits[cid]'hcid_lt'
                                          have hget2 : rTraits[cid]? = some rtr2 := List.getElem?_eq_getElem hcid_lt'
                                          have hmem_zip : (ResolvedTraitRef.Impl implId ts0 cs0 trs0, rtr2) ∈
                                              entry.resolvedTraitArgs.zip rTraits :=
                                            List.mem_of_getElem? (cm_list_getElem?_zip_of_some hcid hget2)
                                          have hz := htr_zip; rw [List.all_eq_true] at hz
                                          exact ⟨rtr2, hget2, hz _ hmem_zip⟩
                                        have hf2 : k + cfuel + 8 = (k + cfuel + 6) + 2 := by omega
                                        rw [hf2] at hrArg1 hrArg2
                                        obtain ⟨eA1, _, hmA1, hdA1, _, hrA1_ty, _⟩ :=
                                          cm_resolvePoly?_traitType_impl_oracle_entry hgt0 hgtr hcompat_ent hti hfa hgap haAdt hnaA hrArg1
                                        obtain ⟨eA2, _, hmA2, hdA2, _, hrA2_ty, _⟩ :=
                                          cm_resolvePoly?_traitType_impl_oracle_entry hgt0 hgtr hcompat_adt hti hfa hgap haAdt hnaA hrArg2
                                        have heq1 := (cm_allDeclEntriesSame_agree hsameA ⟨hmA1, hdA1⟩ heA_mem).1
                                        have heq2 := (cm_allDeclEntriesSame_agree hsameA ⟨hmA2, hdA2⟩ heA_mem).1
                                        rw [hrA1_ty.trans heq1] at hta1
                                        rw [hrA2_ty.trans heq2] at hta2
                                        obtain ⟨hmty, hpi_eq⟩ := cm_subAdtEntriesUnique_agree hfltOk ⟨hm1, hd1, hta1⟩ ⟨hm2, hd2, hta2⟩
                                        have hpi_inj : pi1 = pi2 := Option.some.inj (hp1.symm.trans (hpi_eq.trans hp2))
                                        exact ⟨hr1_ty.trans (hmty.trans hr2_ty.symm), hr1_pi.trans (hpi_inj.trans hr2_pi.symm)⟩
                  | _ => cases hsub1
      | _ => cases hchk

private theorem cmCheckBundleOracleExactBool_sound {prog : Program} {bundle : PolyBundle}
    (hfresh : bundle.withFreshClosures = bundle)
    (hclauses : checkAllPolyAdtClausesBool bundle = true)
    (hexact : cmCheckOracleEntriesExactBool prog bundle = true) :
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
    unfold cmCheckOracleEntriesExactBool at hexact
    rw [List.all_eq_true] at hexact
    have he := hexact entry hentry
    rw [hdecl, hadt] at he; dsimp only at he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
    rcases he with ⟨⟨⟨⟨⟨⟨hpt_len, hpo_len⟩, htr_len0⟩, hpar_coh⟩, htr_wf⟩, hda_empty⟩, hf_coh⟩
    refine ⟨hpt_len, hpo_len, htr_len0, ?_, ?_, ?_, ?_⟩
    · rw [hfresh]; exact checkOracleEntryParentsCoherent_sound hpar_coh
    · intro tr htr; exact cm_checkResolvedTraitRefWfFuel_sound 16 tr (htr_wf tr htr)
    · intro da hda; rw [List.isEmpty_iff.mp (hda_empty da hda)]; trivial
    · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
      rw [hfresh] at hr₁
      unfold OracleEntry.matchesKeyDestructCompat at hcompat
      simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      have htys_eq : entry.typeArgs = rTys.map (·.ty) := hcompat.1.1.1.1.1.1.1.1.1.1.2
      have htr_len : entry.resolvedTraitArgs.length = rTraits.length := hcompat.1.1.1.1.1.1.1.2.1
      have htr_zip : (entry.resolvedTraitArgs.zip rTraits).all (fun (a, b) => a.destructCompat b) = true :=
        hcompat.1.1.1.1.1.1.1.2.2
      have hprime_len : rTys'.length = rTys.length := by dsimp only [rTys']; simp
      have hprime_ty : ∀ i (hi : i < rTys.length),
          (rTys'[i]'(hprime_len ▸ hi)).ty = (rTys[i]'hi).ty ∧
          (rTys'[i]'(hprime_len ▸ hi)).pointee = (rTys[i]'hi).pointee := by
        intro i hi; dsimp only [rTys']; simp only [List.getElem_map, List.getElem_zipIdx]
        exact ⟨trivial, trivial⟩
      have hfid_coh : cmCheckFieldCoherent bundle entry 6 fid = true := by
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
      exact cmCheckFieldCoherent_sound htys_eq hprime_len hprime_ty htr_len htr_zip
        6 50 fid hfid_coh hr₁ hr₂

end OracleExactM83

private theorem cellArcMutexProgBundle_oracleEntriesExact :
    cmCheckOracleEntriesExactBool cell_arc_mutexMonoProg cellArcMutexProgBundle = true := by aeneas_kernel_cbv
theorem cellArcMutexProgBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle declId :=
  @cmCheckBundleOracleExactBool_sound cell_arc_mutexMonoProg cellArcMutexProgBundle
    cellArcMutexProgBundle_withFreshClosures_eq
    cellArcMutexProgBundle_allPolyAdtClauses cellArcMutexProgBundle_oracleEntriesExact

noncomputable def mkCellArcSpinMutexProgCtx (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = cell_arc_mutexMonoProg) : ProgCtx X86_64 where
  bundle := cellArcMutexProgBundle
  env := env
  oracleValid := hprog ▸ cellArcMutexProgBundle_oracleValid
  polyTysWf := hprog ▸ cellArcMutexProgBundle_polyTysWf
  oracleExact := fun d => hprog ▸ cellArcMutexProgBundle_oracleExact d
  noCycleStubs := cellArcMutexProgBundle_noCycleStubs

/-! ## Section 2: Literal `FnName`s, `MonoKey`s, `MonoTables`, & `CrateLoweringAndMonoCerts` -/

def cellArcMutexSafeFunIds : List FunDeclId := [2, 3, 4, 5, 6]

private def cmFindCalleeBlocks (pf : PolyFunction) (targetFunId : Nat) : List (Nat × PolyCallee) :=
  pf.blocks.filterMap fun (bid, bb) =>
    match bb.terminator with
    | .Call (.Fun c) .. => if c.funId == targetFunId then some (bid, .Fun c) else none
    | .Drop _ _ (.Fun c) .. => if c.funId == targetFunId then some (bid, .Fun c) else none
    | _ => none

private def cmExtractCallFnName? (mfn : Function) (bid : Nat) : Option FnName :=
  match mfn.blocks.get ⟨mkName bid⟩ with
  | some bb =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none
  | none => none

private def cmFindCalleeFnNameNth (pf : PolyFunction) (mfn : Function)
    (targetFunId : Nat) (occIdx : Nat := 0) : Option FnName :=
  match (cmFindCalleeBlocks pf targetFunId)[occIdx]? with
  | some (bid, _) => cmExtractCallFnName? mfn bid
  | none => none

def cmResolveMonoKeyNth (bundle : PolyBundle) (callerEnv : MonoEnv)
    (pf : PolyFunction) (targetFunId : Nat) (occIdx : Nat := 0) : MonoKey :=
  match (cmFindCalleeBlocks pf targetFunId)[occIdx]? with
  | some (_, callee) =>
    match resolveCalleeFull? X86_64 bundle callerEnv callee with
    | .ok (.mono k) => k
    | _ => { funId := targetFunId, env := emptyMonoEnv }
  | none => { funId := targetFunId, env := emptyMonoEnv }

private def cmFirstCallee (func : Function) : Option FnName :=
  (func.blocks.entries.filterMap fun (_, bb) =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none)[0]?

cm_def_kernel_fn_name mainName :=
  (cell_arc_mutexMonoProg.functions.get cell_arc_mutexMonoProg.start).bind cmFirstCallee
def mainMfn : Function := (cell_arc_mutexMonoProg.functions.get mainName).getD scDummyMfn

cm_def_kernel_fn_name cellAliasSumName := cmFindCalleeFnNameNth mainPf mainMfn 2 0
def cellAliasSumMfn : Function := (cell_arc_mutexMonoProg.functions.get cellAliasSumName).getD scDummyMfn

cm_def_kernel_fn_name arcPureSumName := cmFindCalleeFnNameNth mainPf mainMfn 3 0
def arcPureSumMfn : Function := (cell_arc_mutexMonoProg.functions.get arcPureSumName).getD scDummyMfn

cm_def_kernel_fn_name mutexBumpStaticName := cmFindCalleeFnNameNth mainPf mainMfn 4 0
def mutexBumpStaticMfn : Function := (cell_arc_mutexMonoProg.functions.get mutexBumpStaticName).getD scDummyMfn

cm_def_kernel_fn_name mutexLocalIntoInnerName := cmFindCalleeFnNameNth mainPf mainMfn 5 0
def mutexLocalIntoInnerMfn : Function := (cell_arc_mutexMonoProg.functions.get mutexLocalIntoInnerName).getD scDummyMfn

cm_def_kernel_fn_name printName := cmFindCalleeFnNameNth mainPf mainMfn 7 0
def printMfn : Function := (cell_arc_mutexMonoProg.functions.get printName).getD scDummyMfn

cm_def_kernel_fn_name cellNewU64Name := cmFindCalleeFnNameNth mainPf mainMfn 23 0
def cellNewU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get cellNewU64Name).getD scDummyMfn

cm_def_kernel_fn_name cellSetU64Name := cmFindCalleeFnNameNth cellAliasSumPf cellAliasSumMfn 18 0
def cellSetU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get cellSetU64Name).getD scDummyMfn

cm_def_kernel_fn_name cellGetU64Name := cmFindCalleeFnNameNth cellAliasSumPf cellAliasSumMfn 19 0
def cellGetU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get cellGetU64Name).getD scDummyMfn

cm_def_kernel_fn_name arcNewU64Name := cmFindCalleeFnNameNth arcPureSumPf arcPureSumMfn 20 0
def arcNewU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get arcNewU64Name).getD scDummyMfn

cm_def_kernel_fn_name arcCloneU64Name := cmFindCalleeFnNameNth arcPureSumPf arcPureSumMfn 21 0
def arcCloneU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get arcCloneU64Name).getD scDummyMfn

cm_def_kernel_fn_name arcDerefU64Name := cmFindCalleeFnNameNth arcPureSumPf arcPureSumMfn 22 0
def arcDerefU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get arcDerefU64Name).getD scDummyMfn

cm_def_kernel_fn_name arcDropGlueU64Name := cmFindCalleeFnNameNth arcPureSumPf arcPureSumMfn 56 0
def arcDropGlueU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get arcDropGlueU64Name).getD scDummyMfn

cm_def_kernel_fn_name spinMutexLockU64Name := cmFindCalleeFnNameNth mutexBumpStaticPf mutexBumpStaticMfn 11 0
def spinMutexLockU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexLockU64Name).getD scDummyMfn

cm_def_kernel_fn_name spinMutexGuardDerefU64Name := cmFindCalleeFnNameNth mutexBumpStaticPf mutexBumpStaticMfn 13 0
def spinMutexGuardDerefU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexGuardDerefU64Name).getD scDummyMfn

cm_def_kernel_fn_name spinMutexGuardDerefMutU64Name := cmFindCalleeFnNameNth mutexBumpStaticPf mutexBumpStaticMfn 14 0
def spinMutexGuardDerefMutU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexGuardDerefMutU64Name).getD scDummyMfn

cm_def_kernel_fn_name spinMutexGuardDropGlueU64Name := cmFindCalleeFnNameNth mutexBumpStaticPf mutexBumpStaticMfn 32 0
def spinMutexGuardDropGlueU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexGuardDropGlueU64Name).getD scDummyMfn

cm_def_kernel_fn_name spinMutexNewU64Name := cmFindCalleeFnNameNth mutexLocalIntoInnerPf mutexLocalIntoInnerMfn 10 0
def spinMutexNewU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexNewU64Name).getD scDummyMfn

cm_def_kernel_fn_name spinMutexIntoInnerU64Name := cmFindCalleeFnNameNth mutexLocalIntoInnerPf mutexLocalIntoInnerMfn 12 0
def spinMutexIntoInnerU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexIntoInnerU64Name).getD scDummyMfn

cm_def_kernel_fn_name tryAcquireLockName := cmFindCalleeFnNameNth spinMutexLockPf spinMutexLockU64Mfn 0 0
def tryAcquireLockMfn : Function := (cell_arc_mutexMonoProg.functions.get tryAcquireLockName).getD scDummyMfn

cm_def_kernel_fn_name spinMutexGuardDropU64Name := cmFindCalleeFnNameNth spinMutexGuardDropGluePf spinMutexGuardDropGlueU64Mfn 15 0
def spinMutexGuardDropU64Mfn : Function := (cell_arc_mutexMonoProg.functions.get spinMutexGuardDropU64Name).getD scDummyMfn

cm_def_kernel_fn_name releaseLockName := cmFindCalleeFnNameNth spinMutexGuardDropPf spinMutexGuardDropU64Mfn 1 0
def releaseLockMfn : Function := (cell_arc_mutexMonoProg.functions.get releaseLockName).getD scDummyMfn

private theorem cm_not_eq_true_of_eq_false {c : Bool} (hc : c = false) : ¬(c = true) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem cm_not_eq_false_of_true {c : Bool} (hc : c = true) : ¬(c = false) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

section EvalMonoKeyElab
open Lean Meta Elab Command Tactic

private def cmStepDataHead (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (e0 : Expr) : TacticM Expr := do
  let env ← getEnv
  let mut cur := e0
  for _ in [:1024] do
    if Bool.or cur.isLit (Bool.or cur.isSort cur.isBVar) then
      return cur
    let w ← match Lean.Kernel.whnf env {} cur with
      | .ok w => pure w
      | .error err => throwError "cmEvalDataWithKernelCbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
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
            if bL then pfL else mkApp2 (mkConst ``cm_not_eq_true_of_eq_false) eqArgs[1]! pfL
          else
            if !bL then pfL else mkApp2 (mkConst ``cm_not_eq_false_of_true) eqArgs[1]! pfL
        cur := mkAppN (mkApp2 args[2]! (toExpr isPos) pfProp) (args.extract 4 args.size)
      else
        return w
    else
      return w
  return cur

private def cmEvalDataWithKernelCbv (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (fuel : Nat) (e : Expr) : TacticM Expr := do
  match fuel with
  | 0 => return e
  | fuel' + 1 =>
    let w ← cmStepDataHead tmpls cache e
    if Bool.or w.isLit (Bool.or w.isSort w.isBVar) then return w
    let env ← getEnv
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← cmEvalDataWithKernelCbv tmpls cache fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def cmAddDeclVal (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : TacticM Unit := do
  let env ← getEnv
  let height := valExpr.foldConsts 0 fun c h =>
    match env.find? c with
    | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
    | _ => h
  addDecl (.defnDecl
    { name := declName, levelParams := [], type := tyExpr,
      value := valExpr, hints := .regular height, safety := .safe })
  modifyEnv (Lean.addNoncomputable · declName)
  addDeclarationRangesFromSyntax declName stx

elab stx:"define_cm_all_mono_keys" : command =>
  Command.liftTermElabM do
    let ns ← getCurrNamespace
    let tmpls ← aeneasBuildWfBoolTmpls
    let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
    let dummyMVar ← mkFreshExprMVar (some (mkConst ``True))
    let _ ← (do
      let keyTy := mkConst ``MiniRust.Poly.MonoKey
      let bundleC := mkConst (ns ++ `cellArcMutexProgBundle)
      let empC := mkConst ``Aeneas.Showcases.emptyMonoEnv
      let resolveFn := mkConst (ns ++ `cmResolveMonoKeyNth)
      let evalKey (nm : Lean.Name) (pfName : Lean.Name) (callerEnvC : Expr) (tgtId : Nat) : TacticM Unit := do
        let raw := mkApp5 resolveFn bundleC callerEnvC (mkConst (ns ++ pfName)) (mkNatLit tgtId) (mkNatLit 0)
        let norm ← cmEvalDataWithKernelCbv tmpls cache 128 raw
        cmAddDeclVal stx (ns ++ nm) keyTy norm
      evalKey `cellNewU64Key `mainPf empC 23
      evalKey `cellSetU64Key `cellAliasSumPf empC 18
      evalKey `cellGetU64Key `cellAliasSumPf empC 19
      evalKey `arcNewU64Key `arcPureSumPf empC 20
      evalKey `arcCloneU64Key `arcPureSumPf empC 21
      evalKey `arcDerefU64Key `arcPureSumPf empC 22
      evalKey `arcDropGlueU64Key `arcPureSumPf empC 56
      evalKey `spinMutexLockU64Key `mutexBumpStaticPf empC 11
      evalKey `spinMutexGuardDerefU64Key `mutexBumpStaticPf empC 13
      evalKey `spinMutexGuardDerefMutU64Key `mutexBumpStaticPf empC 14
      evalKey `spinMutexGuardDropGlueU64Key `mutexBumpStaticPf empC 32
      evalKey `spinMutexNewU64Key `mutexLocalIntoInnerPf empC 10
      evalKey `spinMutexIntoInnerU64Key `mutexLocalIntoInnerPf empC 12
      let guardDropGlueEnv := mkApp (mkConst ``MiniRust.Poly.MonoKey.env) (mkConst (ns ++ `spinMutexGuardDropGlueU64Key))
      evalKey `spinMutexGuardDropU64Key `spinMutexGuardDropGluePf guardDropGlueEnv 15
      return ()).run { elaborator := .anonymous } |>.run { goals := [dummyMVar.mvarId!] }

elab stx:"prove_cm_all_lowered_and_inst" : command =>
  Command.liftTermElabM do
    let ns ← getCurrNamespace
    let tmpls ← aeneasBuildWfBoolTmpls
    let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
    let dummyMVar ← mkFreshExprMVar (some (mkConst ``True))
    let instT ← synthInstance (mkApp (mkConst ``MiniRust.Target) (mkConst ``MiniRust.X86_64))
    let _ ← (do
      let krateC := mkConst (ns ++ `cellArcMutexProgCrate)
      let ptrSz := mkNatLit 8
      let bundleC := mkConst (ns ++ `cellArcMutexProgBundle)
      let progC := mkConst (ns ++ `cell_arc_mutexMonoProg)
      let tblC := mkConst (ns ++ `cellArcMutexTbl)
      let tC := mkConst ``MiniRust.X86_64
      let lowCertTy := mkConst ``LLBC.AstFunCert
      let instCertTy := mkConst ``LLBC.StandardFunInstCert
      let lowSpecs : List (Lean.Name × Lean.Name × Lean.Name) :=
        [(`cellAliasSum_lowered, `cellAliasSumFd, `cellAliasSumPf),
         (`arcPureSum_lowered, `arcPureSumFd, `arcPureSumPf),
         (`mutexBumpStatic_lowered, `mutexBumpStaticFd, `mutexBumpStaticPf),
         (`mutexLocalIntoInner_lowered, `mutexLocalIntoInnerFd, `mutexLocalIntoInnerPf),
         (`main_lowered, `mainFd, `mainPf)]
      for (thmNm, fdNm, pfNm) in lowSpecs do
        let fdC := mkConst (ns ++ fdNm)
        let pfC := mkConst (ns ++ pfNm)
        let synthE := mkAppN (mkConst ``LLBC.buildAstFunCert?) #[krateC, ptrSz, bundleC, fdC, pfC, mkNatLit 1024]
        let optCert ← cmEvalDataWithKernelCbv tmpls cache 128 synthE
        if !optCert.isAppOfArity ``Option.some 2 then
          throwError "prove_cm_all_lowered_and_inst: buildAstFunCert? failed for {thmNm}"
        let certNm := ns ++ thmNm ++ `cert
        cmAddDeclVal stx certNm lowCertTy (optCert.getAppArgs[1]!)
        let certC := mkConst certNm
        let chkE := mkAppN (mkConst ``LLBC.checkAstFunLowers) #[krateC, ptrSz, bundleC, fdC, pfC, certC]
        let (okB, pfB) ← aeneasEvalClosedBool tmpls cache 2048 chkE
        if !okB then
          throwError "prove_cm_all_lowered_and_inst: checkAstFunLowers false for {thmNm}"
        let thmTy := mkAppN (mkConst ``LLBC.AstFunLowered) #[krateC, ptrSz, bundleC, fdC, pfC]
        let thmVal := mkAppN (mkConst ``LLBC.checkAstFunLowers_sound) #[krateC, ptrSz, bundleC, fdC, pfC, certC, pfB]
        addDecl (.thmDecl { name := ns ++ thmNm, levelParams := [], type := thmTy, value := thmVal })
        addDeclarationRangesFromSyntax (ns ++ thmNm) stx

      let empEnv := mkConst ``Aeneas.Showcases.emptyMonoEnv
      let instSpecs : List (Lean.Name × Lean.Name × Lean.Name) :=
        [(`cellAliasSum_inst, `cellAliasSumPf, `cellAliasSumMfn),
         (`arcPureSum_inst, `arcPureSumPf, `arcPureSumMfn),
         (`mutexBumpStatic_inst, `mutexBumpStaticPf, `mutexBumpStaticMfn),
         (`mutexLocalIntoInner_inst, `mutexLocalIntoInnerPf, `mutexLocalIntoInnerMfn),
         (`main_inst, `mainPf, `mainMfn)]
      for (thmNm, pfNm, mfnNm) in instSpecs do
        let pfC := mkConst (ns ++ pfNm)
        let mfnC := mkConst (ns ++ mfnNm)
        let synthE := mkAppN (mkConst ``LLBC.buildAstFunInstCert?) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC]
        let optCert ← cmEvalDataWithKernelCbv tmpls cache 128 synthE
        if !optCert.isAppOfArity ``Option.some 2 then
          throwError "prove_cm_all_lowered_and_inst: buildAstFunInstCert? failed for {thmNm}"
        let certNm := ns ++ thmNm ++ `cert
        cmAddDeclVal stx certNm instCertTy (optCert.getAppArgs[1]!)
        let certC := mkConst certNm
        let chkE := mkAppN (mkConst ``LLBC.checkAstFunInst) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC, certC]
        let (okB, pfB) ← aeneasEvalClosedBool tmpls cache 2048 chkE
        if !okB then
          throwError "prove_cm_all_lowered_and_inst: checkAstFunInst false for {thmNm}"
        let thmTy := mkAppN (mkConst ``LLBC.AstFunInst) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC]
        let thmVal := mkAppN (mkConst ``LLBC.checkAstFunInst_sound) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC, certC, pfB]
        addDecl (.thmDecl { name := ns ++ thmNm, levelParams := [], type := thmTy, value := thmVal })
        addDeclarationRangesFromSyntax (ns ++ thmNm) stx
      return ()).run { elaborator := .anonymous } |>.run { goals := [dummyMVar.mvarId!] }

end EvalMonoKeyElab

private def cmAssocPairEq (a b : Nat × ResolvedTy) : Bool :=
  a.1 == b.1 && strictResolvedTyEq a.2 b.2

private theorem cmAssocPairEq_eq (a b : Nat × ResolvedTy) (h : cmAssocPairEq a b = true) :
    a = b := by
  rcases a with ⟨i1, t1⟩; rcases b with ⟨i2, t2⟩
  simp only [cmAssocPairEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, strictResolvedTyEq_eq _ _ h.2]

private def cmTraitRefEq : Nat → ResolvedTraitRef → ResolvedTraitRef → Bool
  | 0, _, _ => false
  | _ + 1, .NoopDestruct, .NoopDestruct => true
  | _ + 1, .UnknownDestruct, .UnknownDestruct => true
  | _ + 1, .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
  | _ + 1, .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
    tid1 == tid2 && strictListEq cmAssocPairEq as1 as2 && cc1 == cc2
  | fuel + 1, .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
    id1 == id2 && strictListEq strictResolvedTyEq ts1 ts2 &&
    cs1 == cs2 && strictListEq (cmTraitRefEq fuel) trs1 trs2
  | _, _, _ => false

private theorem cmTraitRefEq_eq :
    ∀ (fuel : Nat) (a b : ResolvedTraitRef), cmTraitRefEq fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    cases a <;> cases b <;> try (cases h; done)
    case Impl.Impl =>
      simp only [cmTraitRefEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, strictListEq_eq strictResolvedTyEq_eq h.1.1.2, h.1.2,
          strictListEq_eq (cmTraitRefEq_eq fuel) h.2]
    case NoopDestruct.NoopDestruct => rfl
    case UnknownDestruct.UnknownDestruct => rfl
    case UnsupportedDynAssocBound.UnsupportedDynAssocBound =>
      simp only [cmTraitRefEq, beq_iff_eq] at h; rw [h]
    case Builtin.Builtin =>
      simp only [cmTraitRefEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, strictListEq_eq cmAssocPairEq_eq h.1.2, h.2]

private def cmParentWitEq : Nat → TraitParentWitness → TraitParentWitness → Bool
  | 0, _, _ => false
  | _ + 1, .empty, .empty => true
  | fuel + 1, .mk bp1 ia1, .mk bp2 ia2 =>
    strictListEq (fun p1 p2 => cmTraitRefEq 8 p1.1 p2.1 && cmParentWitEq fuel p1.2 p2.2) bp1 bp2 &&
    strictListEq (cmParentWitEq fuel) ia1 ia2
  | _, _, _ => false

private theorem cmParentWitEq_eq :
    ∀ (fuel : Nat) (a b : TraitParentWitness), cmParentWitEq fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    cases a <;> cases b <;> try (cases h; done)
    case empty.empty => rfl
    case mk.mk =>
      simp only [cmParentWitEq, Bool.and_eq_true] at h
      rw [strictListEq_eq (fun p1 p2 hp => by
            rcases p1 with ⟨r1, w1⟩; rcases p2 with ⟨r2, w2⟩
            simp only [Bool.and_eq_true] at hp
            rw [cmTraitRefEq_eq 8 _ _ hp.1, cmParentWitEq_eq fuel _ _ hp.2]) h.1,
          strictListEq_eq (cmParentWitEq_eq fuel) h.2]

private def cmOptTraitRefEq : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
  | none, none => true
  | some a, some b => cmTraitRefEq 8 a b
  | _, _ => false

private theorem cmOptTraitRefEq_eq (a b : Option ResolvedTraitRef) (h : cmOptTraitRefEq a b = true) :
    a = b := by
  cases a <;> cases b <;> try (cases h; done)
  · rfl
  · exact congrArg some (cmTraitRefEq_eq 8 _ _ h)

def cmMonoEnvEq (a b : MonoEnv) : Bool :=
  strictListEq strictResolvedTyEq a.tyArgs b.tyArgs &&
  a.constArgs == b.constArgs &&
  strictListEq (cmTraitRefEq 8) a.traitArgs b.traitArgs &&
  cmOptTraitRefEq a.selfTraitRef? b.selfTraitRef? &&
  strictListEq (cmParentWitEq 8) a.traitArgParents b.traitArgParents

theorem cmMonoEnvEq_eq {a b : MonoEnv} (h : cmMonoEnvEq a b = true) : a = b := by
  rcases a with ⟨tys₁, cs₁, trs₁, self₁, par₁⟩
  rcases b with ⟨tys₂, cs₂, trs₂, self₂, par₂⟩
  unfold cmMonoEnvEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨htys, hcs⟩, htrs⟩, hself⟩, hpar⟩
  rw [strictListEq_eq strictResolvedTyEq_eq htys, hcs,
      strictListEq_eq (cmTraitRefEq_eq 8) htrs,
      cmOptTraitRefEq_eq _ _ hself,
      strictListEq_eq (cmParentWitEq_eq 8) hpar]

define_cm_all_mono_keys

def cellArcMutexFnOfKey (k : MonoKey) : Option FnName :=
  if k.funId == 0 then if isEmptyMonoEnv k.env then some tryAcquireLockName else none
  else if k.funId == 1 then if isEmptyMonoEnv k.env then some releaseLockName else none
  else if k.funId == 2 then if isEmptyMonoEnv k.env then some cellAliasSumName else none
  else if k.funId == 3 then if isEmptyMonoEnv k.env then some arcPureSumName else none
  else if k.funId == 4 then if isEmptyMonoEnv k.env then some mutexBumpStaticName else none
  else if k.funId == 5 then if isEmptyMonoEnv k.env then some mutexLocalIntoInnerName else none
  else if k.funId == 6 then if isEmptyMonoEnv k.env then some mainName else none
  else if k.funId == 7 then if isEmptyMonoEnv k.env then some printName else none
  else if k.funId == 10 then
    if cmMonoEnvEq k.env spinMutexNewU64Key.env then some spinMutexNewU64Name else none
  else if k.funId == 11 then
    if cmMonoEnvEq k.env spinMutexLockU64Key.env then some spinMutexLockU64Name else none
  else if k.funId == 12 then
    if cmMonoEnvEq k.env spinMutexIntoInnerU64Key.env then some spinMutexIntoInnerU64Name else none
  else if k.funId == 13 then
    if cmMonoEnvEq k.env spinMutexGuardDerefU64Key.env then some spinMutexGuardDerefU64Name else none
  else if k.funId == 14 then
    if cmMonoEnvEq k.env spinMutexGuardDerefMutU64Key.env then some spinMutexGuardDerefMutU64Name else none
  else if k.funId == 15 then
    if cmMonoEnvEq k.env spinMutexGuardDropU64Key.env then some spinMutexGuardDropU64Name else none
  else if k.funId == 18 then
    if cmMonoEnvEq k.env cellSetU64Key.env then some cellSetU64Name else none
  else if k.funId == 19 then
    if cmMonoEnvEq k.env cellGetU64Key.env then some cellGetU64Name else none
  else if k.funId == 20 then
    if cmMonoEnvEq k.env arcNewU64Key.env then some arcNewU64Name else none
  else if k.funId == 21 then
    if cmMonoEnvEq k.env arcCloneU64Key.env then some arcCloneU64Name else none
  else if k.funId == 22 then
    if cmMonoEnvEq k.env arcDerefU64Key.env then some arcDerefU64Name else none
  else if k.funId == 23 then
    if cmMonoEnvEq k.env cellNewU64Key.env then some cellNewU64Name else none
  else if k.funId == 32 then
    if cmMonoEnvEq k.env spinMutexGuardDropGlueU64Key.env then some spinMutexGuardDropGlueU64Name else none
  else if k.funId == 56 then
    if cmMonoEnvEq k.env arcDropGlueU64Key.env then some arcDropGlueU64Name else none
  else none

def cellArcMutexTbl : MonoTables where
  fnOfKey := cellArcMutexFnOfKey
  vtOfKey := fun _ => none
  synthVtOf := fun _ _ => none
  builtinVtOf := fun _ _ _ => none
  dropShim := fun _ _ _ => none
  vtableMethodShim := fun _ _ _ _ _ => none
  dynTrampoline := fun _ _ _ _ _ _ => none
  superGetter := fun _ _ => none
  staticGetter := fun _ _ => none
  builtinCopyClone := fun _ _ => none
  staticInitAddr := fun _ _ => none
  staticInitLock := none
  constInitCache := fun _ _ => none
  staticInitData := fun _ => none
  globalOfId := fun gid =>
    if (cell_arc_mutexMonoProg.globals.get ⟨mkName gid⟩).isSome then some ⟨mkName gid⟩ else none

private theorem get_cellAliasSumMfn : cell_arc_mutexMonoProg.functions.get cellAliasSumName = some cellAliasSumMfn := by aeneas_kernel_rfl
private theorem get_arcPureSumMfn : cell_arc_mutexMonoProg.functions.get arcPureSumName = some arcPureSumMfn := by aeneas_kernel_rfl
private theorem get_mutexBumpStaticMfn : cell_arc_mutexMonoProg.functions.get mutexBumpStaticName = some mutexBumpStaticMfn := by aeneas_kernel_rfl
private theorem get_mutexLocalIntoInnerMfn : cell_arc_mutexMonoProg.functions.get mutexLocalIntoInnerName = some mutexLocalIntoInnerMfn := by aeneas_kernel_rfl
private theorem get_mainMfn : cell_arc_mutexMonoProg.functions.get mainName = some mainMfn := by aeneas_kernel_rfl
private theorem get_fd2 : cellArcMutexProgCrate.funDecls[2]? = some (some cellAliasSumFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd3 : cellArcMutexProgCrate.funDecls[3]? = some (some arcPureSumFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd4 : cellArcMutexProgCrate.funDecls[4]? = some (some mutexBumpStaticFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd5 : cellArcMutexProgCrate.funDecls[5]? = some (some mutexLocalIntoInnerFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd6 : cellArcMutexProgCrate.funDecls[6]? = some (some mainFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
prove_cm_all_lowered_and_inst
def cellArcSpinMutexCerts :
    CrateLoweringAndMonoCerts X86_64 cellArcMutexProgCrate cellArcMutexProgBundle
      cell_arc_mutexMonoProg cellArcMutexSafeFunIds where
  oracleValid := cellArcMutexProgBundle_oracleValid
  polyTysWf := cellArcMutexProgBundle_polyTysWf
  oracleExact := cellArcMutexProgBundle_oracleExact
  noCycleStubs := cellArcMutexProgBundle_noCycleStubs
  tbl := cellArcMutexTbl
  mainFunId := 6
  mainName := mainName
  mainFn := mainMfn
  hEntry := rfl
  hMainKey := by aeneas_kernel_rfl
  hStartWrap := by aeneas_kernel_rfl
  hMainFn := get_mainMfn
  mainAbiOk := MainFnAbiOk.of_unit (by aeneas_kernel_rfl) (by aeneas_kernel_rfl) (by aeneas_kernel_rfl)
  safeFunLowered := by
    intro fid hmem
    simp only [cellArcMutexSafeFunIds, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨cellAliasSumFd, cellAliasSumPf, get_fd2, cellAliasSum_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [cellArcMutexTbl, cellArcMutexFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_cellAliasSumMfn hfn]; exact cellAliasSum_inst
    · refine ⟨arcPureSumFd, arcPureSumPf, get_fd3, arcPureSum_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [cellArcMutexTbl, cellArcMutexFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_arcPureSumMfn hfn]; exact arcPureSum_inst
    · refine ⟨mutexBumpStaticFd, mutexBumpStaticPf, get_fd4, mutexBumpStatic_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [cellArcMutexTbl, cellArcMutexFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_mutexBumpStaticMfn hfn]; exact mutexBumpStatic_inst
    · refine ⟨mutexLocalIntoInnerFd, mutexLocalIntoInnerPf, get_fd5, mutexLocalIntoInner_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [cellArcMutexTbl, cellArcMutexFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_mutexLocalIntoInnerMfn hfn]; exact mutexLocalIntoInner_inst
    · refine ⟨mainFd, mainPf, get_fd6, main_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [cellArcMutexTbl, cellArcMutexFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_mainMfn hfn]; exact main_inst
end
end Aeneas.Showcases.CellArcSpinMutexCrate
