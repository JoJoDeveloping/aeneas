/-
  Wave-5B Showcase #4 (`M83`): `CellArcSpinMutexCrateDefs`
  (`Aeneas.Showcases.CellArcSpinMutexCrate`).

  Isolates `import_llbc` for `Proofs/Aeneas/Showcases/rust_cell_arc_mutex/cell_arc_mutex.llbc`
  (extracted by Charon `0.1.341` with `--extract-opaque-bodies --consts bytes`) and discharges
  `cellArcSpinMutexCerts : CrateLoweringAndMonoCerts X86_64 cellArcMutexProgCrate cellArcMutexProgBundle cell_arc_mutexMonoProg [2, 3, 4, 5, 6]`
  (`cell_alias_sum`, `arc_pure_sum`, `mutex_bump_static`, `mutex_local_into_inner`, `main`)
  with `0` `sorry`, `0` `bv_decide`, and `0` `native_decide`.
-/
import Proofs.Aeneas.Showcases.ShowcaseCertHelpersCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option compiler.extract_closed false

namespace Aeneas.Showcases.CellArcSpinMutexCrate

open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.Aeneas.Showcases

import_llbc (allowHarnessIntrinsics := true) (compile := false) (quietWarnings := true)
  "Proofs/Aeneas/Showcases/rust_cell_arc_mutex/cell_arc_mutex.llbc" as cell_arc_mutex

set_option Elab.async false

def isCmU8NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 1 } } _ => true
  | _ => false

def isCmU32NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 4 } } _ => true
  | _ => false

def isCmU64NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 8 } } _ => true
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
  match e.declId, e.typeArgKeys with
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
  let predConst := mkConst (ns ++ `isCellArcMutexProgOracleEntry)
  let mut keptOracle : Array Expr := #[]
  for e in cmCollectListElems oListExpr do
    let keep ← liftTermElabM do
      match Lean.Kernel.whnf env {} (mkApp predConst e) with
      | .ok w => return w.isConstOf ``Bool.true
      | .error _ => return false
    if keep then
      keptOracle := keptOracle.push e
  let progOracleName := ns ++ `cellArcMutexProgOracle
  let progOracleExpr := mkApp (mkConst ``MiniRust.Poly.LayoutOracle.mk)
    (cmMkBalancedList oTy keptOracle 0 keptOracle.size)
  cmAddSmallDecl stx progOracleName (mkConst ``MiniRust.Poly.LayoutOracle) progOracleExpr

  let (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, noop17) ← liftTermElabM do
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
    let (noop17, _) ← cmFilterNatArrayLt bArgs[17]! 64
    return (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, noop17)
  let nilOracle := mkApp (mkConst ``List.nil [Level.zero]) oTy
  let mut newBArgs := bArgs
  newBArgs := newBArgs.set! 4 poly4 |>.set! 5 mono5 |>.set! 6 tr6
    |>.set! 7 (mkConst progOracleName) |>.set! 8 adt8 |>.set! 9 trt9 |>.set! 10 impl10
    |>.set! 11 gl11 |>.set! 12 vt12 |>.set! 13 fn13 |>.set! 14 sk14
    |>.set! 16 (mkConst ``false) |>.set! 17 noop17 |>.set! 18 nilOracle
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

theorem cellArcMutexProgBundle_oracleValid :
    OracleValid X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    rw [Bool.and_eq_true]
    exact ⟨by aeneas_kernel_cbv, by aeneas_kernel_cbv⟩)

theorem cellArcMutexProgBundle_polyTysWf :
    BundlePolyTysWf X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle :=
  @checkBundlePolyTysWfBool_sound X86_64 _ cell_arc_mutexMonoProg cellArcMutexProgBundle (by decide +kernel)
theorem cellArcMutexProgBundle_noCycleStubs : OracleNoCycleStubs cellArcMutexProgBundle :=
  @oracleNoCycleStubs_of_all cellArcMutexProgBundle (by decide +kernel)
private theorem cellArcMutexProgBundle_allPolyAdtClauses :
    checkAllPolyAdtClausesBool cellArcMutexProgBundle = true := by decide +kernel
private theorem cellArcMutexProgBundle_oracleEntriesExact :
    checkOracleEntriesExactBool X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle = true := by aeneas_kernel_cbv
theorem cellArcMutexProgBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 cell_arc_mutexMonoProg cellArcMutexProgBundle declId :=
  @checkBundleOracleExactBool_sound X86_64 _ cell_arc_mutexMonoProg cellArcMutexProgBundle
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
  cmOptTraitRefEq a.selfTraitRef? b.selfTraitRef?

theorem cmMonoEnvEq_eq {a b : MonoEnv} (h : cmMonoEnvEq a b = true) : a = b := by
  rcases a with ⟨tys₁, cs₁, trs₁, self₁⟩
  rcases b with ⟨tys₂, cs₂, trs₂, self₂⟩
  unfold cmMonoEnvEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨htys, hcs⟩, htrs⟩, hself⟩
  rw [strictListEq_eq strictResolvedTyEq_eq htys, hcs,
      strictListEq_eq (cmTraitRefEq_eq 8) htrs,
      cmOptTraitRefEq_eq _ _ hself]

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
  builtinVtOf := fun _ _ _ _ => none
  dropShim := fun _ _ _ => none
  vtableMethodShim := fun _ _ _ _ _ => none
  dynTrampoline := fun _ => none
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
    CrateLoweringAndMonoCertsErased X86_64 cellArcMutexProgCrate cellArcMutexProgBundle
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
