/-
  Wave-5B Showcase #3 (`M82`): `VecAndRecursiveTreeDefs`
  (`Aeneas.Showcases.VecAndRecursiveTree`).

  Isolates `import_llbc` for `Proofs/Aeneas/Showcases/rust_vec_tree/vec_tree.llbc`
  (extracted by Charon `0.1.341`) and discharges
  `vecTreeCerts : CrateLoweringAndMonoCerts X86_64 vecTreeProgCrate vecTreeProgBundle vec_treeMonoProg [0, 1, 2, 3, 4]`
  (`sum_tree`, `build_vec_u64`, `vec_zst_count`, `box_move_shallow`, `main`) with `0` `sorry`,
  `0` `bv_decide`, and `0` `native_decide`.
-/
import Proofs.Aeneas.Showcases.ShowcaseCertHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option compiler.extract_closed false

local stepindex Nat

namespace Aeneas.Showcases.VecAndRecursiveTree

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.IrisWP _root_.Aeneas.Showcases

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true)
  "Proofs/Aeneas/Showcases/rust_vec_tree/vec_tree.llbc" as vec_tree

set_option Elab.async false

def isVtElemNomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 8 } } => true
  | .adt 0 [] [] => true
  | .adt 1 [] [] => true
  | _ => false

def isVtU8NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 1 } } => true
  | _ => false

def isVtU64NomKey : NominalTyKey → Bool
  | .int { signed := .Unsigned, size := { raw := 8 } } => true
  | _ => false

def isVtNodeNomKey : NominalTyKey → Bool
  | .adt 1 [] [] => true
  | _ => false

def isVtGlobalNomKey : NominalTyKey → Bool
  | .adt 3 [] [] => true
  | _ => false

def isVecTreeProgOracleEntry (e : OracleEntry) : Bool :=
  !e.pointeeOnly &&
  (e.typeArgNominalKeys.length == e.typeArgs.length) &&
  match e.declId, e.typeArgNominalKeys with
  | 0, [] | 1, [] | 3, [] | 26, [] => true
  | 19, [a] => isVtGlobalNomKey a
  | 4, [t] => isVtU64NomKey t
  | 18, [t] => isVtElemNomKey t
  | 6, [t] => isVtNodeNomKey t
  | 12, [t] => Bool.or (isVtU8NomKey t) (isVtNodeNomKey t)
  | 5, [t, a] => isVtNodeNomKey t && isVtGlobalNomKey a
  | 2, [t, a] | 7, [t, a] => isVtElemNomKey t && isVtGlobalNomKey a
  | _, _ => false

section SmallWitnessElab
open Lean Elab Command Meta

private def vtCollectListElems (root : Expr) : Array Expr := Id.run do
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

private def vtMkBalancedListAux : Nat → Expr → Array Expr → Nat → Nat → Expr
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
        (vtMkBalancedListAux fuel ty elems lo mid)
        (vtMkBalancedListAux fuel ty elems mid hi)

private def vtMkBalancedList (ty : Expr) (elems : Array Expr) (lo hi : Nat) : Expr :=
  vtMkBalancedListAux 64 ty elems lo hi

private def vtExtractNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => e.getAppArgs.findSome? fun a => match a with | .lit (.natVal n) => some n | _ => none

private def vtFilterByFirstIdField (arrExpr : Expr) (allowed : Array Nat) : MetaM Expr := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "vtFilterByFirstIdField: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := vtCollectListElems (arrExpr.getArg! 1)
  let kept := elems.filter fun x =>
    match x.getAppArgs[0]?.bind vtExtractNatLit? with
    | some id => allowed.contains id
    | none => true
  return mkApp2 (mkConst ``Array.mk [Level.zero]) ty (vtMkBalancedList ty kept 0 kept.size)

private def vtMaxIdxLt (bound : Nat) : Expr → Nat
  | .lit (.natVal n) => if n < bound then n else 0
  | .app f a => Nat.max (vtMaxIdxLt bound f) (vtMaxIdxLt bound a)
  | _ => 0

private def vtAllowedAdtArr : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 12, 18, 19, 26]
private def vtAllowedFnArr : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 47, 94]

private def vtSliceArrayExpr (arrExpr : Expr) (maxLen : Nat) : MetaM Expr := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "vtSliceArrayExpr: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := vtCollectListElems (arrExpr.getArg! 1)
  let sliced := elems.extract 0 (Nat.min maxLen elems.size)
  return mkApp2 (mkConst ``Array.mk [Level.zero]) ty (vtMkBalancedList ty sliced 0 sliced.size)

private def vtFilterNatArrayLt (arrExpr : Expr) (bound : Nat) : MetaM (Expr × Bool) := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "vtFilterNatArrayLt: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := vtCollectListElems (arrExpr.getArg! 1)
  let kept := elems.filter fun x => match vtExtractNatLit? x with | some n => n < bound | none => false
  return (mkApp2 (mkConst ``Array.mk [Level.zero]) ty (vtMkBalancedList ty kept 0 kept.size), !kept.isEmpty)

private def vtKernelNormCtorTree (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel' + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "vtKernelNormCtorTree: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← vtKernelNormCtorTree env fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def vtAddSmallDecl (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : CommandElabM Unit := do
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

elab stx:"define_vt_small_witnesses" : command => do
  let ns ← getCurrNamespace
  modifyEnv fun e =>
    [ns ++ `vec_treeCrate, ns ++ `vec_treeRustcBundle,
     ns ++ `vec_treeBundle, ns ++ `vec_treeMonoProg].foldl
      Lean.addNoncomputable e
  let env ← getEnv
  let some (.defnInfo bInfo) := env.find? (ns ++ `vec_treeBundle)
    | throwError "define_vt_small_witnesses: missing vec_treeBundle"
  let bVal ← liftTermElabM do
    if bInfo.value.getAppFn.isConstOf ``MiniRust.Poly.PolyBundle.mk then
      return bInfo.value
    else
      match Lean.Kernel.whnf env {} bInfo.value with
      | .ok w => return w
      | .error err => throwError "define_vt_small_witnesses: whnf bundle failed: {err.toMessageData (← getOptions)}"
  let bArgs := bVal.getAppArgs
  let oListExpr := bArgs[7]!.getArg! 0
  let oTy := mkConst ``MiniRust.Poly.OracleEntry
  let nilTr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``MiniRust.Poly.TraitRefId)
  let predConst := mkConst (ns ++ `isVecTreeProgOracleEntry)
  let mut keptOracle : Array Expr := #[]
  for e in vtCollectListElems oListExpr do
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
  let progOracleName := ns ++ `vecTreeProgOracle
  let progOracleExpr := mkApp (mkConst ``MiniRust.Poly.LayoutOracle.mk)
    (vtMkBalancedList oTy keptOracle 0 keptOracle.size)
  vtAddSmallDecl stx progOracleName (mkConst ``MiniRust.Poly.LayoutOracle) progOracleExpr

  let (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, rc17, hasRc, po19, noop20) ← liftTermElabM do
    let fn13 ← vtFilterByFirstIdField bArgs[13]! vtAllowedFnArr
    let adt8 ← vtFilterByFirstIdField bArgs[8]! vtAllowedAdtArr
    let impl10 ← vtSliceArrayExpr bArgs[10]! 64
    let gl11 ← vtSliceArrayExpr bArgs[11]! 64
    let pBound := (vtCollectListElems (bArgs[4]!.getArg! 1)).size + 1
    let maxPty :=
      Nat.max 512
        (Nat.max (vtMaxIdxLt pBound fn13)
          (Nat.max (vtMaxIdxLt pBound adt8)
            (Nat.max (vtMaxIdxLt pBound impl10) (vtMaxIdxLt pBound gl11)))) + 64
    let poly4 ← vtSliceArrayExpr bArgs[4]! maxPty
    let mono5 ← vtSliceArrayExpr bArgs[5]! 0
    let tr6 ← vtSliceArrayExpr bArgs[6]! maxPty
    let trt9 ← vtSliceArrayExpr bArgs[9]! 64
    let vt12 ← vtSliceArrayExpr bArgs[12]! 0
    let sk14 ← vtSliceArrayExpr bArgs[14]! 0
    let envNow ← getEnv
    let rcRaw := mkApp2 (mkConst ``MiniRust.Poly.computeReprCEnumClosure) poly4 adt8
    let rc17 ← vtKernelNormCtorTree envNow 128 rcRaw
    let hasRcB ← match Lean.Kernel.whnf envNow {} (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst ``Array.isEmpty [Level.zero]) (mkConst ``Nat) rc17)) with
      | .ok w => pure (w.isConstOf ``Bool.true)
      | .error _ => pure false
    let po19 ← vtSliceArrayExpr bArgs[19]! 0
    let (noop20, _) ← vtFilterNatArrayLt bArgs[20]! 32
    return (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, rc17, hasRcB, po19, noop20)
  let mut newBArgs := bArgs
  newBArgs := newBArgs.set! 4 poly4 |>.set! 5 mono5 |>.set! 6 tr6
    |>.set! 7 (mkConst progOracleName) |>.set! 8 adt8 |>.set! 9 trt9 |>.set! 10 impl10
    |>.set! 11 gl11 |>.set! 12 vt12 |>.set! 13 fn13 |>.set! 14 sk14
    |>.set! 16 (mkConst (if hasRc then ``true else ``false)) |>.set! 17 rc17
    |>.set! 18 (mkConst ``false) |>.set! 19 po19 |>.set! 20 noop20
  let progBundleExpr := mkAppN bVal.getAppFn newBArgs
  vtAddSmallDecl stx (ns ++ `vecTreeProgBundle) (mkConst ``MiniRust.Poly.PolyBundle) progBundleExpr

  let some (.defnInfo cInfo) := (← getEnv).find? (ns ++ `vec_treeCrate)
    | throwError "define_vt_small_witnesses: missing vec_treeCrate"
  let cArgs := cInfo.value.getAppArgs
  let (cTys5, cFns6, cGls7, cTrs8, cImp9) ← liftTermElabM do
    let t5 ← vtSliceArrayExpr cArgs[5]! 64
    let f6 ← vtSliceArrayExpr cArgs[6]! 100
    let g7 ← vtSliceArrayExpr cArgs[7]! 32
    let tr8 ← vtSliceArrayExpr cArgs[8]! 64
    let im9 ← vtSliceArrayExpr cArgs[9]! 64
    return (t5, f6, g7, tr8, im9)
  let newCArgs := cArgs.set! 5 cTys5 |>.set! 6 cFns6 |>.set! 7 cGls7 |>.set! 8 cTrs8 |>.set! 9 cImp9
  vtAddSmallDecl stx (ns ++ `vecTreeProgCrate) (mkConst ``MiniRust.LLBC.Crate)
    (mkAppN cInfo.value.getAppFn newCArgs)
  let fdOptElems := vtCollectListElems (cFns6.getArg! 1)
  let fdSpecs : List (Nat × Lean.Name) :=
    [(0, `sumTreeFd), (1, `buildVecU64Fd), (2, `vecZstCountFd),
     (3, `boxMoveShallowFd), (4, `mainFd), (5, `printFd),
     (6, `vecLenFd), (7, `vecIndexFd), (8, `vecNewFd),
     (9, `vecPushFd), (10, `vecPopFd), (11, `vecIndexMutFd),
     (12, `boxNewFd), (13, `nodeDropGlueFd),
     (45, `vecDropGlueFd), (47, `boxDropGlueFd), (94, `boxDropFd)]
  for (idx, nm) in fdSpecs do
    let optE := fdOptElems[idx]!
    if !optE.isAppOfArity ``Option.some 2 then
      throwError "define_vt_small_witnesses: funDecls[{idx}] is not `some fd`"
    vtAddSmallDecl stx (ns ++ nm) (mkConst ``MiniRust.LLBC.FunDecl) (optE.getArg! 1)

  let pfElems := vtCollectListElems (fn13.getArg! 1)
  let pfSpecs : List (Nat × Lean.Name) :=
    [(0, `sumTreePf), (1, `buildVecU64Pf), (2, `vecZstCountPf),
     (3, `boxMoveShallowPf), (4, `mainPf), (13, `nodeDropGluePf), (47, `boxDropGluePf)]
  for (fid, nm) in pfSpecs do
    let envCur ← getEnv
    let mut found? : Option Expr := none
    for pfE in pfElems do
      if found?.isNone then
        let idE := pfE.getAppArgs[0]!
        if vtExtractNatLit? idE == some fid then
          found? := some pfE
        else
          if let .ok (.lit (.natVal n)) := Lean.Kernel.whnf envCur {} idE then
            if n == fid then found? := some pfE
    let some pfExpr := found?
      | throwError "define_vt_small_witnesses: missing PolyFunction {fid}"
    vtAddSmallDecl stx (ns ++ nm) (mkConst ``MiniRust.Poly.PolyFunction) pfExpr

elab stx:"vt_def_kernel_fn_name " id:ident " := " optTerm:term : command =>
  Command.liftTermElabM do
    let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.FnName)
    let optE ← Term.elabTerm optTerm (some optTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let optE ← instantiateMVars optE
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} optE with
      | .ok w => pure w
      | .error err => throwError "vt_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if !w.isAppOfArity ``Option.some 2 then
      throwError "vt_def_kernel_fn_name: `{optTerm}` did not reduce to `some fnName`"
    let fnW ← match Lean.Kernel.whnf env {} (w.getAppArgs[1]!) with
      | .ok fw => pure fw
      | .error err => throwError "vt_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let nmW ← match Lean.Kernel.whnf env {} fnW.appArg! with
      | .ok nw => pure nw
      | .error err => throwError "vt_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let natW ← match Lean.Kernel.whnf env {} (mkApp (mkConst ``UInt32.toNat) nmW.appArg!) with
      | .ok nw => pure nw
      | .error err => throwError "vt_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let .lit (.natVal n) := natW
      | throwError "vt_def_kernel_fn_name: expected Nat literal, got {natW}"
    let valExpr := mkApp (mkConst ``MiniRust.FnName.mk)
      (mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n))
    let fullName := (← getCurrNamespace) ++ id.getId
    addDecl (.defnDecl
      { name := fullName, levelParams := [], type := mkConst ``MiniRust.FnName,
        value := valExpr, hints := .abbrev, safety := .safe })
    modifyEnv (Lean.addNoncomputable · fullName)
    addDeclarationRangesFromSyntax fullName stx

end SmallWitnessElab

define_vt_small_witnesses

noncomputable section

/-! ## Section 1: Focused `vecTreeProgBundle`, `InitOk`, `OracleValid`, & `ProgCtx` -/

private def vtCheckInitOkRest (T : Type) [Target T] (prog : Program) : Bool :=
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

private theorem vt_initOk_of_wfFuel (prog : Program)
    (h1 : MiniRust.Poly.checkProgramWfFuel X86_64 prog 128 = true)
    (h2 : vtCheckInitOkRest X86_64 prog = true) :
    prog.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (prog.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 prog 128 h1, Bool.true_and]
  exact h2

theorem vec_treeMonoProg_initOk : vec_treeMonoProg.InitOk X86_64 = true :=
  vt_initOk_of_wfFuel vec_treeMonoProg (by decide +kernel) (by decide +kernel)

theorem vecTreeProgBundle_withFreshClosures_eq :
    vecTreeProgBundle.withFreshClosures = vecTreeProgBundle := by
  have hpo : computePointeeOnlyClosure vecTreeProgBundle.polyTypes vecTreeProgBundle.adts
      vecTreeProgBundle.oracle = vecTreeProgBundle.pointeeOnlyClosure := by decide +kernel
  have hrc : computeReprCEnumClosure vecTreeProgBundle.polyTypes vecTreeProgBundle.adts =
      vecTreeProgBundle.reprCEnumClosure := by decide +kernel
  have hpoB : (!vecTreeProgBundle.pointeeOnlyClosure.isEmpty) =
      vecTreeProgBundle.hasPointeeOnly := by decide +kernel
  have hrcB : (!vecTreeProgBundle.reprCEnumClosure.isEmpty) =
      vecTreeProgBundle.hasReprCEnum := by decide +kernel
  unfold PolyBundle.withFreshClosures
  dsimp only
  rw [hpo, hrc, hpoB, hrcB]

theorem vecTreeProgBundle_oracleValid :
    OracleValid X86_64 vec_treeMonoProg vecTreeProgBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 vec_treeMonoProg vecTreeProgBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    dsimp only
    rw [vecTreeProgBundle_withFreshClosures_eq, Bool.and_eq_true]
    exact ⟨by aeneas_kernel_cbv, by aeneas_kernel_cbv⟩)

theorem vecTreeProgBundle_polyTysWf :
    BundlePolyTysWf X86_64 vec_treeMonoProg vecTreeProgBundle :=
  @checkBundlePolyTysWfBool_sound X86_64 _ vec_treeMonoProg vecTreeProgBundle (by decide +kernel)
theorem vecTreeProgBundle_noCycleStubs : OracleNoCycleStubs vecTreeProgBundle :=
  @oracleNoCycleStubs_of_all vecTreeProgBundle (by decide +kernel)
private theorem vecTreeProgBundle_allPolyAdtClauses :
    checkAllPolyAdtClausesBool vecTreeProgBundle = true := by decide +kernel
private theorem vecTreeProgBundle_oracleEntriesExact :
    checkOracleEntriesExactBool vec_treeMonoProg vecTreeProgBundle = true := by aeneas_kernel_cbv
theorem vecTreeProgBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 vec_treeMonoProg vecTreeProgBundle declId :=
  @checkBundleOracleExactBool_sound vec_treeMonoProg vecTreeProgBundle
    vecTreeProgBundle_withFreshClosures_eq
    vecTreeProgBundle_allPolyAdtClauses vecTreeProgBundle_oracleEntriesExact

noncomputable def mkVecTreeProgCtx (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = vec_treeMonoProg) : ProgCtx X86_64 where
  bundle := vecTreeProgBundle
  env := env
  oracleValid := hprog ▸ vecTreeProgBundle_oracleValid
  polyTysWf := hprog ▸ vecTreeProgBundle_polyTysWf
  oracleExact := fun d => hprog ▸ vecTreeProgBundle_oracleExact d
  noCycleStubs := vecTreeProgBundle_noCycleStubs

/-! ## Section 2: Literal `FnName`s, `MonoKey`s, `MonoTables`, & `CrateLoweringAndMonoCerts` -/

def vecTreeSafeFunIds : List FunDeclId := [0, 1, 2, 3, 4]

private def vtFindCalleeBlocks (pf : PolyFunction) (targetFunId : Nat) : List (Nat × PolyCallee) :=
  pf.blocks.filterMap fun (bid, bb) =>
    match bb.terminator with
    | .Call (.Fun c) .. => if c.funId == targetFunId then some (bid, .Fun c) else none
    | .Drop _ _ (.Fun c) .. => if c.funId == targetFunId then some (bid, .Fun c) else none
    | _ => none

private def vtExtractCallFnName? (mfn : Function) (bid : Nat) : Option FnName :=
  match mfn.blocks.get ⟨mkName bid⟩ with
  | some bb =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none
  | none => none

private def vtFindCalleeFnNameNth (pf : PolyFunction) (mfn : Function)
    (targetFunId : Nat) (occIdx : Nat := 0) : Option FnName :=
  match (vtFindCalleeBlocks pf targetFunId)[occIdx]? with
  | some (bid, _) => vtExtractCallFnName? mfn bid
  | none => none

def vtResolveMonoKeyNth (bundle : PolyBundle) (callerEnv : MonoEnv)
    (pf : PolyFunction) (targetFunId : Nat) (occIdx : Nat := 0) : MonoKey :=
  match (vtFindCalleeBlocks pf targetFunId)[occIdx]? with
  | some (_, callee) =>
    match resolveCalleeFull? X86_64 bundle callerEnv callee with
    | .ok (.mono k) => k
    | _ => { funId := targetFunId, env := emptyMonoEnv }
  | none => { funId := targetFunId, env := emptyMonoEnv }

private def vtFirstCallee (func : Function) : Option FnName :=
  (func.blocks.entries.filterMap fun (_, bb) =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none)[0]?

vt_def_kernel_fn_name mainName :=
  (vec_treeMonoProg.functions.get vec_treeMonoProg.start).bind vtFirstCallee
def mainMfn : Function := (vec_treeMonoProg.functions.get mainName).getD scDummyMfn

vt_def_kernel_fn_name sumTreeName := vtFindCalleeFnNameNth mainPf mainMfn 0 0
def sumTreeMfn : Function := (vec_treeMonoProg.functions.get sumTreeName).getD scDummyMfn

vt_def_kernel_fn_name buildVecU64Name := vtFindCalleeFnNameNth mainPf mainMfn 1 0
def buildVecU64Mfn : Function := (vec_treeMonoProg.functions.get buildVecU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecZstCountName := vtFindCalleeFnNameNth mainPf mainMfn 2 0
def vecZstCountMfn : Function := (vec_treeMonoProg.functions.get vecZstCountName).getD scDummyMfn

vt_def_kernel_fn_name boxMoveShallowName := vtFindCalleeFnNameNth mainPf mainMfn 3 0
def boxMoveShallowMfn : Function := (vec_treeMonoProg.functions.get boxMoveShallowName).getD scDummyMfn

vt_def_kernel_fn_name printName := vtFindCalleeFnNameNth mainPf mainMfn 5 0
def printMfn : Function := (vec_treeMonoProg.functions.get printName).getD scDummyMfn

vt_def_kernel_fn_name nodeDropGlueName := vtFindCalleeFnNameNth mainPf mainMfn 13 0
def nodeDropGlueMfn : Function := (vec_treeMonoProg.functions.get nodeDropGlueName).getD scDummyMfn

vt_def_kernel_fn_name vecNewNodeName := vtFindCalleeFnNameNth mainPf mainMfn 8 0
def vecNewNodeMfn : Function := (vec_treeMonoProg.functions.get vecNewNodeName).getD scDummyMfn

vt_def_kernel_fn_name vecPushNodeName := vtFindCalleeFnNameNth mainPf mainMfn 9 0
def vecPushNodeMfn : Function := (vec_treeMonoProg.functions.get vecPushNodeName).getD scDummyMfn

vt_def_kernel_fn_name vecLenNodeName := vtFindCalleeFnNameNth sumTreePf sumTreeMfn 6 0
def vecLenNodeMfn : Function := (vec_treeMonoProg.functions.get vecLenNodeName).getD scDummyMfn

vt_def_kernel_fn_name vecIndexNodeName := vtFindCalleeFnNameNth sumTreePf sumTreeMfn 7 0
def vecIndexNodeMfn : Function := (vec_treeMonoProg.functions.get vecIndexNodeName).getD scDummyMfn

vt_def_kernel_fn_name vecNewU64Name := vtFindCalleeFnNameNth buildVecU64Pf buildVecU64Mfn 8 0
def vecNewU64Mfn : Function := (vec_treeMonoProg.functions.get vecNewU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecPushU64Name := vtFindCalleeFnNameNth buildVecU64Pf buildVecU64Mfn 9 0
def vecPushU64Mfn : Function := (vec_treeMonoProg.functions.get vecPushU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecPopU64Name := vtFindCalleeFnNameNth buildVecU64Pf buildVecU64Mfn 10 0
def vecPopU64Mfn : Function := (vec_treeMonoProg.functions.get vecPopU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecIndexU64Name := vtFindCalleeFnNameNth buildVecU64Pf buildVecU64Mfn 7 0
def vecIndexU64Mfn : Function := (vec_treeMonoProg.functions.get vecIndexU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecIndexMutU64Name := vtFindCalleeFnNameNth buildVecU64Pf buildVecU64Mfn 11 0
def vecIndexMutU64Mfn : Function := (vec_treeMonoProg.functions.get vecIndexMutU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecDropGlueU64Name := vtFindCalleeFnNameNth buildVecU64Pf buildVecU64Mfn 45 0
def vecDropGlueU64Mfn : Function := (vec_treeMonoProg.functions.get vecDropGlueU64Name).getD scDummyMfn

vt_def_kernel_fn_name vecNewUnitName := vtFindCalleeFnNameNth vecZstCountPf vecZstCountMfn 8 0
def vecNewUnitMfn : Function := (vec_treeMonoProg.functions.get vecNewUnitName).getD scDummyMfn

vt_def_kernel_fn_name vecPushUnitName := vtFindCalleeFnNameNth vecZstCountPf vecZstCountMfn 9 0
def vecPushUnitMfn : Function := (vec_treeMonoProg.functions.get vecPushUnitName).getD scDummyMfn

vt_def_kernel_fn_name vecLenUnitName := vtFindCalleeFnNameNth vecZstCountPf vecZstCountMfn 6 0
def vecLenUnitMfn : Function := (vec_treeMonoProg.functions.get vecLenUnitName).getD scDummyMfn

vt_def_kernel_fn_name vecDropGlueUnitName := vtFindCalleeFnNameNth vecZstCountPf vecZstCountMfn 45 0
def vecDropGlueUnitMfn : Function := (vec_treeMonoProg.functions.get vecDropGlueUnitName).getD scDummyMfn

vt_def_kernel_fn_name boxNewNodeName := vtFindCalleeFnNameNth boxMoveShallowPf boxMoveShallowMfn 12 0
def boxNewNodeMfn : Function := (vec_treeMonoProg.functions.get boxNewNodeName).getD scDummyMfn

vt_def_kernel_fn_name boxDropGlueNodeName := vtFindCalleeFnNameNth boxMoveShallowPf boxMoveShallowMfn 47 0
def boxDropGlueNodeMfn : Function := (vec_treeMonoProg.functions.get boxDropGlueNodeName).getD scDummyMfn

vt_def_kernel_fn_name boxDropNodeName := vtFindCalleeFnNameNth boxDropGluePf boxDropGlueNodeMfn 94 0
def boxDropNodeMfn : Function := (vec_treeMonoProg.functions.get boxDropNodeName).getD scDummyMfn

vt_def_kernel_fn_name vecDropGlueNodeName := vtFindCalleeFnNameNth nodeDropGluePf nodeDropGlueMfn 45 0
def vecDropGlueNodeMfn : Function := (vec_treeMonoProg.functions.get vecDropGlueNodeName).getD scDummyMfn

private theorem vt_not_eq_true_of_eq_false {c : Bool} (hc : c = false) : ¬(c = true) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem vt_not_eq_false_of_true {c : Bool} (hc : c = true) : ¬(c = false) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

section EvalMonoKeyElab
open Lean Meta Elab Command Tactic

private def vtStepDataHead (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (e0 : Expr) : TacticM Expr := do
  let env ← getEnv
  let mut cur := e0
  for _ in [:1024] do
    if Bool.or cur.isLit (Bool.or cur.isSort cur.isBVar) then
      return cur
    let w ← match Lean.Kernel.whnf env {} cur with
      | .ok w => pure w
      | .error err => throwError "vtEvalDataWithKernelCbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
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
            if bL then pfL else mkApp2 (mkConst ``vt_not_eq_true_of_eq_false) eqArgs[1]! pfL
          else
            if !bL then pfL else mkApp2 (mkConst ``vt_not_eq_false_of_true) eqArgs[1]! pfL
        cur := mkAppN (mkApp2 args[2]! (toExpr isPos) pfProp) (args.extract 4 args.size)
      else
        return w
    else
      return w
  return cur

private def vtEvalDataWithKernelCbv (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (fuel : Nat) (e : Expr) : TacticM Expr := do
  match fuel with
  | 0 => return e
  | fuel' + 1 =>
    let w ← vtStepDataHead tmpls cache e
    if Bool.or w.isLit (Bool.or w.isSort w.isBVar) then return w
    let env ← getEnv
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← vtEvalDataWithKernelCbv tmpls cache fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def vtAddDeclVal (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : TacticM Unit := do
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

elab stx:"define_vt_all_mono_keys" : command =>
  Command.liftTermElabM do
    let ns ← getCurrNamespace
    let tmpls ← aeneasBuildWfBoolTmpls
    let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
    let dummyMVar ← mkFreshExprMVar (some (mkConst ``True))
    let _ ← (do
      let keyTy := mkConst ``MiniRust.Poly.MonoKey
      let bundleC := mkConst (ns ++ `vecTreeProgBundle)
      let empC := mkConst ``Aeneas.Showcases.emptyMonoEnv
      let resolveFn := mkConst (ns ++ `vtResolveMonoKeyNth)
      let evalKey (nm : Lean.Name) (pfName : Lean.Name) (callerEnvC : Expr) (tgtId : Nat) : TacticM Unit := do
        let raw := mkApp5 resolveFn bundleC callerEnvC (mkConst (ns ++ pfName)) (mkNatLit tgtId) (mkNatLit 0)
        let norm ← vtEvalDataWithKernelCbv tmpls cache 128 raw
        vtAddDeclVal stx (ns ++ nm) keyTy norm
      evalKey `vecNewNodeKey `mainPf empC 8
      evalKey `vecPushNodeKey `mainPf empC 9
      evalKey `vecLenNodeKey `sumTreePf empC 6
      evalKey `vecIndexNodeKey `sumTreePf empC 7
      evalKey `vecNewU64Key `buildVecU64Pf empC 8
      evalKey `vecPushU64Key `buildVecU64Pf empC 9
      evalKey `vecPopU64Key `buildVecU64Pf empC 10
      evalKey `vecIndexU64Key `buildVecU64Pf empC 7
      evalKey `vecIndexMutU64Key `buildVecU64Pf empC 11
      evalKey `vecDropGlueU64Key `buildVecU64Pf empC 45
      evalKey `vecNewUnitKey `vecZstCountPf empC 8
      evalKey `vecPushUnitKey `vecZstCountPf empC 9
      evalKey `vecLenUnitKey `vecZstCountPf empC 6
      evalKey `vecDropGlueUnitKey `vecZstCountPf empC 45
      evalKey `boxNewNodeKey `boxMoveShallowPf empC 12
      evalKey `boxDropGlueNodeKey `boxMoveShallowPf empC 47
      let boxDropGlueEnv := mkApp (mkConst ``MiniRust.Poly.MonoKey.env) (mkConst (ns ++ `boxDropGlueNodeKey))
      evalKey `boxDropNodeKey `boxDropGluePf boxDropGlueEnv 94
      evalKey `vecDropGlueNodeKey `nodeDropGluePf empC 45
      return ()).run { elaborator := .anonymous } |>.run { goals := [dummyMVar.mvarId!] }

elab stx:"prove_vt_all_lowered_and_inst" : command =>
  Command.liftTermElabM do
    let ns ← getCurrNamespace
    let tmpls ← aeneasBuildWfBoolTmpls
    let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
    let dummyMVar ← mkFreshExprMVar (some (mkConst ``True))
    let instT ← synthInstance (mkApp (mkConst ``MiniRust.Target) (mkConst ``MiniRust.X86_64))
    let _ ← (do
      let krateC := mkConst (ns ++ `vecTreeProgCrate)
      let ptrSz := mkNatLit 8
      let bundleC := mkConst (ns ++ `vecTreeProgBundle)
      let progC := mkConst (ns ++ `vec_treeMonoProg)
      let tblC := mkConst (ns ++ `vecTreeTbl)
      let tC := mkConst ``MiniRust.X86_64
      let lowCertTy := mkConst ``LLBC.AstFunCert
      let instCertTy := mkConst ``LLBC.StandardFunInstCert
      let lowSpecs : List (Lean.Name × Lean.Name × Lean.Name) :=
        [(`sumTree_lowered, `sumTreeFd, `sumTreePf),
         (`buildVecU64_lowered, `buildVecU64Fd, `buildVecU64Pf),
         (`vecZstCount_lowered, `vecZstCountFd, `vecZstCountPf),
         (`boxMoveShallow_lowered, `boxMoveShallowFd, `boxMoveShallowPf),
         (`main_lowered, `mainFd, `mainPf)]
      for (thmNm, fdNm, pfNm) in lowSpecs do
        let fdC := mkConst (ns ++ fdNm)
        let pfC := mkConst (ns ++ pfNm)
        let synthE := mkAppN (mkConst ``LLBC.buildAstFunCert?) #[krateC, ptrSz, bundleC, fdC, pfC, mkNatLit 1024]
        let optCert ← vtEvalDataWithKernelCbv tmpls cache 128 synthE
        if !optCert.isAppOfArity ``Option.some 2 then
          throwError "prove_vt_all_lowered_and_inst: buildAstFunCert? failed for {thmNm}"
        let certNm := ns ++ thmNm ++ `cert
        vtAddDeclVal stx certNm lowCertTy (optCert.getAppArgs[1]!)
        let certC := mkConst certNm
        let chkE := mkAppN (mkConst ``LLBC.checkAstFunLowers) #[krateC, ptrSz, bundleC, fdC, pfC, certC]
        let (okB, pfB) ← aeneasEvalClosedBool tmpls cache 2048 chkE
        if !okB then
          throwError "prove_vt_all_lowered_and_inst: checkAstFunLowers false for {thmNm}"
        let thmTy := mkAppN (mkConst ``LLBC.AstFunLowered) #[krateC, ptrSz, bundleC, fdC, pfC]
        let thmVal := mkAppN (mkConst ``LLBC.checkAstFunLowers_sound) #[krateC, ptrSz, bundleC, fdC, pfC, certC, pfB]
        addDecl (.thmDecl { name := ns ++ thmNm, levelParams := [], type := thmTy, value := thmVal })
        addDeclarationRangesFromSyntax (ns ++ thmNm) stx

      let empEnv := mkConst ``Aeneas.Showcases.emptyMonoEnv
      let instSpecs : List (Lean.Name × Lean.Name × Lean.Name) :=
        [(`sumTree_inst, `sumTreePf, `sumTreeMfn),
         (`buildVecU64_inst, `buildVecU64Pf, `buildVecU64Mfn),
         (`vecZstCount_inst, `vecZstCountPf, `vecZstCountMfn),
         (`boxMoveShallow_inst, `boxMoveShallowPf, `boxMoveShallowMfn),
         (`main_inst, `mainPf, `mainMfn)]
      for (thmNm, pfNm, mfnNm) in instSpecs do
        let pfC := mkConst (ns ++ pfNm)
        let mfnC := mkConst (ns ++ mfnNm)
        let synthE := mkAppN (mkConst ``LLBC.buildAstFunInstCert?) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC]
        let optCert ← vtEvalDataWithKernelCbv tmpls cache 128 synthE
        if !optCert.isAppOfArity ``Option.some 2 then
          throwError "prove_vt_all_lowered_and_inst: buildAstFunInstCert? failed for {thmNm}"
        let certNm := ns ++ thmNm ++ `cert
        vtAddDeclVal stx certNm instCertTy (optCert.getAppArgs[1]!)
        let certC := mkConst certNm
        let chkE := mkAppN (mkConst ``LLBC.checkAstFunInst) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC, certC]
        let (okB, pfB) ← aeneasEvalClosedBool tmpls cache 2048 chkE
        if !okB then
          throwError "prove_vt_all_lowered_and_inst: checkAstFunInst false for {thmNm}"
        let thmTy := mkAppN (mkConst ``LLBC.AstFunInst) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC]
        let thmVal := mkAppN (mkConst ``LLBC.checkAstFunInst_sound) #[tC, instT, bundleC, progC, tblC, pfC, empEnv, mfnC, certC, pfB]
        addDecl (.thmDecl { name := ns ++ thmNm, levelParams := [], type := thmTy, value := thmVal })
        addDeclarationRangesFromSyntax (ns ++ thmNm) stx
      return ()).run { elaborator := .anonymous } |>.run { goals := [dummyMVar.mvarId!] }

end EvalMonoKeyElab

private def vtAssocPairEq (a b : Nat × ResolvedTy) : Bool :=
  a.1 == b.1 && strictResolvedTyEq a.2 b.2

private theorem vtAssocPairEq_eq (a b : Nat × ResolvedTy) (h : vtAssocPairEq a b = true) :
    a = b := by
  rcases a with ⟨i1, t1⟩; rcases b with ⟨i2, t2⟩
  simp only [vtAssocPairEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, strictResolvedTyEq_eq _ _ h.2]

private def vtTraitRefEq : Nat → ResolvedTraitRef → ResolvedTraitRef → Bool
  | 0, _, _ => false
  | _ + 1, .NoopDestruct, .NoopDestruct => true
  | _ + 1, .UnknownDestruct, .UnknownDestruct => true
  | _ + 1, .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
  | _ + 1, .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
    tid1 == tid2 && strictListEq vtAssocPairEq as1 as2 && cc1 == cc2
  | fuel + 1, .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
    id1 == id2 && strictListEq strictResolvedTyEq ts1 ts2 &&
    cs1 == cs2 && strictListEq (vtTraitRefEq fuel) trs1 trs2
  | _, _, _ => false

private theorem vtTraitRefEq_eq :
    ∀ (fuel : Nat) (a b : ResolvedTraitRef), vtTraitRefEq fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    cases a <;> cases b <;> try (cases h; done)
    case Impl.Impl =>
      simp only [vtTraitRefEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, strictListEq_eq strictResolvedTyEq_eq h.1.1.2, h.1.2,
          strictListEq_eq (vtTraitRefEq_eq fuel) h.2]
    case NoopDestruct.NoopDestruct => rfl
    case UnknownDestruct.UnknownDestruct => rfl
    case UnsupportedDynAssocBound.UnsupportedDynAssocBound =>
      simp only [vtTraitRefEq, beq_iff_eq] at h; rw [h]
    case Builtin.Builtin =>
      simp only [vtTraitRefEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, strictListEq_eq vtAssocPairEq_eq h.1.2, h.2]

private def vtParentWitEq : Nat → TraitParentWitness → TraitParentWitness → Bool
  | 0, _, _ => false
  | _ + 1, .empty, .empty => true
  | fuel + 1, .mk bp1 ia1, .mk bp2 ia2 =>
    strictListEq (fun p1 p2 => vtTraitRefEq 8 p1.1 p2.1 && vtParentWitEq fuel p1.2 p2.2) bp1 bp2 &&
    strictListEq (vtParentWitEq fuel) ia1 ia2
  | _, _, _ => false

private theorem vtParentWitEq_eq :
    ∀ (fuel : Nat) (a b : TraitParentWitness), vtParentWitEq fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    cases a <;> cases b <;> try (cases h; done)
    case empty.empty => rfl
    case mk.mk =>
      simp only [vtParentWitEq, Bool.and_eq_true] at h
      rw [strictListEq_eq (fun p1 p2 hp => by
            rcases p1 with ⟨r1, w1⟩; rcases p2 with ⟨r2, w2⟩
            simp only [Bool.and_eq_true] at hp
            rw [vtTraitRefEq_eq 8 _ _ hp.1, vtParentWitEq_eq fuel _ _ hp.2]) h.1,
          strictListEq_eq (vtParentWitEq_eq fuel) h.2]

private def vtOptTraitRefEq : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
  | none, none => true
  | some a, some b => vtTraitRefEq 8 a b
  | _, _ => false

private theorem vtOptTraitRefEq_eq (a b : Option ResolvedTraitRef) (h : vtOptTraitRefEq a b = true) :
    a = b := by
  cases a <;> cases b <;> try (cases h; done)
  · rfl
  · exact congrArg some (vtTraitRefEq_eq 8 _ _ h)

def vtMonoEnvEq (a b : MonoEnv) : Bool :=
  strictListEq strictResolvedTyEq a.tyArgs b.tyArgs &&
  a.constArgs == b.constArgs &&
  strictListEq (vtTraitRefEq 8) a.traitArgs b.traitArgs &&
  vtOptTraitRefEq a.selfTraitRef? b.selfTraitRef? &&
  strictListEq (vtParentWitEq 8) a.traitArgParents b.traitArgParents

theorem vtMonoEnvEq_eq {a b : MonoEnv} (h : vtMonoEnvEq a b = true) : a = b := by
  rcases a with ⟨tys₁, cs₁, trs₁, self₁, par₁⟩
  rcases b with ⟨tys₂, cs₂, trs₂, self₂, par₂⟩
  unfold vtMonoEnvEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨htys, hcs⟩, htrs⟩, hself⟩, hpar⟩
  rw [strictListEq_eq strictResolvedTyEq_eq htys, hcs,
      strictListEq_eq (vtTraitRefEq_eq 8) htrs,
      vtOptTraitRefEq_eq _ _ hself,
      strictListEq_eq (vtParentWitEq_eq 8) hpar]

define_vt_all_mono_keys

def vecTreeFnOfKey (k : MonoKey) : Option FnName :=
  if k.funId == 0 then if isEmptyMonoEnv k.env then some sumTreeName else none
  else if k.funId == 1 then if isEmptyMonoEnv k.env then some buildVecU64Name else none
  else if k.funId == 2 then if isEmptyMonoEnv k.env then some vecZstCountName else none
  else if k.funId == 3 then if isEmptyMonoEnv k.env then some boxMoveShallowName else none
  else if k.funId == 4 then if isEmptyMonoEnv k.env then some mainName else none
  else if k.funId == 5 then if isEmptyMonoEnv k.env then some printName else none
  else if k.funId == 6 then
    if vtMonoEnvEq k.env vecLenNodeKey.env then some vecLenNodeName
    else if vtMonoEnvEq k.env vecLenUnitKey.env then some vecLenUnitName
    else none
  else if k.funId == 7 then
    if vtMonoEnvEq k.env vecIndexNodeKey.env then some vecIndexNodeName
    else if vtMonoEnvEq k.env vecIndexU64Key.env then some vecIndexU64Name
    else none
  else if k.funId == 8 then
    if vtMonoEnvEq k.env vecNewNodeKey.env then some vecNewNodeName
    else if vtMonoEnvEq k.env vecNewU64Key.env then some vecNewU64Name
    else if vtMonoEnvEq k.env vecNewUnitKey.env then some vecNewUnitName
    else none
  else if k.funId == 9 then
    if vtMonoEnvEq k.env vecPushNodeKey.env then some vecPushNodeName
    else if vtMonoEnvEq k.env vecPushU64Key.env then some vecPushU64Name
    else if vtMonoEnvEq k.env vecPushUnitKey.env then some vecPushUnitName
    else none
  else if k.funId == 10 then
    if vtMonoEnvEq k.env vecPopU64Key.env then some vecPopU64Name else none
  else if k.funId == 11 then
    if vtMonoEnvEq k.env vecIndexMutU64Key.env then some vecIndexMutU64Name else none
  else if k.funId == 12 then
    if vtMonoEnvEq k.env boxNewNodeKey.env then some boxNewNodeName else none
  else if k.funId == 13 then
    if isEmptyMonoEnv k.env then some nodeDropGlueName else none
  else if k.funId == 45 then
    if vtMonoEnvEq k.env vecDropGlueNodeKey.env then some vecDropGlueNodeName
    else if vtMonoEnvEq k.env vecDropGlueU64Key.env then some vecDropGlueU64Name
    else if vtMonoEnvEq k.env vecDropGlueUnitKey.env then some vecDropGlueUnitName
    else none
  else if k.funId == 47 then
    if vtMonoEnvEq k.env boxDropGlueNodeKey.env then some boxDropGlueNodeName else none
  else if k.funId == 94 then
    if vtMonoEnvEq k.env boxDropNodeKey.env then some boxDropNodeName else none
  else none

def vecTreeTbl : MonoTables where
  fnOfKey := vecTreeFnOfKey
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
    if (vec_treeMonoProg.globals.get ⟨mkName gid⟩).isSome then some ⟨mkName gid⟩ else none

private theorem get_sumTreeMfn : vec_treeMonoProg.functions.get sumTreeName = some sumTreeMfn := by aeneas_kernel_rfl
private theorem get_buildVecU64Mfn : vec_treeMonoProg.functions.get buildVecU64Name = some buildVecU64Mfn := by aeneas_kernel_rfl
private theorem get_vecZstCountMfn : vec_treeMonoProg.functions.get vecZstCountName = some vecZstCountMfn := by aeneas_kernel_rfl
private theorem get_boxMoveShallowMfn : vec_treeMonoProg.functions.get boxMoveShallowName = some boxMoveShallowMfn := by aeneas_kernel_rfl
private theorem get_mainMfn : vec_treeMonoProg.functions.get mainName = some mainMfn := by aeneas_kernel_rfl

private theorem get_fd0 : vecTreeProgCrate.funDecls[0]? = some (some sumTreeFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd1 : vecTreeProgCrate.funDecls[1]? = some (some buildVecU64Fd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd2 : vecTreeProgCrate.funDecls[2]? = some (some vecZstCountFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd3 : vecTreeProgCrate.funDecls[3]? = some (some boxMoveShallowFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd4 : vecTreeProgCrate.funDecls[4]? = some (some mainFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl

prove_vt_all_lowered_and_inst

def vecTreeCerts :
    CrateLoweringAndMonoCerts X86_64 vecTreeProgCrate vecTreeProgBundle
      vec_treeMonoProg vecTreeSafeFunIds where
  oracleValid := vecTreeProgBundle_oracleValid
  polyTysWf := vecTreeProgBundle_polyTysWf
  oracleExact := vecTreeProgBundle_oracleExact
  noCycleStubs := vecTreeProgBundle_noCycleStubs
  tbl := vecTreeTbl
  mainFunId := 4
  mainName := mainName
  mainFn := mainMfn
  hEntry := rfl
  hMainKey := by aeneas_kernel_rfl
  hStartWrap := by aeneas_kernel_rfl
  hMainFn := get_mainMfn
  mainAbiOk := MainFnAbiOk.of_unit (by aeneas_kernel_rfl) (by aeneas_kernel_rfl) (by aeneas_kernel_rfl)
  safeFunLowered := by
    intro fid hmem
    simp only [vecTreeSafeFunIds, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨sumTreeFd, sumTreePf, get_fd0, sumTree_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [vecTreeTbl, vecTreeFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_sumTreeMfn hfn]; exact sumTree_inst
    · refine ⟨buildVecU64Fd, buildVecU64Pf, get_fd1, buildVecU64_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [vecTreeTbl, vecTreeFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_buildVecU64Mfn hfn]; exact buildVecU64_inst
    · refine ⟨vecZstCountFd, vecZstCountPf, get_fd2, vecZstCount_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [vecTreeTbl, vecTreeFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_vecZstCountMfn hfn]; exact vecZstCount_inst
    · refine ⟨boxMoveShallowFd, boxMoveShallowPf, get_fd3, boxMoveShallow_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [vecTreeTbl, vecTreeFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_boxMoveShallowMfn hfn]; exact boxMoveShallow_inst
    · refine ⟨mainFd, mainPf, get_fd4, main_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [vecTreeTbl, vecTreeFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_mainMfn hfn]; exact main_inst

end

end Aeneas.Showcases.VecAndRecursiveTree
