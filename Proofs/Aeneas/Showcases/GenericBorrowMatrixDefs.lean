/-
  Wave-5B Showcase #2 (`M81`): `GenericBorrowMatrixDefs`
  (`Aeneas.Showcases.GenericBorrowMatrix`).

  Isolates `import_llbc` for `Proofs/Aeneas/Showcases/rust_generic_matrix/generic_matrix.llbc`
  (extracted by Charon `0.1.341` with `--extract-opaque-bodies`) and discharges
  `genericMatrixCerts : CrateLoweringAndMonoCerts X86_64 generic_matrixCrate genericMatrixProgBundle generic_matrixMonoProg [0, 1, 2, 3, 4, 5, 6, 7, 8]`
  (covering both Mode-1 scalar and Mode-2 borrow-carrying instantiations of `id_poly`,
  `apply_id_twice`, and `swap_pair_poly`, plus `core::mem::swap` callers) with `0` `sorry`,
  `0` `bv_decide`, and `0` `native_decide`.
-/
import Proofs.Aeneas.Showcases.ShowcaseCertHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option compiler.extract_closed false

local stepindex Nat

namespace Aeneas.Showcases.GenericBorrowMatrix

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.IrisWP _root_.Aeneas.Showcases

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true)
  "Proofs/Aeneas/Showcases/rust_generic_matrix/generic_matrix.llbc" as generic_matrix

/-- Retains the exact non-`pointeeOnly` ADTs used by `generic_matrix.rs` (`TD[0]: ()` and
    `TD[1]: (T, U)` 2-tuple), excluding unused `core::fmt` stdlib entries. -/
def isGmAllowedNomKey : Nat → NominalTyKey → Bool
  | 0, _ => false
  | _ + 1, .bool => true
  | _ + 1, .int it => it.size.raw == 8
  | fuel + 1, .ref _ inner => isGmAllowedNomKey fuel inner
  | fuel + 1, .adt d ts [] =>
    Bool.or (d == 0 && ts.isEmpty) (d == 1 && ts.all (isGmAllowedNomKey fuel))
  | _, _ => false

def isGenericMatrixProgOracleEntry (e : OracleEntry) : Bool :=
  !e.pointeeOnly && Bool.or (e.declId == 0) (e.declId == 1) &&
  (e.typeArgNominalKeys.length == e.typeArgs.length) &&
  e.typeArgNominalKeys.all (isGmAllowedNomKey 5)

section SmallWitnessElab
open Lean Elab Command Meta

private def gmCollectListElems (root : Expr) : Array Expr := Id.run do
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

private def gmMkBalancedListAux : Nat → Expr → Array Expr → Nat → Nat → Expr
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
        (gmMkBalancedListAux fuel ty elems lo mid)
        (gmMkBalancedListAux fuel ty elems mid hi)

private def gmMkBalancedList (ty : Expr) (elems : Array Expr) (lo hi : Nat) : Expr :=
  gmMkBalancedListAux 64 ty elems lo hi

private def gmExtractNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => e.getAppArgs.findSome? fun a => match a with | .lit (.natVal n) => some n | _ => none

private def gmSliceArrayExpr (arrExpr : Expr) (maxLen : Nat) : MetaM Expr := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "gmSliceArrayExpr: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := gmCollectListElems (arrExpr.getArg! 1)
  let sliced := elems.extract 0 (Nat.min maxLen elems.size)
  return mkApp2 (mkConst ``Array.mk [Level.zero]) ty (gmMkBalancedList ty sliced 0 sliced.size)

private def gmFilterNatArrayLt (arrExpr : Expr) (bound : Nat) : MetaM (Expr × Bool) := do
  if !arrExpr.isAppOfArity ``Array.mk 2 then
    throwError "gmFilterNatArrayLt: expected Array.mk"
  let ty := arrExpr.getArg! 0
  let elems := gmCollectListElems (arrExpr.getArg! 1)
  let kept := elems.filter fun x => match gmExtractNatLit? x with | some n => n < bound | none => false
  return (mkApp2 (mkConst ``Array.mk [Level.zero]) ty (gmMkBalancedList ty kept 0 kept.size), !kept.isEmpty)

private def gmKernelNormCtorTree (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel' + 1, e => do
    if Bool.or e.isLit (Bool.or e.isSort e.isBVar) then return e
    let w ← match Lean.Kernel.whnf env {} e with
      | .ok w => pure w
      | .error err => throwError "gmKernelNormCtorTree: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if Bool.or w.isLit w.isSort then return w
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← gmKernelNormCtorTree env fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def gmAddSmallDecl (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : CommandElabM Unit := do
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

elab stx:"define_gm_small_witnesses" : command => do
  let ns ← getCurrNamespace
  modifyEnv fun e =>
    [ns ++ `generic_matrixCrate, ns ++ `generic_matrixRustcBundle,
     ns ++ `generic_matrixBundle, ns ++ `generic_matrixMonoProg].foldl
      Lean.addNoncomputable e
  let env ← getEnv
  let some (.defnInfo bInfo) := env.find? (ns ++ `generic_matrixBundle)
    | throwError "define_gm_small_witnesses: missing generic_matrixBundle"
  let bVal ← liftTermElabM do
    if bInfo.value.getAppFn.isConstOf ``MiniRust.Poly.PolyBundle.mk then
      return bInfo.value
    else
      match Lean.Kernel.whnf env {} bInfo.value with
      | .ok w => return w
      | .error err => throwError "define_gm_small_witnesses: whnf bundle failed: {err.toMessageData (← getOptions)}"
  let bArgs := bVal.getAppArgs
  let oListExpr := bArgs[7]!.getArg! 0
  let oTy := mkConst ``MiniRust.Poly.OracleEntry
  let nilTr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``MiniRust.Poly.TraitRefId)
  let predConst := mkConst (ns ++ `isGenericMatrixProgOracleEntry)
  let mut keptOracle : Array Expr := #[]
  for e in gmCollectListElems oListExpr do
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
  let progOracleName := ns ++ `genericMatrixProgOracle
  let progOracleExpr := mkApp (mkConst ``MiniRust.Poly.LayoutOracle.mk)
    (gmMkBalancedList oTy keptOracle 0 keptOracle.size)
  gmAddSmallDecl stx progOracleName (mkConst ``MiniRust.Poly.LayoutOracle) progOracleExpr

  let (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, rc17, hasRc, po19, noop20) ← liftTermElabM do
    let poly4 ← gmSliceArrayExpr bArgs[4]! 1800
    let mono5 ← gmSliceArrayExpr bArgs[5]! 0
    let tr6 ← gmSliceArrayExpr bArgs[6]! 1600
    let adt8 ← gmSliceArrayExpr bArgs[8]! 16
    let trt9 ← gmSliceArrayExpr bArgs[9]! 16
    let impl10 ← gmSliceArrayExpr bArgs[10]! 16
    let gl11 ← gmSliceArrayExpr bArgs[11]! 0
    let vt12 ← gmSliceArrayExpr bArgs[12]! 0
    let fn13 ← gmSliceArrayExpr bArgs[13]! 16
    let sk14 ← gmSliceArrayExpr bArgs[14]! 0
    let envNow ← getEnv
    let rcRaw := mkApp2 (mkConst ``MiniRust.Poly.computeReprCEnumClosure) poly4 adt8
    let rc17 ← gmKernelNormCtorTree envNow 128 rcRaw
    let hasRcB ← match Lean.Kernel.whnf envNow {} (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst ``Array.isEmpty [Level.zero]) (mkConst ``Nat) rc17)) with
      | .ok w => pure (w.isConstOf ``Bool.true)
      | .error _ => pure false
    let po19 ← gmSliceArrayExpr bArgs[19]! 0
    let (noop20, _) ← gmFilterNatArrayLt bArgs[20]! 16
    return (poly4, mono5, tr6, adt8, trt9, impl10, gl11, vt12, fn13, sk14, rc17, hasRcB, po19, noop20)
  let mut newBArgs := bArgs
  newBArgs := newBArgs.set! 4 poly4 |>.set! 5 mono5 |>.set! 6 tr6
    |>.set! 7 (mkConst progOracleName) |>.set! 8 adt8 |>.set! 9 trt9 |>.set! 10 impl10
    |>.set! 11 gl11 |>.set! 12 vt12 |>.set! 13 fn13 |>.set! 14 sk14
    |>.set! 16 (mkConst (if hasRc then ``true else ``false)) |>.set! 17 rc17
    |>.set! 18 (mkConst ``false) |>.set! 19 po19 |>.set! 20 noop20
  let progBundleExpr := mkAppN bVal.getAppFn newBArgs
  gmAddSmallDecl stx (ns ++ `genericMatrixProgBundle) (mkConst ``MiniRust.Poly.PolyBundle) progBundleExpr

  -- Slice `generic_matrixCrate` -> `genericMatrixProgCrate` (`typeDecls` 16, `funDecls` 16, `globalDecls` 0)
  -- and extract individual `FunDecl`s (`O(1)` AST terms)
  let some (.defnInfo cInfo) := (← getEnv).find? (ns ++ `generic_matrixCrate)
    | throwError "define_gm_small_witnesses: missing generic_matrixCrate"
  let cArgs := cInfo.value.getAppArgs
  let (cTys5, cFns6, cGls7, cTrs8, cImp9) ← liftTermElabM do
    let t5 ← gmSliceArrayExpr cArgs[5]! 16
    let f6 ← gmSliceArrayExpr cArgs[6]! 16
    let g7 ← gmSliceArrayExpr cArgs[7]! 0
    let tr8 ← gmSliceArrayExpr cArgs[8]! 16
    let im9 ← gmSliceArrayExpr cArgs[9]! 16
    return (t5, f6, g7, tr8, im9)
  let newCArgs := cArgs.set! 5 cTys5 |>.set! 6 cFns6 |>.set! 7 cGls7 |>.set! 8 cTrs8 |>.set! 9 cImp9
  gmAddSmallDecl stx (ns ++ `genericMatrixProgCrate) (mkConst ``MiniRust.LLBC.Crate)
    (mkAppN cInfo.value.getAppFn newCArgs)
  let fdOptElems := gmCollectListElems (cFns6.getArg! 1)
  let fdSpecs : List (Nat × Lean.Name) :=
    [(0, `idPolyFd), (1, `applyIdTwiceFd), (2, `swapPairPolyFd),
     (3, `useApplyIdMutFd), (4, `useSwapPairRepFd), (5, `useSwapPairNestFd),
     (6, `swapShrLiftFd), (7, `swapMutNestedFd), (8, `mainFd),
     (9, `printFd), (10, `memSwapFd)]
  for (idx, nm) in fdSpecs do
    let optE := fdOptElems[idx]!
    if !optE.isAppOfArity ``Option.some 2 then
      throwError "define_gm_small_witnesses: funDecls[{idx}] is not `some fd`"
    gmAddSmallDecl stx (ns ++ nm) (mkConst ``MiniRust.LLBC.FunDecl) (optE.getArg! 1)

  -- Extract individual `PolyFunction`s directly from `fn13`
  let pfElems := gmCollectListElems (fn13.getArg! 1)
  let pfSpecs : List (Nat × Lean.Name) :=
    [(0, `idPolyPf), (1, `applyIdTwicePf), (2, `swapPairPolyPf),
     (3, `useApplyIdMutPf), (4, `useSwapPairRepPf), (5, `useSwapPairNestPf),
     (6, `swapShrLiftPf), (7, `swapMutNestedPf), (8, `mainPf)]
  for (fid, nm) in pfSpecs do
    let envCur ← getEnv
    let mut found? : Option Expr := none
    for pfE in pfElems do
      if found?.isNone then
        let idE := pfE.getAppArgs[0]!
        if gmExtractNatLit? idE == some fid then
          found? := some pfE
        else
          if let .ok (.lit (.natVal n)) := Lean.Kernel.whnf envCur {} idE then
            if n == fid then found? := some pfE
    let some pfExpr := found?
      | throwError "define_gm_small_witnesses: missing PolyFunction {fid}"
    gmAddSmallDecl stx (ns ++ nm) (mkConst ``MiniRust.Poly.PolyFunction) pfExpr

elab stx:"gm_def_kernel_fn_name " id:ident " := " optTerm:term : command =>
  Command.liftTermElabM do
    let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MiniRust.FnName)
    let optE ← Term.elabTerm optTerm (some optTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let optE ← instantiateMVars optE
    let env ← getEnv
    let w ← match Lean.Kernel.whnf env {} optE with
      | .ok w => pure w
      | .error err => throwError "gm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    if !w.isAppOfArity ``Option.some 2 then
      throwError "gm_def_kernel_fn_name: `{optTerm}` did not reduce to `some fnName`"
    let fnW ← match Lean.Kernel.whnf env {} (w.getAppArgs[1]!) with
      | .ok fw => pure fw
      | .error err => throwError "gm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let nmW ← match Lean.Kernel.whnf env {} fnW.appArg! with
      | .ok nw => pure nw
      | .error err => throwError "gm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let natW ← match Lean.Kernel.whnf env {} (mkApp (mkConst ``UInt32.toNat) nmW.appArg!) with
      | .ok nw => pure nw
      | .error err => throwError "gm_def_kernel_fn_name: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
    let .lit (.natVal n) := natW
      | throwError "gm_def_kernel_fn_name: expected Nat literal, got {natW}"
    let valExpr := mkApp (mkConst ``MiniRust.FnName.mk)
      (mkApp (mkConst ``MiniRust.Poly.mkName) (mkNatLit n))
    let fullName := (← getCurrNamespace) ++ id.getId
    addDecl (.defnDecl
      { name := fullName, levelParams := [], type := mkConst ``MiniRust.FnName,
        value := valExpr, hints := .abbrev, safety := .safe })
    modifyEnv (Lean.addNoncomputable · fullName)
    addDeclarationRangesFromSyntax fullName stx

end SmallWitnessElab

define_gm_small_witnesses

noncomputable section

/-! ## Section 1: Focused `genericMatrixProgBundle`, `InitOk`, `OracleValid`, & `ProgCtx` -/

theorem generic_matrixMonoProg_initOk : generic_matrixMonoProg.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (generic_matrixMonoProg.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 generic_matrixMonoProg 128 (by decide +kernel)]
  decide +kernel

theorem genericMatrixProgBundle_withFreshClosures_eq :
    genericMatrixProgBundle.withFreshClosures = genericMatrixProgBundle := by
  have hpo : computePointeeOnlyClosure genericMatrixProgBundle.polyTypes genericMatrixProgBundle.adts
      genericMatrixProgBundle.oracle = genericMatrixProgBundle.pointeeOnlyClosure := by decide +kernel
  have hrc : computeReprCEnumClosure genericMatrixProgBundle.polyTypes genericMatrixProgBundle.adts =
      genericMatrixProgBundle.reprCEnumClosure := by decide +kernel
  have hpoB : (!genericMatrixProgBundle.pointeeOnlyClosure.isEmpty) =
      genericMatrixProgBundle.hasPointeeOnly := by decide +kernel
  have hrcB : (!genericMatrixProgBundle.reprCEnumClosure.isEmpty) =
      genericMatrixProgBundle.hasReprCEnum := by decide +kernel
  unfold PolyBundle.withFreshClosures
  dsimp only
  rw [hpo, hrc, hpoB, hrcB]

set_option Elab.async false in
theorem genericMatrixProgBundle_oracleValid :
    OracleValid X86_64 generic_matrixMonoProg genericMatrixProgBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 generic_matrixMonoProg genericMatrixProgBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    dsimp only
    rw [genericMatrixProgBundle_withFreshClosures_eq, Bool.and_eq_true]
    exact ⟨by aeneas_kernel_cbv, by aeneas_kernel_cbv⟩)

theorem genericMatrixProgBundle_polyTysWf :
    BundlePolyTysWf X86_64 generic_matrixMonoProg genericMatrixProgBundle :=
  checkBundlePolyTysWfBool_sound (by decide +kernel)

theorem genericMatrixProgBundle_noCycleStubs : OracleNoCycleStubs genericMatrixProgBundle :=
  oracleNoCycleStubs_of_all (by decide +kernel)

private theorem genericMatrixProgBundle_allPolyAdtClauses :
    checkAllPolyAdtClausesBool genericMatrixProgBundle = true := by
  decide +kernel

set_option Elab.async false in
private theorem genericMatrixProgBundle_oracleEntriesExact :
    checkOracleEntriesExactBool generic_matrixMonoProg genericMatrixProgBundle = true := by
  aeneas_kernel_cbv

theorem genericMatrixProgBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 generic_matrixMonoProg genericMatrixProgBundle declId :=
  checkBundleOracleExactBool_sound genericMatrixProgBundle_withFreshClosures_eq
    genericMatrixProgBundle_allPolyAdtClauses genericMatrixProgBundle_oracleEntriesExact

noncomputable def mkGenericMatrixProgCtx (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = generic_matrixMonoProg) : ProgCtx X86_64 where
  bundle := genericMatrixProgBundle
  env := env
  oracleValid := hprog ▸ genericMatrixProgBundle_oracleValid
  polyTysWf := hprog ▸ genericMatrixProgBundle_polyTysWf
  oracleExact := fun d => hprog ▸ genericMatrixProgBundle_oracleExact d
  noCycleStubs := genericMatrixProgBundle_noCycleStubs

/-! ## Section 2: Safe/Polymorphic `MonoKey`s, `MonoTables`, & `CrateLoweringAndMonoCerts` -/

def genericMatrixSafeFunIds : List FunDeclId := [0, 1, 2, 3, 4, 5, 6, 7, 8]

private def gmFnDirectCallees (func : Function) : List FnName :=
  func.blocks.entries.filterMap fun (_, bb) =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) .. => some nm
    | _ => none

-- Extract literal `FnName`s directly from the call graph rooted at `generic_matrixMonoProg.start`
gm_def_kernel_fn_name mainName :=
  (generic_matrixMonoProg.functions.get generic_matrixMonoProg.start).bind
    fun f => (gmFnDirectCallees f)[0]?
def mainMfn : Function := (generic_matrixMonoProg.functions.get mainName).getD scDummyMfn

gm_def_kernel_fn_name applyIdU64Name := (gmFnDirectCallees mainMfn)[0]?
def applyIdU64Mfn : Function := (generic_matrixMonoProg.functions.get applyIdU64Name).getD scDummyMfn

gm_def_kernel_fn_name idU64Name := (gmFnDirectCallees applyIdU64Mfn)[0]?
def idU64Mfn : Function := (generic_matrixMonoProg.functions.get idU64Name).getD scDummyMfn

gm_def_kernel_fn_name useApplyIdMutName := (gmFnDirectCallees mainMfn)[1]?
def useApplyIdMutMfn : Function := (generic_matrixMonoProg.functions.get useApplyIdMutName).getD scDummyMfn

gm_def_kernel_fn_name applyIdMutName := (gmFnDirectCallees useApplyIdMutMfn)[0]?
def applyIdMutMfn : Function := (generic_matrixMonoProg.functions.get applyIdMutName).getD scDummyMfn

gm_def_kernel_fn_name idMutName := (gmFnDirectCallees applyIdMutMfn)[0]?
def idMutMfn : Function := (generic_matrixMonoProg.functions.get idMutName).getD scDummyMfn

gm_def_kernel_fn_name useSwapPairRepName := (gmFnDirectCallees mainMfn)[2]?
def useSwapPairRepMfn : Function := (generic_matrixMonoProg.functions.get useSwapPairRepName).getD scDummyMfn

gm_def_kernel_fn_name swapPairRepName := (gmFnDirectCallees useSwapPairRepMfn)[0]?
def swapPairRepMfn : Function := (generic_matrixMonoProg.functions.get swapPairRepName).getD scDummyMfn

gm_def_kernel_fn_name useSwapPairNestName := (gmFnDirectCallees mainMfn)[3]?
def useSwapPairNestMfn : Function := (generic_matrixMonoProg.functions.get useSwapPairNestName).getD scDummyMfn

gm_def_kernel_fn_name swapPairNestName := (gmFnDirectCallees useSwapPairNestMfn)[0]?
def swapPairNestMfn : Function := (generic_matrixMonoProg.functions.get swapPairNestName).getD scDummyMfn

gm_def_kernel_fn_name swapShrLiftName := (gmFnDirectCallees mainMfn)[4]?
def swapShrLiftMfn : Function := (generic_matrixMonoProg.functions.get swapShrLiftName).getD scDummyMfn

gm_def_kernel_fn_name memSwapShrName := (gmFnDirectCallees swapShrLiftMfn)[0]?

gm_def_kernel_fn_name swapMutNestedName := (gmFnDirectCallees mainMfn)[5]?
def swapMutNestedMfn : Function := (generic_matrixMonoProg.functions.get swapMutNestedName).getD scDummyMfn

gm_def_kernel_fn_name memSwapMutName := (gmFnDirectCallees swapMutNestedMfn)[0]?

gm_def_kernel_fn_name memSwapU64Name := (gmFnDirectCallees mainMfn)[6]?
gm_def_kernel_fn_name printName := (gmFnDirectCallees mainMfn)[7]?

private theorem gm_not_eq_true_of_eq_false {c : Bool} (hc : c = false) : ¬(c = true) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

private theorem gm_not_eq_false_of_true {c : Bool} (hc : c = true) : ¬(c = false) :=
  fun h => Bool.noConfusion (hc.symm.trans h)

section EvalMonoKeyElab
open Lean Meta Elab Command Tactic

private def gmStepDataHead (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) (e0 : Expr) : TacticM Expr := do
  let env ← getEnv
  let mut cur := e0
  for _ in [:2048] do
    if Bool.or cur.isLit (Bool.or cur.isSort cur.isBVar) then
      return cur
    let w ← match Lean.Kernel.whnf env {} cur with
      | .ok w => pure w
      | .error err => throwError "gmEvalDataWithKernelCbv: Kernel.whnf failed: {err.toMessageData (← getOptions)}"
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
            if bL then pfL else mkApp2 (mkConst ``gm_not_eq_true_of_eq_false) eqArgs[1]! pfL
          else
            if !bL then pfL else mkApp2 (mkConst ``gm_not_eq_false_of_true) eqArgs[1]! pfL
        cur := mkAppN (mkApp2 args[2]! (toExpr isPos) pfProp) (args.extract 4 args.size)
      else
        return w
    else
      return w
  return cur

private def gmEvalDataWithKernelCbv (tmpls : Array AeneasWfBoolTmpl)
    (cache : IO.Ref (Std.HashMap Expr (Bool × Expr))) : Nat → Expr → TacticM Expr
  | 0, e => return e
  | fuel' + 1, e => do
    let w ← gmStepDataHead tmpls cache e
    if Bool.or w.isLit (Bool.or w.isSort w.isBVar) then return w
    let env ← getEnv
    let fn := w.getAppFn
    if fn.isConst then
      if let some (.ctorInfo cv) := env.find? fn.constName! then
        let args := w.getAppArgs
        let mut args' := args
        for i in [cv.numParams : args.size] do
          let a' ← gmEvalDataWithKernelCbv tmpls cache fuel' args[i]!
          args' := args'.set! i a'
        return mkAppN fn args'
    return w

private def gmAddDeclVal (stx : Syntax) (declName : Lean.Name) (tyExpr valExpr : Expr) : TacticM Unit := do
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

elab stx:"define_gm_all_mono_keys" : command =>
  Command.liftTermElabM do
    let ns ← getCurrNamespace
    let tmpls ← aeneasBuildWfBoolTmpls
    let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
    let dummyMVar ← mkFreshExprMVar (some (mkConst ``True))
    let _ ← (do
      let keyTy := mkConst ``MiniRust.Poly.MonoKey
      let bundleC := mkConst (ns ++ `genericMatrixProgBundle)
      let empC := mkConst ``Aeneas.Showcases.emptyMonoEnv
      let evalKey (nm : Lean.Name) (envExpr : Expr) (pfName : Lean.Name) (tgtId : Nat) : TacticM Expr := do
        let raw := mkApp5 (mkConst ``Aeneas.Showcases.resolveMonoKeyFromCallNth)
          bundleC envExpr (mkConst (ns ++ pfName)) (mkNatLit tgtId) (mkNatLit 0)
        let norm ← gmEvalDataWithKernelCbv tmpls cache 4096 raw
        gmAddDeclVal stx (ns ++ nm) keyTy norm
        return norm
      let kAppU64 ← evalKey `applyIdU64Key empC `mainPf 1
      let kAppMut ← evalKey `applyIdMutKey empC `useApplyIdMutPf 1
      let _ ← evalKey `idU64Key (kAppU64.getAppArgs[1]!) `applyIdTwicePf 0
      let _ ← evalKey `idMutKey (kAppMut.getAppArgs[1]!) `applyIdTwicePf 0
      let _ ← evalKey `swapPairRepKey empC `useSwapPairRepPf 2
      let _ ← evalKey `swapPairNestKey empC `useSwapPairNestPf 2
      let _ ← evalKey `memSwapShrKey empC `swapShrLiftPf 10
      let _ ← evalKey `memSwapMutKey empC `swapMutNestedPf 10
      let _ ← evalKey `memSwapU64Key empC `mainPf 10
      return ()).run { elaborator := .anonymous } |>.run { goals := [dummyMVar.mvarId!] }

elab stx:"prove_gm_all_lowered_and_inst" : command =>
  Command.liftTermElabM do
    let ns ← getCurrNamespace
    let tmpls ← aeneasBuildWfBoolTmpls
    let cache ← IO.mkRef ({} : Std.HashMap Expr (Bool × Expr))
    let dummyMVar ← mkFreshExprMVar (some (mkConst ``True))
    let instT ← synthInstance (mkApp (mkConst ``MiniRust.Target) (mkConst ``MiniRust.X86_64))
    let _ ← (do
      let krateC := mkConst (ns ++ `genericMatrixProgCrate)
      let ptrSz := mkNatLit 8
      let bundleC := mkConst (ns ++ `genericMatrixProgBundle)
      let progC := mkConst (ns ++ `generic_matrixMonoProg)
      let tblC := mkConst (ns ++ `genericMatrixTbl)
      let tC := mkConst ``MiniRust.X86_64
      let lowCertTy := mkConst ``LLBC.AstFunCert
      let instCertTy := mkConst ``LLBC.StandardFunInstCert
      let lowSpecs : List (Lean.Name × Lean.Name × Lean.Name) :=
        [(`idPoly_lowered, `idPolyFd, `idPolyPf),
         (`applyIdTwice_lowered, `applyIdTwiceFd, `applyIdTwicePf),
         (`swapPairPoly_lowered, `swapPairPolyFd, `swapPairPolyPf),
         (`useApplyIdMut_lowered, `useApplyIdMutFd, `useApplyIdMutPf),
         (`useSwapPairRep_lowered, `useSwapPairRepFd, `useSwapPairRepPf),
         (`useSwapPairNest_lowered, `useSwapPairNestFd, `useSwapPairNestPf),
         (`swapShrLift_lowered, `swapShrLiftFd, `swapShrLiftPf),
         (`swapMutNested_lowered, `swapMutNestedFd, `swapMutNestedPf),
         (`main_lowered, `mainFd, `mainPf)]
      for (thmNm, fdNm, pfNm) in lowSpecs do
        let fdC := mkConst (ns ++ fdNm)
        let pfC := mkConst (ns ++ pfNm)
        let synthE := mkAppN (mkConst ``LLBC.buildAstFunCert?) #[krateC, ptrSz, bundleC, fdC, pfC, mkNatLit 1024]
        let optCert ← gmEvalDataWithKernelCbv tmpls cache 4096 synthE
        if !optCert.isAppOfArity ``Option.some 2 then
          throwError "prove_gm_all_lowered_and_inst: buildAstFunCert? failed for {thmNm}"
        let certNm := ns ++ thmNm ++ `cert
        gmAddDeclVal stx certNm lowCertTy (optCert.getAppArgs[1]!)
        let certC := mkConst certNm
        let chkE := mkAppN (mkConst ``LLBC.checkAstFunLowers) #[krateC, ptrSz, bundleC, fdC, pfC, certC]
        let (okB, pfB) ← aeneasEvalClosedBool tmpls cache 2048 chkE
        if !okB then
          throwError "prove_gm_all_lowered_and_inst: checkAstFunLowers false for {thmNm}"
        let thmTy := mkAppN (mkConst ``LLBC.AstFunLowered) #[krateC, ptrSz, bundleC, fdC, pfC]
        let thmVal := mkAppN (mkConst ``LLBC.checkAstFunLowers_sound) #[krateC, ptrSz, bundleC, fdC, pfC, certC, pfB]
        addDecl (.thmDecl { name := ns ++ thmNm, levelParams := [], type := thmTy, value := thmVal })
        addDeclarationRangesFromSyntax (ns ++ thmNm) stx

      let empEnv := mkConst ``Aeneas.Showcases.emptyMonoEnv
      let keyEnv (kn : Lean.Name) : Expr := mkApp (mkConst ``MiniRust.Poly.MonoKey.env) (mkConst (ns ++ kn))
      let instSpecs : List (Lean.Name × Lean.Name × Expr × Lean.Name) :=
        [(`idU64_inst, `idPolyPf, keyEnv `idU64Key, `idU64Mfn),
         (`idMut_inst, `idPolyPf, keyEnv `idMutKey, `idMutMfn),
         (`applyIdU64_inst, `applyIdTwicePf, keyEnv `applyIdU64Key, `applyIdU64Mfn),
         (`applyIdMut_inst, `applyIdTwicePf, keyEnv `applyIdMutKey, `applyIdMutMfn),
         (`swapPairRep_inst, `swapPairPolyPf, keyEnv `swapPairRepKey, `swapPairRepMfn),
         (`swapPairNest_inst, `swapPairPolyPf, keyEnv `swapPairNestKey, `swapPairNestMfn),
         (`useApplyIdMut_inst, `useApplyIdMutPf, empEnv, `useApplyIdMutMfn),
         (`useSwapPairRep_inst, `useSwapPairRepPf, empEnv, `useSwapPairRepMfn),
         (`useSwapPairNest_inst, `useSwapPairNestPf, empEnv, `useSwapPairNestMfn),
         (`swapShrLift_inst, `swapShrLiftPf, empEnv, `swapShrLiftMfn),
         (`swapMutNested_inst, `swapMutNestedPf, empEnv, `swapMutNestedMfn),
         (`main_inst, `mainPf, empEnv, `mainMfn)]
      for (thmNm, pfNm, envE, mfnNm) in instSpecs do
        let pfC := mkConst (ns ++ pfNm)
        let mfnC := mkConst (ns ++ mfnNm)
        let synthE := mkAppN (mkConst ``LLBC.buildAstFunInstCert?) #[tC, instT, bundleC, progC, tblC, pfC, envE, mfnC]
        let optCert ← gmEvalDataWithKernelCbv tmpls cache 4096 synthE
        if !optCert.isAppOfArity ``Option.some 2 then
          throwError "prove_gm_all_lowered_and_inst: buildAstFunInstCert? failed for {thmNm}"
        let certNm := ns ++ thmNm ++ `cert
        gmAddDeclVal stx certNm instCertTy (optCert.getAppArgs[1]!)
        let certC := mkConst certNm
        let chkE := mkAppN (mkConst ``LLBC.checkAstFunInst) #[tC, instT, bundleC, progC, tblC, pfC, envE, mfnC, certC]
        let (okB, pfB) ← aeneasEvalClosedBool tmpls cache 2048 chkE
        if !okB then
          throwError "prove_gm_all_lowered_and_inst: checkAstFunInst false for {thmNm}"
        let thmTy := mkAppN (mkConst ``LLBC.AstFunInst) #[tC, instT, bundleC, progC, tblC, pfC, envE, mfnC]
        let thmVal := mkAppN (mkConst ``LLBC.checkAstFunInst_sound) #[tC, instT, bundleC, progC, tblC, pfC, envE, mfnC, certC, pfB]
        addDecl (.thmDecl { name := ns ++ thmNm, levelParams := [], type := thmTy, value := thmVal })
        addDeclarationRangesFromSyntax (ns ++ thmNm) stx
      return ()).run { elaborator := .anonymous } |>.run { goals := [dummyMVar.mvarId!] }

end EvalMonoKeyElab

private def gmAssocPairEq (a b : Nat × ResolvedTy) : Bool :=
  a.1 == b.1 && strictResolvedTyEq a.2 b.2

private theorem gmAssocPairEq_eq (a b : Nat × ResolvedTy) (h : gmAssocPairEq a b = true) :
    a = b := by
  rcases a with ⟨i1, t1⟩; rcases b with ⟨i2, t2⟩
  simp only [gmAssocPairEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, strictResolvedTyEq_eq _ _ h.2]

private def gmTraitRefEq : Nat → ResolvedTraitRef → ResolvedTraitRef → Bool
  | 0, _, _ => false
  | _ + 1, .NoopDestruct, .NoopDestruct => true
  | _ + 1, .UnknownDestruct, .UnknownDestruct => true
  | _ + 1, .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
  | _ + 1, .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
    tid1 == tid2 && strictListEq gmAssocPairEq as1 as2 && cc1 == cc2
  | fuel + 1, .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
    id1 == id2 && strictListEq strictResolvedTyEq ts1 ts2 &&
    cs1 == cs2 && strictListEq (gmTraitRefEq fuel) trs1 trs2
  | _, _, _ => false

private theorem gmTraitRefEq_eq :
    ∀ (fuel : Nat) (a b : ResolvedTraitRef), gmTraitRefEq fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    cases a <;> cases b <;> try (cases h; done)
    case Impl.Impl =>
      simp only [gmTraitRefEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, strictListEq_eq strictResolvedTyEq_eq h.1.1.2, h.1.2,
          strictListEq_eq (gmTraitRefEq_eq fuel) h.2]
    case NoopDestruct.NoopDestruct => rfl
    case UnknownDestruct.UnknownDestruct => rfl
    case UnsupportedDynAssocBound.UnsupportedDynAssocBound =>
      simp only [gmTraitRefEq, beq_iff_eq] at h; rw [h]
    case Builtin.Builtin =>
      simp only [gmTraitRefEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, strictListEq_eq gmAssocPairEq_eq h.1.2, h.2]

private def gmParentWitEq : Nat → TraitParentWitness → TraitParentWitness → Bool
  | 0, _, _ => false
  | _ + 1, .empty, .empty => true
  | fuel + 1, .mk bp1 ia1, .mk bp2 ia2 =>
    strictListEq (fun p1 p2 => gmTraitRefEq 8 p1.1 p2.1 && gmParentWitEq fuel p1.2 p2.2) bp1 bp2 &&
    strictListEq (gmParentWitEq fuel) ia1 ia2
  | _, _, _ => false

private theorem gmParentWitEq_eq :
    ∀ (fuel : Nat) (a b : TraitParentWitness), gmParentWitEq fuel a b = true → a = b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
    cases a <;> cases b <;> try (cases h; done)
    case empty.empty => rfl
    case mk.mk =>
      simp only [gmParentWitEq, Bool.and_eq_true] at h
      rw [strictListEq_eq (fun p1 p2 hp => by
            rcases p1 with ⟨r1, w1⟩; rcases p2 with ⟨r2, w2⟩
            simp only [Bool.and_eq_true] at hp
            rw [gmTraitRefEq_eq 8 _ _ hp.1, gmParentWitEq_eq fuel _ _ hp.2]) h.1,
          strictListEq_eq (gmParentWitEq_eq fuel) h.2]

private def gmOptTraitRefEq : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
  | none, none => true
  | some a, some b => gmTraitRefEq 8 a b
  | _, _ => false

private theorem gmOptTraitRefEq_eq (a b : Option ResolvedTraitRef) (h : gmOptTraitRefEq a b = true) :
    a = b := by
  cases a <;> cases b <;> try (cases h; done)
  · rfl
  · exact congrArg some (gmTraitRefEq_eq 8 _ _ h)

def gmMonoEnvEq (a b : MonoEnv) : Bool :=
  strictListEq strictResolvedTyEq a.tyArgs b.tyArgs &&
  a.constArgs == b.constArgs &&
  strictListEq (gmTraitRefEq 8) a.traitArgs b.traitArgs &&
  gmOptTraitRefEq a.selfTraitRef? b.selfTraitRef? &&
  strictListEq (gmParentWitEq 8) a.traitArgParents b.traitArgParents

theorem gmMonoEnvEq_eq {a b : MonoEnv} (h : gmMonoEnvEq a b = true) : a = b := by
  rcases a with ⟨tys₁, cs₁, trs₁, self₁, par₁⟩
  rcases b with ⟨tys₂, cs₂, trs₂, self₂, par₂⟩
  unfold gmMonoEnvEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨htys, hcs⟩, htrs⟩, hself⟩, hpar⟩
  rw [strictListEq_eq strictResolvedTyEq_eq htys, hcs,
      strictListEq_eq (gmTraitRefEq_eq 8) htrs,
      gmOptTraitRefEq_eq _ _ hself,
      strictListEq_eq (gmParentWitEq_eq 8) hpar]

-- Normalized concrete `MonoKey`s for polymorphic user functions `FD[0..2]` and `FD[10]` (`core::mem::swap`)
define_gm_all_mono_keys

def genericMatrixFnOfKey (k : MonoKey) : Option FnName :=
  if k.funId == 0 then
    if gmMonoEnvEq k.env idU64Key.env then some idU64Name
    else if gmMonoEnvEq k.env idMutKey.env then some idMutName
    else none
  else if k.funId == 1 then
    if gmMonoEnvEq k.env applyIdU64Key.env then some applyIdU64Name
    else if gmMonoEnvEq k.env applyIdMutKey.env then some applyIdMutName
    else none
  else if k.funId == 2 then
    if gmMonoEnvEq k.env swapPairRepKey.env then some swapPairRepName
    else if gmMonoEnvEq k.env swapPairNestKey.env then some swapPairNestName
    else none
  else if k.funId == 3 then if isEmptyMonoEnv k.env then some useApplyIdMutName else none
  else if k.funId == 4 then if isEmptyMonoEnv k.env then some useSwapPairRepName else none
  else if k.funId == 5 then if isEmptyMonoEnv k.env then some useSwapPairNestName else none
  else if k.funId == 6 then if isEmptyMonoEnv k.env then some swapShrLiftName else none
  else if k.funId == 7 then if isEmptyMonoEnv k.env then some swapMutNestedName else none
  else if k.funId == 8 then if isEmptyMonoEnv k.env then some mainName else none
  else if k.funId == 9 then if isEmptyMonoEnv k.env then some printName else none
  else if k.funId == 10 then
    if gmMonoEnvEq k.env memSwapShrKey.env then some memSwapShrName
    else if gmMonoEnvEq k.env memSwapMutKey.env then some memSwapMutName
    else if gmMonoEnvEq k.env memSwapU64Key.env then some memSwapU64Name
    else none
  else none

def genericMatrixTbl : MonoTables where
  fnOfKey := genericMatrixFnOfKey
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
  globalOfId := fun _ => none

private theorem get_idU64Mfn : generic_matrixMonoProg.functions.get idU64Name = some idU64Mfn := by aeneas_kernel_rfl
private theorem get_idMutMfn : generic_matrixMonoProg.functions.get idMutName = some idMutMfn := by aeneas_kernel_rfl
private theorem get_applyIdU64Mfn : generic_matrixMonoProg.functions.get applyIdU64Name = some applyIdU64Mfn := by aeneas_kernel_rfl
private theorem get_applyIdMutMfn : generic_matrixMonoProg.functions.get applyIdMutName = some applyIdMutMfn := by aeneas_kernel_rfl
private theorem get_swapPairRepMfn : generic_matrixMonoProg.functions.get swapPairRepName = some swapPairRepMfn := by aeneas_kernel_rfl
private theorem get_swapPairNestMfn : generic_matrixMonoProg.functions.get swapPairNestName = some swapPairNestMfn := by aeneas_kernel_rfl
private theorem get_useApplyIdMutMfn : generic_matrixMonoProg.functions.get useApplyIdMutName = some useApplyIdMutMfn := by aeneas_kernel_rfl
private theorem get_useSwapPairRepMfn : generic_matrixMonoProg.functions.get useSwapPairRepName = some useSwapPairRepMfn := by aeneas_kernel_rfl
private theorem get_useSwapPairNestMfn : generic_matrixMonoProg.functions.get useSwapPairNestName = some useSwapPairNestMfn := by aeneas_kernel_rfl
private theorem get_swapShrLiftMfn : generic_matrixMonoProg.functions.get swapShrLiftName = some swapShrLiftMfn := by aeneas_kernel_rfl
private theorem get_swapMutNestedMfn : generic_matrixMonoProg.functions.get swapMutNestedName = some swapMutNestedMfn := by aeneas_kernel_rfl
private theorem get_mainMfn : generic_matrixMonoProg.functions.get mainName = some mainMfn := by aeneas_kernel_rfl

private theorem get_fd0 : genericMatrixProgCrate.funDecls[0]? = some (some idPolyFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd1 : genericMatrixProgCrate.funDecls[1]? = some (some applyIdTwiceFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd2 : genericMatrixProgCrate.funDecls[2]? = some (some swapPairPolyFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd3 : genericMatrixProgCrate.funDecls[3]? = some (some useApplyIdMutFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd4 : genericMatrixProgCrate.funDecls[4]? = some (some useSwapPairRepFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd5 : genericMatrixProgCrate.funDecls[5]? = some (some useSwapPairNestFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd6 : genericMatrixProgCrate.funDecls[6]? = some (some swapShrLiftFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd7 : genericMatrixProgCrate.funDecls[7]? = some (some swapMutNestedFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl
private theorem get_fd8 : genericMatrixProgCrate.funDecls[8]? = some (some mainFd) := by
  rw [← Array.getElem?_toList]; aeneas_kernel_rfl

prove_gm_all_lowered_and_inst

def genericMatrixCerts :
    CrateLoweringAndMonoCerts X86_64 genericMatrixProgCrate genericMatrixProgBundle
      generic_matrixMonoProg genericMatrixSafeFunIds where
  oracleValid := genericMatrixProgBundle_oracleValid
  polyTysWf := genericMatrixProgBundle_polyTysWf
  oracleExact := genericMatrixProgBundle_oracleExact
  noCycleStubs := genericMatrixProgBundle_noCycleStubs
  tbl := genericMatrixTbl
  mainFunId := 8
  mainName := mainName
  mainFn := mainMfn
  hEntry := rfl
  hMainKey := by aeneas_kernel_rfl
  hStartWrap := by aeneas_kernel_rfl
  hMainFn := get_mainMfn
  mainAbiOk := MainFnAbiOk.of_unit (by aeneas_kernel_rfl) (by aeneas_kernel_rfl) (by aeneas_kernel_rfl)
  safeFunLowered := by
    intro fid hmem
    simp only [genericMatrixSafeFunIds, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨idPolyFd, idPolyPf, get_fd0, idPoly_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      change (if gmMonoEnvEq env idU64Key.env then some idU64Name
        else if gmMonoEnvEq env idMutKey.env then some idMutName else none) = some fnName at hkey
      by_cases h1 : gmMonoEnvEq env idU64Key.env = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hkey; subst hkey
        rw [gmMonoEnvEq_eq h1, prog_functions_get_eq_of_some get_idU64Mfn hfn]; exact idU64_inst
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hkey
        cases h2 : gmMonoEnvEq env idMutKey.env <;> simp [h2] at hkey
        subst hkey; rw [gmMonoEnvEq_eq h2, prog_functions_get_eq_of_some get_idMutMfn hfn]; exact idMut_inst
    · refine ⟨applyIdTwiceFd, applyIdTwicePf, get_fd1, applyIdTwice_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      change (if gmMonoEnvEq env applyIdU64Key.env then some applyIdU64Name
        else if gmMonoEnvEq env applyIdMutKey.env then some applyIdMutName else none) = some fnName at hkey
      by_cases h1 : gmMonoEnvEq env applyIdU64Key.env = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hkey; subst hkey
        rw [gmMonoEnvEq_eq h1, prog_functions_get_eq_of_some get_applyIdU64Mfn hfn]; exact applyIdU64_inst
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hkey
        cases h2 : gmMonoEnvEq env applyIdMutKey.env <;> simp [h2] at hkey
        subst hkey; rw [gmMonoEnvEq_eq h2, prog_functions_get_eq_of_some get_applyIdMutMfn hfn]; exact applyIdMut_inst
    · refine ⟨swapPairPolyFd, swapPairPolyPf, get_fd2, swapPairPoly_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      change (if gmMonoEnvEq env swapPairRepKey.env then some swapPairRepName
        else if gmMonoEnvEq env swapPairNestKey.env then some swapPairNestName else none) = some fnName at hkey
      by_cases h1 : gmMonoEnvEq env swapPairRepKey.env = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hkey; subst hkey
        rw [gmMonoEnvEq_eq h1, prog_functions_get_eq_of_some get_swapPairRepMfn hfn]; exact swapPairRep_inst
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hkey
        cases h2 : gmMonoEnvEq env swapPairNestKey.env <;> simp [h2] at hkey
        subst hkey; rw [gmMonoEnvEq_eq h2, prog_functions_get_eq_of_some get_swapPairNestMfn hfn]; exact swapPairNest_inst
    · refine ⟨useApplyIdMutFd, useApplyIdMutPf, get_fd3, useApplyIdMut_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [genericMatrixTbl, genericMatrixFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_useApplyIdMutMfn hfn]; exact useApplyIdMut_inst
    · refine ⟨useSwapPairRepFd, useSwapPairRepPf, get_fd4, useSwapPairRep_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [genericMatrixTbl, genericMatrixFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_useSwapPairRepMfn hfn]; exact useSwapPairRep_inst
    · refine ⟨useSwapPairNestFd, useSwapPairNestPf, get_fd5, useSwapPairNest_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [genericMatrixTbl, genericMatrixFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_useSwapPairNestMfn hfn]; exact useSwapPairNest_inst
    · refine ⟨swapShrLiftFd, swapShrLiftPf, get_fd6, swapShrLift_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [genericMatrixTbl, genericMatrixFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_swapShrLiftMfn hfn]; exact swapShrLift_inst
    · refine ⟨swapMutNestedFd, swapMutNestedPf, get_fd7, swapMutNested_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [genericMatrixTbl, genericMatrixFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_swapMutNestedMfn hfn]; exact swapMutNested_inst
    · refine ⟨mainFd, mainPf, get_fd8, main_lowered, ?_⟩
      intro env fnName mfn hkey hfn
      dsimp only [genericMatrixTbl, genericMatrixFnOfKey] at hkey
      cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
      subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_mainMfn hfn]; exact main_inst

end

end Aeneas.Showcases.GenericBorrowMatrix
