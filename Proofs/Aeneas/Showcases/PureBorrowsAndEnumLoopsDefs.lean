/-
  Wave-5B Showcase #1 (`M80`): `PureBorrowsAndEnumLoopsDefs`
  (`Aeneas.Showcases.PureBorrowsAndEnumLoops`).

  Isolates `import_llbc (withRegions := true)` for
  `Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc` (`92,793` bytes, extracted by
  Charon `0.1.341`) and discharges
  `pureBorrowsCerts : CrateLoweringAndMonoCertsCore X86_64 pure_borrowsRegCrate pure_borrowsBundle pure_borrowsMonoProg [0, 1, 2, 3]`
  with `0` `sorry`, `0` `bv_decide`, and `0` `native_decide`.
-/
import Proofs.Aeneas.Showcases.ShowcaseCertHelpersCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Showcases.PureBorrowsAndEnumLoops

open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.Aeneas.Showcases

import_llbc (allowHarnessIntrinsics := true) (quietWarnings := true) (withRegions := true)
  "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc" as pure_borrows

/-! ## Section 1: `InitOk`, `OracleValid`, `BundlePolyTysWf`, `OracleDeclExactNonLegacy`, & `ProgCtx` -/

theorem pure_borrowsMonoProg_initOk : pure_borrowsMonoProg.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (pure_borrowsMonoProg.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 pure_borrowsMonoProg 128 (by decide +kernel)]
  decide +kernel

set_option Elab.async false in
theorem pure_borrowsBundle_oracleValid :
    OracleValid X86_64 pure_borrowsMonoProg pure_borrowsBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 pure_borrowsMonoProg pure_borrowsBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    rw [Bool.and_eq_true]
    exact ⟨by aeneas_kernel_cbv, by aeneas_kernel_cbv⟩)

theorem pure_borrowsBundle_polyTysWf :
    BundlePolyTysWf X86_64 pure_borrowsMonoProg pure_borrowsBundle :=
  checkBundlePolyTysWfBool_sound (by decide +kernel)

theorem pure_borrowsBundle_noCycleStubs : OracleNoCycleStubs pure_borrowsBundle :=
  oracleNoCycleStubs_of_all (by decide +kernel)

private theorem pure_borrowsBundle_allPolyAdtClauses :
    checkAllPolyAdtClausesBool pure_borrowsBundle = true := by
  decide +kernel

set_option Elab.async false in
private theorem pure_borrowsBundle_oracleEntriesExact :
    checkOracleEntriesExactBool X86_64 pure_borrowsMonoProg pure_borrowsBundle = true := by
  aeneas_kernel_cbv

theorem pure_borrowsBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 pure_borrowsMonoProg pure_borrowsBundle declId :=
  checkBundleOracleExactBool_sound
    pure_borrowsBundle_allPolyAdtClauses pure_borrowsBundle_oracleEntriesExact

noncomputable def mkPureBorrowsProgCtx (env : GlobalEnv (BasicMem X86_64))
    (hprog : env.prog = pure_borrowsMonoProg) : ProgCtx X86_64 where
  bundle := pure_borrowsBundle
  env := env
  oracleValid := hprog ▸ pure_borrowsBundle_oracleValid
  polyTysWf := hprog ▸ pure_borrowsBundle_polyTysWf
  oracleExact := fun d => hprog ▸ pure_borrowsBundle_oracleExact d
  noCycleStubs := pure_borrowsBundle_noCycleStubs

/-! ## Section 2: Function Declarations, `MonoTables`, & `CrateLoweringAndMonoCertsCore` -/

def pureBorrowsSafeFunIds : List FunDeclId := [0, 1, 2, 3]

def pureBorrowsBaseTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 (smallLookupBundle pure_borrowsBundle 16) pure_borrowsMonoProg

def optMutSumZeroFd : FunDecl := findCrateFunDecl pure_borrowsCrate 0
def relay2HopFd : FunDecl := findCrateFunDecl pure_borrowsCrate 1
def overwriteAnonBumpFd : FunDecl := findCrateFunDecl pure_borrowsCrate 2
def mainFd : FunDecl := findCrateFunDecl pure_borrowsCrate 3
def printFd : FunDecl := findCrateFunDecl pure_borrowsCrate 4

def optMutSumZeroRegFd : MiniRust.LLBC.Reg.FunDecl := findRegCrateFunDecl pure_borrowsRegCrate 0
def relay2HopRegFd : MiniRust.LLBC.Reg.FunDecl := findRegCrateFunDecl pure_borrowsRegCrate 1
def overwriteAnonBumpRegFd : MiniRust.LLBC.Reg.FunDecl := findRegCrateFunDecl pure_borrowsRegCrate 2
def mainRegFd : MiniRust.LLBC.Reg.FunDecl := findRegCrateFunDecl pure_borrowsRegCrate 3

def optMutSumZeroPf : PolyFunction := findBundleFun pure_borrowsBundle 0 16
def relay2HopPf : PolyFunction := findBundleFun pure_borrowsBundle 1 16
def overwriteAnonBumpPf : PolyFunction := findBundleFun pure_borrowsBundle 2 16
def mainPf : PolyFunction := findBundleFun pure_borrowsBundle 3 16

def mainName : FnName :=
  (pureBorrowsBaseTbl.fnOfKey { funId := 3, env := emptyMonoEnv }).getD ⟨mkName 0⟩
def optMutSumZeroName : FnName :=
  (pureBorrowsBaseTbl.fnOfKey { funId := 0, env := emptyMonoEnv }).getD mainName
def relay2HopName : FnName :=
  (pureBorrowsBaseTbl.fnOfKey { funId := 1, env := emptyMonoEnv }).getD mainName
def overwriteAnonBumpName : FnName :=
  (pureBorrowsBaseTbl.fnOfKey { funId := 2, env := emptyMonoEnv }).getD mainName
def printName : FnName :=
  (pureBorrowsBaseTbl.fnOfKey { funId := 4, env := emptyMonoEnv }).getD mainName

def optMutSumZeroMfn : Function := (pure_borrowsMonoProg.functions.get optMutSumZeroName).getD scDummyMfn
def relay2HopMfn : Function := (pure_borrowsMonoProg.functions.get relay2HopName).getD scDummyMfn
def overwriteAnonBumpMfn : Function := (pure_borrowsMonoProg.functions.get overwriteAnonBumpName).getD scDummyMfn
def mainMfn : Function := (pure_borrowsMonoProg.functions.get mainName).getD scDummyMfn
def printMfn : Function := (pure_borrowsMonoProg.functions.get printName).getD scDummyMfn

def pureBorrowsFnOfKey (k : MonoKey) : Option FnName :=
  if k.funId == 0 then if isEmptyMonoEnv k.env then some optMutSumZeroName else none
  else if k.funId == 1 then if isEmptyMonoEnv k.env then some relay2HopName else none
  else if k.funId == 2 then if isEmptyMonoEnv k.env then some overwriteAnonBumpName else none
  else if k.funId == 3 then if isEmptyMonoEnv k.env then some mainName else none
  else pureBorrowsBaseTbl.fnOfKey k

def pureBorrowsTbl : MonoTables :=
  { pureBorrowsBaseTbl with fnOfKey := pureBorrowsFnOfKey }

private theorem get_optMutSumZeroMfn :
    pure_borrowsMonoProg.functions.get optMutSumZeroName = some optMutSumZeroMfn := by
  aeneas_kernel_rfl

private theorem get_relay2HopMfn :
    pure_borrowsMonoProg.functions.get relay2HopName = some relay2HopMfn := by
  aeneas_kernel_rfl

private theorem get_overwriteAnonBumpMfn :
    pure_borrowsMonoProg.functions.get overwriteAnonBumpName = some overwriteAnonBumpMfn := by
  aeneas_kernel_rfl

private theorem get_mainMfn :
    pure_borrowsMonoProg.functions.get mainName = some mainMfn := by
  aeneas_kernel_rfl

set_option Elab.async false in
private theorem optMutSumZero_lowered :
    AstFunLowered pure_borrowsCrate 8 pure_borrowsBundle optMutSumZeroFd optMutSumZeroPf := by
  aeneas_prove_lowered

set_option Elab.async false in
private theorem relay2Hop_lowered :
    AstFunLowered pure_borrowsCrate 8 pure_borrowsBundle relay2HopFd relay2HopPf := by
  aeneas_prove_lowered

set_option Elab.async false in
private theorem overwriteAnonBump_lowered :
    AstFunLowered pure_borrowsCrate 8 pure_borrowsBundle overwriteAnonBumpFd overwriteAnonBumpPf := by
  aeneas_prove_lowered

set_option Elab.async false in
private theorem main_lowered :
    AstFunLowered pure_borrowsCrate 8 pure_borrowsBundle mainFd mainPf := by
  aeneas_prove_lowered

set_option Elab.async false in
private theorem optMutSumZero_inst :
    LLBC.AstFunInst X86_64 pure_borrowsBundle pure_borrowsMonoProg pureBorrowsTbl
      optMutSumZeroPf emptyMonoEnv optMutSumZeroMfn := by
  aeneas_prove_inst

set_option Elab.async false in
private theorem relay2Hop_inst :
    LLBC.AstFunInst X86_64 pure_borrowsBundle pure_borrowsMonoProg pureBorrowsTbl
      relay2HopPf emptyMonoEnv relay2HopMfn := by
  aeneas_prove_inst

set_option Elab.async false in
private theorem overwriteAnonBump_inst :
    LLBC.AstFunInst X86_64 pure_borrowsBundle pure_borrowsMonoProg pureBorrowsTbl
      overwriteAnonBumpPf emptyMonoEnv overwriteAnonBumpMfn := by
  aeneas_prove_inst

set_option Elab.async false in
private theorem main_inst :
    LLBC.AstFunInst X86_64 pure_borrowsBundle pure_borrowsMonoProg pureBorrowsTbl
      mainPf emptyMonoEnv mainMfn := by
  aeneas_prove_inst

private theorem optMutSumZeroRegFd_erase : optMutSumZeroRegFd.erase = optMutSumZeroFd := by
  aeneas_kernel_rfl
private theorem relay2HopRegFd_erase : relay2HopRegFd.erase = relay2HopFd := by
  aeneas_kernel_rfl
private theorem overwriteAnonBumpRegFd_erase : overwriteAnonBumpRegFd.erase = overwriteAnonBumpFd := by
  aeneas_kernel_rfl
private theorem mainRegFd_erase : mainRegFd.erase = mainFd := by
  aeneas_kernel_rfl

def pureBorrowsCerts :
    CrateLoweringAndMonoCertsCore X86_64 pure_borrowsRegCrate pure_borrowsBundle
      pure_borrowsMonoProg pureBorrowsSafeFunIds where
  oracleValid := pure_borrowsBundle_oracleValid
  polyTysWf := pure_borrowsBundle_polyTysWf
  oracleExact := pure_borrowsBundle_oracleExact
  noCycleStubs := pure_borrowsBundle_noCycleStubs
  tbl := pureBorrowsTbl
  mainFunId := 3
  mainName := mainName
  mainFn := mainMfn
  hEntry := rfl
  hMainKey := by aeneas_kernel_rfl
  hStartWrap := by aeneas_kernel_rfl
  hMainFn := get_mainMfn
  mainAbiOk := MainFnAbiOk.of_unit (by aeneas_kernel_rfl) (by aeneas_kernel_rfl) (by aeneas_kernel_rfl)
  safeFunLowered := by
    intro fid hmem
    simp only [pureBorrowsSafeFunIds, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨optMutSumZeroRegFd, optMutSumZeroPf, by aeneas_kernel_rfl, ?_, ?_⟩
      · rw [pure_borrowsRegCrate_erase, optMutSumZeroRegFd_erase]; exact optMutSumZero_lowered
      · intro env fnName mfn hkey hfn
        dsimp only [pureBorrowsTbl, pureBorrowsFnOfKey] at hkey
        cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
        subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_optMutSumZeroMfn hfn]
        exact optMutSumZero_inst
    · refine ⟨relay2HopRegFd, relay2HopPf, by aeneas_kernel_rfl, ?_, ?_⟩
      · rw [pure_borrowsRegCrate_erase, relay2HopRegFd_erase]; exact relay2Hop_lowered
      · intro env fnName mfn hkey hfn
        dsimp only [pureBorrowsTbl, pureBorrowsFnOfKey] at hkey
        cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
        subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_relay2HopMfn hfn]
        exact relay2Hop_inst
    · refine ⟨overwriteAnonBumpRegFd, overwriteAnonBumpPf, by aeneas_kernel_rfl, ?_, ?_⟩
      · rw [pure_borrowsRegCrate_erase, overwriteAnonBumpRegFd_erase]; exact overwriteAnonBump_lowered
      · intro env fnName mfn hkey hfn
        dsimp only [pureBorrowsTbl, pureBorrowsFnOfKey] at hkey
        cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
        subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_overwriteAnonBumpMfn hfn]
        exact overwriteAnonBump_inst
    · refine ⟨mainRegFd, mainPf, by aeneas_kernel_rfl, ?_, ?_⟩
      · rw [pure_borrowsRegCrate_erase, mainRegFd_erase]; exact main_lowered
      · intro env fnName mfn hkey hfn
        dsimp only [pureBorrowsTbl, pureBorrowsFnOfKey] at hkey
        cases hemp : isEmptyMonoEnv env <;> simp [hemp] at hkey
        subst hkey; rw [isEmptyMonoEnv_eq_true hemp, prog_functions_get_eq_of_some get_mainMfn hfn]
        exact main_inst

end Aeneas.Showcases.PureBorrowsAndEnumLoops
