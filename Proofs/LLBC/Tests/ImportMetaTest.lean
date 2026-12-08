import LLBC.Import.Meta
import Proofs.LLBC.StructLoweringConcrete

namespace LLBC.Tests.ImportMetaTest

import_llbc "Proofs/LLBC/Showcases/rust_gcd/gcd.llbc" as gcd

example : MiniRust.LLBC.Crate := gcdCrate
example : MiniRust.Poly.PolyBundle := gcdRustcBundle
example : MiniRust.Poly.PolyBundle := gcdBundle
example : MiniRust.Program := gcdMonoProg

theorem gcdMonoProg_wf : gcdMonoProg.Wf MiniRust.X86_64 := by
  unfold MiniRust.Program.Wf
  decide +kernel

theorem gcdBundle_oracleValid :
    MiniRust.Poly.OracleValid MiniRust.X86_64 gcdMonoProg gcdBundle :=
  MiniRust.Poly.checkBundleOracle_sound MiniRust.X86_64 gcdMonoProg gcdBundle
    (by cbv)

-- Note: `importLlbc?`, `completeBundleOracle?`, and `monomorphize?` internally use
-- `Std.HashMap` / `Std.HashSet` (whose buckets hash via `USize` /
-- `System.Platform.numBits`, an `extern` constant) and `partial` helpers such as
-- `tyHasSafePtr`, so round-trip equality does not reduce in the Lean kernel (`cbv`/`rfl`).
-- We verify the entire round-trip pipeline at elaboration time via `#guard`.
#guard (gcdCrate.hasErrors == false)
#guard (reprStr (MiniRust.LLBC.importLlbc? MiniRust.X86_64 gcdCrate) ==
  reprStr (Except.ok gcdRustcBundle : Except String MiniRust.Poly.PolyBundle))
#guard (reprStr (MiniRust.Poly.completeBundleOracle? MiniRust.X86_64 gcdRustcBundle) ==
  reprStr (Except.ok gcdBundle : Except String MiniRust.Poly.PolyBundle))
#guard (MiniRust.Poly.monomorphize? MiniRust.X86_64 gcdBundle == .ok gcdMonoProg)
#guard (reprStr (MiniRust.LLBC.monomorphizeLlbc? MiniRust.X86_64 gcdCrate) ==
  reprStr (Except.ok (gcdBundle, gcdMonoProg) : Except String (MiniRust.Poly.PolyBundle × MiniRust.Program)))
#guard (MiniRust.Poly.verifyFixedOracle MiniRust.X86_64 gcdBundle == .ok ())
#guard (MiniRust.Poly.checkBundleOracle MiniRust.X86_64 gcdMonoProg gcdBundle == .ok ())

theorem gcdRustcBundle_eq_gcdBundle : gcdRustcBundle = gcdBundle := rfl

private def gcdCert : LLBC.LowerCert :=
  LLBC.LowerCert.ofList
    [ .basic 0
    , .basic 1
    , .loop 1 (some 6)
        (LLBC.LowerCert.ofList
          [ .basic 1
          , .basic 1
          , .basic 1
          , .basic 1
          , .switch [(0, 1)] [2, 3] (some 7)
              (LLBC.LowerBranchCerts.ofList
                [ [ .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1
                  , .assert 4 8
                  , .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1
                  , .basic 1, .basic 1, .basic 1, .basic 1, .basic 1, .basic 1 ]
                , [ .brk 6 ] ])
          , .cont 1 ])
    , .basic 1
    , .basic 1
    , .basic 1
    , .ret ]

private def gcdMainCert : LLBC.LowerCert :=
  LLBC.LowerCert.ofList
    [ .basic 0
    , .basic 1
    , .call 1 (some 2) (LLBC.LowerCert.ofList [.ub])
    , .basic 1
    , .basic 1
    , .basic 1
    , .call 3 (some 4) (LLBC.LowerCert.ofList [.ub])
    , .basic 1
    , .basic 1
    , .basic 1
    , .basic 1
    , .ret ]

/-- Kernel-checked lowering certification for the Charon-imported `gcd::gcd` function
    against `gcdBundle` via `LLBC.checkConcreteLowersToFun_sound`. -/
theorem gcd_fun_lowersToFun :
    let fd := (gcdCrate.funDecls[0]'(by decide)).get (by decide)
    let pf := gcdBundle.functions[0]'(by decide)
    LLBC.LowersToFun (LLBC.concreteLoweringOracle gcdCrate gcdBundle fd) fd pf :=
  LLBC.checkConcreteLowersToFun_sound gcdCrate gcdBundle _ _ gcdCert (by decide)

/-- Kernel-checked lowering certification for the Charon-imported `gcd::main` function
    against `gcdBundle` via `LLBC.checkConcreteLowersToFun_sound`. -/
theorem gcd_main_lowersToFun :
    let fd := (gcdCrate.funDecls[1]'(by decide)).get (by decide)
    let pf := gcdBundle.functions[1]'(by decide)
    LLBC.LowersToFun (LLBC.concreteLoweringOracle gcdCrate gcdBundle fd) fd pf :=
  LLBC.checkConcreteLowersToFun_sound gcdCrate gcdBundle _ _ gcdMainCert (by decide)

/-- Kernel-checked lowering certification for `gcd::gcd` against `gcdRustcBundle`. -/
theorem gcd_fun_rustc_lowersToFun :
    let fd := (gcdCrate.funDecls[0]'(by decide)).get (by decide)
    let pf := gcdRustcBundle.functions[0]'(by decide)
    LLBC.LowersToFun (LLBC.concreteLoweringOracle gcdCrate gcdRustcBundle fd) fd pf :=
  gcd_fun_lowersToFun

/-- Kernel-checked lowering certification for `gcd::main` against `gcdRustcBundle`. -/
theorem gcd_main_rustc_lowersToFun :
    let fd := (gcdCrate.funDecls[1]'(by decide)).get (by decide)
    let pf := gcdRustcBundle.functions[1]'(by decide)
    LLBC.LowersToFun (LLBC.concreteLoweringOracle gcdCrate gcdRustcBundle fd) fd pf :=
  gcd_main_lowersToFun

/-! ## Cross-Module Smoke Tests (`P2-1` Visibility & `P3-2` `checkLowersToBlock`) -/

section CrossModuleSmoke

theorem smoke_dropPreciseWithSteps_crossModule
    {krate : MiniRust.LLBC.Crate} {bundle : MiniRust.Poly.PolyBundle} {fd : MiniRust.LLBC.FunDecl}
    {pfLocals : List (Nat × MiniRust.Poly.PolyTyId)}
    {place : LLBCPlace} {fnPtr : LLBCFnPtr}
    {steps : List (List MiniRust.Poly.PolyStatement × MiniRust.Poly.PolyTerminator)}
    {sl : MiniRust.Poly.PolyStatement} {callee : MiniRust.Poly.PolyCallee}
    {arg : MiniRust.Poly.PolyArgumentExpr} {retLoc : Nat}
    {tail uwDeads : List MiniRust.Poly.PolyStatement} {usizeId : MiniRust.Poly.PolyTyId}
    (h : (concreteLoweringOracle krate bundle fd).dropPreciseWithStepsLowersWithLocals pfLocals
      place fnPtr steps sl callee arg retLoc tail uwDeads)
    (husz : cIsUsizePolyTy bundle usizeId = true) :
    (∃ hoistState : HoistState,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      isStorageDeadListOf (cHoistEnvLocals hoistState.avail) tail = true) ∧
    bundle.polyTypes[usizeId]? = some (.Int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }) := by
  obtain ⟨⟨hoistState, _pp, _ptrTy, _pt, hchk, _hsl, _hretGe, _hunp, _hcal, _harg, _hpp, _hty, _hpt,
      _hused, htail, _hfreed, _huw⟩, ⟨_retTyId, _hmem, hunit⟩⟩ :=
    concrete_dropPreciseWithStepsLowers_spec_withLocals h
  have hchk' := hchk
  unfold cCheckHoistStepsCore at hchk'
  have _ := cIsUnitPolyTy_spec hunit
  exact ⟨⟨hoistState, hchk, htail⟩, cIsUsizePolyTy_eq husz⟩

theorem smoke_callFullRegular_crossModule
    {krate : MiniRust.LLBC.Crate} {bundle : MiniRust.Poly.PolyBundle} {fd : MiniRust.LLBC.FunDecl}
    {pfLocals : List (Nat × MiniRust.Poly.PolyTyId)} {c : LLBCCall} {dest : LLBCPlace} {fp : LLBCFnPtr}
    {steps : List (List MiniRust.Poly.PolyStatement × MiniRust.Poly.PolyTerminator)}
    {preStmts : List MiniRust.Poly.PolyStatement} {callee : MiniRust.Poly.PolyCallee}
    {cc : MiniRust.CallingConvention} {args : List MiniRust.Poly.PolyArgumentExpr}
    {retPlace : MiniRust.Poly.PolyPlaceExpr} {postStmts uwDeads : List MiniRust.Poly.PolyStatement}
    (hfunc : c.func = .Regular fp)
    (h : (concreteLoweringOracle krate bundle fd).callFullLowersWithLocals pfLocals
      c dest steps preStmts callee cc args retPlace postStmts uwDeads) :
    ∃ (hoistState : HoistState) (info : CallPreInfo),
      hoistState.avail = hoistState.avail ∧
      info.availTmps = info.availTmps ∧
      info.packedArgMap = info.packedArgMap ∧
      info.retTmp? = info.retTmp? ∧
      cCheckCallPreAndVt krate bundle concreteDefaultFuel c dest retPlace hoistState [] preStmts
        (cMinSynthLocal fd) (some pfLocals) = some info := by
  obtain ⟨hoistState, info, _hvt, _hchk, hpre, _hfp, _habi, _hargs, _hdest, _hpost, _hused, _huw⟩ :=
    concrete_callFullLowers_regular_withLocals hfunc h
  have hpre' := hpre
  unfold cCheckCallPreAndVt at hpre'
  exact ⟨hoistState, info, rfl, rfl, rfl, rfl, hpre⟩

theorem smoke_boxAssign_crossModule
    {krate : MiniRust.LLBC.Crate} {bundle : MiniRust.Poly.PolyBundle} {fd : MiniRust.LLBC.FunDecl}
    {pfLocals : List (Nat × MiniRust.Poly.PolyTyId)} {argCount : Nat} {dest : LLBCPlace}
    {ref : MiniRust.LLBC.TypeDeclRef} {ops : List MiniRust.LLBC.Operand}
    {ss : List MiniRust.Poly.PolyStatement}
    (hbox : cIsLoweredBoxTy krate dest.ty = true)
    (h : (concreteLoweringOracle krate bundle fd).stmtLowersWithLocals pfLocals argCount
      (.Assign dest (.Aggregate (.Adt ref none none) ops)) ss) :
    cCheckBoxAggregateStmts krate bundle concreteDefaultFuel [] dest ops ss
      (cMinSynthLocal fd) [] (some pfLocals) = true := by
  have hres := concrete_stmtLowers_boxAssign_withLocals hbox h
  have hres' := hres
  unfold cCheckBoxAggregateStmts at hres'
  exact hres

theorem smoke_switchBool_crossModule
    {krate : MiniRust.LLBC.Crate} {bundle : MiniRust.Poly.PolyBundle} {fd : MiniRust.LLBC.FunDecl}
    {pfLocals : List (Nat × MiniRust.Poly.PolyTyId)} {data : LLBCSwitchData}
    {branches : List LLBCBlock}
    {steps : List (List MiniRust.Poly.PolyStatement × MiniRust.Poly.PolyTerminator)}
    {scrut : MiniRust.Poly.PolyValueExpr} {casePairs : List (Int × Nat)}
    {branchDeads : List (List MiniRust.Poly.PolyStatement)}
    (hbool : cOperandTy data.scrutinee = .Scalar .Bool)
    (hnonEnum : match data.scrutinee with
      | .Copy p | .Move p => match p.ty with | .Adt _ => False | _ => True
      | .Const _ => True)
    (h : (concreteLoweringOracle krate bundle fd).switchWithStepsLowersWithLocals pfLocals
      data branches steps scrut casePairs branchDeads) :
    ∃ hoistState : HoistState,
      cCheckHoistStepsCore krate bundle concreteDefaultFuel steps (cMinSynthLocal fd) (some pfLocals) = some hoistState ∧
      (allPairwise data.branches casePairs fun (c, brIdx) (iv, brIdx') =>
        brIdx == brIdx' && cConstSwitchInt? krate c == some iv) = true ∧
      cHoistStateUsedOk hoistState (cPolyExprLocalsUsed scrut) = true ∧
      (branchDeads.all fun ds =>
        isStorageDeadListOf (cHoistEnvLocals hoistState.avail) ds &&
        cAllLiveFreed hoistState.avail ds) = true := by
  obtain ⟨hoistState, _u8Id, _rawVal, hchk, _hscrut, _hu8, _hop, hcases, hused, hdeads⟩ :=
    concrete_switchWithStepsLowers_bool_withLocals hbool hnonEnum h
  exact ⟨hoistState, hchk, hcases, hused, hdeads⟩

private def smokeBlocks : PolyBlockMap :=
  [(0, { kind := .Regular, statements := [.StorageLive 3, .StorageDead 3], terminator := .Return })]

private def smokeBlock : LLBCBlock :=
  { statements := [.StorageLive 3, .StorageDead 3, .Return] }

private def smokeExits : PolyStructuredExits :=
  { normal := none, ret := none, abort := none, brk := [], cont := [] }

theorem smoke_checkLowersToBlock_withLocals :
    let fd := (gcdCrate.funDecls[0]'(by decide)).get (by decide)
    let pf := gcdBundle.functions[0]'(by decide)
    LowersToBlock (concreteLoweringOracle gcdCrate gcdBundle fd)
      smokeBlocks 2 .Regular 0 smokeExits .ret smokeBlock pf.locals :=
  checkLowersToBlock_sound (concreteDecLoweringOracle gcdCrate gcdBundle _)
    smokeBlocks 2 .Regular 0 smokeExits .ret smokeBlock
    (LowerCert.ofList [.basic 1, .basic 1, .ret]) (by decide)

example : (gcdBundle.functions[0]'(by decide)).locals.isEmpty = false := by decide

end CrossModuleSmoke

end LLBC.Tests.ImportMetaTest
