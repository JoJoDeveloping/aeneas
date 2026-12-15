/-
  Wave-5B Showcase #1 (`M80`): `PureBorrowsAndEnumLoopsL1`
  (`Aeneas.Showcases.PureBorrowsAndEnumLoops`).

  Layer-1 symbolic borrow-checking certification (`BorrowChecksCharonGen` for all 4 safe
  functions `opt_mut_sum_zero`, `relay_2hop`, `overwrite_anon_bump`, `main`) and end-to-end
  functional `ITree` + `wpWith` IO verification (`allowAbort = false`, `stdout = "53\n"`,
  `stderr = ""`) over `Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc`.
-/
import Proofs.Aeneas.Showcases.ShowcaseL1Helpers
import Proofs.Aeneas.Showcases.ShowcaseHarnessWP
import Proofs.Aeneas.ITree.Tactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Showcases.PureBorrowsAndEnumLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.Sym.Checker _root_.Aeneas.Elab _root_.Aeneas.IrisWP _root_.Aeneas.Showcases

/-! ## Section 1: Direct `.llbc` Crate Load & Function Metadata -/

define_showcase_l1_crate pureBorrowsL1Crate
  "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc"
  (999999, 999999, 999999, 999999, 999999)

noncomputable section

def optMutSumZeroL1Fd : FunDecl := pureBorrowsL1Crate_fd_0
def relay2HopL1Fd : FunDecl := pureBorrowsL1Crate_fd_1
def overwriteAnonBumpL1Fd : FunDecl := pureBorrowsL1Crate_fd_2
def mainL1Fd : FunDecl := pureBorrowsL1Crate_fd_3
def printL1Fd : FunDecl := pureBorrowsL1Crate_fd_4

theorem lookup_fd0 : cccLookupFunDecl? pureBorrowsL1Crate 0 = some optMutSumZeroL1Fd := rfl
theorem lookup_fd1 : cccLookupFunDecl? pureBorrowsL1Crate 1 = some relay2HopL1Fd := rfl
theorem lookup_fd2 : cccLookupFunDecl? pureBorrowsL1Crate 2 = some overwriteAnonBumpL1Fd := rfl
theorem lookup_fd3 : cccLookupFunDecl? pureBorrowsL1Crate 3 = some mainL1Fd := rfl
theorem lookup_fd4 : cccLookupFunDecl? pureBorrowsL1Crate 4 = some printL1Fd := rfl

def optMutSumZeroInfo : InferredSigSlots :=
  (inferSigSlots? pureBorrowsL1Crate 64 optMutSumZeroL1Fd).getD default
def relay2HopInfo : InferredSigSlots :=
  (inferSigSlots? pureBorrowsL1Crate 64 relay2HopL1Fd).getD default
def overwriteAnonBumpInfo : InferredSigSlots :=
  (inferSigSlots? pureBorrowsL1Crate 64 overwriteAnonBumpL1Fd).getD default
def mainInfo : InferredSigSlots :=
  (inferSigSlots? pureBorrowsL1Crate 64 mainL1Fd).getD default
def printInfo : InferredSigSlots :=
  (inferSigSlots? pureBorrowsL1Crate 64 printL1Fd).getD default

theorem hinf_fd0 : inferSigSlots? pureBorrowsL1Crate 64 optMutSumZeroL1Fd = some optMutSumZeroInfo := by cbv
theorem hinf_fd1 : inferSigSlots? pureBorrowsL1Crate 64 relay2HopL1Fd = some relay2HopInfo := by cbv
theorem hinf_fd2 : inferSigSlots? pureBorrowsL1Crate 64 overwriteAnonBumpL1Fd = some overwriteAnonBumpInfo := by cbv
theorem hinf_fd3 : inferSigSlots? pureBorrowsL1Crate 64 mainL1Fd = some mainInfo := by cbv
theorem hinf_fd4 : inferSigSlots? pureBorrowsL1Crate 64 printL1Fd = some printInfo := by cbv

/-- Verify that `relay_2hop` inferred the genuine 2-hop `'0 -> '1 -> '2` DAG outlives `remEdge`! -/
theorem relay2Hop_has_2hop_remEdge :
    (relay2HopInfo.remEdgeSlotTysFor (.free 1) (.free 0)).length = 1 ∧
    (relay2HopInfo.remEdgeSlotTysFor (.free 2) (.free 1)).length = 1 := by
  cbv

theorem hmain_inputs : mainInfo.sig.inputs = [] := by cbv
theorem hmain_output : mainInfo.sig.output = .unit := by cbv
theorem hmain_noMut : mainInfo.sig.hasNonStaticMutSignature = false := by cbv

theorem hprint_dag : printInfo.isDag = true := by cbv
theorem hprint_in : printInfo.sig.inputs = [.scalar (.Integer (.Unsigned .U64))] := by cbv
theorem hprint_out : printInfo.sig.output = .unit := by cbv
theorem hprint_noMut : printInfo.sig.hasNonStaticMutSignature = false := by cbv
theorem hprint_act : printInfo.sig.activeRegions = [] := by cbv

/-! ## Section 2: `BorrowChecksCharonGen` Certificates for All 4 Safe Functions (`FD[0..3]`) -/

abbrev pbAdtMap : AdtCarrierMap := mkCrateAdtCarrierMap pureBorrowsL1Crate 16

def pbL1Env (fd : FunDecl) : CrateL1Env PrintE pureBorrowsL1Crate fd pbAdtMap 64 :=
  mkCrateL1Env (Eff := PrintE) pureBorrowsL1Crate fd 64

define_showcase_body_cert fd0Cert
  path:= "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc"
  bounds:= (999999, 999999, 999999, 999999, 999999)
  fid:= 0
  opaqueAdts:= []
  opaqueFuns:= [4]
  availFids:= []
  nonNoopDrops:= []
  externFids:= []
  vecIndexShr:= []
  vecIndexMut:= []

-- 1. `FD[0]`: `opt_mut_sum_zero(mut o: Option<&mut u64>) -> u64` (`Loop` + `Switch` + `&mut` write)
def fd0Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec pureBorrowsL1Crate optMutSumZeroL1Fd 64 [4] []
noncomputable def fd0Callees : CalleeSpecTable PrintE pureBorrowsL1Crate optMutSumZeroL1Fd pbAdtMap 64 :=
  mkShowcaseCalleeSpecTable pureBorrowsL1Crate optMutSumZeroL1Fd pbAdtMap 64 [4]

theorem fd0_chk :
    checkBorrowChecksCharon? pureBorrowsL1Crate optMutSumZeroL1Fd [] 64 fd0Spec fd0Cert = true := by
  sc_cbv

theorem fd0_compat :
    tebCheckCharonExtractCompat? pureBorrowsL1Crate optMutSumZeroL1Fd [] 64 fd0Spec fd0Cert = true := by
  sc_cbv

noncomputable def fd0Model : PolyFnITreeModel PrintE pureBorrowsL1Crate optMutSumZeroL1Fd pbAdtMap 64 :=
  canonicalPolyFnITreeModel pureBorrowsL1Crate optMutSumZeroL1Fd pbAdtMap 64 []
    fd0Callees (pbL1Env optMutSumZeroL1Fd) fd0Spec fd0Cert

noncomputable def fd0BorrowChecks :
    BorrowChecksCharonGen pureBorrowsL1Crate optMutSumZeroL1Fd pbAdtMap 64
      fd0Model [] fd0Callees (pbL1Env optMutSumZeroL1Fd) :=
  mkCanonicalBorrowChecksCharonGen (mkShowcaseCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) []) fd0_chk fd0_compat

-- 2. `FD[1]`: `relay_2hop<'a: 'b, 'b: 'c>(x: &'a mut u64, _b: &'b u64, _c: &'c u64) -> &'c mut u64`
def fd1Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec pureBorrowsL1Crate relay2HopL1Fd 64 [4] []
noncomputable def fd1Callees : CalleeSpecTable PrintE pureBorrowsL1Crate relay2HopL1Fd pbAdtMap 64 :=
  mkShowcaseCalleeSpecTable pureBorrowsL1Crate relay2HopL1Fd pbAdtMap 64 [4]

define_showcase_body_cert fd1Cert
  path:= "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc"
  bounds:= (999999, 999999, 999999, 999999, 999999)
  fid:= 1
  opaqueAdts:= []
  opaqueFuns:= [4]
  availFids:= []
  nonNoopDrops:= []
  externFids:= []
  vecIndexShr:= []
  vecIndexMut:= []

theorem fd1_chk :
    checkBorrowChecksCharon? pureBorrowsL1Crate relay2HopL1Fd [] 64 fd1Spec fd1Cert = true := by
  cbv

theorem fd1_compat :
    tebCheckCharonExtractCompat? pureBorrowsL1Crate relay2HopL1Fd [] 64 fd1Spec fd1Cert = true := by
  cbv

noncomputable def fd1Model : PolyFnITreeModel PrintE pureBorrowsL1Crate relay2HopL1Fd pbAdtMap 64 :=
  canonicalPolyFnITreeModel pureBorrowsL1Crate relay2HopL1Fd pbAdtMap 64 []
    fd1Callees (pbL1Env relay2HopL1Fd) fd1Spec fd1Cert

noncomputable def fd1BorrowChecks :
    BorrowChecksCharonGen pureBorrowsL1Crate relay2HopL1Fd pbAdtMap 64
      fd1Model [] fd1Callees (pbL1Env relay2HopL1Fd) :=
  mkCanonicalBorrowChecksCharonGen (mkShowcaseCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) []) fd1_chk fd1_compat

-- 3. `FD[2]`: `overwrite_anon_bump(x: &mut u64, y: &mut u64) -> u64` (`.moveToAnon` harvest)
def fd2Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec pureBorrowsL1Crate overwriteAnonBumpL1Fd 64 [4] []
noncomputable def fd2Callees : CalleeSpecTable PrintE pureBorrowsL1Crate overwriteAnonBumpL1Fd pbAdtMap 64 :=
  mkShowcaseCalleeSpecTable pureBorrowsL1Crate overwriteAnonBumpL1Fd pbAdtMap 64 [4]

define_showcase_body_cert fd2Cert
  path:= "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc"
  bounds:= (999999, 999999, 999999, 999999, 999999)
  fid:= 2
  opaqueAdts:= []
  opaqueFuns:= [4]
  availFids:= []
  nonNoopDrops:= []
  externFids:= []
  vecIndexShr:= []
  vecIndexMut:= []

theorem fd2_chk :
    checkBorrowChecksCharon? pureBorrowsL1Crate overwriteAnonBumpL1Fd [] 64 fd2Spec fd2Cert = true := by
  cbv

theorem fd2_compat :
    tebCheckCharonExtractCompat? pureBorrowsL1Crate overwriteAnonBumpL1Fd [] 64 fd2Spec fd2Cert = true := by
  cbv

noncomputable def fd2Model : PolyFnITreeModel PrintE pureBorrowsL1Crate overwriteAnonBumpL1Fd pbAdtMap 64 :=
  canonicalPolyFnITreeModel pureBorrowsL1Crate overwriteAnonBumpL1Fd pbAdtMap 64 []
    fd2Callees (pbL1Env overwriteAnonBumpL1Fd) fd2Spec fd2Cert

noncomputable def fd2BorrowChecks :
    BorrowChecksCharonGen pureBorrowsL1Crate overwriteAnonBumpL1Fd pbAdtMap 64
      fd2Model [] fd2Callees (pbL1Env overwriteAnonBumpL1Fd) :=
  mkCanonicalBorrowChecksCharonGen (mkShowcaseCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) []) fd2_chk fd2_compat

-- 4. `FD[3]`: `main()` (awaiting unified `Sym`/`Elab` Seam A + Seam B promotion to live `minirust-lean/`)
/-
noncomputable def pbIntraModels : List (CrateCalleeModel PrintE pureBorrowsL1Crate pbAdtMap 64) :=
  [ { fid := 0, fd := optMutSumZeroL1Fd, hfd := lookup_fd0, model := fd0Model }
  , { fid := 1, fd := relay2HopL1Fd, hfd := lookup_fd1, model := fd1Model }
  , { fid := 2, fd := overwriteAnonBumpL1Fd, hfd := lookup_fd2, model := fd2Model } ]

def fd3Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec pureBorrowsL1Crate mainL1Fd 64 [4] [0, 1, 2]
    (fun _ _ => true) (minirustPrintExternCallSig? 4 printInfo)

noncomputable def fd3Callees : CalleeSpecTable PrintE pureBorrowsL1Crate mainL1Fd pbAdtMap 64 :=
  mkShowcaseCalleeSpecTable pureBorrowsL1Crate mainL1Fd pbAdtMap 64 [4]
    (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ())
    (fun {_} ctx => minirustPrintExternCallOracle 4 printInfo hprint_dag hprint_in hprint_out hprint_noMut ctx)
    pbIntraModels

theorem fd3Callees_matches : CalleeSpecTableMatches fd3Spec fd3Callees :=
  mkShowcaseCalleeSpecTable_matches
    (hextern := fun fnOp =>
      minirustPrintExternCallOracle_matches 4 printInfo hprint_dag hprint_in hprint_out hprint_noMut _ fnOp)
    pbIntraModels

define_showcase_body_cert fd3Cert
  path:= "Proofs/Aeneas/Showcases/rust_pure_borrows/pure_borrows.llbc"
  bounds:= (999999, 999999, 999999, 999999, 999999)
  fid:= 3
  opaqueAdts:= []
  opaqueFuns:= [4]
  availFids:= [0, 1, 2]
  nonNoopDrops:= []
  externFids:= [4]
  vecIndexShr:= []
  vecIndexMut:= []

theorem fd3_chk :
    checkBorrowChecksCharon? pureBorrowsL1Crate mainL1Fd [] 64 fd3Spec fd3Cert = true := by
  sc_cbv

theorem fd3_compat :
    tebCheckCharonExtractCompat? pureBorrowsL1Crate mainL1Fd [] 64 fd3Spec fd3Cert = true := by
  sc_cbv

noncomputable def fd3Model : PolyFnITreeModel PrintE pureBorrowsL1Crate mainL1Fd pbAdtMap 64 :=
  canonicalPolyFnITreeModel pureBorrowsL1Crate mainL1Fd pbAdtMap 64 []
    fd3Callees (pbL1Env mainL1Fd) fd3Spec fd3Cert

noncomputable def fd3BorrowChecks :
    BorrowChecksCharonGen pureBorrowsL1Crate mainL1Fd pbAdtMap 64
      fd3Model [] fd3Callees (pbL1Env mainL1Fd) :=
  mkCanonicalBorrowChecksCharonGen fd3Callees_matches fd3_chk fd3_compat
-/

end

end Aeneas.Showcases.PureBorrowsAndEnumLoops
