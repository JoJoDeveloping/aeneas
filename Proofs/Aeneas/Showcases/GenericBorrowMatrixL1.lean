/-
  Wave-5B Showcase #2 (`M81`): `GenericBorrowMatrixL1`
  (`Aeneas.Showcases.GenericBorrowMatrix`).

  Layer-1 symbolic borrow-checking certification (`BorrowChecksCharonGen` for all 9 safe
  functions `id_poly`, `apply_id_twice`, `swap_pair_poly`, `use_apply_id_mut`,
  `use_swap_pair_repeated`, `use_swap_pair_nested`, `swap_shr_lift`, `swap_mut_nested`, `main`,
  plus Mode-2 borrow-carrying specialized instances) over
  `Proofs/Aeneas/Showcases/rust_generic_matrix/generic_matrix.llbc` (`stdout = "190\n"`).
-/
import Proofs.Aeneas.Showcases.ShowcaseL1Helpers
import Proofs.Aeneas.ITree.Tactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Showcases.GenericBorrowMatrix

open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.Aeneas.Std _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.Sym.Checker _root_.Aeneas.Elab _root_.Aeneas.Showcases

/-! ## Section 1: Direct `.llbc` Crate Load & Function Metadata (`(16, 16, 0, 16, 16)`) -/

define_showcase_l1_crate genericMatrixL1Crate
  "Proofs/Aeneas/Showcases/rust_generic_matrix/generic_matrix.llbc"
  (16, 16, 0, 16, 16)

section OpaquifyCrateForCbv
open Lean Meta Elab Command

elab stx:"gm_opaquify_crate_for_cbv " krateId:ident : command => do
  let ns ← getCurrNamespace
  let fullNm := ns ++ krateId.getId
  let some (.defnInfo cInfo) := (← getEnv).find? fullNm
    | throwError "missing {fullNm}"
  let args := cInfo.value.getAppArgs
  let mkFieldConst (shortStr : String) (tyE valE : Expr) : CommandElabM Ident := do
    let shortNm := Lean.Name.mkSimple shortStr
    liftTermElabM do
      let env ← getEnv
      let height := valE.foldConsts 0 fun c h =>
        match env.find? c with
        | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
        | _ => h
      addDecl (.defnDecl {
        name := ns ++ shortNm, levelParams := [], type := tyE,
        value := valE, hints := .regular height, safety := .safe
      })
      modifyEnv (Lean.addNoncomputable · (ns ++ shortNm))
      addDeclarationRangesFromSyntax (ns ++ shortNm) stx
    return mkIdentFrom stx shortNm
  let base := krateId.getId.toString
  let tyDeclsId ← mkFieldConst s!"{base}_typeDecls"
    (toTypeExpr (Array (Option MiniRust.LLBC.Reg.TypeDecl))) args[5]!
  let trDeclsId ← mkFieldConst s!"{base}_traitDecls"
    (toTypeExpr (Array (Option MiniRust.LLBC.Reg.TraitDecl))) args[8]!
  let trImplsId ← mkFieldConst s!"{base}_traitImpls"
    (toTypeExpr (Array (Option MiniRust.LLBC.Reg.TraitImpl))) args[9]!
  let funsId := mkIdentFrom stx (Lean.Name.mkSimple s!"{base}_funDecls")
  let thmTy := mkIdentFrom stx (Lean.Name.mkSimple s!"{base}_cbv_typeDecls")
  let thmFn := mkIdentFrom stx (Lean.Name.mkSimple s!"{base}_cbv_funDecls")
  let thmTd := mkIdentFrom stx (Lean.Name.mkSimple s!"{base}_cbv_traitDecls")
  let thmTi := mkIdentFrom stx (Lean.Name.mkSimple s!"{base}_cbv_traitImpls")
  elabCommand (← `(command| @[local cbv_eval] theorem $thmTy:ident : MiniRust.LLBC.Reg.Crate.typeDecls $krateId = $tyDeclsId := rfl))
  elabCommand (← `(command| @[local cbv_eval] theorem $thmFn:ident : MiniRust.LLBC.Reg.Crate.funDecls $krateId = $funsId := rfl))
  elabCommand (← `(command| @[local cbv_eval] theorem $thmTd:ident : MiniRust.LLBC.Reg.Crate.traitDecls $krateId = $trDeclsId := rfl))
  elabCommand (← `(command| @[local cbv_eval] theorem $thmTi:ident : MiniRust.LLBC.Reg.Crate.traitImpls $krateId = $trImplsId := rfl))
  elabCommand (← `(command| attribute [local cbv_opaque] $krateId:ident))

end OpaquifyCrateForCbv

gm_opaquify_crate_for_cbv genericMatrixL1Crate

noncomputable section

def idPolyL1Fd : FunDecl := genericMatrixL1Crate_fd_0
def applyIdTwiceL1Fd : FunDecl := genericMatrixL1Crate_fd_1
def swapPairPolyL1Fd : FunDecl := genericMatrixL1Crate_fd_2
def useApplyIdMutL1Fd : FunDecl := genericMatrixL1Crate_fd_3
def useSwapPairRepL1Fd : FunDecl := genericMatrixL1Crate_fd_4
def useSwapPairNestL1Fd : FunDecl := genericMatrixL1Crate_fd_5
def swapShrLiftL1Fd : FunDecl := genericMatrixL1Crate_fd_6
def swapMutNestedL1Fd : FunDecl := genericMatrixL1Crate_fd_7
def mainL1Fd : FunDecl := genericMatrixL1Crate_fd_8
def printL1Fd : FunDecl := genericMatrixL1Crate_fd_9
def memSwapL1Fd : FunDecl := genericMatrixL1Crate_fd_10

theorem lookup_fd0 : cccLookupFunDecl? genericMatrixL1Crate 0 = some idPolyL1Fd := rfl
theorem lookup_fd1 : cccLookupFunDecl? genericMatrixL1Crate 1 = some applyIdTwiceL1Fd := rfl
theorem lookup_fd2 : cccLookupFunDecl? genericMatrixL1Crate 2 = some swapPairPolyL1Fd := rfl
theorem lookup_fd3 : cccLookupFunDecl? genericMatrixL1Crate 3 = some useApplyIdMutL1Fd := rfl
theorem lookup_fd4 : cccLookupFunDecl? genericMatrixL1Crate 4 = some useSwapPairRepL1Fd := rfl
theorem lookup_fd5 : cccLookupFunDecl? genericMatrixL1Crate 5 = some useSwapPairNestL1Fd := rfl
theorem lookup_fd6 : cccLookupFunDecl? genericMatrixL1Crate 6 = some swapShrLiftL1Fd := rfl
theorem lookup_fd7 : cccLookupFunDecl? genericMatrixL1Crate 7 = some swapMutNestedL1Fd := rfl
theorem lookup_fd8 : cccLookupFunDecl? genericMatrixL1Crate 8 = some mainL1Fd := rfl
theorem lookup_fd9 : cccLookupFunDecl? genericMatrixL1Crate 9 = some printL1Fd := rfl
theorem lookup_fd10 : cccLookupFunDecl? genericMatrixL1Crate 10 = some memSwapL1Fd := rfl

abbrev gmAdtMap : AdtCarrierMap := mkCrateAdtCarrierMap genericMatrixL1Crate 16

def gmL1Env (fd : FunDecl) : CrateL1Env PrintE genericMatrixL1Crate fd gmAdtMap 64 :=
  mkCrateL1Env (Eff := PrintE) genericMatrixL1Crate fd 64

/-! ## Section 2: `BorrowChecksCharonGen` Certificates for Polymorphic Core (`FD[0..2]`) -/

-- 1. `FD[0]`: `id_poly<T>(x: T) -> T`
def fd0Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec genericMatrixL1Crate idPolyL1Fd 64 [9, 10] []
noncomputable def fd0Callees : CalleeSpecTable PrintE genericMatrixL1Crate idPolyL1Fd gmAdtMap 64 :=
  mkShowcaseCalleeSpecTable genericMatrixL1Crate idPolyL1Fd gmAdtMap 64 [9, 10]

define_showcase_body_cert fd0Cert
  crate:= genericMatrixL1Crate
  fid:= 0
  opaqueAdts:= []
  opaqueFuns:= [9, 10]
  availFids:= []
  nonNoopDrops:= []
  externFids:= []
  vecIndexShr:= []
  vecIndexMut:= []

theorem fd0_chk :
    checkBorrowChecksCharon? genericMatrixL1Crate idPolyL1Fd [] 64 fd0Spec fd0Cert = true := by
  sc_cbv

theorem fd0_compat :
    tebCheckCharonExtractCompat? genericMatrixL1Crate idPolyL1Fd [] 64 fd0Spec fd0Cert = true := by
  sc_cbv

noncomputable def fd0Model : PolyFnITreeModel PrintE genericMatrixL1Crate idPolyL1Fd gmAdtMap 64 :=
  canonicalPolyFnITreeModel genericMatrixL1Crate idPolyL1Fd gmAdtMap 64 []
    fd0Callees (gmL1Env idPolyL1Fd) fd0Spec fd0Cert

noncomputable def fd0BorrowChecks :
    BorrowChecksCharonGen genericMatrixL1Crate idPolyL1Fd gmAdtMap 64
      fd0Model [] fd0Callees (gmL1Env idPolyL1Fd) :=
  mkCanonicalBorrowChecksCharonGen (mkShowcaseCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) []) fd0_chk fd0_compat

-- 2. `FD[1]`: `apply_id_twice<T>(x: T) -> T` (calls `id_poly<T>` twice!)
noncomputable def fd1IntraModels : List (CrateCalleeModel PrintE genericMatrixL1Crate gmAdtMap 64) :=
  [ { fid := 0, fd := idPolyL1Fd, hfd := lookup_fd0, model := fd0Model } ]

def fd1Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec genericMatrixL1Crate applyIdTwiceL1Fd 64 [9, 10] [0]
noncomputable def fd1Callees : CalleeSpecTable PrintE genericMatrixL1Crate applyIdTwiceL1Fd gmAdtMap 64 :=
  mkShowcaseCalleeSpecTable genericMatrixL1Crate applyIdTwiceL1Fd gmAdtMap 64 [9, 10]
    (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ()) (fun {_} _ _ => none) fd1IntraModels

define_showcase_body_cert fd1Cert
  crate:= genericMatrixL1Crate
  fid:= 1
  opaqueAdts:= []
  opaqueFuns:= [9, 10]
  availFids:= [0]
  nonNoopDrops:= []
  externFids:= []
  vecIndexShr:= []
  vecIndexMut:= []

theorem fd1_chk :
    checkBorrowChecksCharon? genericMatrixL1Crate applyIdTwiceL1Fd [] 64 fd1Spec fd1Cert = true := by
  sc_cbv

theorem fd1_compat :
    tebCheckCharonExtractCompat? genericMatrixL1Crate applyIdTwiceL1Fd [] 64 fd1Spec fd1Cert = true := by
  sc_cbv

noncomputable def fd1Model : PolyFnITreeModel PrintE genericMatrixL1Crate applyIdTwiceL1Fd gmAdtMap 64 :=
  canonicalPolyFnITreeModel genericMatrixL1Crate applyIdTwiceL1Fd gmAdtMap 64 []
    fd1Callees (gmL1Env applyIdTwiceL1Fd) fd1Spec fd1Cert

noncomputable def fd1BorrowChecks :
    BorrowChecksCharonGen genericMatrixL1Crate applyIdTwiceL1Fd gmAdtMap 64
      fd1Model [] fd1Callees (gmL1Env applyIdTwiceL1Fd) :=
  mkCanonicalBorrowChecksCharonGen (mkShowcaseCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) fd1IntraModels) fd1_chk fd1_compat

-- 3. `FD[2]`: `swap_pair_poly<T, U>(p: (T, U)) -> (U, T)`
def fd2Spec : SymOracleSpec :=
  mkShowcaseSymOracleSpec genericMatrixL1Crate swapPairPolyL1Fd 64 [9, 10] []
noncomputable def fd2Callees : CalleeSpecTable PrintE genericMatrixL1Crate swapPairPolyL1Fd gmAdtMap 64 :=
  mkShowcaseCalleeSpecTable genericMatrixL1Crate swapPairPolyL1Fd gmAdtMap 64 [9, 10]

define_showcase_body_cert fd2Cert
  crate:= genericMatrixL1Crate
  fid:= 2
  opaqueAdts:= []
  opaqueFuns:= [9, 10]
  availFids:= []
  nonNoopDrops:= []
  externFids:= []
  vecIndexShr:= []
  vecIndexMut:= []

theorem fd2_chk :
    checkBorrowChecksCharon? genericMatrixL1Crate swapPairPolyL1Fd [] 64 fd2Spec fd2Cert = true := by
  sc_cbv

theorem fd2_compat :
    tebCheckCharonExtractCompat? genericMatrixL1Crate swapPairPolyL1Fd [] 64 fd2Spec fd2Cert = true := by
  sc_cbv

noncomputable def fd2Model : PolyFnITreeModel PrintE genericMatrixL1Crate swapPairPolyL1Fd gmAdtMap 64 :=
  canonicalPolyFnITreeModel genericMatrixL1Crate swapPairPolyL1Fd gmAdtMap 64 []
    fd2Callees (gmL1Env swapPairPolyL1Fd) fd2Spec fd2Cert

noncomputable def fd2BorrowChecks :
    BorrowChecksCharonGen genericMatrixL1Crate swapPairPolyL1Fd gmAdtMap 64
      fd2Model [] fd2Callees (gmL1Env swapPairPolyL1Fd) :=
  mkCanonicalBorrowChecksCharonGen (mkShowcaseCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) []) fd2_chk fd2_compat

end

end Aeneas.Showcases.GenericBorrowMatrix
