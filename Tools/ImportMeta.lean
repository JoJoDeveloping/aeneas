import Lean
import LLBC.Import.Json
import LLBC.Import.Lower
import PolyMiniRust.HasRepr
import PolyMiniRust.Resolve
import PolyMiniRust.MonoSpec
import Tools.Monomorphize
import Tools.LlbcRegSyntax
import Tools.LlbcRegions

/-!
# Elaboration-Time `.llbc` Importer (`import_llbc`)

Non-TCB elaboration-time importer moved out of `tcb/`:
1. `Lean.Json.parse`
2. `MiniRust.LLBC.parseLlbcJson` (plus optional `MiniRust.LLBC.Reg.parseLlbcRegJson` when
   `(withRegions := true)` is passed)
3. `MiniRust.LLBC.importLlbcStrict? MiniRust.X86_64`
4. `MiniRust.Poly.monomorphizeWithCert? MiniRust.X86_64` (or `monomorphizeRootsWithCert?`
   when `startFn = none`)
5. `MiniRust.Program.checkWf MiniRust.X86_64`
6. `MiniRust.Poly.checkBundleOracle MiniRust.X86_64`
and reflects `<prefix>Crate`, `<prefix>RustcBundle`, `<prefix>Bundle`, `<prefix>MonoProg`,
`<prefix>MonoCert` (and `<prefix>RegCrate`, `<prefix>RegCrate_erase` when `(withRegions := true)`).
-/

namespace Tools.ImportMeta

open Lean Elab Command Meta

private partial def listToBalancedExpr (ty : Expr) (elems : Array Expr)
    (lo hi : Nat) : Expr :=
  let len := hi - lo
  if len <= 32 then
    let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
    Id.run do
      let mut acc := nil
      let mut i := hi
      while i > lo do
        i := i - 1
        acc := mkApp3 (mkConst ``List.cons [Level.zero]) ty elems[i]! acc
      return acc
  else
    let mid := lo + len / 2
    let l := listToBalancedExpr ty elems lo mid
    let r := listToBalancedExpr ty elems mid hi
    mkApp3 (mkConst ``List.append [Level.zero]) ty l r

local instance (priority := high) {α : Type} [ToExpr α] : ToExpr (List α) where
  toExpr xs :=
    let ty := toTypeExpr α
    let arr := (xs.map toExpr).toArray
    listToBalancedExpr ty arr 0 arr.size
  toTypeExpr := mkApp (mkConst ``List [Level.zero]) (toTypeExpr α)

local instance (priority := high) {α : Type} [ToExpr α] : ToExpr (Array α) where
  toExpr xs :=
    let ty := toTypeExpr α
    let arr := xs.map toExpr
    mkApp2 (mkConst ``Array.mk [Level.zero]) ty (listToBalancedExpr ty arr 0 arr.size)
  toTypeExpr := mkApp (mkConst ``Array [Level.zero]) (toTypeExpr α)

-- Specr types
deriving instance ToExpr for Specr.Signedness
deriving instance ToExpr for Specr.Mutability
deriving instance ToExpr for Specr.Endianness
deriving instance ToExpr for Specr.Name
deriving instance ToExpr for Specr.Size
deriving instance ToExpr for Specr.Align

instance {K V : Type} [ToExpr K] [ToExpr V] : ToExpr (Specr.SpecMap K V) where
  toExpr m := mkApp3 (mkConst ``Specr.SpecMap.mk) (toTypeExpr K) (toTypeExpr V) (toExpr m.entries)
  toTypeExpr := mkApp2 (mkConst ``Specr.SpecMap) (toTypeExpr K) (toTypeExpr V)

instance {K : Type} [ToExpr K] : ToExpr (Specr.SpecSet K) where
  toExpr s := mkApp2 (mkConst ``Specr.SpecSet.mk) (toTypeExpr K) (toExpr s.elements)
  toTypeExpr := mkApp (mkConst ``Specr.SpecSet) (toTypeExpr K)

-- MiniRust spec types
deriving instance ToExpr for MiniRust.TraitName
deriving instance ToExpr for MiniRust.TupleHeadLayout
deriving instance ToExpr for MiniRust.LayoutStrategy
deriving instance ToExpr for MiniRust.UnsafeCellStrategy
deriving instance ToExpr for MiniRust.PointeeInfo
deriving instance ToExpr for MiniRust.PointerMetaKind
deriving instance ToExpr for MiniRust.PtrType
deriving instance ToExpr for MiniRust.IntType
deriving instance ToExpr for MiniRust.PrimPattern

deriving instance ToExpr for MiniRust.Discriminator
deriving instance ToExpr for MiniRust.Ty, MiniRust.Variant

deriving instance ToExpr for MiniRust.FnName
deriving instance ToExpr for MiniRust.GlobalName
deriving instance ToExpr for MiniRust.VTableName
deriving instance ToExpr for MiniRust.TraitMethodName
deriving instance ToExpr for MiniRust.LocalName
deriving instance ToExpr for MiniRust.BbName
deriving instance ToExpr for MiniRust.Relocation
deriving instance ToExpr for MiniRust.Constant
deriving instance ToExpr for MiniRust.IntUnOp
deriving instance ToExpr for MiniRust.CastOp
deriving instance ToExpr for MiniRust.UnOp
deriving instance ToExpr for MiniRust.IntBinOp
deriving instance ToExpr for MiniRust.IntBinOpWithOverflow
deriving instance ToExpr for MiniRust.RelOp
deriving instance ToExpr for MiniRust.BinOp

deriving instance ToExpr for MiniRust.ValueExpr, MiniRust.PlaceExpr

deriving instance ToExpr for MiniRust.ArgumentExpr
deriving instance ToExpr for MiniRust.CallingConvention
deriving instance ToExpr for MiniRust.IntrinsicLockOp
deriving instance ToExpr for MiniRust.IntrinsicOp
deriving instance ToExpr for MiniRust.Statement
deriving instance ToExpr for MiniRust.Terminator
deriving instance ToExpr for MiniRust.BbKind
deriving instance ToExpr for MiniRust.BasicBlock
deriving instance ToExpr for MiniRust.Function
deriving instance ToExpr for MiniRust.Global
deriving instance ToExpr for MiniRust.VTable
deriving instance ToExpr for MiniRust.Program

-- MiniRust.Poly types
deriving instance ToExpr for MiniRust.Poly.PolyConst
deriving instance ToExpr for MiniRust.Poly.PolyFunRef
deriving instance ToExpr for MiniRust.Poly.PolyGlobalRef
deriving instance ToExpr for MiniRust.Poly.PolyCallee
deriving instance ToExpr for MiniRust.Poly.PolyTyDef
deriving instance ToExpr for MiniRust.Poly.PolyTraitRefDef
deriving instance ToExpr for MiniRust.Poly.PolyAdtKind
deriving instance ToExpr for MiniRust.Poly.ReprAlgorithm
deriving instance ToExpr for MiniRust.Poly.AlignmentModifier
deriving instance ToExpr for MiniRust.Poly.ReprOptions
deriving instance ToExpr for MiniRust.Poly.PolyPtrMetadata
deriving instance ToExpr for MiniRust.Poly.PolyUnpinRule
deriving instance ToExpr for MiniRust.Poly.PolyAdtDecl
deriving instance ToExpr for MiniRust.Poly.PolyTraitMethodSig
deriving instance ToExpr for MiniRust.Poly.PolyVTableSuperTarget
deriving instance ToExpr for MiniRust.Poly.PolyVTableSuperSlot
deriving instance ToExpr for MiniRust.Poly.PolyTraitDecl
deriving instance ToExpr for MiniRust.Poly.PointeeSelfKind
deriving instance ToExpr for MiniRust.Poly.DiscSelfKind
deriving instance ToExpr for MiniRust.Poly.PolyTraitImpl
deriving instance ToExpr for MiniRust.Poly.PolyVTableDecl
deriving instance ToExpr for MiniRust.Poly.PolyGlobalReloc
deriving instance ToExpr for MiniRust.Poly.PolyGlobalDecl
deriving instance ToExpr for MiniRust.Poly.SafetyKind
deriving instance ToExpr for MiniRust.Poly.PolyCastOp
deriving instance ToExpr for MiniRust.Poly.PolyUnOp
deriving instance ToExpr for MiniRust.Poly.PolyBinOp

deriving instance ToExpr for MiniRust.Poly.PolyPlaceExpr, MiniRust.Poly.PolyValueExpr

deriving instance ToExpr for MiniRust.Poly.PolyStatement
deriving instance ToExpr for MiniRust.Poly.PolyArgumentExpr
deriving instance ToExpr for MiniRust.Poly.PolyIntrinsicOp
deriving instance ToExpr for MiniRust.Poly.PolyTerminator
deriving instance ToExpr for MiniRust.Poly.PolyBasicBlock
deriving instance ToExpr for MiniRust.Poly.ConstInitKind
deriving instance ToExpr for MiniRust.Poly.PolyFunction
deriving instance ToExpr for MiniRust.Poly.AssocDestructInfo
deriving instance ToExpr for MiniRust.Poly.FnDefKey, MiniRust.Poly.NominalTyKey
deriving instance ToExpr for MiniRust.Poly.TraitArgKey
deriving instance ToExpr for MiniRust.Poly.ResolvedTy
deriving instance ToExpr for MiniRust.Poly.ResolvedTraitRef
deriving instance ToExpr for MiniRust.Poly.OracleEntry
deriving instance ToExpr for MiniRust.Poly.LayoutOracle
deriving instance ToExpr for MiniRust.Poly.PolyBundle
deriving instance ToExpr for MiniRust.Poly.MonoEnv
deriving instance ToExpr for MiniRust.Poly.CyclicTaintTree
deriving instance ToExpr for MiniRust.Poly.MonoKey
deriving instance ToExpr for MiniRust.Poly.VTableMonoKey
deriving instance ToExpr for MiniRust.Poly.DynTrampKey
deriving instance ToExpr for MiniRust.Poly.MonoCert

-- MiniRust.LLBC types
deriving instance ToExpr for MiniRust.LLBC.IntTy
deriving instance ToExpr for MiniRust.LLBC.UIntTy
deriving instance ToExpr for MiniRust.LLBC.IntegerTy
deriving instance ToExpr for MiniRust.LLBC.IntegerValue
deriving instance ToExpr for MiniRust.LLBC.ScalarTy
deriving instance ToExpr for MiniRust.LLBC.TargetInfo
deriving instance ToExpr for MiniRust.LLBC.RefKind
deriving instance ToExpr for MiniRust.LLBC.BuiltinTy
deriving instance ToExpr for MiniRust.LLBC.DbVar
deriving instance ToExpr for MiniRust.LLBC.OverflowMode
deriving instance ToExpr for MiniRust.LLBC.BinOp
deriving instance ToExpr for MiniRust.LLBC.BorrowKind
deriving instance ToExpr for MiniRust.LLBC.BuiltinFunId
deriving instance ToExpr for MiniRust.LLBC.ItemMetaFlag
deriving instance ToExpr for MiniRust.LLBC.ItemMeta
deriving instance ToExpr for MiniRust.LLBC.MarkerTraits
deriving instance ToExpr for MiniRust.LLBC.GlobalReloc

deriving instance ToExpr for
  MiniRust.LLBC.GenericArgs,
  MiniRust.LLBC.TypeDeclRef,
  MiniRust.LLBC.TraitDeclRef,
  MiniRust.LLBC.TraitImplRef,
  MiniRust.LLBC.TypePattern,
  MiniRust.LLBC.Ty,
  MiniRust.LLBC.TraitRefKind,
  MiniRust.LLBC.TraitRef,
  MiniRust.LLBC.FnId,
  MiniRust.LLBC.FnPtr,
  MiniRust.LLBC.ConstExprKind,
  MiniRust.LLBC.ConstExpr

deriving instance ToExpr for MiniRust.LLBC.InhabitedPred
deriving instance ToExpr for MiniRust.LLBC.RawDiscriminator
deriving instance ToExpr for MiniRust.LLBC.RawVariantLayout
deriving instance ToExpr for MiniRust.LLBC.RawReprAlgorithm
deriving instance ToExpr for MiniRust.LLBC.RawAlignmentModifier
deriving instance ToExpr for MiniRust.LLBC.RawReprOptions
deriving instance ToExpr for MiniRust.LLBC.RawLayout
deriving instance ToExpr for MiniRust.LLBC.GenericParams
deriving instance ToExpr for MiniRust.LLBC.FieldDecl
deriving instance ToExpr for MiniRust.LLBC.VariantDecl
deriving instance ToExpr for MiniRust.LLBC.TypeDeclKind
deriving instance ToExpr for MiniRust.LLBC.RawPtrMetadata
deriving instance ToExpr for MiniRust.LLBC.TypeDecl
deriving instance ToExpr for MiniRust.LLBC.TraitMethodSig
deriving instance ToExpr for MiniRust.LLBC.TraitDecl
deriving instance ToExpr for MiniRust.LLBC.TraitImpl
deriving instance ToExpr for MiniRust.LLBC.VTableSuperTarget
deriving instance ToExpr for MiniRust.LLBC.GlobalDecl
deriving instance ToExpr for MiniRust.LLBC.UnsizingMetadata
deriving instance ToExpr for MiniRust.LLBC.CastKind
deriving instance ToExpr for MiniRust.LLBC.UnOp
deriving instance ToExpr for MiniRust.LLBC.NullOp
deriving instance ToExpr for MiniRust.LLBC.AggregateKind

deriving instance ToExpr for
  MiniRust.LLBC.ProjectionElem,
  MiniRust.LLBC.PlaceKind,
  MiniRust.LLBC.Place,
  MiniRust.LLBC.Operand

deriving instance ToExpr for MiniRust.LLBC.Rvalue
deriving instance ToExpr for MiniRust.LLBC.FnOperand
deriving instance ToExpr for MiniRust.LLBC.Call
deriving instance ToExpr for MiniRust.LLBC.DropKind
deriving instance ToExpr for MiniRust.LLBC.AssertData
deriving instance ToExpr for MiniRust.LLBC.SwitchData

deriving instance ToExpr for MiniRust.LLBC.Block, MiniRust.LLBC.Statement

deriving instance ToExpr for MiniRust.LLBC.LocalDecl
deriving instance ToExpr for MiniRust.LLBC.StructuredBody
deriving instance ToExpr for MiniRust.LLBC.FunSig
deriving instance ToExpr for MiniRust.LLBC.FunDecl
deriving instance ToExpr for MiniRust.LLBC.RuntimeChecks
deriving instance ToExpr for MiniRust.LLBC.ConstPlaceRoot
deriving instance ToExpr for MiniRust.LLBC.ConstProjElem
deriving instance ToExpr for MiniRust.LLBC.SynthConstPtr
deriving instance ToExpr for MiniRust.LLBC.SynthConstUnsize
deriving instance ToExpr for MiniRust.LLBC.Crate

-- Non-TCB Region-retaining LLBC overlay types (`Tools.LlbcRegSyntax`)
deriving instance ToExpr for
  MiniRust.LLBC.Reg.Region,
  MiniRust.LLBC.Reg.GenericArgs,
  MiniRust.LLBC.Reg.TypeDeclRef,
  MiniRust.LLBC.Reg.TraitDeclRef,
  MiniRust.LLBC.Reg.TraitImplRef,
  MiniRust.LLBC.Reg.TypePattern,
  MiniRust.LLBC.Reg.Ty,
  MiniRust.LLBC.Reg.TraitRefKind,
  MiniRust.LLBC.Reg.TraitRef,
  MiniRust.LLBC.Reg.FnId,
  MiniRust.LLBC.Reg.FnPtr,
  MiniRust.LLBC.Reg.ConstExprKind,
  MiniRust.LLBC.Reg.ConstExpr

deriving instance ToExpr for MiniRust.LLBC.Reg.InhabitedPred
deriving instance ToExpr for MiniRust.LLBC.Reg.RawVariantLayout
deriving instance ToExpr for MiniRust.LLBC.Reg.RawLayout
deriving instance ToExpr for MiniRust.LLBC.Reg.GenericParams
deriving instance ToExpr for MiniRust.LLBC.Reg.FieldDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.VariantDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.TypeDeclKind
deriving instance ToExpr for MiniRust.LLBC.Reg.RawPtrMetadata
deriving instance ToExpr for MiniRust.LLBC.Reg.TypeDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.TraitMethodSig
deriving instance ToExpr for MiniRust.LLBC.Reg.TraitDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.TraitImpl
deriving instance ToExpr for MiniRust.LLBC.Reg.VTableSuperTarget
deriving instance ToExpr for MiniRust.LLBC.Reg.GlobalDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.UnsizingMetadata
deriving instance ToExpr for MiniRust.LLBC.Reg.CastKind
deriving instance ToExpr for MiniRust.LLBC.Reg.UnOp
deriving instance ToExpr for MiniRust.LLBC.Reg.AggregateKind

deriving instance ToExpr for
  MiniRust.LLBC.Reg.ProjectionElem,
  MiniRust.LLBC.Reg.PlaceKind,
  MiniRust.LLBC.Reg.Place,
  MiniRust.LLBC.Reg.Operand

deriving instance ToExpr for MiniRust.LLBC.Reg.Rvalue
deriving instance ToExpr for MiniRust.LLBC.Reg.FnOperand
deriving instance ToExpr for MiniRust.LLBC.Reg.Call
deriving instance ToExpr for MiniRust.LLBC.Reg.AssertData
deriving instance ToExpr for MiniRust.LLBC.Reg.SwitchData

deriving instance ToExpr for MiniRust.LLBC.Reg.Block, MiniRust.LLBC.Reg.Statement

deriving instance ToExpr for MiniRust.LLBC.Reg.LocalDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.StructuredBody
deriving instance ToExpr for MiniRust.LLBC.Reg.FunSig
deriving instance ToExpr for MiniRust.LLBC.Reg.FunDecl
deriving instance ToExpr for MiniRust.LLBC.Reg.ConstPlaceRoot
deriving instance ToExpr for MiniRust.LLBC.Reg.ConstProjElem
deriving instance ToExpr for MiniRust.LLBC.Reg.SynthConstUnsize
deriving instance ToExpr for MiniRust.LLBC.Reg.SynthConstPtr
deriving instance ToExpr for MiniRust.LLBC.Reg.Crate

-- BEq instances for meta-time `regCrate.erase == tcbCrate` verification
deriving instance BEq for MiniRust.LLBC.TypeDeclRef
deriving instance BEq for MiniRust.LLBC.TraitDeclRef
deriving instance BEq for MiniRust.LLBC.TraitImplRef
deriving instance BEq for MiniRust.LLBC.TypePattern
deriving instance BEq for MiniRust.LLBC.TraitRefKind
deriving instance BEq for MiniRust.LLBC.FnId
deriving instance BEq for MiniRust.LLBC.FnPtr
deriving instance BEq for MiniRust.LLBC.ConstExprKind
deriving instance BEq for MiniRust.LLBC.RawPtrMetadata
deriving instance BEq for MiniRust.LLBC.FieldDecl
deriving instance BEq for MiniRust.LLBC.VariantDecl
deriving instance BEq for MiniRust.LLBC.TypeDeclKind
deriving instance BEq for MiniRust.LLBC.TypeDecl
deriving instance BEq for MiniRust.LLBC.TraitMethodSig
deriving instance BEq for MiniRust.LLBC.TraitDecl
deriving instance BEq for MiniRust.LLBC.VTableSuperTarget
deriving instance BEq for MiniRust.LLBC.TraitImpl
deriving instance BEq for MiniRust.LLBC.GlobalDecl
deriving instance BEq for MiniRust.LLBC.UnsizingMetadata
deriving instance BEq for MiniRust.LLBC.CastKind
deriving instance BEq for MiniRust.LLBC.UnOp
deriving instance BEq for MiniRust.LLBC.NullOp
deriving instance BEq for MiniRust.LLBC.AggregateKind

deriving instance BEq for
  MiniRust.LLBC.ProjectionElem,
  MiniRust.LLBC.PlaceKind,
  MiniRust.LLBC.Place,
  MiniRust.LLBC.Operand

deriving instance BEq for MiniRust.LLBC.Rvalue
deriving instance BEq for MiniRust.LLBC.FnOperand
deriving instance BEq for MiniRust.LLBC.Call
deriving instance BEq for MiniRust.LLBC.AssertData
deriving instance BEq for MiniRust.LLBC.SwitchData

deriving instance BEq for MiniRust.LLBC.Block, MiniRust.LLBC.Statement

deriving instance BEq for MiniRust.LLBC.LocalDecl
deriving instance BEq for MiniRust.LLBC.StructuredBody
deriving instance BEq for MiniRust.LLBC.FunSig
deriving instance BEq for MiniRust.LLBC.FunDecl
deriving instance BEq for MiniRust.LLBC.ConstPlaceRoot
deriving instance BEq for MiniRust.LLBC.ConstProjElem
deriving instance BEq for MiniRust.LLBC.SynthConstUnsize
deriving instance BEq for MiniRust.LLBC.SynthConstPtr
deriving instance BEq for MiniRust.LLBC.Crate

private def checkRegCrateEraseEq (regCrate : MiniRust.LLBC.Reg.Crate)
    (tcbCrate : MiniRust.LLBC.Crate) : Except String Unit := do
  let erased := regCrate.erase
  if erased.crateName != tcbCrate.crateName then
    throw s!"crateName mismatch: `{erased.crateName}` vs `{tcbCrate.crateName}`"
  if erased.charonVersion != tcbCrate.charonVersion then
    throw s!"charonVersion mismatch: `{erased.charonVersion}` vs `{tcbCrate.charonVersion}`"
  if erased.hasErrors != tcbCrate.hasErrors then
    throw s!"hasErrors mismatch"
  if erased.runtimeChecks != tcbCrate.runtimeChecks then
    throw s!"runtimeChecks mismatch"
  if erased.targets != tcbCrate.targets then
    throw s!"targets mismatch"
  if erased.typeDecls.size != tcbCrate.typeDecls.size then
    throw s!"typeDecls size mismatch: {erased.typeDecls.size} vs {tcbCrate.typeDecls.size}"
  for i in [0:erased.typeDecls.size] do
    if erased.typeDecls[i]! != tcbCrate.typeDecls[i]! then
      throw s!"typeDecls[{i}] mismatch"
  if erased.funDecls.size != tcbCrate.funDecls.size then
    throw s!"funDecls size mismatch: {erased.funDecls.size} vs {tcbCrate.funDecls.size}"
  for i in [0:erased.funDecls.size] do
    if erased.funDecls[i]! != tcbCrate.funDecls[i]! then
      throw s!"funDecls[{i}] mismatch"
  if erased.globalDecls.size != tcbCrate.globalDecls.size then
    throw s!"globalDecls size mismatch: {erased.globalDecls.size} vs {tcbCrate.globalDecls.size}"
  for i in [0:erased.globalDecls.size] do
    if erased.globalDecls[i]! != tcbCrate.globalDecls[i]! then
      throw s!"globalDecls[{i}] mismatch"
  if erased.traitDecls.size != tcbCrate.traitDecls.size then
    throw s!"traitDecls size mismatch: {erased.traitDecls.size} vs {tcbCrate.traitDecls.size}"
  for i in [0:erased.traitDecls.size] do
    if erased.traitDecls[i]! != tcbCrate.traitDecls[i]! then
      throw s!"traitDecls[{i}] mismatch"
  if erased.traitImpls.size != tcbCrate.traitImpls.size then
    throw s!"traitImpls size mismatch: {erased.traitImpls.size} vs {tcbCrate.traitImpls.size}"
  for i in [0:erased.traitImpls.size] do
    if erased.traitImpls[i]! != tcbCrate.traitImpls[i]! then
      throw s!"traitImpls[{i}] mismatch"
  if erased.customUnpinImpls != tcbCrate.customUnpinImpls then
    throw s!"customUnpinImpls mismatch"
  if erased.customUnsafeUnpinImpls != tcbCrate.customUnsafeUnpinImpls then
    throw s!"customUnsafeUnpinImpls mismatch"
  if erased.customFreezeImpls != tcbCrate.customFreezeImpls then
    throw s!"customFreezeImpls mismatch"
  if erased.hasEntryPointField != tcbCrate.hasEntryPointField ||
      erased.entryPoint? != tcbCrate.entryPoint? ||
      erased.hasDefaultSpecialization != tcbCrate.hasDefaultSpecialization then
    throw s!"crate metadata mismatch (entryPoint / hasDefaultSpecialization)"
  if erased.synthConstPtrs != tcbCrate.synthConstPtrs then
    throw s!"synthConstPtrs mismatch"
  if erased.synthConstUnsizeCasts != tcbCrate.synthConstUnsizeCasts then
    throw s!"synthConstUnsizeCasts mismatch"
  if erased != tcbCrate then
    throw s!"Crate mismatch"

private def isRegularFile (p : System.FilePath) : IO Bool := do
  return (← p.pathExists) && !(← p.isDir)

private def isRealPathWithinRoot (realCand realRoot : System.FilePath) : Bool :=
  let candStr := realCand.toString
  let rootStr := realRoot.toString
  let prefixStr := if rootStr.endsWith "/" then rootStr else rootStr ++ "/"
  candStr.startsWith prefixStr

private def findEnclosingWorkspaceRoot? (startDir? : Option System.FilePath) :
    IO (Option System.FilePath) := do
  let mut dir? := startDir?
  for _ in [:12] do
    let some dir := dir? | break
    if (← dir.pathExists) && dir.fileName != some "tcb" &&
        ((← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists)) then
      return some dir
    dir? := dir.parent
  return none

private def resolveLlbcPath (rawPath : String) : CommandElabM System.FilePath := do
  if !rawPath.endsWith ".llbc" then
    throwError "import_llbc: path must have `.llbc` extension: `{rawPath}`"
  let fp := System.FilePath.mk rawPath
  if fp.isAbsolute then
    throwError "import_llbc: absolute paths are not permitted (`{rawPath}`); use a workspace-relative `.llbc` path"
  if fp.components.contains ".." then
    throwError "import_llbc: parent-directory (`..`) traversal is not permitted: `{rawPath}`"
  let srcFile ← getFileName
  let srcFp := System.FilePath.mk srcFile
  let rawSrcParent? := srcFp.parent
  let realSrcParent? ← match rawSrcParent? with
    | some sp =>
      if sp.toString != "" && (← sp.pathExists) then
        pure (some (← IO.FS.realPath sp))
      else if ← srcFp.pathExists then
        pure (some (← IO.FS.realPath (← IO.currentDir)))
      else
        pure none
    | none =>
      if ← srcFp.pathExists then
        pure (some (← IO.FS.realPath (← IO.currentDir)))
      else
        pure none
  let srcWsRoot? ← findEnclosingWorkspaceRoot? realSrcParent?
  let mut searchDirs : Array System.FilePath := #[]
  let mut allowedRealRoots : Array System.FilePath := #[]
  match srcWsRoot? with
  | some wsRoot =>
    let realWs ← IO.FS.realPath wsRoot
    allowedRealRoots := allowedRealRoots.push realWs
    let mut dir? := realSrcParent?
    for _ in [:12] do
      let some dir := dir? | break
      searchDirs := searchDirs.push dir
      if dir == realWs then break
      dir? := dir.parent
  | none =>
    if let some realSp := realSrcParent? then
      allowedRealRoots := allowedRealRoots.push realSp
      searchDirs := searchDirs.push realSp
    let cwd ← IO.currentDir
    let realCwd ← IO.FS.realPath cwd
    if let some cwdWs ← findEnclosingWorkspaceRoot? (some realCwd) then
      let realCwdWs ← IO.FS.realPath cwdWs
      if !allowedRealRoots.contains realCwdWs then
        allowedRealRoots := allowedRealRoots.push realCwdWs
      let mut dir? : Option System.FilePath := some realCwd
      for _ in [:12] do
        let some dir := dir? | break
        if !searchDirs.contains dir then
          searchDirs := searchDirs.push dir
        if dir == realCwdWs then break
        dir? := dir.parent
    else
      if !allowedRealRoots.contains realCwd then
        allowedRealRoots := allowedRealRoots.push realCwd
      if !searchDirs.contains realCwd then
        searchDirs := searchDirs.push realCwd
  let mut candidates : Array System.FilePath := #[]
  let mut escapedReasons : Array String := #[]
  for dir in searchDirs do
    let c := dir / fp
    candidates := candidates.push c
    if ← isRegularFile c then
      let realCand ← IO.FS.realPath c
      if !realCand.toString.endsWith ".llbc" then
        escapedReasons := escapedReasons.push s!"`{c}` resolved to non-`.llbc` target `{realCand}`"
      else if allowedRealRoots.any (isRealPathWithinRoot realCand) then
        return realCand
      else
        escapedReasons := escapedReasons.push s!"`{c}` resolved outside workspace root (`{realCand}`)"
  if !escapedReasons.isEmpty then
    throwError "import_llbc: refusing out-of-workspace `.llbc` path `{rawPath}`: {String.intercalate "; " escapedReasons.toList}"
  throwError "import_llbc: file not found `{rawPath}`; tried: {candidates.toList.map toString}"

private def addDefnFromExpr (stx : Syntax) (declName : Name) (typeExpr valueExpr : Expr)
    (doc? : Option String := none) (compile : Bool := true) : CommandElabM Unit := do
  liftTermElabM <| withOptions (fun opts =>
    let opts := maxRecDepth.set opts (max (maxRecDepth.get opts) 1000000)
    maxHeartbeats.set opts (max (maxHeartbeats.get opts) 4000000)) do
    let env ← getEnv
    let height := valueExpr.foldConsts 0 fun c h =>
      match env.find? c with
      | some (.defnInfo val) =>
        match val.hints with
        | .regular h' => max h (h' + 1)
        | _ => h
      | _ => h
    let decl := Declaration.defnDecl {
      name := declName
      levelParams := []
      type := typeExpr
      value := valueExpr
      hints := .regular height
      safety := .safe
    }
    if compile then
      addAndCompile decl
    else
      addDecl decl
      modifyEnv (Lean.addNoncomputable · declName)
    addDeclarationRangesFromSyntax declName stx
    if let some doc := doc? then
      addDocStringCore declName doc

private def addThmFromExpr (stx : Syntax) (declName : Name) (typeExpr valueExpr : Expr)
    (doc? : Option String := none) : CommandElabM Unit := do
  liftTermElabM <| withOptions (fun opts =>
    let opts := maxRecDepth.set opts (max (maxRecDepth.get opts) 1000000)
    maxHeartbeats.set opts (max (maxHeartbeats.get opts) 4000000)) do
    let decl := Declaration.thmDecl {
      name := declName
      levelParams := []
      type := typeExpr
      value := valueExpr
    }
    addDecl decl
    addDeclarationRangesFromSyntax declName stx
    if let some doc := doc? then
      addDocStringCore declName doc

syntax importLlbcOpt := "(" ident " := " ident ")"

/-- Import a Charon `.llbc` file at elaboration time and emit `<prefix>Crate`,
    `<prefix>RustcBundle`, `<prefix>Bundle`, `<prefix>MonoProg`, and `<prefix>MonoCert`.
    Pass optional `(allowHarnessIntrinsics := true)` to opt into lowering harness shims
    such as `minirust_print` (defaults strictly to `false`, `R32-L2`).
    Pass optional `(compile := true|false)` to override LCNF compilation of the emitted
    definitions (defaults to `true` when `effBundle.functions.size ≤ 500`).
    Pass optional `(quietWarnings := true|false)` to log import/monomorphization warnings
    as info messages instead of compiler warnings (defaults to `false`).
    Pass optional `(withRegions := true|false)` to also parse and emit `<prefix>RegCrate :
    MiniRust.LLBC.Reg.Crate` (via `MiniRust.LLBC.Reg.parseLlbcRegJson`) and
    `theorem <prefix>RegCrate_erase : (<prefix>RegCrate).erase = <prefix>Crate := rfl`
    (defaults to `false` for zero `.olean` bloat). -/
syntax (name := importLlbcCmd)
  "import_llbc " (importLlbcOpt)* str &" as " ident : command

def checkSingleTargetCrate? (krate : MiniRust.LLBC.Crate) : Except String Unit := do
  if krate.targets.length != 1 then
    throw s!"out-of-scope: multi-target: LLBC crate `{krate.crateName}` has {krate.targets.length} target triples (expected 1; multi-target `--targets` .llbc files are not supported)"
  let checkMeta (im : MiniRust.LLBC.ItemMeta) : Except String Unit :=
    if im.hasTargetPathElem then
      throw s!"out-of-scope: multi-target: item `{im.name}` carries target-gated `PathElem::Target` segment"
    else pure ()
  for td? in krate.typeDecls do
    if let some td := td? then checkMeta td.itemMeta
  for fd? in krate.funDecls do
    if let some fd := fd? then checkMeta fd.itemMeta
  for gd? in krate.globalDecls do
    if let some gd := gd? then checkMeta gd.itemMeta
  for trd? in krate.traitDecls do
    if let some trd := trd? then checkMeta trd.itemMeta
  for tri? in krate.traitImpls do
    if let some tri := tri? then checkMeta tri.itemMeta

private def runImportLlbc (stx : Syntax) (rawPath : String) (id : Ident)
    (allowHarnessIntrinsics : Bool) (compile? : Option Bool)
    (quietWarnings : Bool) (withRegions : Bool) : CommandElabM Unit := do
    let resolved ← resolveLlbcPath rawPath
    let rawJson ← IO.FS.readFile resolved
    let json ← match Lean.Json.parse rawJson with
      | .ok j => pure j
      | .error err => throwError "import_llbc: JSON parse error in `{resolved}`: {err}"
    let krate ← match MiniRust.LLBC.parseLlbcJson json with
      | .ok c => pure c
      | .error err => throwError "import_llbc: parseLlbcJson error in `{resolved}`: {err}"
    let regCrate? ← if withRegions then
        match MiniRust.LLBC.Reg.parseLlbcRegJson json with
        | .ok r =>
          match checkRegCrateEraseEq r krate with
          | .ok () => pure (some r)
          | .error err =>
            throwError "import_llbc: internal error: Reg.Crate.erase != Crate in `{resolved}`: {err}"
        | .error err => throwError "import_llbc: parseLlbcRegJson error in `{resolved}`: {err}"
      else
        pure none
    if let .error err := checkSingleTargetCrate? krate then
      throwError "import_llbc: {err}"
    for w in krate.importWarnings do
      if quietWarnings then
        Lean.logInfo m!"import_llbc: {w}"
      else
        Lean.logWarning m!"import_llbc: {w}"
    if allowHarnessIntrinsics then
      Lean.logInfo m!"import_llbc: `allowHarnessIntrinsics := true` enabled for `{rawPath}` (harness shims such as `minirust_print` are lowered)"
    if krate.hasErrors then
      throwError "import_llbc: Charon crate `{resolved}` has `hasErrors = true` (refusing to import incomplete/erroneous LLBC)"
    let preferredTriple? : Option String :=
      (krate.targets.find? fun t => t.triple.startsWith "x86_64").map (·.triple)
      <|> (krate.targets.find? fun t => t.ptrSize == 8).map (·.triple)
    let rustcBundle ← match MiniRust.LLBC.importLlbcStrict? MiniRust.X86_64 krate preferredTriple? allowHarnessIntrinsics with
      | .ok b => pure b
      | .error err => throwError "import_llbc: importLlbcStrict? error in `{resolved}`: {err}"
    let effBundle := rustcBundle
    let (monoProg, monoCert, monoWarnings) ←
      if effBundle.startFn.isSome then
        match MiniRust.Poly.monomorphizeWithCert? MiniRust.X86_64 effBundle 8000 with
        | .ok res => pure res
        | .error err => throwError "import_llbc: monomorphizeWithCert? error in `{resolved}`: {err}"
      else
        let rootIds := (effBundle.functions.filter fun pf =>
          pf.numTypeVars == 0 && pf.numConstVars == 0 && pf.numTraitClauses == 0 &&
          ((krate.funDecls[pf.id]?).join.map (·.itemMeta.isLocal) == some true)).toList.map (·.id)
        match MiniRust.Poly.monomorphizeRootsWithCert? MiniRust.X86_64 effBundle rootIds 8000 with
        | .ok res => pure res
        | .error err => throwError "import_llbc: monomorphizeRootsWithCert? error in `{resolved}`: {err}"
    for w in monoWarnings do
      let isAtomicProgressOnly := w.startsWith "atomic:"
      if quietWarnings || isAtomicProgressOnly then
        Lean.logInfo m!"import_llbc: {w}"
      else
        Lean.logWarning m!"import_llbc: {w}"
    if let .error err := monoProg.checkWf MiniRust.X86_64 then
      throwError "import_llbc: Program.checkWf failed in `{resolved}`: {err}"
    if let .error err := MiniRust.Poly.checkBundleOracle MiniRust.X86_64 monoProg effBundle then
      throwError "import_llbc: checkBundleOracle failed in `{resolved}`: {err}"

    if effBundle.functions.isEmpty then
      throwError "import_llbc: `{resolved}` lowered to 0 functions"
    if monoProg.functions.isEmpty then
      throwError "import_llbc: `{resolved}` monomorphized to 0 functions"

    let shouldCompile := compile?.getD (effBundle.functions.size <= 500)
    let ns ← getCurrNamespace
    let rawView := Lean.extractMacroScopes id.getId
    if rawView.name == Lean.rootNamespace || rawView.name.isAnonymous then
      throwErrorAt id "import_llbc: target prefix `{id}` cannot be `_root_` or anonymous"
    let mkOutName (suffix : String) : Name :=
      let isRoot := rawView.name.getRoot == Lean.rootNamespace
      let stripped := if isRoot then rawView.name.replacePrefix Lean.rootNamespace .anonymous else rawView.name
      let effNs := if isRoot then .anonymous else ns
      let base := match stripped with
        | .str pre s => effNs ++ (pre ++ Name.mkSimple (s ++ suffix))
        | n => effNs ++ Name.mkSimple (n.toString ++ suffix)
      { rawView with name := base }.review
    let crateName := mkOutName "Crate"
    let rustcBundleName := mkOutName "RustcBundle"
    let bundleName := mkOutName "Bundle"
    let monoProgName := mkOutName "MonoProg"
    let monoCertName := mkOutName "MonoCert"
    let regCrateName := mkOutName "RegCrate"
    let regCrateEraseName := mkOutName "RegCrate_erase"

    let outDeclNames :=
      [crateName, rustcBundleName, bundleName, monoProgName, monoCertName] ++
      (if regCrate?.isSome then [regCrateName, regCrateEraseName] else [])
    let curEnv ← getEnv
    for declName in outDeclNames do
      if curEnv.contains declName || curEnv.contains (Lean.mkPrivateName curEnv declName) then
        throwError "import_llbc: declaration `{declName}` already exists in the environment"

    addDefnFromExpr stx crateName
      (mkConst ``MiniRust.LLBC.Crate) (toExpr krate)
      (some s!"Parsed Charon LLBC crate imported from `{rawPath}`.") shouldCompile
    addDefnFromExpr stx rustcBundleName
      (mkConst ``MiniRust.Poly.PolyBundle) (toExpr rustcBundle)
      (some s!"Lowered & verified `PolyBundle` (via `importLlbcStrict? X86_64`) imported from `{rawPath}`.") shouldCompile
    addDefnFromExpr stx bundleName
      (mkConst ``MiniRust.Poly.PolyBundle) (mkConst rustcBundleName)
      (some s!"Verified `PolyBundle` (via `importLlbcStrict? X86_64`) imported from `{rawPath}`.") shouldCompile
    let monoViaDoc :=
      if effBundle.startFn.isSome then
        "`monomorphizeWithCert? X86_64 (fuel := 8000)`"
      else
        "`monomorphizeRootsWithCert? X86_64 (fuel := 8000)` (library/multi-root mode; `start` is a synthetic no-op `Exit` stub)"
    addDefnFromExpr stx monoProgName
      (mkConst ``MiniRust.Program) (toExpr monoProg)
      (some s!"Monomorphized `MiniRust.Program` (via {monoViaDoc}) imported from `{rawPath}`.") shouldCompile
    addDefnFromExpr stx monoCertName
      (mkConst ``MiniRust.Poly.MonoCert) (toExpr monoCert)
      (some s!"Monomorphization certificate (`MonoCert`) emitted alongside `{monoProgName}` from `{rawPath}`.") shouldCompile
    if let some reg := regCrate? then
      addDefnFromExpr stx regCrateName
        (mkConst ``MiniRust.LLBC.Reg.Crate) (toExpr reg)
        (some s!"Parsed region-retaining Charon LLBC crate imported from `{rawPath}`.") shouldCompile
      let crateTy := mkConst ``MiniRust.LLBC.Crate
      let lhs := mkApp (mkConst ``MiniRust.LLBC.Reg.Crate.erase) (mkConst regCrateName)
      let rhs := mkConst crateName
      let eqTy := mkApp3 (mkConst ``Eq [Level.one]) crateTy lhs rhs
      let eqProof := mkApp2 (mkConst ``Eq.refl [Level.one]) crateTy rhs
      addThmFromExpr stx regCrateEraseName eqTy eqProof
        (some s!"Definitional erasure equality `({regCrateName}).erase = {crateName}`.")

@[command_elab importLlbcCmd]
def elabImportLlbc : CommandElab := fun stx => do
  match stx with
  | `(command| import_llbc $opts:importLlbcOpt* $pathStx:str as $id:ident) =>
    let mut allowHarness? : Option Bool := none
    let mut compile? : Option Bool := none
    let mut quietWarnings? : Option Bool := none
    let mut withRegions? : Option Bool := none
    for opt in opts do
      match opt with
      | `(importLlbcOpt| ( $k:ident := $v:ident )) =>
        let kId := k.getId.eraseMacroScopes
        let vId := v.getId.eraseMacroScopes
        let valBool ← match vId with
          | `true => pure true
          | `false => pure false
          | other =>
            throwErrorAt v "import_llbc: `{kId}` must be `true` or `false`, got `{other}`"
        if kId == `allowHarnessIntrinsics then
          if allowHarness?.isSome then
            throwErrorAt k "import_llbc: duplicate option `allowHarnessIntrinsics`"
          allowHarness? := some valBool
        else if kId == `compile then
          if compile?.isSome then
            throwErrorAt k "import_llbc: duplicate option `compile`"
          compile? := some valBool
        else if kId == `quietWarnings then
          if quietWarnings?.isSome then
            throwErrorAt k "import_llbc: duplicate option `quietWarnings`"
          quietWarnings? := some valBool
        else if kId == `withRegions then
          if withRegions?.isSome then
            throwErrorAt k "import_llbc: duplicate option `withRegions`"
          withRegions? := some valBool
        else
          throwErrorAt k "import_llbc: unknown option `{kId}` (expected `allowHarnessIntrinsics`, `compile`, `quietWarnings`, or `withRegions`)"
      | _ => throwUnsupportedSyntax
    let allowHarness := allowHarness?.getD false
    let quietWarnings := quietWarnings?.getD false
    let withRegions := withRegions?.getD false
    runImportLlbc stx pathStx.getString id allowHarness compile? quietWarnings withRegions
  | _ => throwUnsupportedSyntax

end Tools.ImportMeta
