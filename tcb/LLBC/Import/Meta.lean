import Lean
import LLBC.Import.Json
import LLBC.Import.Lower
import PolyMiniRust.HasRepr
import PolyMiniRust.Monomorphize

/-!
# Elaboration-Time `.llbc` Importer (`import_llbc`)

Imports a Charon `.llbc` JSON file directly at Lean elaboration time, runs:
1. `Lean.Json.parse`
2. `MiniRust.LLBC.parseLlbcJson` (logging every `krate.importWarnings` entry via
   `Lean.logWarning` unless `(quietWarnings := true)` is passed, and failing closed
   if `krate.hasErrors = true`)
3. `MiniRust.LLBC.importLlbcStrict? MiniRust.X86_64` (runs `selectTarget`, `validateTargetInfo`,
   `lowerCrateToPoly`, and `verifyFixedOracle` — pure TCB, no fallback layout synthesis)
4. `MiniRust.Poly.monomorphizeWithWarnings? MiniRust.X86_64` (logging `atomic:*` notes
   via `Lean.logInfo`, and all other `MonoState.warnings` entries via `Lean.logWarning`
   unless `(quietWarnings := true)` is passed)
5. `MiniRust.Program.checkWf MiniRust.X86_64`
6. `MiniRust.Poly.checkBundleOracle MiniRust.X86_64`
and reflects the resulting `Crate`, `PolyBundle`s, and `Program` into clean kernel definitions.

## Trust Boundary & Lake Build Trace Notes

* **Elaboration-time trusted steps (TCB):** Reading the `.llbc` file from disk via
  `IO.FS.readFile`, `Lean.Json.parse`, `MiniRust.LLBC.parseLlbcJson`,
  `MiniRust.LLBC.importLlbcStrict?`, `MiniRust.Poly.monomorphizeWithWarnings?`,
  `MiniRust.Program.checkWf`, and `MiniRust.Poly.checkBundleOracle`. None of these steps
  reduce inside the Lean kernel (due to `IO`, `Std.HashMap`/`Std.HashSet` hashing via `USize` /
  `System.Platform.numBits`, and `partial` helpers), so the emitted ground definitions
  (`<prefix>Crate`, `<prefix>RustcBundle`, `<prefix>Bundle`, `<prefix>MonoProg`) are
  trusted to reflect the imported `.llbc` artifact, though `import_llbc` fails closed on
  any `verifyFixedOracle`, `Program.checkWf`, or `checkBundleOracle` error and surfaces all
  `krate.importWarnings` and `MonoState.warnings` as Lean compiler diagnostics
  (`Lean.logInfo` for `allowHarnessIntrinsics` / `atomic:*` notes, `Lean.logWarning` for
  remaining warnings by default, or `Lean.logInfo` when `(quietWarnings := true)`).
* **Kernel-proved artifacts:** Downstream properties established over the emitted
  definitions are fully checked by the Lean kernel, including `MiniRust.Program.Wf`,
  `MiniRust.Poly.OracleValid` (via `checkBundleOracle_sound`),
  `checkConcreteLowersToFun_sound`, `MonoBundleSoundSpec`, and Iris weakest-precondition
  and adequacy theorems (`SafeStepsIO` / `RawMachineTrace`).
* **Lake staleness:** `IO.FS.readFile` inside a command elaborator does **not** register
  external `.llbc` files in Lake's build trace. Modifying an `.llbc` file on disk
  requires forcing a rebuild of modules that invoke `import_llbc` (unless the file is
  explicitly tracked in `lakefile.toml`).
* **Fixed target:** `import_llbc` currently targets `MiniRust.X86_64`.
-/

namespace LLBC.ImportMeta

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
deriving instance ToExpr for MiniRust.Poly.PolyTyDef
deriving instance ToExpr for MiniRust.Poly.PolyTraitRefDef
deriving instance ToExpr for MiniRust.Poly.PolyCallee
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
deriving instance ToExpr for MiniRust.Poly.PointeeOnlyTree
deriving instance ToExpr for MiniRust.Poly.ReprCNicheTree
deriving instance ToExpr for MiniRust.Poly.AssocDestructInfo
deriving instance ToExpr for MiniRust.Poly.NominalTyKey
deriving instance ToExpr for MiniRust.Poly.DynAssocVal
deriving instance ToExpr for MiniRust.Poly.ResolvedTy
deriving instance ToExpr for MiniRust.Poly.ResolvedTraitRef
deriving instance ToExpr for MiniRust.Poly.TraitParentWitness
deriving instance ToExpr for MiniRust.Poly.OracleEntry
deriving instance ToExpr for MiniRust.Poly.LayoutOracle
deriving instance ToExpr for MiniRust.Poly.PolyBundle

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
  MiniRust.LLBC.Region,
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
deriving instance ToExpr for MiniRust.LLBC.Crate

private def isRegularFile (p : System.FilePath) : IO Bool := do
  return (← p.pathExists) && !(← p.isDir)

private def resolveLlbcPath (rawPath : String) : CommandElabM System.FilePath := do
  let fp := System.FilePath.mk rawPath
  if fp.isAbsolute then
    if ← isRegularFile fp then return fp
    throwError "import_llbc: file not found: `{rawPath}`"
  let mut candidates : Array System.FilePath := #[]
  let srcFile ← getFileName
  let mut dir? := (System.FilePath.mk srcFile).parent
  for _ in [:6] do
    let some dir := dir? | break
    candidates := candidates.push (dir / fp)
    if dir.fileName != some "tcb" &&
        ((← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists)) then
      break
    dir? := dir.parent
  candidates := candidates.push fp
  for c in candidates do
    if ← isRegularFile c then
      return c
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
    addDeclarationRangesFromSyntax declName stx
    if let some doc := doc? then
      addDocStringCore declName doc

/-- Import a Charon `.llbc` file at elaboration time and emit `<prefix>Crate`,
    `<prefix>RustcBundle`, `<prefix>Bundle`, and `<prefix>MonoProg`.
    Pass optional `(allowHarnessIntrinsics := true)` to opt into lowering harness shims
    such as `minirust_print` (defaults strictly to `false`, `R32-L2`).
    Pass optional `(compile := true|false)` to override LCNF compilation of the emitted
    definitions (defaults to `true` when `effBundle.functions.size ≤ 500`, `false` on
    larger crates to prevent compiler stack/LCNF blowups).
    Pass optional `(quietWarnings := true|false)` to log import/monomorphization warnings
    as info messages instead of compiler warnings (defaults to `false`). -/
syntax importLlbcOpt := "(" ident " := " ident ")"

syntax (name := importLlbcCmd)
  "import_llbc " (importLlbcOpt)* str " as " ident : command

private def runImportLlbc (stx : Syntax) (rawPath : String) (id : Ident)
    (allowHarnessIntrinsics : Bool) (compile? : Option Bool)
    (quietWarnings : Bool) : CommandElabM Unit := do
    let resolved ← resolveLlbcPath rawPath
    let rawJson ← IO.FS.readFile resolved
    let json ← match Lean.Json.parse rawJson with
      | .ok j => pure j
      | .error err => throwError "import_llbc: JSON parse error in `{resolved}`: {err}"
    let krate ← match MiniRust.LLBC.parseLlbcJson json with
      | .ok c => pure c
      | .error err => throwError "import_llbc: parseLlbcJson error in `{resolved}`: {err}"
    for w in krate.importWarnings do
      if quietWarnings then
        Lean.logInfo m!"import_llbc: {w}"
      else
        Lean.logWarning m!"import_llbc: {w}"
    if allowHarnessIntrinsics then
      Lean.logInfo m!"import_llbc: `allowHarnessIntrinsics := true` enabled for `{rawPath}` (harness shims such as `minirust_print` are lowered)"
    if krate.hasErrors then
      throwError "import_llbc: Charon crate `{resolved}` has `hasErrors = true` (refusing to import incomplete/erroneous LLBC)"
    let rustcBundle ← match MiniRust.LLBC.importLlbcStrict? MiniRust.X86_64 krate none allowHarnessIntrinsics with
      | .ok b => pure b
      | .error err => throwError "import_llbc: importLlbcStrict? error in `{resolved}`: {err}"
    let effBundle := rustcBundle
    let (monoProg, monoWarnings) ← match MiniRust.Poly.monomorphizeWithWarnings? MiniRust.X86_64 effBundle 8000 with
      | .ok res => pure res
      | .error err => throwError "import_llbc: monomorphizeWithWarnings? error in `{resolved}`: {err}"
    for w in monoWarnings do
      if quietWarnings || w.startsWith "atomic:" then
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
    let mkOutName (suffix : String) : Name :=
      match id.getId with
      | .str pre s => ns ++ (pre ++ Name.mkSimple (s ++ suffix))
      | n => ns ++ Name.mkSimple (n.toString ++ suffix)
    let crateName := mkOutName "Crate"
    let rustcBundleName := mkOutName "RustcBundle"
    let bundleName := mkOutName "Bundle"
    let monoProgName := mkOutName "MonoProg"

    addDefnFromExpr stx crateName
      (mkConst ``MiniRust.LLBC.Crate) (toExpr krate)
      (some s!"Parsed Charon LLBC crate imported from `{rawPath}`.") shouldCompile
    addDefnFromExpr stx rustcBundleName
      (mkConst ``MiniRust.Poly.PolyBundle) (toExpr rustcBundle)
      (some s!"Lowered & verified `PolyBundle` (via `importLlbcStrict? X86_64`) imported from `{rawPath}`.") shouldCompile
    addDefnFromExpr stx bundleName
      (mkConst ``MiniRust.Poly.PolyBundle) (mkConst rustcBundleName)
      (some s!"Verified `PolyBundle` (via `importLlbcStrict? X86_64`) imported from `{rawPath}`.") shouldCompile
    addDefnFromExpr stx monoProgName
      (mkConst ``MiniRust.Program) (toExpr monoProg)
      (some s!"Monomorphized `MiniRust.Program` (via `monomorphize? X86_64`) imported from `{rawPath}`.") shouldCompile

@[command_elab importLlbcCmd]
def elabImportLlbc : CommandElab := fun stx => do
  match stx with
  | `(command| import_llbc $opts:importLlbcOpt* $pathStx:str as $id:ident) =>
    let mut allowHarness? : Option Bool := none
    let mut compile? : Option Bool := none
    let mut quietWarnings? : Option Bool := none
    for opt in opts do
      match opt with
      | `(importLlbcOpt| ( $k:ident := $v:ident )) =>
        let valBool ← match v.getId with
          | `true => pure true
          | `false => pure false
          | other =>
            throwErrorAt v "import_llbc: `{k.getId}` must be `true` or `false`, got `{other}`"
        if k.getId == `allowHarnessIntrinsics then
          if allowHarness?.isSome then
            throwErrorAt k "import_llbc: duplicate option `allowHarnessIntrinsics`"
          allowHarness? := some valBool
        else if k.getId == `compile then
          if compile?.isSome then
            throwErrorAt k "import_llbc: duplicate option `compile`"
          compile? := some valBool
        else if k.getId == `quietWarnings then
          if quietWarnings?.isSome then
            throwErrorAt k "import_llbc: duplicate option `quietWarnings`"
          quietWarnings? := some valBool
        else
          throwErrorAt k "import_llbc: unknown option `{k.getId}` (expected `allowHarnessIntrinsics`, `compile`, or `quietWarnings`)"
      | _ => throwUnsupportedSyntax
    let allowHarness := allowHarness?.getD false
    let quietWarnings := quietWarnings?.getD false
    runImportLlbc stx pathStx.getString id allowHarness compile? quietWarnings
  | _ => throwUnsupportedSyntax

end LLBC.ImportMeta
