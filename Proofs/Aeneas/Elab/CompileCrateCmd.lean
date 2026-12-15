/-
  Top-Level Crate Compiler Command `#aeneas_compile_crate` & Configurable Wave-3C / Wave-5B
  Verification Bundle Assembly (`Aeneas.Elab.CompileCrateCmd`, Milestone `M77` Part 2).

  Extends `Proofs.Aeneas.Elab.CompileCrateCore` (`M77a`) and links directly into
  `Proofs.Aeneas.IrisWP.FnSoundTop` (`M66`):

  1. **Section 1 — Configurable Hooks, Mode-2 Call Routing, & Crate Soundness Assembly (`Seam 1`)**:
     - `mkCrateSymOracleSpecWithMode2`, `mkCrateCalleeSpecTableWithMode2`, &
       `mkCrateCalleeSpecTableWithMode2_matches`: signature-level and `CalleeSpecTable`-level
       fallback Mode-2 intra-crate routing (`mode2CallSig?` / `mode2CallOracle`) paired with
       opaque extern calls (`externCallSig?` / `externCallOracle`) so callers in `M81` can invoke
       both Mode-1 and Mode-2 instantiations of the same `FunDeclId`.
     - `CrateOracleSigHooks`, `CrateExternHooks`, & `mkHookedFnCertPackage`: configurable
       computable signature hooks + noncomputable ITree/Iris `dropItree`, `externCallOracle`,
       `mode2CallOracle`, and `l1Env` (`StaticGlobalSigValid`), building topological
       `CrateCalleeModel` / `CratePolyFnEntry` / `CalleeSpecTable` / `BorrowChecksCharonGen`.
     - `mkCratePolyFnEntry_of_bc`, `mkSafePolyFnCert_of_bc`, `CharonWholeCrateBodyHyps`,
       `mkCrateFnEnv_of_hyps`, `mkCrateVerificationBundle_of_hyps`,
       `crateFnSpecsCharon_sound_of_hyps` (`sglob.inv ⊢ CrateFnSpecsCharon ...`),
       `SafePolyFnCertList`, & `mkCrateVerificationBundle_of_certList`.
  2. **Section 2 — `#aeneas_compile_crate` & `#aeneas_compile_crate_with` Command Elaborators**:
     - `#aeneas_compile_crate <crateIdent_or_path> as <Ns> [opaque [...]] [safe [...]]`:
       runs `#aeneas_certify_crate`, exposes public `<fn>_hfind`, `<fn>_entry`, `<fn>_safeCert`,
       `<Ns>.crateSafeFns`, `<Ns>.crateFnEnv`, `<Ns>.crateVerificationBundle`,
       `<Ns>.crateSafeVerificationBundle`, and `<Ns>.crate_specs_sound`.
     - `#aeneas_compile_crate_with <crateIdent_or_path> as <Ns> sigHooks <term> ...`:
       certifies `safeFns` computably inside the Lean kernel (`by decide` / `cbv` via
       `synthAndPrepBodyCertWithHooks?`) against `sigHooks : CrateOracleSigHooks` and
       arbitrary `CrateExternHooks` (`hooks.sig = sigHooks`, fixing `Seam 1` for `M80..M83`).
  3. **Section 3 — Silent Kernel Sanity Canaries (`0` banned tokens)**.
-/
import PolyMiniRust.MonoSpec
import Tools.ImportMeta
import Tools.LlbcRegSyntax
import Proofs.Aeneas.Elab.CompileCrateCore
import Proofs.Aeneas.IrisWP.FnSoundTop

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Elab

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.Sym.Checker
open _root_.Aeneas.ITree _root_.Aeneas.IrisWP
open _root_.ITree (Effect ITree ITreeF)

/-! ## Section 1: Configurable Hooks, Mode-2 Call Routing, & `CrateVerificationBundle` Assembly -/

section CrateBundleAssembly

/-- Pure signature-level oracle extension matching `mkCrateSymOracleSpec` while falling back
    to `mode2CallSig?` whenever intra-crate Mode-1 instantiation returns `none` (`M81` mixed
    Mode-1 + Mode-2 callers on the same `FunDeclId`, plus opaque `externCallSig?`). -/
def mkCrateSymOracleSpecWithMode2 (krate : Crate) (fd_caller : FunDecl) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := []) (availFids : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (externCallSig? : FnOperand → Option InferredSigSlots := fun _ => none)
    (mode2CallSig? : FnOperand → Option InferredSigSlots := fun _ => none) :
    SymOracleSpec where
  isNoopDrop := isNoopDrop
  callSig? := fun fnOp =>
    if isShallowBoxDropCall krate fnOp then none
    else
      ((mkCrateSymOracleSpec krate fd_caller aliasFuel opaqueFuns availFids
          isNoopDrop externCallSig?).callSig? fnOp).orElse fun _ =>
        mode2CallSig? fnOp

/-- `CalleeSpecTable` counterpart of `mkCrateSymOracleSpecWithMode2`, routing intra-crate Mode-1
    calls through certified `models`, opaque extern calls through `externCallOracle`, and
    fallback Mode-2 intra-crate calls through `mode2CallOracle`. -/
noncomputable def mkCrateCalleeSpecTableWithMode2 {Eff : Effect.{0}}
    (krate : Crate) (fd_caller : FunDecl)
    (adtMap : AdtCarrierMap := mkCrateAdtCarrierMap krate 16) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
      fun {_ _ _ _ _ _} _ _ _ => pure ())
    (externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (mode2CallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel) := []) :
    CalleeSpecTable Eff krate fd_caller adtMap aliasFuel where
  dropOracle := fun {_ _ _ _ _ _} => { isNoopDrop := isNoopDrop, dropItree := dropItree }
  callOracle := fun {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp =>
    if isShallowBoxDropCall krate fnOp then none
    else
      let ctx : PolyTyCtx Eff krate fd_caller :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      ((mkCrateCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
          externCallOracle models).callOracle fnOp).orElse fun _ =>
        mode2CallOracle ctx fnOp

theorem mkCrateCalleeSpecTableWithMode2_matches {Eff : Effect.{0}}
    {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallSig? mode2CallSig? : FnOperand → Option InferredSigSlots}
    {externCallOracle mode2CallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    (hextern : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller) fnOp).map (·.info)) = externCallSig? fnOp := by
      intros; rfl)
    (hmode2 : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((mode2CallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller) fnOp).map (·.info)) = mode2CallSig? fnOp := by
      intros; rfl)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTableMatches
      (mkCrateSymOracleSpecWithMode2 krate fd_caller aliasFuel opaqueFuns (models.map (·.fid))
        isNoopDrop externCallSig? mode2CallSig?)
      (mkCrateCalleeSpecTableWithMode2 krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle mode2CallOracle models) := by
  have hbase := mkCrateCalleeSpecTable_matches (fd_caller := fd_caller)
    (opaqueFuns := opaqueFuns) (isNoopDrop := isNoopDrop) (dropItree := dropItree)
    (externCallOracle := externCallOracle) (hextern := hextern) models
  intro tc cv layouts dicts adtCodec copyOracle
  obtain ⟨hd, hc⟩ := hbase tc cv layouts dicts adtCodec copyOracle
  refine ⟨hd, fun fnOp => ?_⟩
  have hcb := hc fnOp
  dsimp only [mkCrateSymOracleSpecWithMode2, mkCrateCalleeSpecTableWithMode2]
  cases hsb : isShallowBoxDropCall krate fnOp with
  | true =>
    simp only [↓reduceIte, Option.map_none]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hco : (mkCrateCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle models).callOracle (tyCarriers := tc) (constVals := cv) (layouts := layouts)
        (dicts := dicts) (adtCodec := adtCodec) (copyOracle := copyOracle) fnOp with
    | none =>
      simp only [hco, Option.map_none] at hcb
      rw [← hcb]
      exact hmode2 fnOp
    | some entry =>
      simp only [hco, Option.map_some] at hcb
      rw [← hcb]
      rfl

theorem mkCrateCalleeSpecTableWithMode2_not_shallowBoxDrop {Eff : Effect.{0}}
    {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallOracle mode2CallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    {models : List (CrateCalleeModel Eff krate adtMap aliasFuel)}
    {tyCarriers constVals layouts dicts adtCodec copyOracle}
    {fnOp : FnOperand}
    {entry : CallSpecEntry Eff krate
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller)}
    (horacle :
      (mkCrateCalleeSpecTableWithMode2 krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle mode2CallOracle models).callOracle
        (tyCarriers := tyCarriers) (constVals := constVals) (layouts := layouts)
        (dicts := dicts) (adtCodec := adtCodec) (copyOracle := copyOracle) fnOp = some entry) :
    isShallowBoxDropCall krate fnOp = false := by
  dsimp only [mkCrateCalleeSpecTableWithMode2] at horacle
  cases hsb : isShallowBoxDropCall krate fnOp with
  | false => rfl
  | true => rw [hsb] at horacle; simp only [↓reduceIte] at horacle; cases horacle

/-- Pure computable signature-only oracle configuration extracted from `CrateExternHooks`,
    allowing `#aeneas_compile_crate_with` to run `synthBodyCert?`, `checkBorrowChecksCharon?`,
    and `tebCheckCharonExtractCompat?` cleanly inside `cbv` even when ITree/Iris implementations
    are `noncomputable`. -/
structure CrateOracleSigHooks where
  isNoopDrop     : FnPtr → SymTy → Bool := fun _ _ => true
  externCallSig? : FunDecl → FnOperand → Option InferredSigSlots := fun _ _ => none
  mode2CallSig?  : FunDecl → FnOperand → Option InferredSigSlots := fun _ _ => none

/-- Computable `SymOracleSpec` builder from `CrateOracleSigHooks`. -/
def CrateOracleSigHooks.symOracleSpec (sig : CrateOracleSigHooks)
    (krate : Crate) (fd_caller : FunDecl) (aliasFuel : Nat := 64)
    (opaqueFuns availFids : List FunDeclId := []) : SymOracleSpec :=
  mkCrateSymOracleSpecWithMode2 krate fd_caller aliasFuel opaqueFuns availFids
    sig.isNoopDrop (sig.externCallSig? fd_caller) (sig.mode2CallSig? fd_caller)

/-- Pure computable `SymBodyCert` synthesizer + `.retPrep` flattener + checker gate for
    `#aeneas_compile_crate_with`, keeping all certification inside the Lean kernel (`by cbv`)
    with zero `unsafe`, zero `implemented_by`, and zero `evalExpr`. -/
def synthAndPrepBodyCertWithHooks? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (hooks : CrateOracleSigHooks) (opaqueFuns priorFids : List FunDeclId) :
    Option SymBodyCert :=
  let spec_fn := hooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids
  match synthBodyCert? krate fd opaqueAdts aliasFuel spec_fn 8 with
  | none => none
  | some cert₀ =>
    let cert : SymBodyCert :=
      match mkInitSymResult? krate fd aliasFuel with
      | some initRes =>
        match prepFinalSymDag? krate opaqueAdts initRes cert₀.preRetState cert₀.prepFuel
            (fdLocalSymTyHint? krate aliasFuel fd) with
        | some prepRes =>
          match cert₀.stmts.reverse with
          | .retPrep preReorg [] _ :: restRev =>
            let certPlain : SymBodyCert :=
              { stmts := (SymStmtCert.plain (preReorg ++ prepRes.reorgTrace) [] prepRes.stateRelTrace :: restRev).reverse
                preRetState := prepRes.endState
                prepFuel := 1 }
            if checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec_fn certPlain &&
               tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec_fn certPlain then
              certPlain
            else cert₀
          | _ => cert₀
        | none => cert₀
      | none => cert₀
    if checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec_fn cert &&
       tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec_fn cert then
      some cert
    else none

/-- Extract both checker & translation-compatibility certificates in `O(1)` from a single
    `synthAndPrepBodyCertWithHooks? ... = some cert` evaluation (`[P2-3]`). -/
theorem synthAndPrepBodyCertWithHooks?_some_props
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId} {aliasFuel : Nat}
    {hooks : CrateOracleSigHooks} {opaqueFuns priorFids : List FunDeclId}
    {cert : SymBodyCert}
    (hsome : synthAndPrepBodyCertWithHooks? krate fd opaqueAdts aliasFuel hooks opaqueFuns priorFids = some cert) :
    checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) cert = true ∧
    tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) cert = true := by
  have hite : ∀ {P : Prop} [Decidable P] {c : SymBodyCert},
      (if P then some c else none) = some cert → P ∧ c = cert := by
    intro P _ c h
    by_cases hp : P
    · simp [hp] at h; exact ⟨hp, h⟩
    · simp [hp] at h
  dsimp only [synthAndPrepBodyCertWithHooks?] at hsome
  cases hc : synthBodyCert? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) 8 with
  | none => simp [hc] at hsome
  | some cert₀ =>
    rw [hc] at hsome
    dsimp only at hsome
    obtain ⟨hboth, hceq⟩ := hite hsome
    subst hceq
    exact Bool.and_eq_true_iff.mp hboth

/-- `Option.get` corollary of `synthAndPrepBodyCertWithHooks?_some_props` so `#aeneas_compile_crate_with`
    runs `cbv` once per function (on `<fn>_certSome`) and projects `<fn>_chk` and `<fn>_comp` in `O(1)`. -/
theorem synthAndPrepBodyCertWithHooks?_get_props
    {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId} {aliasFuel : Nat}
    {hooks : CrateOracleSigHooks} {opaqueFuns priorFids : List FunDeclId}
    (hsome : (synthAndPrepBodyCertWithHooks? krate fd opaqueAdts aliasFuel hooks opaqueFuns priorFids).isSome = true) :
    let certOpt := synthAndPrepBodyCertWithHooks? krate fd opaqueAdts aliasFuel hooks opaqueFuns priorFids
    checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) (certOpt.get hsome) = true ∧
    tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) (certOpt.get hsome) = true :=
  synthAndPrepBodyCertWithHooks?_some_props (Option.some_get hsome).symm

/-- Configurable Layer-1 hook bundle for `#aeneas_compile_crate_with` and Wave-5B showcases
    (`M80..M83`), pairing computable `sig : CrateOracleSigHooks` with non-trivial ITree/Iris
    implementations (`dropItree`, `externCallOracle`, `mode2CallOracle`, and `l1Env` /
    `StaticGlobalSigValid`). -/
structure CrateExternHooks (Eff : Effect.{0}) (krate : Crate)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64) : Type 1 where
  sig : CrateOracleSigHooks := {}
  dropItree : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle},
    FnPtr → (τ : SymTy) →
    ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
      PolyTyCtx Eff krate fd).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
    fun {_ _ _ _ _ _ _} _ _ _ => pure ()
  externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
    fun {_} _ _ => none
  hextern : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
    ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
      PolyTyCtx Eff krate fd) fnOp).map (·.info)) = sig.externCallSig? fd fnOp := by
    intros; rfl
  mode2CallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
    fun {_} _ _ => none
  hmode2 : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
    ((mode2CallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
      PolyTyCtx Eff krate fd) fnOp).map (·.info)) = sig.mode2CallSig? fd fnOp := by
    intros; rfl
  l1Env : ∀ fd : FunDecl, CrateL1Env Eff krate fd adtMap aliasFuel :=
    fun _ =>
      { adtCodecOf := fun _ _ _ _ => {}
        copyOracleOf := fun _ _ _ _ _ => false
        sglobOf := fun _ _ _ _ => StaticGlobalSig.empty _ }
  hsglob : ∀ (fd : FunDecl) tyCarriers constVals layouts dicts initRes,
    mkInitSymResult? krate fd aliasFuel = some initRes →
    StaticGlobalSigValid initRes.state ((l1Env fd).sglobOf tyCarriers constVals layouts dicts) := by
    intros; exact StaticGlobalSig.empty_valid _ _

/-- Default `CrateExternHooks` matching `#aeneas_certify_crate`'s empty extern/static environment. -/
def CrateExternHooks.default {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat := 64) :
    CrateExternHooks Eff krate (mkCrateAdtCarrierMap krate 16) aliasFuel where
  l1Env fd := mkCrateL1Env krate fd aliasFuel

/-- Combined external + Mode-2 `SymOracleSpec` builder from `CrateExternHooks`. -/
def CrateExternHooks.symOracleSpec {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (fd_caller : FunDecl) (opaqueFuns availFids : List FunDeclId) : SymOracleSpec :=
  hooks.sig.symOracleSpec krate fd_caller aliasFuel opaqueFuns availFids

/-- Combined external + Mode-2 `CalleeSpecTable` builder from `CrateExternHooks`. -/
noncomputable def CrateExternHooks.calleeSpecTable {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (fd_caller : FunDecl) (opaqueFuns : List FunDeclId)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTable Eff krate fd_caller adtMap aliasFuel :=
  mkCrateCalleeSpecTableWithMode2 krate fd_caller adtMap aliasFuel opaqueFuns
    hooks.sig.isNoopDrop (fun fnPtr τ x => hooks.dropItree fnPtr τ x)
    hooks.externCallOracle hooks.mode2CallOracle models

theorem CrateExternHooks.calleeSpecTable_matches {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (fd_caller : FunDecl) (opaqueFuns : List FunDeclId)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTableMatches
      (hooks.symOracleSpec fd_caller opaqueFuns (models.map (·.fid)))
      (hooks.calleeSpecTable fd_caller opaqueFuns models) :=
  mkCrateCalleeSpecTableWithMode2_matches (krate := krate) (fd_caller := fd_caller)
    (adtMap := adtMap) (aliasFuel := aliasFuel) (opaqueFuns := opaqueFuns)
    (isNoopDrop := hooks.sig.isNoopDrop)
    (dropItree := fun fnPtr τ x => hooks.dropItree fnPtr τ x)
    (externCallSig? := hooks.sig.externCallSig? fd_caller)
    (mode2CallSig? := hooks.sig.mode2CallSig? fd_caller)
    (externCallOracle := hooks.externCallOracle)
    (mode2CallOracle := hooks.mode2CallOracle)
    (hextern := fun fnOp => hooks.hextern fnOp)
    (hmode2 := fun fnOp => hooks.hmode2 fnOp)
    models

/-- Construct a `CratePolyFnEntry` directly from a certified `BorrowChecksCharonGen`,
    reusing `bc.initRes.info` cleanly with zero extra `cbv` evaluation of `inferSigSlots?`. -/
noncomputable def mkCratePolyFnEntry_of_bc {Eff : Effect.{0}} {krate : Crate}
    (fid : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[fid]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (fModel : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    {opaqueAdts : List TypeDeclId}
    {callees : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksCharonGen krate fd adtMap aliasFuel fModel opaqueAdts callees l1Env) :
    CratePolyFnEntry Eff krate where
  funId     := fid
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := bc.initRes.info
  hinf      := by
    have aux : ∀ pvs st,
        InitSymDag krate fd aliasFuel bc.initRes.info bc.initRes.mainAbsIds bc.initRes.pipeAbsIds
          bc.initRes.extEntries bc.initRes.extEntriesPipe pvs st →
        inferSigSlots? krate aliasFuel fd = some bc.initRes.info :=
      fun _ _ h' => by cases h' with | mk hsig => exact hsig
    exact aux _ _ bc.hinit
  fModel    := fModel

/-- Construct a `SafePolyFnCert` directly from a function's `BorrowChecksCharonGen`
    and its per-instantiation Wave-3C body proof (`CalleeSpecsSound` + `SymEvalStmtsSoundHyp` +
    `FnInitAndFinalHyp`). -/
noncomputable def mkSafePolyFnCert_of_bc
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MiniRust.Poly.MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (e : CratePolyFnEntry Eff krate)
    (opaqueAdts : List TypeDeclId)
    (callees : CalleeSpecTable Eff krate e.fd e.adtMap e.aliasFuel)
    (bc : BorrowChecksCharonGen krate e.fd e.adtMap e.aliasFuel e.fModel opaqueAdts callees e.l1Env)
    (forInst :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (fnName : FnName) (mfn : Function),
        tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        Σ (sc : CharonStateCtx T GF Eff pc krate e.fd) (ac : AstFunCtx T GF pc SemCtx.empty)
            (extStable : CharonExtPinHook T GF sc → Prop),
          PLift (sc.sglob = sglob ∧ ac.mfn = mfn ∧ ac.krate = krate.erase ∧ ac.fd = e.fd.erase ∧
            sc.ctx = hvalid.ctx ∧ sc.opaqueAdts = opaqueAdts ∧
            HEq sc.sglobSig (e.l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
            sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = MSpecs ∧
            ∀ extHook, extStable extHook →
              SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees extHook) ×
          CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees ×
          FnInitAndFinalHyp hvalid opaqueAdts bc.initRes sc ac TermPost MSpecs fnEnv.opaqueSpec
            e.info e.hinf hadt extStable) :
    SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e where
  opaqueAdts := opaqueAdts
  callees    := callees
  bc         := bc
  forInst    := forInst

/-- Combined whole-crate certification + soundness witness bundle consumed by `mkCrateFnEnv_of_hyps`,
    `mkCrateVerificationBundle_of_hyps`, and `crateFnSpecsCharon_sound_of_hyps` (`M77`/`M78`). -/
structure CharonWholeCrateBodyHyps
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) : Type 2 where
  hNoUb           : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝
  safeFns         : List (CratePolyFnEntry Eff krate) := []
  externFns       : List (CratePolyFnEntry Eff krate) := []
  mode2Fns        : List (CrateMode2FnEntry Eff krate) := []
  dropGlues       : List (CrateDropGlueEntry T GF Eff pc) := []
  shallowBoxDrops : List CrateShallowBoxDropEntry := []
  rawUnsafeSpecs  : List (FnName × LFnSpec GF) := []
  opaqueSpec      : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty
  instValid       : ∀ {fd adtMap aliasFuel l1Env},
    ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env → Prop := fun _ => True
  safeCert :
    let fnEnv : CrateFnEnv T GF Eff pc krate :=
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
    ∀ e ∈ safeFns, SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e
  externCert :
    let fnEnv : CrateFnEnv T GF Eff pc krate :=
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
    ∀ e ∈ externFns,
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = e.adtMap)
          (fnName : FnName) (mfn : Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
          ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          lfn_wp pc TermPost mfn
            (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt opaqueSpec) := by
    dsimp only; intro _ he; exact False.elim (by cases he)
  mode2Cert :
    let fnEnv : CrateFnEnv T GF Eff pc krate :=
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
    ∀ e ∈ mode2Fns, Mode2FnCert pc sglob tbl TermPost MSpecs krate fnEnv e := by
    dsimp only; intro _ he; exact False.elim (by cases he)
  dropGlueCert :
    let fnEnv : CrateFnEnv T GF Eff pc krate :=
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
    ∀ e ∈ dropGlues, CrateDropGlueCert pc sglob tbl TermPost MSpecs krate fnEnv e := by
    dsimp only; intro _ he; exact False.elim (by cases he)
  shallowBoxDropCert :
    let fnEnv : CrateFnEnv T GF Eff pc krate :=
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
    ∀ e ∈ shallowBoxDrops,
      ∀ (mfn : Function) (p_b : MrPlace),
        pc.env.prog.functions.get e.fnName = some mfn →
        sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b) := by
    dsimp only; intro _ he; exact False.elim (by cases he)
  rawUnsafeCert :
    let fnEnv : CrateFnEnv T GF Eff pc krate :=
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
    ∀ fnName spec, (fnName, spec) ∈ rawUnsafeSpecs →
      ∀ mfn, pc.env.prog.functions.get fnName = some mfn →
        sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_wp pc TermPost mfn spec := by
    dsimp only; intro _ _ hp; exact False.elim (by cases hp)

/-- Extract `CrateFnEnv` directly from `CharonWholeCrateBodyHyps`. -/
def mkCrateFnEnv_of_hyps
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MiniRust.Poly.MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {krate : Crate}
    (hyps : CharonWholeCrateBodyHyps pc sglob tbl TermPost MSpecs krate) :
    CrateFnEnv T GF Eff pc krate where
  safeFns         := hyps.safeFns
  externFns       := hyps.externFns
  mode2Fns        := hyps.mode2Fns
  dropGlues       := hyps.dropGlues
  shallowBoxDrops := hyps.shallowBoxDrops
  rawUnsafeSpecs  := hyps.rawUnsafeSpecs
  opaqueSpec      := hyps.opaqueSpec
  instValid       := hyps.instValid

/-- Assemble `CrateVerificationBundle` directly from `CharonWholeCrateBodyHyps`. -/
def mkCrateVerificationBundle_of_hyps
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MiniRust.Poly.MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {krate : Crate}
    (hyps : CharonWholeCrateBodyHyps pc sglob tbl TermPost MSpecs krate) :
    CrateVerificationBundle pc sglob tbl TermPost MSpecs krate (mkCrateFnEnv_of_hyps hyps) where
  hNoUb              := hyps.hNoUb
  safeCert           := hyps.safeCert
  externCert         := hyps.externCert
  mode2Cert          := hyps.mode2Cert
  dropGlueCert       := hyps.dropGlueCert
  shallowBoxDropCert := hyps.shallowBoxDropCert
  rawUnsafeCert      := hyps.rawUnsafeCert

/-- Closed whole-crate soundness theorem (`sglob.inv ⊢ CrateFnSpecsCharon ...`) from
    `CharonWholeCrateBodyHyps`, invoking `crateFnSpecsCharon_sound`. -/
theorem crateFnSpecsCharon_sound_of_hyps
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MiniRust.Poly.MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {krate : Crate}
    (hyps : CharonWholeCrateBodyHyps pc sglob tbl TermPost MSpecs krate) :
    sglob.inv ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs krate (mkCrateFnEnv_of_hyps hyps) :=
  crateFnSpecsCharon_sound pc sglob tbl TermPost MSpecs krate (mkCrateFnEnv_of_hyps hyps)
    (mkCrateVerificationBundle_of_hyps hyps)

/-- Heterogeneously typed per-element certificate list matching `entries : List (CratePolyFnEntry ...)`
    1-to-1, eliminating manual `List.mem_cons` plumbing in `#aeneas_compile_crate` output. -/
inductive SafePolyFnCertList
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) :
    List (CratePolyFnEntry Eff krate) → Type 2 where
  | nil  : SafePolyFnCertList pc sglob tbl TermPost MSpecs krate fnEnv []
  | cons {e : CratePolyFnEntry Eff krate} {es : List (CratePolyFnEntry Eff krate)} :
      SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e →
      SafePolyFnCertList pc sglob tbl TermPost MSpecs krate fnEnv es →
      SafePolyFnCertList pc sglob tbl TermPost MSpecs krate fnEnv (e :: es)

/-- Lookup a `SafePolyFnCert` for any `e ∈ es` from `SafePolyFnCertList`. -/
noncomputable def SafePolyFnCertList.lookup
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MiniRust.Poly.MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate} :
    ∀ {es : List (CratePolyFnEntry Eff krate)},
      SafePolyFnCertList pc sglob tbl TermPost MSpecs krate fnEnv es →
      ∀ e ∈ es, SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e
  | [], .nil, _, hmem => False.elim (by cases hmem)
  | e₀ :: _, .cons c cs, e, hmem =>
    open Classical in
    if heq : e = e₀ then heq ▸ c
    else cs.lookup e ((List.mem_cons.mp hmem).resolve_left heq)

/-- Helper converting a `SafePolyFnCertList` + optional auxiliary certificates cleanly into
    a `CrateVerificationBundle`. -/
noncomputable def mkCrateVerificationBundle_of_certList
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (safeFns : List (CratePolyFnEntry Eff krate))
    (externFns : List (CratePolyFnEntry Eff krate) := [])
    (mode2Fns : List (CrateMode2FnEntry Eff krate) := [])
    (dropGlues : List (CrateDropGlueEntry T GF Eff pc) := [])
    (shallowBoxDrops : List CrateShallowBoxDropEntry := [])
    (rawUnsafeSpecs : List (FnName × LFnSpec GF) := [])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (instValid : ∀ {fd adtMap aliasFuel l1Env},
      ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env → Prop := fun _ => True)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (certs : SafePolyFnCertList pc sglob tbl TermPost MSpecs krate
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
      safeFns)
    (externCert :
      let fnEnv : CrateFnEnv T GF Eff pc krate :=
        { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
      ∀ e ∈ externFns,
        sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
            (_hinst : fnEnv.instValid hvalid)
            (hadt : hvalid.ctx.adtMap = e.adtMap)
            (fnName : FnName) (mfn : Function)
            (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
            ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
              pc.env.prog.functions.get fnName = some mfn⌝ -∗
            lfn_wp pc TermPost mfn
              (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt opaqueSpec) := by
        dsimp only; intro _ he; exact False.elim (by cases he))
    (mode2Cert :
      let fnEnv : CrateFnEnv T GF Eff pc krate :=
        { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
      ∀ e ∈ mode2Fns, Mode2FnCert pc sglob tbl TermPost MSpecs krate fnEnv e := by
        dsimp only; intro _ he; exact False.elim (by cases he))
    (dropGlueCert :
      let fnEnv : CrateFnEnv T GF Eff pc krate :=
        { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
      ∀ e ∈ dropGlues, CrateDropGlueCert pc sglob tbl TermPost MSpecs krate fnEnv e := by
        dsimp only; intro _ he; exact False.elim (by cases he))
    (shallowBoxDropCert :
      let fnEnv : CrateFnEnv T GF Eff pc krate :=
        { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
      ∀ e ∈ shallowBoxDrops,
        ∀ (mfn : Function) (p_b : MrPlace),
          pc.env.prog.functions.get e.fnName = some mfn →
          sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
            lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b) := by
        dsimp only; intro _ he; exact False.elim (by cases he))
    (rawUnsafeCert :
      let fnEnv : CrateFnEnv T GF Eff pc krate :=
        { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid }
      ∀ fnName spec, (fnName, spec) ∈ rawUnsafeSpecs →
        ∀ mfn, pc.env.prog.functions.get fnName = some mfn →
          sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
            lfn_wp pc TermPost mfn spec := by
        dsimp only; intro _ _ hp; exact False.elim (by cases hp)) :
    CrateVerificationBundle pc sglob tbl TermPost MSpecs krate
      { safeFns, externFns, mode2Fns, dropGlues, shallowBoxDrops, rawUnsafeSpecs, opaqueSpec, instValid } where
  hNoUb              := hNoUb
  safeCert           := certs.lookup
  externCert         := externCert
  mode2Cert          := mode2Cert
  dropGlueCert       := dropGlueCert
  shallowBoxDropCert := shallowBoxDropCert
  rawUnsafeCert      := rawUnsafeCert

/-- Top-level `PolyFnITreeModel` wrapper for `hooks : CrateExternHooks` so downstream
    `BorrowChecksCharonGen` and `CratePolyFnEntry` unify `fModel` by head constant in `O(1)`
    without unfolding `canonicalPolyFnITreeModel`. -/
noncomputable def mkHookedFnModel {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId) (opaqueFuns : List FunDeclId)
    (fd : FunDecl)
    (priorModels : List (CrateCalleeModel Eff krate adtMap aliasFuel))
    (cert : SymBodyCert) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  canonicalPolyFnITreeModel krate fd adtMap aliasFuel opaqueAdts
    (hooks.calleeSpecTable fd opaqueFuns priorModels) (hooks.l1Env fd)
    (hooks.symOracleSpec fd opaqueFuns (priorModels.map (·.fid))) cert

/-- Top-level `BorrowChecksCharonGen` builder for `mkHookedFnModel`. -/
noncomputable def mkHookedFnBorrowChecks {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId) (opaqueFuns : List FunDeclId)
    (fd : FunDecl)
    (priorModels : List (CrateCalleeModel Eff krate adtMap aliasFuel))
    (cert : SymBodyCert)
    (hchk : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec fd opaqueFuns (priorModels.map (·.fid))) cert = true)
    (hcomp : tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec fd opaqueFuns (priorModels.map (·.fid))) cert = true) :
    BorrowChecksCharonGen krate fd adtMap aliasFuel
      (mkHookedFnModel hooks opaqueAdts opaqueFuns fd priorModels cert)
      opaqueAdts (hooks.calleeSpecTable fd opaqueFuns priorModels) (hooks.l1Env fd) :=
  mkCanonicalBorrowChecksCharonGen
    (hooks.calleeSpecTable_matches fd opaqueFuns priorModels) hchk hcomp (hooks.hsglob fd)

/-- Transport wrapper around `mkHookedFnBorrowChecks` rewriting `hooks.sig = sigHooks` and
    `priorModels.map (·.fid) = priorFids` over abstract variables in `O(1)` without unfolding `cert`. -/
noncomputable def mkHookedFnBorrowChecks_of_sig {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (sigHooks : CrateOracleSigHooks)
    (hsig : hooks.sig = sigHooks)
    (opaqueAdts : List TypeDeclId) (opaqueFuns : List FunDeclId)
    (fd : FunDecl)
    (priorModels : List (CrateCalleeModel Eff krate adtMap aliasFuel))
    (priorFids : List FunDeclId)
    (hprior : priorModels.map (·.fid) = priorFids)
    (cert : SymBodyCert)
    (hchk : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel
      (sigHooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) cert = true)
    (hcomp : tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel
      (sigHooks.symOracleSpec krate fd aliasFuel opaqueFuns priorFids) cert = true) :
    BorrowChecksCharonGen krate fd adtMap aliasFuel
      (mkHookedFnModel hooks opaqueAdts opaqueFuns fd priorModels cert)
      opaqueAdts (hooks.calleeSpecTable fd opaqueFuns priorModels) (hooks.l1Env fd) := by
  cases hsig
  cases hprior
  exact mkHookedFnBorrowChecks hooks opaqueAdts opaqueFuns fd priorModels cert hchk hcomp

/-- Concrete certified entry builder for a single function `fid` under arbitrary `hooks : CrateExternHooks`,
    returning `(CrateCalleeModel, CratePolyFnEntry, CalleeSpecTable, BorrowChecksCharonGen)` in
    topological order without modifying `CompileCrateCore.lean` (`Seam 1` + `M81` Mode-2 callers). -/
noncomputable def mkHookedFnCertPackage {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId) (opaqueFuns : List FunDeclId)
    (fid : FunDeclId) (fd : FunDecl)
    (hfind : krate.funDecls[fid]? = some (some fd))
    (hfd : cccLookupFunDecl? krate fid = some fd)
    (priorModels : List (CrateCalleeModel Eff krate adtMap aliasFuel))
    (cert : SymBodyCert)
    (hchk : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec fd opaqueFuns (priorModels.map (·.fid))) cert = true)
    (hcomp : tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel
      (hooks.symOracleSpec fd opaqueFuns (priorModels.map (·.fid))) cert = true) :
    Σ (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
      (fModel : PolyFnITreeModel Eff krate fd adtMap aliasFuel),
      CrateCalleeModel Eff krate adtMap aliasFuel ×
      CratePolyFnEntry Eff krate ×
      BorrowChecksCharonGen krate fd adtMap aliasFuel fModel opaqueAdts callees (hooks.l1Env fd) :=
  let bc := mkHookedFnBorrowChecks hooks opaqueAdts opaqueFuns fd priorModels cert hchk hcomp
  ⟨hooks.calleeSpecTable fd opaqueFuns priorModels,
   mkHookedFnModel hooks opaqueAdts opaqueFuns fd priorModels cert,
   ⟨fid, fd, hfd, mkHookedFnModel hooks opaqueAdts opaqueFuns fd priorModels cert⟩,
   mkCratePolyFnEntry_of_bc (Eff := Eff) (krate := krate) fid fd hfind adtMap aliasFuel
     (hooks.l1Env fd) (mkHookedFnModel hooks opaqueAdts opaqueFuns fd priorModels cert)
     (opaqueAdts := opaqueAdts)
     (callees := hooks.calleeSpecTable fd opaqueFuns priorModels)
     bc,
   bc⟩

end CrateBundleAssembly

/-! ## Section 2: `#aeneas_compile_crate` & `#aeneas_compile_crate_with` Command Elaborators -/

section CompileCrateElab

open Lean Meta Elab Command

private def cmdSanitizeFnIdentStr (fallback : String) (s : String) : String :=
  let cleaned := String.ofList (s.toList.map fun c =>
    if Bool.or c.isAlphanum (c == '_') then c else '_')
  let base := if cleaned.isEmpty then fallback else cleaned
  let base := if base.front.isDigit then "_" ++ base else base
  let reserved := ["where", "with", "let", "in", "match", "if", "then", "else", "fun",
    "def", "theorem", "structure", "inductive", "class", "instance", "type", "Type",
    "Prop", "Sort", "end", "namespace", "section", "open", "import", "private", "do",
    "return", "for", "while", "break", "continue", "by", "have", "show", "from", "at"]
  if reserved.contains base then base ++ "_" else base

private def cmdBuildFnNames (krate : Crate) (order : List FunDeclId) : List (FunDeclId × String) := Id.run do
  let mut used : List String := []
  let mut out : List (FunDeclId × String) := []
  for fid in order do
    let raw := match cccLookupFunDecl? krate fid with
      | some fd => fd.itemMeta.shortName
      | none => s!"fn_{fid}"
    let base := cmdSanitizeFnIdentStr s!"fn_{fid}" raw
    let nm := if used.contains base then s!"{base}_{fid}" else base
    used := nm :: used
    out := out ++ [(fid, nm)]
  return out

private def cmdNatTerm (n : Nat) : Term := Syntax.mkNumLit (toString n)

private def cmdNatListTerm (xs : List Nat) : MacroM Term := do
  let lits := xs.toArray.map fun n => (Syntax.mkNumLit (toString n) : Term)
  ``([$[$lits],*])

/-- Emit `#aeneas_certify_crate` first and then elaborate all Wave-3C `FnSoundTop` / `M77`
    crate definitions (`<fn>_hfind`, `<fn>_entry`, `<fn>_safeCert`, `crateSafeFns`, `crateFnEnv`,
    `crateVerificationBundle`, `crate_specs_sound`) inside `namespace <ns>`. -/
private def emitCompileCrateWave3C (krate : Crate)
    (crateSource : Sum Ident (TSyntax `str))
    (ns : Ident) (opaqueAdts : List TypeDeclId) (safeFunIds? : Option (List FunDeclId)) :
    CommandElabM Unit := do
  -- 1. Delegate Layer-0/1 type + ITree model + BorrowChecksCharonGen emission to `#aeneas_certify_crate`.
  let opqLits : Array (TSyntax `num) := (opaqueAdts.map fun n => Syntax.mkNumLit (toString n)).toArray
  match crateSource, safeFunIds? with
  | .inl cid, none =>
    elabCommand (← `(command| #aeneas_certify_crate $cid:ident as $ns:ident opaque [$[$opqLits],*]))
  | .inl cid, some ids =>
    let safeLits : Array (TSyntax `num) := (ids.map fun n => Syntax.mkNumLit (toString n)).toArray
    elabCommand (← `(command| #aeneas_certify_crate $cid:ident as $ns:ident opaque [$[$opqLits],*] safe [$[$safeLits],*]))
  | .inr pathStx, none =>
    elabCommand (← `(command| #aeneas_certify_crate $pathStx:str as $ns:ident opaque [$[$opqLits],*]))
  | .inr pathStx, some ids =>
    let safeLits : Array (TSyntax `num) := (ids.map fun n => Syntax.mkNumLit (toString n)).toArray
    elabCommand (← `(command| #aeneas_certify_crate $pathStx:str as $ns:ident opaque [$[$opqLits],*] safe [$[$safeLits],*]))

  let rawCrateTerm? : Option Term ← match crateSource with
    | .inl _ => pure none
    | .inr _ => some <$> (liftTermElabM <|
      withOptions (fun o => o.setBool `pp.fullNames true) <|
        Lean.PrettyPrinter.delab (toExpr krate))
  let crateValId := mkIdent `crateVal
  let crateTerm : Term := match crateSource with
    | .inl cid => cid
    | .inr _ => crateValId
  let safeFunIds := match safeFunIds? with
    | some ids => ids
    | none => defaultSafeFunIds krate []
  let order := topoSortSafeFuns krate safeFunIds
  let fnNames := cmdBuildFnNames krate order
  let opaqueAdtsTerm ← liftMacroM (cmdNatListTerm opaqueAdts)

  let tId := mkIdent `T
  let gfId := mkIdent `GF
  let hlcId := mkIdent `hlc
  let effId := mkIdent `Eff
  let pcId := mkIdent `pc
  let sglobId := mkIdent `sglob
  let tblId := mkIdent `tbl
  let termPostId := mkIdent `TermPost
  let mspecsId := mkIdent `MSpecs
  let fnEnvParamId := mkIdent `fnEnv
  let forInstId := mkIdent `forInst
  let externFnsId := mkIdent `externFns
  let mode2FnsId := mkIdent `mode2Fns
  let dropGluesId := mkIdent `dropGlues
  let shallowBoxDropsId := mkIdent `shallowBoxDrops
  let rawUnsafeSpecsId := mkIdent `rawUnsafeSpecs
  let opaqueSpecId := mkIdent `opaqueSpec
  let instValidId := mkIdent `instValid
  let hNoUbId := mkIdent `hNoUb
  let externCertId := mkIdent `externCert
  let mode2CertId := mkIdent `mode2Cert
  let dropGlueCertId := mkIdent `dropGlueCert
  let shallowBoxDropCertId := mkIdent `shallowBoxDropCert
  let rawUnsafeCertId := mkIdent `rawUnsafeCert
  let vbParamId := mkIdent `vb
  let adtMapId := mkIdent `crateAdtMap
  let l1EnvId := mkIdent `crateL1Env
  let safeFnsId := mkIdent `crateSafeFns
  let fnEnvId := mkIdent `crateFnEnv
  let vbId := mkIdent `crateVerificationBundle
  let safeVbId := mkIdent `crateSafeVerificationBundle
  let specsSoundId := mkIdent `crate_specs_sound

  let mut cmds : Array (TSyntax `command) := #[]
  if let some rawCrate := rawCrateTerm? then
    cmds := cmds.push (← liftMacroM `(command|
      def $crateValId:ident : MiniRust.LLBC.Reg.Crate := $rawCrate))
  let mut entryTerms : Array Term := #[]
  let mut safeCertParams : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut safeCertParamsSafe : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut certPairTerms : Array Term := #[]

  for (fid, fnName) in fnNames do
    let fidLit := cmdNatTerm fid
    let declId := mkIdent (Name.mkSimple (fnName ++ "_decl"))
    let hfindId := mkIdent (Name.mkSimple (fnName ++ "_hfind"))
    let specsId := mkIdent (Name.mkSimple (fnName ++ "_calleeSpecs"))
    let modelId := mkIdent (Name.mkSimple (fnName ++ "_model"))
    let bcId := mkIdent (Name.mkSimple (fnName ++ "_borrowChecks"))
    let entryId := mkIdent (Name.mkSimple (fnName ++ "_entry"))
    let certBuilderId := mkIdent (Name.mkSimple (fnName ++ "_safeCert"))
    let hinstArgId := mkIdent (Name.mkSimple ("hinst_" ++ fnName))

    cmds := cmds.push (← liftMacroM `(command|
      theorem $hfindId:ident :
          ($crateTerm : MiniRust.LLBC.Reg.Crate).funDecls[$fidLit]? = some (some $declId) := by
        cbv))
    cmds := cmds.push (← liftMacroM `(command|
      noncomputable def $entryId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
          Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm :=
        Aeneas.Elab.mkCratePolyFnEntry_of_bc $fidLit $declId $hfindId $adtMapId 64
          ($l1EnvId $declId) (@$modelId $effId) ($bcId $effId)))
    cmds := cmds.push (← liftMacroM `(command|
      noncomputable def $certBuilderId:ident
          {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
          [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
          [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
          {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
          {$sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId}
          {$tblId:ident : MiniRust.Poly.MonoTables} {$termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId}
          {$mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId}
          {$fnEnvParamId:ident : Aeneas.IrisWP.CrateFnEnv $tId $gfId $effId $pcId $crateTerm}
          ($forInstId:ident :
            ∀ (hvalid : Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm $declId $adtMapId 64 ($l1EnvId $declId))
              (_hinst : ($fnEnvParamId).instValid hvalid)
              (hadt : hvalid.ctx.adtMap = $adtMapId)
              (fnName : MiniRust.FnName) (mfn : MiniRust.Function),
              ($tblId).fnOfKey { funId := $fidLit, env := hvalid.hκ.monoEnv } = some fnName →
              ($pcId).env.prog.functions.get fnName = some mfn →
              Σ (sc : Aeneas.IrisWP.CharonStateCtx $tId $gfId $effId $pcId $crateTerm $declId)
                (ac : LLBC.AstFunCtx $tId $gfId $pcId LLBC.SemCtx.empty)
                (extStable : Aeneas.IrisWP.CharonExtPinHook $tId $gfId sc → Prop),
                PLift (sc.sglob = $sglobId ∧ ac.mfn = mfn ∧ ac.krate = ($crateTerm).erase ∧ ac.fd = ($declId).erase ∧
                  sc.ctx = hvalid.ctx ∧ sc.opaqueAdts = $opaqueAdtsTerm ∧
                  HEq sc.sglobSig (($l1EnvId $declId).sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
                  sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = $mspecsId ∧
                  ∀ extHook, extStable extHook →
                    Aeneas.IrisWP.SymEvalStmtsSoundHyp sc ac $termPostId $tblId $mspecsId $fnEnvParamId hvalid ($specsId $effId) extHook) ×
                Aeneas.IrisWP.CalleeSpecsSound $pcId $tblId $termPostId $mspecsId hvalid $fnEnvParamId ($specsId $effId) ×
                Aeneas.IrisWP.FnInitAndFinalHyp hvalid $opaqueAdtsTerm ($bcId $effId).initRes sc ac $termPostId $mspecsId
                  ($fnEnvParamId).opaqueSpec ($entryId $effId).info ($entryId $effId).hinf hadt extStable) :
          Aeneas.IrisWP.SafePolyFnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm $fnEnvParamId ($entryId $effId) :=
        Aeneas.Elab.mkSafePolyFnCert_of_bc ($entryId $effId) $opaqueAdtsTerm ($specsId $effId) ($bcId $effId) $forInstId))

    entryTerms := entryTerms.push (← liftMacroM ``(@$entryId $effId))
    let binder ← liftMacroM `(bracketedBinder|
      ($hinstArgId:ident :
        Aeneas.IrisWP.SafePolyFnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          { safeFns := $safeFnsId $effId, externFns := $externFnsId, mode2Fns := $mode2FnsId,
            dropGlues := $dropGluesId, shallowBoxDrops := $shallowBoxDropsId,
            rawUnsafeSpecs := $rawUnsafeSpecsId, opaqueSpec := $opaqueSpecId, instValid := $instValidId }
          ($entryId $effId)))
    let binderSafe ← liftMacroM `(bracketedBinder|
      ($hinstArgId:ident :
        Aeneas.IrisWP.SafePolyFnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $effId $pcId)
          ($entryId $effId)))
    safeCertParams := safeCertParams.push binder
    safeCertParamsSafe := safeCertParamsSafe.push binderSafe
    certPairTerms := certPairTerms.push hinstArgId

  let safeListTerm ← liftMacroM ``([$[$entryTerms],*])
  cmds := cmds.push (← liftMacroM `(command|
    noncomputable def $safeFnsId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
        List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) :=
      $safeListTerm))

  cmds := cmds.push (← liftMacroM `(command|
    noncomputable def $fnEnvId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [LLBC.LLBCBaseGS $gfId]
        ($effId:ident : _root_.ITree.Effect.{0}) ($pcId:ident : LLBC.ProgCtx $tId)
        ($externFnsId:ident : List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) := [])
        ($mode2FnsId:ident : List (Aeneas.IrisWP.CrateMode2FnEntry $effId $crateTerm) := [])
        ($dropGluesId:ident : List (Aeneas.IrisWP.CrateDropGlueEntry $tId $gfId $effId $pcId) := [])
        ($shallowBoxDropsId:ident : List Aeneas.IrisWP.CrateShallowBoxDropEntry := [])
        ($rawUnsafeSpecsId:ident : List (MiniRust.FnName × LLBC.LFnSpec $gfId) := [])
        ($opaqueSpecId:ident : Aeneas.IrisWP.OpaqueBorrowAdtSpec $tId $gfId $effId $pcId :=
          Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty)
        ($instValidId:ident : ∀ {fd adtMap aliasFuel l1Env},
          Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm fd adtMap aliasFuel l1Env → Prop := fun _ => True) :
        Aeneas.IrisWP.CrateFnEnv $tId $gfId $effId $pcId $crateTerm where
      safeFns         := $safeFnsId $effId
      externFns       := $externFnsId
      mode2Fns        := $mode2FnsId
      dropGlues       := $dropGluesId
      shallowBoxDrops := $shallowBoxDropsId
      rawUnsafeSpecs  := $rawUnsafeSpecsId
      opaqueSpec      := $opaqueSpecId
      instValid       := $instValidId))

  let mut certListTerm : Term ← liftMacroM `(Aeneas.Elab.SafePolyFnCertList.nil)
  for cTerm in certPairTerms.reverse do
    certListTerm ← liftMacroM `(Aeneas.Elab.SafePolyFnCertList.cons $cTerm $certListTerm)

  cmds := cmds.push (← liftMacroM `(command|
    noncomputable def $vbId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        ($sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId)
        ($tblId:ident : MiniRust.Poly.MonoTables)
        ($termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId)
        ($mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId)
        ($externFnsId:ident : List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) := [])
        ($mode2FnsId:ident : List (Aeneas.IrisWP.CrateMode2FnEntry $effId $crateTerm) := [])
        ($dropGluesId:ident : List (Aeneas.IrisWP.CrateDropGlueEntry $tId $gfId $effId $pcId) := [])
        ($shallowBoxDropsId:ident : List Aeneas.IrisWP.CrateShallowBoxDropEntry := [])
        ($rawUnsafeSpecsId:ident : List (MiniRust.FnName × LLBC.LFnSpec $gfId) := [])
        ($opaqueSpecId:ident : Aeneas.IrisWP.OpaqueBorrowAdtSpec $tId $gfId $effId $pcId :=
          Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty)
        ($instValidId:ident : ∀ {fd adtMap aliasFuel l1Env},
          Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm fd adtMap aliasFuel l1Env → Prop := fun _ => True)
        ($hNoUbId:ident : ∀ msg, ($termPostId (.Ub msg)) ⊢@{Iris.IProp $gfId} ⌜False⌝)
        $[$safeCertParams]*
        ($externCertId:ident :
          let fnEnv := $fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $externFnsId,
            ($sglobId).inv ∗ □ ▷ Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm fnEnv ⊢@{Iris.IProp $gfId}
              ∀ (hvalid : Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm e.fd e.adtMap e.aliasFuel e.l1Env)
                (_hinst : fnEnv.instValid hvalid)
                (hadt : hvalid.ctx.adtMap = e.adtMap)
                (fnName : MiniRust.FnName) (mfn : MiniRust.Function)
                (binds : Aeneas.IrisWP.AeneasCallBinds $tId $gfId $effId $pcId hvalid.ctx e.info),
                ⌜($tblId).fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
                  ($pcId).env.prog.functions.get fnName = some mfn⌝ -∗
                LLBC.lfn_wp $pcId $termPostId mfn
                  (Aeneas.IrisWP.aeneasPolyFnSpec $mspecsId $termPostId hvalid e.info e.hinf e.fModel binds hadt $opaqueSpecId) := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($mode2CertId:ident :
          let fnEnv := $fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $mode2FnsId, Aeneas.IrisWP.Mode2FnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm fnEnv e := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($dropGlueCertId:ident :
          let fnEnv := $fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $dropGluesId, Aeneas.IrisWP.CrateDropGlueCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm fnEnv e := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($shallowBoxDropCertId:ident :
          let fnEnv := $fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $shallowBoxDropsId,
            ∀ (mfn : MiniRust.Function) (p_b : LLBC.MrPlace),
              ($pcId).env.prog.functions.get e.fnName = some mfn →
              ($sglobId).inv ∗ □ ▷ Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm fnEnv ⊢@{Iris.IProp $gfId}
                LLBC.lfn_spec $pcId $termPostId mfn
                  (Aeneas.Stdlib.shallowBoxDropCoreSpec $pcId e.boxPointee e.boxTy e.innerTy p_b) := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($rawUnsafeCertId:ident :
          let fnEnv := $fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ fnName spec, (fnName, spec) ∈ $rawUnsafeSpecsId →
            ∀ mfn, ($pcId).env.prog.functions.get fnName = some mfn →
              ($sglobId).inv ∗ □ ▷ Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm fnEnv ⊢@{Iris.IProp $gfId}
                LLBC.lfn_wp $pcId $termPostId mfn spec := by
          dsimp only; intro _ _ hp; exact False.elim (by cases hp)) :
        Aeneas.IrisWP.CrateVerificationBundle $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId) :=
      Aeneas.Elab.mkCrateVerificationBundle_of_certList $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
        ($safeFnsId $effId) $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
        $hNoUbId $certListTerm $externCertId $mode2CertId $dropGlueCertId $shallowBoxDropCertId $rawUnsafeCertId))

  cmds := cmds.push (← liftMacroM `(command|
    noncomputable def $safeVbId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        ($sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId)
        ($tblId:ident : MiniRust.Poly.MonoTables)
        ($termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId)
        ($mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId)
        ($hNoUbId:ident : ∀ msg, ($termPostId (.Ub msg)) ⊢@{Iris.IProp $gfId} ⌜False⌝)
        $[$safeCertParamsSafe]* :
        Aeneas.IrisWP.CrateVerificationBundle $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $effId $pcId) :=
      Aeneas.Elab.mkCrateVerificationBundle_of_certList $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
        ($safeFnsId $effId) [] [] [] [] [] Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty (fun _ => True)
        $hNoUbId $certListTerm))

  cmds := cmds.push (← liftMacroM `(command|
    theorem $specsSoundId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        ($sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId)
        ($tblId:ident : MiniRust.Poly.MonoTables)
        ($termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId)
        ($mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId)
        ($externFnsId:ident : List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) := [])
        ($mode2FnsId:ident : List (Aeneas.IrisWP.CrateMode2FnEntry $effId $crateTerm) := [])
        ($dropGluesId:ident : List (Aeneas.IrisWP.CrateDropGlueEntry $tId $gfId $effId $pcId) := [])
        ($shallowBoxDropsId:ident : List Aeneas.IrisWP.CrateShallowBoxDropEntry := [])
        ($rawUnsafeSpecsId:ident : List (MiniRust.FnName × LLBC.LFnSpec $gfId) := [])
        ($opaqueSpecId:ident : Aeneas.IrisWP.OpaqueBorrowAdtSpec $tId $gfId $effId $pcId :=
          Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty)
        ($instValidId:ident : ∀ {fd adtMap aliasFuel l1Env},
          Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm fd adtMap aliasFuel l1Env → Prop := fun _ => True)
        ($vbParamId:ident : Aeneas.IrisWP.CrateVerificationBundle $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId)) :
        ($sglobId).inv ⊢@{Iris.IProp $gfId}
          Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm
            ($fnEnvId $effId $pcId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId) :=
      Aeneas.IrisWP.crateFnSpecsCharon_sound $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm _ $vbParamId))

  elabCommand (← `(command| namespace $ns:ident))
  for c in cmds do
    elabCommand c
  elabCommand (← `(command| end $ns:ident))

private def mkHookedFnCertCmds
    (crateTerm sigHooksTerm opaqueAdtsTerm opaqueFunsTerm priorFidsTerm fidLit : Term)
    (declId declEqId hfindId certOptId certSomeId certId chkId compId : Ident) :
    MacroM (Array (TSyntax `command)) := do
  let c1 ← `(command|
    def $declId:ident : MiniRust.LLBC.Reg.FunDecl :=
      Aeneas.Elab.cccGetFunDecl $crateTerm $fidLit)
  let c2 ← `(command|
    theorem $declEqId:ident :
        Aeneas.Elab.cccLookupFunDecl? $crateTerm $fidLit = some $declId := by
      cbv)
  let c3 ← `(command|
    theorem $hfindId:ident :
        ($crateTerm : MiniRust.LLBC.Reg.Crate).funDecls[$fidLit]? = some (some $declId) := by
      cbv)
  let c4 ← `(command|
    def $certOptId:ident : Option Aeneas.Sym.Checker.SymBodyCert :=
      Aeneas.Elab.synthAndPrepBodyCertWithHooks? $crateTerm $declId $opaqueAdtsTerm 64
        ($sigHooksTerm : Aeneas.Elab.CrateOracleSigHooks) $opaqueFunsTerm $priorFidsTerm)
  let c5 ← `(command|
    theorem $certSomeId:ident : ($certOptId).isSome = true := by
      cbv)
  let c6 ← `(command|
    def $certId:ident : Aeneas.Sym.Checker.SymBodyCert :=
      ($certOptId).get $certSomeId)
  let c7 ← `(command|
    theorem $chkId:ident :
        Aeneas.Sym.Checker.checkBorrowChecksCharon? $crateTerm $declId $opaqueAdtsTerm 64
          (($sigHooksTerm : Aeneas.Elab.CrateOracleSigHooks).symOracleSpec
            $crateTerm $declId 64 $opaqueFunsTerm $priorFidsTerm) $certId = true :=
      (Aeneas.Elab.synthAndPrepBodyCertWithHooks?_get_props $certSomeId).1)
  let c8 ← `(command|
    theorem $compId:ident :
        Aeneas.Elab.tebCheckCharonExtractCompat? $crateTerm $declId $opaqueAdtsTerm 64
          (($sigHooksTerm : Aeneas.Elab.CrateOracleSigHooks).symOracleSpec
            $crateTerm $declId 64 $opaqueFunsTerm $priorFidsTerm) $certId = true :=
      (Aeneas.Elab.synthAndPrepBodyCertWithHooks?_get_props $certSomeId).2)
  return #[c1, c2, c3, c4, c5, c6, c7, c8]

private def mkHookedFnPkgCmds
    (crateTerm sigHooksTerm opaqueAdtsTerm opaqueFunsTerm priorFidsTerm priorModelsTerm fidLit : Term)
    (declId declEqId hfindId certId chkId compId specsId modelId calModelId entryId bcId : Ident) :
    MacroM (Array (TSyntax `command)) := do
  let effId := mkIdent `Eff
  let hooksId := mkIdent `hooks
  let hsigId := mkIdent `hsig
  let adtMapId := mkIdent `crateAdtMap
  let c1 ← `(command|
    noncomputable def $specsId:ident
        {$effId:ident : _root_.ITree.Effect.{0}}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm) :
        Aeneas.Sym.CalleeSpecTable $effId $crateTerm $declId $adtMapId 64 :=
      let _ := $hsigId
      ($hooksId).calleeSpecTable $declId $opaqueFunsTerm
        ($priorModelsTerm : List (Aeneas.Elab.CrateCalleeModel $effId $crateTerm $adtMapId 64)))
  let c2 ← `(command|
    noncomputable def $modelId:ident
        {$effId:ident : _root_.ITree.Effect.{0}}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm) :
        Aeneas.Sym.PolyFnITreeModel $effId $crateTerm $declId $adtMapId 64 :=
      let _ := $hsigId
      Aeneas.Elab.mkHookedFnModel $hooksId $opaqueAdtsTerm $opaqueFunsTerm $declId
        ($priorModelsTerm : List (Aeneas.Elab.CrateCalleeModel $effId $crateTerm $adtMapId 64))
        $certId)
  let c3 ← `(command|
    noncomputable def $calModelId:ident
        {$effId:ident : _root_.ITree.Effect.{0}}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm) :
        Aeneas.Elab.CrateCalleeModel $effId $crateTerm $adtMapId 64 :=
      ⟨$fidLit, $declId, $declEqId, @$modelId $effId $hooksId $hsigId⟩)
  let c4 ← `(command|
    noncomputable def $bcId:ident
        {$effId:ident : _root_.ITree.Effect.{0}}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm) :
        Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
          (@$modelId $effId $hooksId $hsigId) $opaqueAdtsTerm
          (@$specsId $effId $hooksId $hsigId) (($hooksId).l1Env $declId) :=
      Aeneas.Elab.mkHookedFnBorrowChecks_of_sig $hooksId ($sigHooksTerm : Aeneas.Elab.CrateOracleSigHooks)
        $hsigId $opaqueAdtsTerm $opaqueFunsTerm $declId
        ($priorModelsTerm : List (Aeneas.Elab.CrateCalleeModel $effId $crateTerm $adtMapId 64))
        $priorFidsTerm rfl $certId $chkId $compId)
  let c5 ← `(command|
    noncomputable def $entryId:ident
        {$effId:ident : _root_.ITree.Effect.{0}}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm) :
        Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm :=
      Aeneas.Elab.mkCratePolyFnEntry_of_bc (Eff := $effId) (krate := $crateTerm)
        $fidLit $declId $hfindId $adtMapId 64 (($hooksId).l1Env $declId)
        (@$modelId $effId $hooksId $hsigId)
        (opaqueAdts := $opaqueAdtsTerm)
        (callees := @$specsId $effId $hooksId $hsigId)
        (@$bcId $effId $hooksId $hsigId))
  return #[c1, c2, c3, c4, c5]

private def mkHookedFnSafeCertCmd
    (crateTerm sigHooksTerm opaqueAdtsTerm fidLit : Term)
    (declId specsId entryId bcId certBuilderId : Ident) :
    MacroM (TSyntax `command) := do
  let tId := mkIdent `T
  let gfId := mkIdent `GF
  let hlcId := mkIdent `hlc
  let effId := mkIdent `Eff
  let pcId := mkIdent `pc
  let sglobId := mkIdent `sglob
  let tblId := mkIdent `tbl
  let termPostId := mkIdent `TermPost
  let mspecsId := mkIdent `MSpecs
  let fnEnvParamId := mkIdent `fnEnv
  let hooksId := mkIdent `hooks
  let hsigId := mkIdent `hsig
  let forInstId := mkIdent `forInst
  let adtMapId := mkIdent `crateAdtMap
  `(command|
    noncomputable def $certBuilderId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        {$sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId}
        {$tblId:ident : MiniRust.Poly.MonoTables} {$termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId}
        {$mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId}
        {$fnEnvParamId:ident : Aeneas.IrisWP.CrateFnEnv $tId $gfId $effId $pcId $crateTerm}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm)
        ($forInstId:ident :
          ∀ (hvalid : Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm $declId $adtMapId 64 (($hooksId).l1Env $declId))
            (_hinst : ($fnEnvParamId).instValid hvalid)
            (hadt : hvalid.ctx.adtMap = $adtMapId)
            (fnName : MiniRust.FnName) (mfn : MiniRust.Function),
            ($tblId).fnOfKey { funId := $fidLit, env := hvalid.hκ.monoEnv } = some fnName →
            ($pcId).env.prog.functions.get fnName = some mfn →
            Σ (sc : Aeneas.IrisWP.CharonStateCtx $tId $gfId $effId $pcId $crateTerm $declId)
              (ac : LLBC.AstFunCtx $tId $gfId $pcId LLBC.SemCtx.empty)
              (extStable : Aeneas.IrisWP.CharonExtPinHook $tId $gfId sc → Prop),
              PLift (sc.sglob = $sglobId ∧ ac.mfn = mfn ∧ ac.krate = ($crateTerm).erase ∧ ac.fd = ($declId).erase ∧
                sc.ctx = hvalid.ctx ∧ sc.opaqueAdts = $opaqueAdtsTerm ∧
                HEq sc.sglobSig ((($hooksId).l1Env $declId).sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
                sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = $mspecsId ∧
                ∀ extHook, extStable extHook →
                  Aeneas.IrisWP.SymEvalStmtsSoundHyp sc ac $termPostId $tblId $mspecsId $fnEnvParamId hvalid (@$specsId $effId $hooksId $hsigId) extHook) ×
              Aeneas.IrisWP.CalleeSpecsSound $pcId $tblId $termPostId $mspecsId hvalid $fnEnvParamId (@$specsId $effId $hooksId $hsigId) ×
              Aeneas.IrisWP.FnInitAndFinalHyp hvalid $opaqueAdtsTerm (@$bcId $effId $hooksId $hsigId).initRes sc ac $termPostId $mspecsId
                ($fnEnvParamId).opaqueSpec (@$entryId $effId $hooksId $hsigId).info (@$entryId $effId $hooksId $hsigId).hinf hadt extStable) :
        Aeneas.IrisWP.SafePolyFnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm $fnEnvParamId (@$entryId $effId $hooksId $hsigId) :=
      Aeneas.Elab.mkSafePolyFnCert_of_bc (@$entryId $effId $hooksId $hsigId) $opaqueAdtsTerm
        (@$specsId $effId $hooksId $hsigId) (@$bcId $effId $hooksId $hsigId) $forInstId)

private def mkHookedCrateEnvAndVbCmds
    (crateTerm sigHooksTerm safeListTerm certListTerm : Term)
    (safeCertParams : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) :
    MacroM (Array (TSyntax `command)) := do
  let tId := mkIdent `T
  let gfId := mkIdent `GF
  let hlcId := mkIdent `hlc
  let effId := mkIdent `Eff
  let pcId := mkIdent `pc
  let sglobId := mkIdent `sglob
  let tblId := mkIdent `tbl
  let termPostId := mkIdent `TermPost
  let mspecsId := mkIdent `MSpecs
  let hooksId := mkIdent `hooks
  let hsigId := mkIdent `hsig
  let externFnsId := mkIdent `externFns
  let mode2FnsId := mkIdent `mode2Fns
  let dropGluesId := mkIdent `dropGlues
  let shallowBoxDropsId := mkIdent `shallowBoxDrops
  let rawUnsafeSpecsId := mkIdent `rawUnsafeSpecs
  let opaqueSpecId := mkIdent `opaqueSpec
  let instValidId := mkIdent `instValid
  let hNoUbId := mkIdent `hNoUb
  let externCertId := mkIdent `externCert
  let mode2CertId := mkIdent `mode2Cert
  let dropGlueCertId := mkIdent `dropGlueCert
  let shallowBoxDropCertId := mkIdent `shallowBoxDropCert
  let rawUnsafeCertId := mkIdent `rawUnsafeCert
  let adtMapId := mkIdent `crateAdtMap
  let safeFnsId := mkIdent `crateSafeFns
  let fnEnvId := mkIdent `crateFnEnv
  let vbId := mkIdent `crateVerificationBundle
  let c1 ← `(command|
    noncomputable def $safeFnsId:ident
        {$effId:ident : _root_.ITree.Effect.{0}}
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm) :
        List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) :=
      $safeListTerm)
  let c2 ← `(command|
    noncomputable def $fnEnvId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} ($pcId:ident : LLBC.ProgCtx $tId)
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm)
        ($externFnsId:ident : List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) := [])
        ($mode2FnsId:ident : List (Aeneas.IrisWP.CrateMode2FnEntry $effId $crateTerm) := [])
        ($dropGluesId:ident : List (Aeneas.IrisWP.CrateDropGlueEntry $tId $gfId $effId $pcId) := [])
        ($shallowBoxDropsId:ident : List Aeneas.IrisWP.CrateShallowBoxDropEntry := [])
        ($rawUnsafeSpecsId:ident : List (MiniRust.FnName × LLBC.LFnSpec $gfId) := [])
        ($opaqueSpecId:ident : Aeneas.IrisWP.OpaqueBorrowAdtSpec $tId $gfId $effId $pcId :=
          Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty)
        ($instValidId:ident : ∀ {fd adtMap aliasFuel l1Env},
          Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm fd adtMap aliasFuel l1Env → Prop := fun _ => True) :
        Aeneas.IrisWP.CrateFnEnv $tId $gfId $effId $pcId $crateTerm where
      safeFns         := $safeFnsId $hooksId $hsigId
      externFns       := $externFnsId
      mode2Fns        := $mode2FnsId
      dropGlues       := $dropGluesId
      shallowBoxDrops := $shallowBoxDropsId
      rawUnsafeSpecs  := $rawUnsafeSpecsId
      opaqueSpec      := $opaqueSpecId
      instValid       := $instValidId)
  let c3 ← `(command|
    noncomputable def $vbId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        ($sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId)
        ($tblId:ident : MiniRust.Poly.MonoTables)
        ($termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId)
        ($mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId)
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm)
        ($externFnsId:ident : List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) := [])
        ($mode2FnsId:ident : List (Aeneas.IrisWP.CrateMode2FnEntry $effId $crateTerm) := [])
        ($dropGluesId:ident : List (Aeneas.IrisWP.CrateDropGlueEntry $tId $gfId $effId $pcId) := [])
        ($shallowBoxDropsId:ident : List Aeneas.IrisWP.CrateShallowBoxDropEntry := [])
        ($rawUnsafeSpecsId:ident : List (MiniRust.FnName × LLBC.LFnSpec $gfId) := [])
        ($opaqueSpecId:ident : Aeneas.IrisWP.OpaqueBorrowAdtSpec $tId $gfId $effId $pcId :=
          Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty)
        ($instValidId:ident : ∀ {fd adtMap aliasFuel l1Env},
          Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm fd adtMap aliasFuel l1Env → Prop := fun _ => True)
        ($hNoUbId:ident : ∀ msg, ($termPostId (.Ub msg)) ⊢@{Iris.IProp $gfId} ⌜False⌝)
        $[$safeCertParams]*
        ($externCertId:ident :
          let fnEnv := $fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $externFnsId,
            ($sglobId).inv ∗ □ ▷ Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm fnEnv ⊢@{Iris.IProp $gfId}
              ∀ (hvalid : Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm e.fd e.adtMap e.aliasFuel e.l1Env)
                (_hinst : fnEnv.instValid hvalid)
                (hadt : hvalid.ctx.adtMap = e.adtMap)
                (fnName : MiniRust.FnName) (mfn : MiniRust.Function)
                (binds : Aeneas.IrisWP.AeneasCallBinds $tId $gfId $effId $pcId hvalid.ctx e.info),
                ⌜($tblId).fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
                  ($pcId).env.prog.functions.get fnName = some mfn⌝ -∗
                LLBC.lfn_wp $pcId $termPostId mfn
                  (Aeneas.IrisWP.aeneasPolyFnSpec $mspecsId $termPostId hvalid e.info e.hinf e.fModel binds hadt $opaqueSpecId) := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($mode2CertId:ident :
          let fnEnv := $fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $mode2FnsId, Aeneas.IrisWP.Mode2FnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm fnEnv e := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($dropGlueCertId:ident :
          let fnEnv := $fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $dropGluesId, Aeneas.IrisWP.CrateDropGlueCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm fnEnv e := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($shallowBoxDropCertId:ident :
          let fnEnv := $fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ e ∈ $shallowBoxDropsId,
            ∀ (mfn : MiniRust.Function) (p_b : LLBC.MrPlace),
              ($pcId).env.prog.functions.get e.fnName = some mfn →
              ($sglobId).inv ∗ □ ▷ Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm fnEnv ⊢@{Iris.IProp $gfId}
                LLBC.lfn_spec $pcId $termPostId mfn
                  (Aeneas.Stdlib.shallowBoxDropCoreSpec $pcId e.boxPointee e.boxTy e.innerTy p_b) := by
          dsimp only; intro _ he; exact False.elim (by cases he))
        ($rawUnsafeCertId:ident :
          let fnEnv := $fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
          ∀ fnName spec, (fnName, spec) ∈ $rawUnsafeSpecsId →
            ∀ mfn, ($pcId).env.prog.functions.get fnName = some mfn →
              ($sglobId).inv ∗ □ ▷ Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm fnEnv ⊢@{Iris.IProp $gfId}
                LLBC.lfn_wp $pcId $termPostId mfn spec := by
          dsimp only; intro _ _ hp; exact False.elim (by cases hp)) :
        Aeneas.IrisWP.CrateVerificationBundle $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId) :=
      Aeneas.Elab.mkCrateVerificationBundle_of_certList $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
        ($safeFnsId $hooksId $hsigId) $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId
        $hNoUbId $certListTerm $externCertId $mode2CertId $dropGlueCertId $shallowBoxDropCertId $rawUnsafeCertId)
  return #[c1, c2, c3]

private def mkHookedCrateSafeAndSoundCmds
    (crateTerm sigHooksTerm certListTerm : Term)
    (safeCertParamsSafe : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) :
    MacroM (Array (TSyntax `command)) := do
  let tId := mkIdent `T
  let gfId := mkIdent `GF
  let hlcId := mkIdent `hlc
  let effId := mkIdent `Eff
  let pcId := mkIdent `pc
  let sglobId := mkIdent `sglob
  let tblId := mkIdent `tbl
  let termPostId := mkIdent `TermPost
  let mspecsId := mkIdent `MSpecs
  let hooksId := mkIdent `hooks
  let hsigId := mkIdent `hsig
  let externFnsId := mkIdent `externFns
  let mode2FnsId := mkIdent `mode2Fns
  let dropGluesId := mkIdent `dropGlues
  let shallowBoxDropsId := mkIdent `shallowBoxDrops
  let rawUnsafeSpecsId := mkIdent `rawUnsafeSpecs
  let opaqueSpecId := mkIdent `opaqueSpec
  let instValidId := mkIdent `instValid
  let hNoUbId := mkIdent `hNoUb
  let vbParamId := mkIdent `vb
  let adtMapId := mkIdent `crateAdtMap
  let safeFnsId := mkIdent `crateSafeFns
  let fnEnvId := mkIdent `crateFnEnv
  let safeVbId := mkIdent `crateSafeVerificationBundle
  let specsSoundId := mkIdent `crate_specs_sound
  let c1 ← `(command|
    noncomputable def $safeVbId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        ($sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId)
        ($tblId:ident : MiniRust.Poly.MonoTables)
        ($termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId)
        ($mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId)
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm)
        ($hNoUbId:ident : ∀ msg, ($termPostId (.Ub msg)) ⊢@{Iris.IProp $gfId} ⌜False⌝)
        $[$safeCertParamsSafe]* :
        Aeneas.IrisWP.CrateVerificationBundle $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $pcId $hooksId $hsigId) :=
      Aeneas.Elab.mkCrateVerificationBundle_of_certList $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
        ($safeFnsId $hooksId $hsigId) [] [] [] [] [] Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty (fun _ => True)
        $hNoUbId $certListTerm)
  let c2 ← `(command|
    theorem $specsSoundId:ident
        {$tId:ident : Type} [MiniRust.Target $tId] {$gfId:ident : Iris.BundledGFunctors} {$hlcId:ident : Iris.HasLC}
        [Iris.InvGS_gen $hlcId $gfId] [MiniRust.Iris.BasicMemGS $tId $gfId] [MiniRust.Iris.OutputGS $gfId]
        [MiniRust.Iris.ThreadStatusGS $gfId] [MiniRust.Iris.ParLockGS $gfId] [LLBC.LLBCBaseGS $gfId]
        {$effId:ident : _root_.ITree.Effect.{0}} {$pcId:ident : LLBC.ProgCtx $tId}
        ($sglobId:ident : Aeneas.IrisWP.StaticGlobalEnv $tId $gfId $effId $pcId)
        ($tblId:ident : MiniRust.Poly.MonoTables)
        ($termPostId:ident : MiniRust.TerminationInfo → Iris.IProp $gfId)
        ($mspecsId:ident : LLBC.LLBCThreadId → Aeneas.ITree.MagicSpecs $gfId $effId)
        ($hooksId:ident : Aeneas.Elab.CrateExternHooks $effId $crateTerm $adtMapId 64)
        ($hsigId:ident : ($hooksId).sig = $sigHooksTerm)
        ($externFnsId:ident : List (Aeneas.IrisWP.CratePolyFnEntry $effId $crateTerm) := [])
        ($mode2FnsId:ident : List (Aeneas.IrisWP.CrateMode2FnEntry $effId $crateTerm) := [])
        ($dropGluesId:ident : List (Aeneas.IrisWP.CrateDropGlueEntry $tId $gfId $effId $pcId) := [])
        ($shallowBoxDropsId:ident : List Aeneas.IrisWP.CrateShallowBoxDropEntry := [])
        ($rawUnsafeSpecsId:ident : List (MiniRust.FnName × LLBC.LFnSpec $gfId) := [])
        ($opaqueSpecId:ident : Aeneas.IrisWP.OpaqueBorrowAdtSpec $tId $gfId $effId $pcId :=
          Aeneas.IrisWP.OpaqueBorrowAdtSpec.empty)
        ($instValidId:ident : ∀ {fd adtMap aliasFuel l1Env},
          Aeneas.IrisWP.ValidHiInst $tId $gfId $effId $pcId $crateTerm fd adtMap aliasFuel l1Env → Prop := fun _ => True)
        ($vbParamId:ident : Aeneas.IrisWP.CrateVerificationBundle $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId)) :
        ($sglobId).inv ⊢@{Iris.IProp $gfId}
          Aeneas.IrisWP.CrateFnSpecsCharon $pcId $tblId $termPostId $mspecsId $crateTerm
            ($fnEnvId $pcId $hooksId $hsigId $externFnsId $mode2FnsId $dropGluesId $shallowBoxDropsId $rawUnsafeSpecsId $opaqueSpecId $instValidId) :=
      Aeneas.IrisWP.crateFnSpecsCharon_sound $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm _ $vbParamId)
  return #[c1, c2]

/-- Hook-configured emitter (`#aeneas_compile_crate_with`) generating computable `SymBodyCert`
    checks against `sigHooks : CrateOracleSigHooks` via `cbv` and `mkHookedFnCertPackage`
    entries against arbitrary `hooks : CrateExternHooks` (`hsig : hooks.sig = sigHooks`),
    eliminating Seam 1 for `M80..M83` cleanly without touching `CompileCrateCore.lean`. -/
private def emitCompileCrateWithHooks (krate : Crate)
    (crateSource : Sum Ident (TSyntax `str))
    (ns : Ident) (sigHooksTerm : Term)
    (opaqueAdts : List TypeDeclId) (safeFunIds? : Option (List FunDeclId)) :
    CommandElabM Unit := do
  match crateSource with
  | .inl cid => elabCommand (← `(command| #aeneas_gen_types $cid:ident as $ns:ident))
  | .inr pathStx => elabCommand (← `(command| #aeneas_gen_types $pathStx:str as $ns:ident))

  let rawCrateTerm? : Option Term ← match crateSource with
    | .inl _ => pure none
    | .inr _ => some <$> (liftTermElabM <|
      withOptions (fun o => o.setBool `pp.fullNames true) <|
        Lean.PrettyPrinter.delab (toExpr krate))
  let crateValId := mkIdent `crateVal
  let crateTerm : Term := match crateSource with
    | .inl cid => cid
    | .inr _ => crateValId
  let safeFunIds := match safeFunIds? with
    | some ids => ids
    | none => defaultSafeFunIds krate []
  let opaqueFuns := krate.funDecls.toList.filterMap fun fd? =>
    fd?.bind fun fd => if safeFunIds.contains fd.id then none else some fd.id
  let order := topoSortSafeFuns krate safeFunIds
  let _ ← liftTermElabM do
    let ty := mkConst ``Aeneas.Elab.CrateOracleSigHooks
    let e ← Term.elabTermEnsuringType sigHooksTerm (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar || e.hasFVar then
      throwError "aeneas_compile_crate_with: `sigHooks` must elaborate to a closed `CrateOracleSigHooks` term, got:\n{e}"
    pure ()

  let fnNames := cmdBuildFnNames krate order
  let opaqueAdtsTerm ← liftMacroM (cmdNatListTerm opaqueAdts)
  let opaqueFunsTerm ← liftMacroM (cmdNatListTerm opaqueFuns)
  let effId := mkIdent `Eff
  let pcId := mkIdent `pc
  let sglobId := mkIdent `sglob
  let tblId := mkIdent `tbl
  let termPostId := mkIdent `TermPost
  let mspecsId := mkIdent `MSpecs
  let hooksId := mkIdent `hooks
  let hsigId := mkIdent `hsig
  let externFnsId := mkIdent `externFns
  let mode2FnsId := mkIdent `mode2Fns
  let dropGluesId := mkIdent `dropGlues
  let shallowBoxDropsId := mkIdent `shallowBoxDrops
  let rawUnsafeSpecsId := mkIdent `rawUnsafeSpecs
  let opaqueSpecId := mkIdent `opaqueSpec
  let instValidId := mkIdent `instValid
  let safeFnsId := mkIdent `crateSafeFns
  let fnEnvId := mkIdent `crateFnEnv

  let mut cmds : Array (TSyntax `command) := #[]
  if let some rawCrate := rawCrateTerm? then
    cmds := cmds.push (← liftMacroM `(command|
      def $crateValId:ident : MiniRust.LLBC.Reg.Crate := $rawCrate))
  let mut priorFids : Array Term := #[]
  let mut priorModels : Array Term := #[]
  let mut entryTerms : Array Term := #[]
  let mut safeCertParams : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut safeCertParamsSafe : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut certPairTerms : Array Term := #[]

  for (fid, fnName) in fnNames do
    let fidLit := cmdNatTerm fid
    let declId := mkIdent (Name.mkSimple (fnName ++ "_decl"))
    let declEqId := mkIdent (Name.mkSimple (fnName ++ "_decl_eq"))
    let hfindId := mkIdent (Name.mkSimple (fnName ++ "_hfind"))
    let certOptId := mkIdent (Name.mkSimple (fnName ++ "_certOpt"))
    let certSomeId := mkIdent (Name.mkSimple (fnName ++ "_certSome"))
    let certId := mkIdent (Name.mkSimple (fnName ++ "_cert"))
    let chkId := mkIdent (Name.mkSimple (fnName ++ "_chk"))
    let compId := mkIdent (Name.mkSimple (fnName ++ "_comp"))
    let specsId := mkIdent (Name.mkSimple (fnName ++ "_calleeSpecs"))
    let modelId := mkIdent (Name.mkSimple (fnName ++ "_model"))
    let entryId := mkIdent (Name.mkSimple (fnName ++ "_entry"))
    let bcId := mkIdent (Name.mkSimple (fnName ++ "_borrowChecks"))
    let calModelId := mkIdent (Name.mkSimple (fnName ++ "_calleeModel"))
    let certBuilderId := mkIdent (Name.mkSimple (fnName ++ "_safeCert"))
    let hinstArgId := mkIdent (Name.mkSimple ("hinst_" ++ fnName))
    let priorFidsTerm ← liftMacroM ``([$[$priorFids],*])
    let priorModelsTerm ← liftMacroM ``([$[$priorModels],*])

    let certCmds ← liftMacroM (mkHookedFnCertCmds crateTerm sigHooksTerm opaqueAdtsTerm opaqueFunsTerm
      priorFidsTerm fidLit declId declEqId hfindId certOptId certSomeId certId chkId compId)
    let pkgCmds ← liftMacroM (mkHookedFnPkgCmds crateTerm sigHooksTerm opaqueAdtsTerm opaqueFunsTerm
      priorFidsTerm priorModelsTerm fidLit declId declEqId hfindId certId chkId compId
      specsId modelId calModelId entryId bcId)
    let safeCertCmd ← liftMacroM (mkHookedFnSafeCertCmd crateTerm sigHooksTerm opaqueAdtsTerm fidLit
      declId specsId entryId bcId certBuilderId)
    cmds := cmds ++ certCmds ++ pkgCmds |>.push safeCertCmd

    priorFids := priorFids.push fidLit
    priorModels := priorModels.push (← liftMacroM ``(@$calModelId $effId $hooksId $hsigId))
    entryTerms := entryTerms.push (← liftMacroM ``(@$entryId $effId $hooksId $hsigId))
    let binder ← liftMacroM `(bracketedBinder|
      ($hinstArgId:ident :
        Aeneas.IrisWP.SafePolyFnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          { safeFns := $safeFnsId $hooksId $hsigId, externFns := $externFnsId, mode2Fns := $mode2FnsId,
            dropGlues := $dropGluesId, shallowBoxDrops := $shallowBoxDropsId,
            rawUnsafeSpecs := $rawUnsafeSpecsId, opaqueSpec := $opaqueSpecId, instValid := $instValidId }
          (@$entryId $effId $hooksId $hsigId)))
    let binderSafe ← liftMacroM `(bracketedBinder|
      ($hinstArgId:ident :
        Aeneas.IrisWP.SafePolyFnCert $pcId $sglobId $tblId $termPostId $mspecsId $crateTerm
          ($fnEnvId $pcId $hooksId $hsigId)
          (@$entryId $effId $hooksId $hsigId)))
    safeCertParams := safeCertParams.push binder
    safeCertParamsSafe := safeCertParamsSafe.push binderSafe
    certPairTerms := certPairTerms.push hinstArgId

  let safeListTerm ← liftMacroM ``([$[$entryTerms],*])
  let mut certListTerm : Term ← liftMacroM `(Aeneas.Elab.SafePolyFnCertList.nil)
  for cTerm in certPairTerms.reverse do
    certListTerm ← liftMacroM `(Aeneas.Elab.SafePolyFnCertList.cons $cTerm $certListTerm)

  let envVbCmds ← liftMacroM (mkHookedCrateEnvAndVbCmds crateTerm sigHooksTerm safeListTerm certListTerm safeCertParams)
  let safeSoundCmds ← liftMacroM (mkHookedCrateSafeAndSoundCmds crateTerm sigHooksTerm certListTerm safeCertParamsSafe)
  cmds := cmds ++ envVbCmds ++ safeSoundCmds

  elabCommand (← `(command| namespace $ns:ident))
  for c in cmds do
    elabCommand c
  elabCommand (← `(command| end $ns:ident))

/-- `#aeneas_compile_crate <crateConst> as <Ns> [opaque [tid₁, ...]] [safe [fid₁, ...]]`:
    runs `#aeneas_certify_crate` and automatically emits Wave-3C `<fn>_entry`, `<fn>_safeCert`,
    `<Ns>.crateSafeFns`, `<Ns>.crateFnEnv`, `<Ns>.crateVerificationBundle`, and the closed
    `⊢ CrateFnSpecsCharon ...` theorem `<Ns>.crate_specs_sound`. -/
syntax (name := aeneasCompileCrateIdentCmd)
  "#aeneas_compile_crate " ident " as " ident (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? : command

/-- `#aeneas_compile_crate "<path>.llbc" as <Ns> [opaque [tid₁, ...]] [safe [fid₁, ...]]`:
    loads a `.llbc` JSON file directly and emits certified types, Layer-1 models, and Wave-3C
    `CrateFnEnv` / `CrateVerificationBundle` / `crate_specs_sound` inside `<Ns>`. -/
syntax (name := aeneasCompileCratePathCmd)
  "#aeneas_compile_crate " str " as " ident (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? : command

/-- High-precedence `sigHooks` argument wrapper so trailing `opaque [...]` / `safe [...]` clauses
    are not parsed as function arguments to `sigHooks`. -/
syntax aeneasSigHooksArg := term:max

/-- `#aeneas_compile_crate_with <crateConst> as <Ns> sigHooks <term:max> [opaque [...]] [safe [...]]`:
    hook-configured crate compiler certifying `safeFns` computably via `cbv` against
    `sigHooks : CrateOracleSigHooks` (`isNoopDrop`, `externCallSig?`, `mode2CallSig?`) and
    parameterizing `<Ns>.crateFnEnv`, `<Ns>.crateVerificationBundle`, and `<Ns>.crate_specs_sound`
    over any `hooks : CrateExternHooks` (`dropItree`, `externCallOracle`, `mode2CallOracle`,
    `StaticGlobalSig`) matching `hooks.sig = sigHooks` (`Seam 1` + `M80..M83`). -/
syntax (name := aeneasCompileCrateWithIdentCmd)
  "#aeneas_compile_crate_with " ident " as " ident " sigHooks " aeneasSigHooksArg
    (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? : command

/-- `#aeneas_compile_crate_with "<path>.llbc" as <Ns> sigHooks <term:max> [opaque [...]] [safe [...]]`:
    loads a `.llbc` JSON file directly and runs the hook-configured crate compiler against
    `sigHooks : CrateOracleSigHooks` inside `<Ns>` (`[P2-CCC-2]`). -/
syntax (name := aeneasCompileCrateWithPathCmd)
  "#aeneas_compile_crate_with " str " as " ident " sigHooks " aeneasSigHooksArg
    (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? : command

@[command_elab aeneasCompileCrateIdentCmd]
def elabAeneasCompileCrateIdent : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_compile_crate $id:ident as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]?) =>
    let constName ← liftTermElabM (Lean.resolveGlobalConstNoOverload id)
    let krate ← loadCrateFromJsonOrConst (.inl constName)
    let opqList := match opqs with | some arr => arr.toList.map (·.getNat) | none => []
    let safeOpt := safes.map fun arr => arr.toList.map (·.getNat)
    emitCompileCrateWave3C krate (.inl id) ns opqList safeOpt
  | _ => throwUnsupportedSyntax

@[command_elab aeneasCompileCratePathCmd]
def elabAeneasCompileCratePath : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_compile_crate $pathStx:str as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]?) =>
    let krate ← loadCrateFromJsonOrConst (.inr pathStx.getString)
    let opqList := match opqs with | some arr => arr.toList.map (·.getNat) | none => []
    let safeOpt := safes.map fun arr => arr.toList.map (·.getNat)
    emitCompileCrateWave3C krate (.inr pathStx) ns opqList safeOpt
  | _ => throwUnsupportedSyntax

@[command_elab aeneasCompileCrateWithIdentCmd]
def elabAeneasCompileCrateWithIdent : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_compile_crate_with $id:ident as $ns:ident sigHooks $sh:aeneasSigHooksArg $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]?) =>
    let shTerm : Term := ⟨sh.raw[0]⟩
    let constName ← liftTermElabM (Lean.resolveGlobalConstNoOverload id)
    let krate ← loadCrateFromJsonOrConst (.inl constName)
    let opqList := match opqs with | some arr => arr.toList.map (·.getNat) | none => []
    let safeOpt := safes.map fun arr => arr.toList.map (·.getNat)
    emitCompileCrateWithHooks krate (.inl id) ns shTerm opqList safeOpt
  | _ => throwUnsupportedSyntax

@[command_elab aeneasCompileCrateWithPathCmd]
def elabAeneasCompileCrateWithPath : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_compile_crate_with $pathStx:str as $ns:ident sigHooks $sh:aeneasSigHooksArg $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]?) =>
    let shTerm : Term := ⟨sh.raw[0]⟩
    let krate ← loadCrateFromJsonOrConst (.inr pathStx.getString)
    let opqList := match opqs with | some arr => arr.toList.map (·.getNat) | none => []
    let safeOpt := safes.map fun arr => arr.toList.map (·.getNat)
    emitCompileCrateWithHooks krate (.inr pathStx) ns shTerm opqList safeOpt
  | _ => throwUnsupportedSyntax

end CompileCrateElab

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    let hyps : CharonWholeCrateBodyHyps pc sglob tbl TermPost MSpecs krate :=
      { hNoUb := hNoUb, safeCert := fun _ h => False.elim (by cases h) }
    sglob.inv ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs krate (mkCrateFnEnv_of_hyps hyps) := by
  intro hyps
  exact crateFnSpecsCharon_sound_of_hyps hyps

private example {Eff : Effect.{0}} (krate : Crate) (fd_caller : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (hooks : CrateExternHooks Eff krate adtMap aliasFuel)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTableMatches
      (hooks.symOracleSpec fd_caller [] (models.map (·.fid)))
      (hooks.calleeSpecTable fd_caller [] models) :=
  mkCrateCalleeSpecTableWithMode2_matches (krate := krate) (fd_caller := fd_caller)
    (adtMap := adtMap) (aliasFuel := aliasFuel) (opaqueFuns := [])
    (isNoopDrop := hooks.sig.isNoopDrop)
    (dropItree := fun fnPtr τ x => hooks.dropItree fnPtr τ x)
    (externCallSig? := hooks.sig.externCallSig? fd_caller)
    (mode2CallSig? := hooks.sig.mode2CallSig? fd_caller)
    (externCallOracle := hooks.externCallOracle)
    (mode2CallOracle := hooks.mode2CallOracle)
    (hextern := fun fnOp => hooks.hextern fnOp)
    (hmode2 := fun fnOp => hooks.hmode2 fnOp)
    models

private abbrev cmdCanU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev cmdCanUnitLLBC : MiniRust.LLBC.Reg.Ty :=
  .Adt { id := 9, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }
private abbrev cmdCanR0 : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
private abbrev cmdCanMutU32 : MiniRust.LLBC.Reg.Ty := .Ref cmdCanU32LLBC .Mut cmdCanR0
private abbrev cmdCanLoc (i : LocalId) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place := { kind := .Local i, ty := t }
private abbrev cmdCanDeref (p : MiniRust.LLBC.Reg.Place) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection p .Deref, ty := t }

private def cmdCanUnitRval : Rvalue :=
  .Aggregate (.Adt { id := 9, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) []

/-- End-to-end Wave-3C canary crate exercising `#aeneas_compile_crate`:
    `bump_u32<'0>(r: &'0 mut u32)` (`*r += 1`) and `call_bump<'0>(r: &'0 mut u32)` (`[P3-CCC-1]`). -/
private def cmdWave3CCanaryCrate : Crate :=
  let bumpFd : FunDecl :=
    { id := 0
      itemMeta := { name := "crate::bump_u32", shortName := "bump_u32", isLocal := true }
      generics := { numRegions := 1 }
      signature := { inputs := [cmdCanMutU32], output := cmdCanUnitLLBC }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := cmdCanUnitLLBC }, { index := 1, ty := cmdCanMutU32 }]
          body := { statements :=
            [ .StorageLive 0
            , .Assign (cmdCanDeref (cmdCanLoc 1 cmdCanMutU32) cmdCanU32LLBC)
                (.BinaryOp (.Add .Wrap)
                  (.Copy (cmdCanDeref (cmdCanLoc 1 cmdCanMutU32) cmdCanU32LLBC))
                  (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := cmdCanU32LLBC }))
            , .Assign (cmdCanLoc 0 cmdCanUnitLLBC) cmdCanUnitRval
            , .Return ] } } }
  let bumpOp : FnOperand :=
    .Regular { kind := .Fun 0, generics := { regions := [cmdCanR0], types := [], constGenerics := [], traitRefs := [] } }
  let callBumpFd : FunDecl :=
    { id := 1
      itemMeta := { name := "crate::call_bump", shortName := "call_bump", isLocal := true }
      generics := { numRegions := 1 }
      signature := { inputs := [cmdCanMutU32], output := cmdCanUnitLLBC }
      body := some
        { argCount := 1
          locals := [ { index := 0, ty := cmdCanUnitLLBC }, { index := 1, ty := cmdCanMutU32 }
                    , { index := 2, ty := cmdCanMutU32 } ]
          body := { statements :=
            [ .StorageLive 0
            , .StorageLive 2
            , .Assign (cmdCanLoc 2 cmdCanMutU32) (.Ref (cmdCanDeref (cmdCanLoc 1 cmdCanMutU32) cmdCanU32LLBC) .Mut)
            , .Call { func := bumpOp, args := [.Move (cmdCanLoc 2 cmdCanMutU32)] } (cmdCanLoc 0 cmdCanUnitLLBC) { statements := [] }
            , .StorageDead 2
            , .Return ] } } }
  { crateName := "cmd_wave3c_canary"
    targets := []
    typeDecls := #[]
    funDecls := #[some bumpFd, some callBumpFd]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

#aeneas_compile_crate cmdWave3CCanaryCrate as CmdWave3CTest

/-- Verify `<Ns>.crateFnEnv` elaborates without `[OutputGS] [ThreadStatusGS] [ParLockGS]`. -/
private noncomputable example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : Effect.{0}) (pc : ProgCtx T) :
    CrateFnEnv T GF Eff pc cmdWave3CCanaryCrate :=
  CmdWave3CTest.crateFnEnv Eff pc

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (cBump : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdWave3CCanaryCrate
      (CmdWave3CTest.crateFnEnv Eff pc) (CmdWave3CTest.bump_u32_entry Eff))
    (cCall : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdWave3CCanaryCrate
      (CmdWave3CTest.crateFnEnv Eff pc) (CmdWave3CTest.call_bump_entry Eff)) :
    sglob.inv ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs cmdWave3CCanaryCrate
        (CmdWave3CTest.crateFnEnv Eff pc) :=
  CmdWave3CTest.crate_specs_sound sglob tbl TermPost MSpecs
    (vb := CmdWave3CTest.crateVerificationBundle sglob tbl TermPost MSpecs
      (hNoUb := hNoUb) (hinst_bump_u32 := cBump) (hinst_call_bump := cCall))

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (cBump : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdWave3CCanaryCrate
      (CmdWave3CTest.crateFnEnv Eff pc) (CmdWave3CTest.bump_u32_entry Eff))
    (cCall : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdWave3CCanaryCrate
      (CmdWave3CTest.crateFnEnv Eff pc) (CmdWave3CTest.call_bump_entry Eff)) :
    sglob.inv ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs cmdWave3CCanaryCrate
        (CmdWave3CTest.crateFnEnv Eff pc) :=
  CmdWave3CTest.crate_specs_sound sglob tbl TermPost MSpecs
    (vb := CmdWave3CTest.crateSafeVerificationBundle sglob tbl TermPost MSpecs hNoUb cBump cCall)

/-- End-to-end hook-configured canary crate exercising `#aeneas_compile_crate_with`
    with an opaque extern callee `ext_inc(x: u32) -> u32` (`id = 0`), a safe caller
    `call_ext_inc(x: u32) -> u32` (`id = 1`), and a second safe caller
    `relay_ext_inc(x: u32) -> u32` (`id = 2`) calling `call_ext_inc` (`priorModels ≠ []`). -/
private def cmdHookCanaryCrate : Crate :=
  let extIncFd : FunDecl :=
    { id := 0
      itemMeta := { name := "crate::ext_inc", shortName := "ext_inc", isLocal := false }
      generics := {}
      signature := { inputs := [cmdCanU32LLBC], output := cmdCanU32LLBC }
      body := none }
  let extIncOp : FnOperand :=
    .Regular { kind := .Fun 0, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] } }
  let callExtIncFd : FunDecl :=
    { id := 1
      itemMeta := { name := "crate::call_ext_inc", shortName := "call_ext_inc", isLocal := true }
      generics := {}
      signature := { inputs := [cmdCanU32LLBC], output := cmdCanU32LLBC }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := cmdCanU32LLBC }, { index := 1, ty := cmdCanU32LLBC }]
          body := { statements :=
            [ .StorageLive 0
            , .Call { func := extIncOp, args := [.Move (cmdCanLoc 1 cmdCanU32LLBC)] }
                (cmdCanLoc 0 cmdCanU32LLBC) { statements := [] }
            , .Return ] } } }
  let callExtIncOp : FnOperand :=
    .Regular { kind := .Fun 1, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] } }
  let relayExtIncFd : FunDecl :=
    { id := 2
      itemMeta := { name := "crate::relay_ext_inc", shortName := "relay_ext_inc", isLocal := true }
      generics := {}
      signature := { inputs := [cmdCanU32LLBC], output := cmdCanU32LLBC }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := cmdCanU32LLBC }, { index := 1, ty := cmdCanU32LLBC }]
          body := { statements :=
            [ .StorageLive 0
            , .Call { func := callExtIncOp, args := [.Move (cmdCanLoc 1 cmdCanU32LLBC)] }
                (cmdCanLoc 0 cmdCanU32LLBC) { statements := [] }
            , .Return ] } } }
  { crateName := "cmd_hook_canary"
    targets := []
    typeDecls := #[]
    funDecls := #[some extIncFd, some callExtIncFd, some relayExtIncFd]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private abbrev cmdCanU32Sym : SymTy := .scalar (.Integer (.Unsigned .U32))

private def cmdIsExtIncOp : FnOperand → Bool
  | .Regular fp => fp.kind == .Fun 0
  | _ => false

private def cmdExtIncInfo : InferredSigSlots :=
  { sig := { regions := [], inputs := [cmdCanU32Sym], output := cmdCanU32Sym, outlives := [] }
    remSlotTys := []
    remEdgeSlotTys := []
    outlivesDagOrder := []
    isDag := true }

private def cmdHookCanarySig : CrateOracleSigHooks where
  externCallSig? _fd fnOp := if cmdIsExtIncOp fnOp then some cmdExtIncInfo else none

#aeneas_compile_crate_with cmdHookCanaryCrate as CmdHookTest sigHooks cmdHookCanarySig

private example : 0 < CmdHookTest.call_ext_inc_cert.stmts.length ∧ 0 < CmdHookTest.relay_ext_inc_cert.stmts.length := by
  cbv

private noncomputable def cmdHookCanaryExtern {Eff : Effect.{0}} :
    CrateExternHooks Eff cmdHookCanaryCrate CmdHookTest.crateAdtMap 64 where
  sig := cmdHookCanarySig
  externCallOracle := fun _ctx fnOp =>
    if cmdIsExtIncOp fnOp then
      some
        { info := cmdExtIncInfo
          isDag := rfl
          inputTys := [cmdCanU32Sym]
          outputTy := cmdCanU32Sym
          hsigIn := rfl
          hsigOut := rfl
          callModel := fun x => pure x }
    else none
  hextern := by
    intros _ _ _ _ _ _ _ fnOp
    dsimp [cmdHookCanarySig]
    cases cmdIsExtIncOp fnOp <;> rfl

private noncomputable example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : Effect.{0}) (pc : ProgCtx T) :
    CrateFnEnv T GF Eff pc cmdHookCanaryCrate :=
  CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (cCallExt : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdHookCanaryCrate
      (CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl)
      (CmdHookTest.call_ext_inc_entry (cmdHookCanaryExtern (Eff := Eff)) rfl))
    (cRelayExt : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdHookCanaryCrate
      (CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl)
      (CmdHookTest.relay_ext_inc_entry (cmdHookCanaryExtern (Eff := Eff)) rfl)) :
    sglob.inv ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs cmdHookCanaryCrate
        (CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl) :=
  CmdHookTest.crate_specs_sound sglob tbl TermPost MSpecs
    (cmdHookCanaryExtern (Eff := Eff)) rfl
    (vb := CmdHookTest.crateVerificationBundle sglob tbl TermPost MSpecs
      (cmdHookCanaryExtern (Eff := Eff)) rfl (hNoUb := hNoUb)
      (hinst_call_ext_inc := cCallExt) (hinst_relay_ext_inc := cRelayExt))

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : Effect.{0}} {pc : ProgCtx T} (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (cCallExt : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdHookCanaryCrate
      (CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl)
      (CmdHookTest.call_ext_inc_entry (cmdHookCanaryExtern (Eff := Eff)) rfl))
    (cRelayExt : SafePolyFnCert pc sglob tbl TermPost MSpecs cmdHookCanaryCrate
      (CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl)
      (CmdHookTest.relay_ext_inc_entry (cmdHookCanaryExtern (Eff := Eff)) rfl)) :
    sglob.inv ⊢@{IProp GF}
      CrateFnSpecsCharon pc tbl TermPost MSpecs cmdHookCanaryCrate
        (CmdHookTest.crateFnEnv pc (cmdHookCanaryExtern (Eff := Eff)) rfl) :=
  CmdHookTest.crate_specs_sound sglob tbl TermPost MSpecs
    (cmdHookCanaryExtern (Eff := Eff)) rfl
    (vb := CmdHookTest.crateSafeVerificationBundle sglob tbl TermPost MSpecs
      (cmdHookCanaryExtern (Eff := Eff)) rfl hNoUb cCallExt cRelayExt)

end SanityCanaries

end Aeneas.Elab
