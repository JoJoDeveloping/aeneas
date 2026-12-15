/-
  Wave-5 Crate Linking & Stdlib/Global Composition (`Aeneas.IrisWP.LinkedCrate`, Milestone `M78`).

  Links:
  - A compiled Charon crate (`krate`, `bundle`, `prog`, `tbl`, `MonoTables`, `AstFunLowered`/`AstFunInst`),
  - Startup `'static` literal + lazy global initialization (`StaticGlobalInitBundle` via
    `StaticGlobalEnv.alloc_all`),
  - Safe Mode-1 / Mode-2 functions (`safeFns`, `mode2Fns`), verified stdlib `ExternFunCharon`
    shims (`Box`, `mem`, `Slice`, `Vec`, `Cell`, `Arc`, `SpinMutex`), `dropGlues` (`M65`),
    `shallowBoxDrops` (`BoxOpsWP`), and low-level `rawUnsafeSpecs`,
  - `M66` whole-crate mutual Löb fixpoint (`CrateFnSpecsCharon_sound`),
  emitting the verified entry point `lfn_spec pc TermPost hCerts.mainFn (aeneasPolyFnSpec ...)`
  for `M79` (`AeneasAdequacy`).

  Phase-2 Sync (`[P1-4]`):
  - `StdlibCrateRegistry` carries `instValid` (`:= fun _ => True`) forwarded into `CrateFnEnv`.
  - `LinkedCharonCrate` adds `hmain_instValid : fnEnv.instValid hmain_valid.hvalid` and passes it
    to `CrateFnSpecsCharon.lookup_safe` cleanly.
-/
import PolyMiniRust.MonoSpec
import Tools.LlbcRegSyntax
import Proofs.LLBC.Adequacy
import Proofs.LLBC.AstTactics
import Proofs.LLBC.AstMonoInst
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.StaticGlobals

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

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
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Lowering/Mono Certificates & Decoupled `M66` Link Contract -/

section LoweringAndLinkContracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Crate-level LLBC → `PolyBundle` → `Program` lowering and monomorphization certificates
    required by `M78`/`M79` (`Plan §6.2`), compatible with both `MiniRust.Poly.MonoInstWith`
    (`MonoTables.ofCert`) and per-key `AstFunInst` tables. -/
structure CrateLoweringAndMonoCerts (T : Type) [Target T]
    (krate : MiniRust.LLBC.Reg.Crate)
    (bundle : MiniRust.Poly.PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId) where
  oracleValid    : MiniRust.Poly.OracleValid T prog bundle
  polyTysWf      : LLBC.Poly.BundlePolyTysWf T prog bundle
  oracleExact    : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy T prog bundle declId
  noCycleStubs   : LLBC.Poly.OracleNoCycleStubs bundle
  tbl            : MiniRust.Poly.MonoTables
  mainFunId      : MiniRust.LLBC.FunDeclId
  mainName       : FnName
  mainFn         : MiniRust.Function
  monoInst?      : Option (MiniRust.Poly.MonoInstWith T bundle prog tbl mainFunId mainName) := none
  hEntry         : krate.entryPoint? = some mainFunId
  hMainKey       : tbl.fnOfKey
                     { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
                   some mainName
  hStartWrap     : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName)
  hMainFn        : prog.functions.get mainName = some mainFn
  mainAbiOk      : MainFnAbiOk mainFn
  safeFunLowered : ∀ fid ∈ safeFunIds, ∃ fd pf,
    krate.funDecls[fid]? = some (some fd) ∧
    AstFunLowered krate.erase (Target.ptrSize T).bytesNat bundle fd.erase pf ∧
    ∀ env fnName mfn,
      tbl.fnOfKey { funId := fid, env } = some fnName →
      prog.functions.get fnName = some mfn →
      LLBC.AstFunInst T bundle prog tbl pf env mfn

/-- Construct `CrateLoweringAndMonoCerts` directly from a kernel-checked
    `MiniRust.Poly.MonoInstWith` certificate (`MonoCert.lean`). -/
def CrateLoweringAndMonoCerts.ofMonoInstWith {T : Type} [Target T]
    {krate : MiniRust.LLBC.Reg.Crate}
    {bundle : MiniRust.Poly.PolyBundle} {prog : MiniRust.Program}
    {safeFunIds : List MiniRust.LLBC.FunDeclId}
    {tbl : MiniRust.Poly.MonoTables}
    {mainFunId : MiniRust.LLBC.FunDeclId} {mainName : FnName} {mainFn : MiniRust.Function}
    (oracleValid : MiniRust.Poly.OracleValid T prog bundle)
    (polyTysWf : LLBC.Poly.BundlePolyTysWf T prog bundle)
    (oracleExact : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy T prog bundle declId)
    (noCycleStubs : LLBC.Poly.OracleNoCycleStubs bundle)
    (hmono : MiniRust.Poly.MonoInstWith T bundle prog tbl mainFunId mainName)
    (hEntry : krate.entryPoint? = some mainFunId)
    (hMainFn : prog.functions.get mainName = some mainFn)
    (mainAbiOk : MainFnAbiOk mainFn)
    (safeFunLowered : ∀ fid ∈ safeFunIds, ∃ fd pf,
      krate.funDecls[fid]? = some (some fd) ∧
      AstFunLowered krate.erase (Target.ptrSize T).bytesNat bundle fd.erase pf ∧
      ∀ env fnName mfn,
        tbl.fnOfKey { funId := fid, env } = some fnName →
        prog.functions.get fnName = some mfn →
        LLBC.AstFunInst T bundle prog tbl pf env mfn) :
    CrateLoweringAndMonoCerts T krate bundle prog safeFunIds where
  oracleValid    := oracleValid
  polyTysWf      := polyTysWf
  oracleExact    := oracleExact
  noCycleStubs   := noCycleStubs
  tbl            := tbl
  mainFunId      := mainFunId
  mainName       := mainName
  mainFn         := mainFn
  monoInst?      := some hmono
  hEntry         := hEntry
  hMainKey       := hmono.main_entry
  hStartWrap     := hmono.start_fn
  hMainFn        := hMainFn
  mainAbiOk      := mainAbiOk
  safeFunLowered := safeFunLowered

/-- Abstract whole-crate verification contract matching `M66` (`crateFnSpecsCharon_sound`),
    decoupling `M78` cleanly from `FnSoundTop` so both compile independently. -/
def CrateFnSpecsSoundHyp {Eff : _root_.ITree.Effect.{0}}
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MiniRust.Poly.MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) : Prop :=
  sglob.inv ⊢@{IProp GF} CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv

/-- Valid high-level instantiation witness for zero-generic `fn main() -> ()`, constructed from
    empty `(tyCarriers, constVals, layouts, dicts)` and zero-argument `HiInstCtx`. -/
structure MainValidHiInst {Eff : _root_.ITree.Effect.{0}}
    (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel) : Type 2 where
  hvalid    : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env
  hmono_emp : hvalid.hκ.monoEnv = { tyArgs := [], constArgs := [], traitArgs := [] }
  hadt      : hvalid.ctx.adtMap = adtMap

end LoweringAndLinkContracts

/-! ## Section 2: Startup Global & Promoted-Cache Initialization (`StaticGlobalInitBundle`) -/

section StartupGlobalInit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Pre-execution crate global/static initialization plan bundling literal globals, lazy
    initializer globals, and optional crate `PromotedCache4Cfg` (`STATIC_INIT_LOCK`),
    matched against `prog.globals.entries`. -/
structure StaticGlobalInitBundle
    (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (prog : MiniRust.Program)
    (γt₀ : LLBCThreadId) (F : CoPset) : Type 2 where
  litSpecs   : List (LiteralGlobalInitSpec T GF Eff pc γt₀ F) := []
  lazySpecs  : List (LazyGlobalInitSpec T GF Eff pc) := []
  lockN      : Namespace := staticLockN
  lockName?  : Option GlobalName := none
  prom4Cfg?  : Option PromotedCache4Cfg := none
  hLockCfg   : ∀ cfg, prom4Cfg? = some cfg → lockName? = some cfg.lockName
  hlazyLock  : lazySpecs ≠ [] → lockName?.isSome = true
  hmatch     : matchStaticGlobals prog.globals.entries
                 (StaticGlobalEnv.allRequiredGlobals litSpecs lazySpecs lockName? prom4Cfg?) = true

/-- Trivial empty `StaticGlobalInitBundle` for crates with zero verified static globals or
    promoted caches. -/
def StaticGlobalInitBundle.empty
    (pc : ProgCtx T) (prog : MiniRust.Program)
    (γt₀ : LLBCThreadId) (F : CoPset) :
    StaticGlobalInitBundle T GF Eff pc prog γt₀ F where
  hLockCfg := fun _ h => by cases h
  hlazyLock := fun h => False.elim (h rfl)
  hmatch := by simp [StaticGlobalEnv.allRequiredGlobals, matchStaticGlobals]

/-- Allocate all crate literal globals, lazy globals, and `PromotedCache4Cfg` from
    `listSep (global_init_res T pc.env) prog.globals.entries` in a single `|={⊤}=>` view-shift
    (with **0 `▷` laters**), returning `sglob.inv` (`Persistent`) and `NaPool γt₀ F`. -/
theorem StaticGlobalInitBundle.alloc
    {pc : ProgCtx T} {prog : MiniRust.Program} {γt₀ : LLBCThreadId} {F : CoPset}
    (gb : StaticGlobalInitBundle T GF Eff pc prog γt₀ F) :
    listSep (global_init_res T pc.env) prog.globals.entries ∗ NaPool γt₀ F ⊢@{IProp GF}
      |={⊤}=> ∃ (sglob : StaticGlobalEnv T GF Eff pc),
        ⌜AllLiteralSpecsMatch gb.litSpecs (sglob.entries.take gb.litSpecs.length) ∧
          AllLazySpecsMatch gb.lazySpecs (sglob.entries.drop gb.litSpecs.length) ∧
          sglob.LoansNodup ∧
          sglob.lockN = gb.lockN ∧
          sglob.lockName? = gb.lockName? ∧
          sglob.prom4Cfg? = gb.prom4Cfg?⌝ ∗
        sglob.inv ∗
        NaPool γt₀ F ∗
        listSep (global_init_res T pc.env)
          (remainingStaticGlobals prog.globals.entries
            (StaticGlobalEnv.allRequiredGlobals gb.litSpecs gb.lazySpecs gb.lockName? gb.prom4Cfg?)) :=
  StaticGlobalEnv.alloc_all (T := T) (GF := GF) (Eff := Eff) (pc := pc) (γt₀ := γt₀) (F := F)
    prog.globals.entries gb.litSpecs gb.lazySpecs
    gb.lockN gb.lockName? gb.prom4Cfg? gb.hLockCfg gb.hlazyLock gb.hmatch

end StartupGlobalInit

/-! ## Section 3: Main Entry `OwnCallArgs` / `Post` Lemmas & `LinkedCharonCrate` -/

section LinkedCrateDefs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem lc_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x
  unfold PolyTyCtx.carrier
  rw [hadt]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem lc_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple
  rw [hinf]
  dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (lc_carrier_adtMap_eq hvalid hadt)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem lc_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel) =
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
  unfold ReturnAndBackTuple
  rw [hinf]
  dsimp only
  have hc := congrFun (lc_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢
  rw [hadt]

/-- Construct canonical `AeneasCallBinds` for `fn main() -> ()` (`inputs = []`, `output = .unit`,
    `hasNonStaticMutSignature = false`) carrying exit postcondition `TermPost .MachineStop ∧
    TermPost .MemoryLeak`. -/
noncomputable def mainCallBinds
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinp : info.sig.inputs = []) :
    AeneasCallBinds T GF Eff pc hvalid.ctx info where
  a_args := cast (by rw [hinp]; rfl) ()
  Ψ      := fun _ => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Zero-argument `OwnCallArgs` holds unconditionally for `mainCallBinds` on `args = []`. -/
theorem mainCallBinds_ownCallArgs
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hinp : info.sig.inputs = []) (γt : LLBCThreadId) :
    ⊢@{IProp GF}
      OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        (mainCallBinds TermPost hvalid info hinp) γt [] := by
  rcases info with ⟨⟨inps, out, outlives, regions⟩, r1, r2, r3, r4⟩
  dsimp only at hinp
  subst hinp
  unfold OwnCallArgs mainCallBinds
  dsimp only [cast_eq, unpackRightProd]
  rw [popCallValListBindsVal.eq_def, ownCallValListCore.eq_def]
  dsimp only [AeneasCallBinds.toCursor]
  isplitr
  · ipureintro
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract `TermPost .MachineStop ∧ TermPost .MemoryLeak` cleanly from `aeneasPolyFnSpec.Post`
    when instantiated at `mainCallBinds`. -/
theorem mainCallBinds_post_to_exit
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (f_poly : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hinp : info.sig.inputs = []) (γt : LLBCThreadId) (rv : MrValue) :
    (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly
        (mainCallBinds TermPost hvalid info hinp) hadt opaqueSpec).Post γt rv ⊢@{IProp GF}
      |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak) := by
  unfold aeneasPolyFnSpec aeneasSigFnSpec
  dsimp only [mainCallBinds]
  iintro ⟨%_, %_, %_, Hexit, _⟩
  imodintro
  iexact Hexit

/-- Composable stdlib & custom `CrateFnEnv` builder combining verified `ExternFunCharon`s,
    Mode-1 safe functions, Mode-2 functions, `drop_glue`s, shallow `Box::drop`s, and low-level
    primitive specs cleanly into one `CrateFnEnv`. -/
structure StdlibCrateRegistry
    (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (krate : Crate) : Type 2 where
  safeFns         : List (CratePolyFnEntry Eff krate) := []
  externFns       : List (CratePolyFnEntry Eff krate) := []
  mode2Fns        : List (CrateMode2FnEntry Eff krate) := []
  dropGlues       : List (CrateDropGlueEntry T GF Eff pc) := []
  shallowBoxDrops : List CrateShallowBoxDropEntry := []
  rawUnsafeSpecs  : List (FnName × LFnSpec GF) := []
  opaqueSpec      : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty
  instValid       : ∀ {fd adtMap aliasFuel l1Env},
    ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env → Prop := fun _ => True

def StdlibCrateRegistry.toCrateFnEnv
    {krate : Crate} (r : StdlibCrateRegistry T GF Eff pc krate) :
    CrateFnEnv T GF Eff pc krate where
  safeFns         := r.safeFns
  externFns       := r.externFns
  mode2Fns        := r.mode2Fns
  dropGlues       := r.dropGlues
  shallowBoxDrops := r.shallowBoxDrops
  rawUnsafeSpecs  := r.rawUnsafeSpecs
  opaqueSpec      := r.opaqueSpec
  instValid       := r.instValid

/-- End-to-end linked Charon crate package (`M78`), pairing compiled `fnEnv`, `CrateFnSpecsCharon`
    soundness (`crateFnSpecsCharon_sound`), and verified `fn main() -> ()` entry linking directly to
    `main_itree ()`. -/
structure LinkedCharonCrate
    (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MiniRust.Poly.MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (safeFunIds : List FunDeclId) : Type 2 where
  fnEnv           : CrateFnEnv T GF Eff pc krate
  allSpecsSound   : CrateFnSpecsSoundHyp pc sglob tbl TermPost MSpecs krate fnEnv
  mainEntry       : CratePolyFnEntry Eff krate
  hmain_in        : mainEntry ∈ fnEnv.safeFns
  main_itree      : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  hmain_inputs    : mainEntry.info.sig.inputs = []
  hmain_output    : mainEntry.info.sig.output = .unit
  hmain_noMut     : mainEntry.info.sig.hasNonStaticMutSignature = false
  hmain_valid     : MainValidHiInst T GF pc krate mainEntry.fd mainEntry.adtMap
                      mainEntry.aliasFuel mainEntry.l1Env
  hmain_instValid : fnEnv.instValid hmain_valid.hvalid
  hmain_model     :
    cast (lc_itree_returnAndBack_eq_of_hinf (hvalid := hmain_valid.hvalid) mainEntry.hinf hmain_valid.hadt)
      (mainEntry.fModel hmain_valid.hvalid.ctx.tyCarriers hmain_valid.hvalid.ctx.constVals
        hmain_valid.hvalid.ctx.layouts hmain_valid.hvalid.ctx.dicts
        (cast (lc_paramTuple_eq_of_hinf (hvalid := hmain_valid.hvalid) mainEntry.hinf hmain_valid.hadt).symm
          (mainCallBinds TermPost hmain_valid.hvalid mainEntry.info hmain_inputs).a_args)) =
    cast (by
      have hu : hmain_valid.hvalid.ctx.carrier mainEntry.info.sig.output = Unit := by
        rw [hmain_output]; exact hmain_valid.hvalid.ctx.carrier_tuple []
      simp only [hmain_noMut, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hu.symm)
      (main_itree ())
  mainItree?      : FunDeclId → Option (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) :=
    fun fid => if fid == mainEntry.funId then some main_itree else none

/-- Extract `lfn_spec pc TermPost mainFn (aeneasPolyFnSpec ...)` for the linked `main` entry
    directly from `LinkedCharonCrate.allSpecsSound` (`sglob.inv`) via `CrateFnSpecsCharon.lookup_safe`. -/
theorem LinkedCharonCrate.main_lfn_spec
    {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc} {tbl : MiniRust.Poly.MonoTables}
    {TermPost : TerminationInfo → IProp GF} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {safeFunIds : List FunDeclId}
    (lc : LinkedCharonCrate T GF Eff pc sglob tbl TermPost MSpecs krate safeFunIds)
    {mainFn : MiniRust.Function} {mainName : FnName}
    (hkey : tbl.fnOfKey { funId := lc.mainEntry.funId, env := lc.hmain_valid.hvalid.hκ.monoEnv } =
              some mainName)
    (hfn : pc.env.prog.functions.get mainName = some mainFn) :
    sglob.inv ⊢@{IProp GF}
      lfn_spec pc TermPost mainFn
        (aeneasPolyFnSpec MSpecs TermPost lc.hmain_valid.hvalid lc.mainEntry.info lc.mainEntry.hinf
          lc.mainEntry.fModel
          (mainCallBinds TermPost lc.hmain_valid.hvalid lc.mainEntry.info lc.hmain_inputs)
          lc.hmain_valid.hadt lc.fnEnv.opaqueSpec) := by
  refine lc.allSpecsSound.trans ?_
  exact CrateFnSpecsCharon.lookup_safe pc tbl TermPost MSpecs krate lc.fnEnv
    lc.hmain_in lc.hmain_valid.hvalid lc.hmain_instValid
    (mainCallBinds TermPost lc.hmain_valid.hvalid lc.mainEntry.info lc.hmain_inputs)
    hkey hfn lc.hmain_valid.hadt

/-- Package `wpWith ... (lc.main_itree ()) ...` + `sglob.inv` into `(aeneasPolyFnSpec ...).Pre`
    at `NaPool γt (↑unsyncN)` and `lfn_spec` ready for `M79` (`AeneasAdequacy`). -/
theorem LinkedCharonCrate.main_pre_and_spec
    {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc} {tbl : MiniRust.Poly.MonoTables}
    {TermPost : TerminationInfo → IProp GF} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {safeFunIds : List FunDeclId}
    (lc : LinkedCharonCrate T GF Eff pc sglob tbl TermPost MSpecs krate safeFunIds)
    {mainFn : MiniRust.Function} {mainName : FnName}
    (hkey : tbl.fnOfKey { funId := lc.mainEntry.funId, env := lc.hmain_valid.hvalid.hκ.monoEnv } =
              some mainName)
    (hfn : pc.env.prog.functions.get mainName = some mainFn)
    (γt : LLBCThreadId) :
    let binds := mainCallBinds TermPost lc.hmain_valid.hvalid lc.mainEntry.info lc.hmain_inputs
    let mainSpec := aeneasPolyFnSpec MSpecs TermPost lc.hmain_valid.hvalid lc.mainEntry.info
      lc.mainEntry.hinf lc.mainEntry.fModel binds lc.hmain_valid.hadt lc.fnEnv.opaqueSpec
    sglob.inv ∗ NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost (lc.main_itree ())
        (fun () => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) ⊢@{IProp GF}
      lfn_spec pc TermPost mainFn mainSpec ∗
      mainSpec.Pre γt [] ∗
      (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) := by
  intro binds mainSpec
  iintro ⟨Hsglob, Hpool, Hwp_main⟩
  ihave #Hspec := lc.main_lfn_spec hkey hfn $$ Hsglob
  isplitr; · iexact Hspec
  isplitl [Hpool Hwp_main]
  · unfold mainSpec aeneasPolyFnSpec aeneasSigFnSpec
    isplitr
    · iapply (mainCallBinds_ownCallArgs TermPost lc.hmain_valid.hvalid lc.fnEnv.opaqueSpec
        lc.mainEntry.info lc.hmain_inputs γt)
    isplitl [Hpool]; · iexact Hpool
    dsimp only [binds, mainCallBinds]
    have hu : lc.hmain_valid.hvalid.ctx.carrier lc.mainEntry.info.sig.output = Unit := by
      rw [lc.hmain_output]; exact lc.hmain_valid.hvalid.ctx.carrier_tuple []
    have hret_t :
        (if lc.mainEntry.info.sig.hasNonStaticMutSignature then
          lc.hmain_valid.hvalid.ctx.carrier lc.mainEntry.info.sig.output ×
          BackClosureTuple Eff krate lc.mainEntry.fd lc.hmain_valid.hvalid.ctx.tyCarriers
            lc.hmain_valid.hvalid.ctx.constVals lc.hmain_valid.hvalid.ctx.dicts
            lc.mainEntry.info lc.hmain_valid.hvalid.ctx.adtMap
        else lc.hmain_valid.hvalid.ctx.carrier lc.mainEntry.info.sig.output) = Unit := by
      simp only [lc.hmain_noMut, Bool.false_eq_true, ↓reduceIte]
      exact hu
    have hmodel' :
        ∀ {A B : Type} (hA1 hA2 : A = B) (x : A), cast hA1 x = cast hA2 x := by
      intro _ _ _ _ _; rfl
    have harg_cast :
        ∀ {A B : Type} (h1 h2 : B = A) (f : A → _root_.ITree.ITree (termE ⊕ₑ Eff)
          (ReturnAndBackTuple Eff krate lc.mainEntry.fd lc.hmain_valid.hvalid.ctx.tyCarriers
            lc.hmain_valid.hvalid.ctx.constVals lc.hmain_valid.hvalid.ctx.dicts
            lc.mainEntry.adtMap lc.mainEntry.aliasFuel)) (b : B),
          f (cast h1 b) = f (cast h2 b) := by
      intro _ _ _ _ _ _; rfl
    have htree_eq :
        cast (lc_itree_returnAndBack_eq_of_hinf (hvalid := lc.hmain_valid.hvalid) lc.mainEntry.hinf lc.hmain_valid.hadt)
          (lc.mainEntry.fModel lc.hmain_valid.hvalid.ctx.tyCarriers lc.hmain_valid.hvalid.ctx.constVals
            lc.hmain_valid.hvalid.ctx.layouts lc.hmain_valid.hvalid.ctx.dicts
            (cast (lc_paramTuple_eq_of_hinf (hvalid := lc.hmain_valid.hvalid) lc.mainEntry.hinf lc.hmain_valid.hadt).symm
              (mainCallBinds TermPost lc.hmain_valid.hvalid lc.mainEntry.info lc.hmain_inputs).a_args)) =
        cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_t.symm) (lc.main_itree ()) :=
      lc.hmain_model.trans (hmodel' _ _ _)
    have hgoal_tree :
        ∀ (hOut : _root_.ITree.ITree (termE ⊕ₑ Eff)
            (ReturnAndBackTuple Eff krate lc.mainEntry.fd lc.hmain_valid.hvalid.ctx.tyCarriers
              lc.hmain_valid.hvalid.ctx.constVals lc.hmain_valid.hvalid.ctx.dicts
              lc.mainEntry.adtMap lc.mainEntry.aliasFuel) =
          _root_.ITree.ITree (termE ⊕ₑ Eff)
            (if lc.mainEntry.info.sig.hasNonStaticMutSignature then
              lc.hmain_valid.hvalid.ctx.carrier lc.mainEntry.info.sig.output ×
              BackClosureTuple Eff krate lc.mainEntry.fd lc.hmain_valid.hvalid.ctx.tyCarriers
                lc.hmain_valid.hvalid.ctx.constVals lc.hmain_valid.hvalid.ctx.dicts
                lc.mainEntry.info lc.hmain_valid.hvalid.ctx.adtMap
            else lc.hmain_valid.hvalid.ctx.carrier lc.mainEntry.info.sig.output))
          (hIn : ParamTuple krate lc.mainEntry.fd lc.hmain_valid.hvalid.ctx.tyCarriers
            lc.hmain_valid.hvalid.ctx.constVals lc.hmain_valid.hvalid.ctx.dicts
            lc.mainEntry.adtMap lc.mainEntry.aliasFuel =
            rightProdType (lc.mainEntry.info.sig.inputs.map lc.hmain_valid.hvalid.ctx.carrier))
          (hInp : rightProdType (List.map lc.hmain_valid.hvalid.ctx.carrier []) =
            rightProdType (lc.mainEntry.info.sig.inputs.map lc.hmain_valid.hvalid.ctx.carrier)),
          wpWith (MSpecs γt) ⊤ TermPost (lc.main_itree ())
            (fun () => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost
            (cast hOut
              (lc.mainEntry.fModel lc.hmain_valid.hvalid.ctx.tyCarriers lc.hmain_valid.hvalid.ctx.constVals
                lc.hmain_valid.hvalid.ctx.layouts lc.hmain_valid.hvalid.ctx.dicts
                (cast hIn.symm (cast hInp ()))))
            (fun _ => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) := by
      intro hOut hIn hInp
      have heq_t :
          cast hOut
            (lc.mainEntry.fModel lc.hmain_valid.hvalid.ctx.tyCarriers lc.hmain_valid.hvalid.ctx.constVals
              lc.hmain_valid.hvalid.ctx.layouts lc.hmain_valid.hvalid.ctx.dicts
              (cast hIn.symm (cast hInp ()))) =
          cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_t.symm) (lc.main_itree ()) :=
        (hmodel' hOut _ _).trans ((congrArg (cast _) (harg_cast hIn.symm _ _ _)).trans htree_eq)
      rw [heq_t]
      have htr :
          ∀ (T_out : Type) (h : Unit = T_out),
            wpWith (MSpecs γt) ⊤ TermPost (lc.main_itree ())
              (fun () => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost
              (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) (lc.main_itree ()))
              (fun (_ : T_out) => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) := by
        intro _ h; cases h; exact .rfl
      exact htr _ hret_t.symm
    iapply (hgoal_tree
      (lc_itree_returnAndBack_eq_of_hinf (hvalid := lc.hmain_valid.hvalid) lc.mainEntry.hinf lc.hmain_valid.hadt)
      (lc_paramTuple_eq_of_hinf (hvalid := lc.hmain_valid.hvalid) lc.mainEntry.hinf lc.hmain_valid.hadt)
      (congrArg (fun l => rightProdType (l.map lc.hmain_valid.hvalid.ctx.carrier)) lc.hmain_inputs.symm))
    iexact Hwp_main
  · iintro %rv Hpost
    iapply (mainCallBinds_post_to_exit MSpecs TermPost lc.hmain_valid.hvalid lc.fnEnv.opaqueSpec
      lc.mainEntry.info lc.mainEntry.hinf lc.mainEntry.fModel lc.hmain_valid.hadt
      lc.hmain_inputs γt rv) $$ Hpost

/-- Compose `StaticGlobalInitBundle.alloc` (`∃ sglob`, `0` laters) with a crate linker
    `hlink : ∀ sglob, ... → LinkedCharonCrate ...` and `LinkedCharonCrate.main_pre_and_spec`,
    packaging `(mainSpec, lfn_spec, Pre, Post)` in the exact `|={⊤}=>` shape consumed by
    `AeneasAdequacy.aeneas_imported_crate_adequacy_{gen,x86_64}` (`[P2-LC-1]`). -/
theorem StaticGlobalInitBundle.to_main_init
    {pc : ProgCtx T} {prog : MiniRust.Program} {γt : LLBCThreadId}
    (gb : StaticGlobalInitBundle T GF Eff pc prog γt (↑unsyncN))
    {tbl : MiniRust.Poly.MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {safeFunIds : List FunDeclId}
    {mainFunId : FunDeclId} {mainName : FnName} {mainFn : MiniRust.Function}
    (hMainKey : tbl.fnOfKey
      { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
      some mainName)
    (hMainFn : pc.env.prog.functions.get mainName = some mainFn)
    (mainItree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (hlink : ∀ (sglob : StaticGlobalEnv T GF Eff pc),
      AllLiteralSpecsMatch gb.litSpecs (sglob.entries.take gb.litSpecs.length) →
      AllLazySpecsMatch gb.lazySpecs (sglob.entries.drop gb.litSpecs.length) →
      sglob.LoansNodup →
      sglob.lockN = gb.lockN →
      sglob.lockName? = gb.lockName? →
      sglob.prom4Cfg? = gb.prom4Cfg? →
      Σ (lc : LinkedCharonCrate T GF Eff pc sglob tbl TermPost MSpecs krate safeFunIds),
        PLift (lc.mainEntry.funId = mainFunId ∧ lc.main_itree = mainItree)) :
    listSep (global_init_res T pc.env) prog.globals.entries ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (mainItree ())
      (fun () => iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) ⊢@{IProp GF}
      |={⊤}=> ∃ (mainSpec : LFnSpec GF),
        lfn_spec pc TermPost mainFn mainSpec ∗
        mainSpec.Pre γt [] ∗
        (∀ rv, mainSpec.Post γt rv -∗
          |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) := by
  iintro ⟨Hglobs, Hpool, Hwp⟩
  imod gb.alloc $$ [Hglobs Hpool] with ⟨%sglob, %⟨hlit, hlazy, hnd, hlockN, hlockNm, hprom⟩, Hsglob, Hpool', _⟩
  · iframe Hglobs Hpool
  obtain ⟨lc, ⟨hmain_id, hmain_tree⟩⟩ := hlink sglob hlit hlazy hnd hlockN hlockNm hprom
  have hkey :
      tbl.fnOfKey { funId := lc.mainEntry.funId, env := lc.hmain_valid.hvalid.hκ.monoEnv } =
        some mainName := by
    rw [hmain_id, lc.hmain_valid.hmono_emp]
    exact hMainKey
  irevert Hwp
  rw [← hmain_tree]
  iintro Hwp
  ihave ⟨Hspec, Hpre, Hpost⟩ := lc.main_pre_and_spec hkey hMainFn γt $$ [Hsglob Hpool' Hwp]
  · iframe Hsglob Hpool' Hwp
  imodintro
  iexists _
  iframe Hspec Hpre Hpost

end LinkedCrateDefs

end Aeneas.IrisWP
