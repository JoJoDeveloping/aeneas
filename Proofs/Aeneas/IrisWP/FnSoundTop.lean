/-
  Wave-3C Top-Level Verification Theorem: Mode-1, Mode-2, & Whole-Crate Mutual Löb Soundness
  (`Aeneas.IrisWP.FnSoundTop`, Milestone `M66`).

  Covers:
  1. `fn_sound_of_borrowChecks` & `fn_sound_charon_poly` (Mode 1 — universal polymorphic verification).
  2. `BorrowChecksCharonGen.ofNested2Cert` & `fn_sound_charon_mode2` (Mode 2 — nested borrow-bearing
     type-parameter substitution via `Gen.substGSymFunSig` / `Gen.Nested2LoweredCert`).
  3. `CrateVerificationBundle` & `crateFnSpecsCharon_sound` (whole-crate mutual Löb fixpoint via
     `CrateFnSpecsCharon_loeb`, simultaneously verifying mutually recursive `safeFns`, `externFns`,
     `mode2Fns`, `dropGlues`, `shallowBoxDrops`, and `rawUnsafeSpecs`).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.Stdlib.BoxOpsWP
import Proofs.Aeneas.Sym.Gen.GenNestedTvarTop
import Proofs.LLBC.AstWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure & Iris Helpers (`wpWith`, `evalFinalRetAndBacks`, & `ValidHiInst` Adapters) -/

section Helpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Universe-monomorphic cast composition lemma avoiding dependency on library `cast_cast` names. -/
private theorem fnTop_cast_cast {α β γ : Type} (h₁ : α = β) (h₂ : β = γ) (x : α) :
    cast h₂ (cast h₁ x) = cast (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

private theorem initSymDag_inferSigSlots_eq {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {initRes : InitSymResult}
    (h : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state) :
    inferSigSlots? krate aliasFuel fd = some initRes.info := by
  have aux : ∀ info mainIds pipeIds ext extP pvs st,
      InitSymDag krate fd aliasFuel info mainIds pipeIds ext extP pvs st →
      inferSigSlots? krate aliasFuel fd = some info := fun _ _ _ _ _ _ _ h' => by
    cases h' with | mk hsig => exact hsig
  exact aux _ _ _ _ _ _ _ h

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Transport `wpWith` cleanly across a return-type equality cast on an `ITree`. -/
private theorem wpWith_cast {α β : Type} (h : α = β)
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) t) Φ =
      wpWith MSpecs M TermPost t (fun a => Φ (cast h a)) := by
  subst h; rfl

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Eliminate `wpWith ... (Aeneas.ITree.ub msg) Φ` into `|={⊤}=> ⌜False⌝` under `hNoUb`. -/
theorem fnTop_wpWith_ub_elim (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Φ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Φ ⊢@{IProp GF} |={⊤}=> ⌜False⌝ := by
  rw [wpWith_ub]
  iintro >Hub
  ihave %hf := hNoUb msg $$ Hub
  exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Lift `|={⊤}=> P` into `LUpd1 κ γt γf ⊤ F P`. -/
theorem fnTop_LUpd1_of_fupd {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {F : CoPset} {P : IProp GF} :
    (|={⊤}=> P) ⊢@{IProp GF} LUpd1 κ γt γf ⊤ F P := by
  iintro Hupd
  iapply (LUpd_fupd κ γt γf ⊤ ⊤ F)
  imod Hupd; imodintro; iexact Hupd

/-- Canonical `CharonStateCtx` constructed directly from `hvalid : ValidHiInst ... l1Env`
    with zero carrier or codec casts (`sc.ctx = hvalid.ctx`, `sc.env = hvalid.env`,
    `sc.bridge = hvalid.bridge`, `sc.sglobSig = l1Env.sglobOf ...`). -/
def CharonStateCtx.ofValidHiInst
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hstd : hvalid.ctx = hvalid.stdCtx)
    (opaqueAdts : List TypeDeclId) (ext : ExtSigEnv)
    (sglob : StaticGlobalEnv T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (localTy? : LocalId → Option SymTy)
    (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) :
    CharonStateCtx T GF Eff pc krate fd where
  opaqueAdts := opaqueAdts
  ext        := ext
  env        := hvalid.env
  henv_krate := hvalid.henv_krate
  ctx        := hvalid.ctx
  bridge     := hvalid.bridge
  sglob      := sglob
  sglobSig   := hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
  MSpecs     := MSpecs
  localTy?   := localTy?
  localPty?  := localPty?
  argCount   := argCount
  dropRoot?  := none

private abbrev fnTopStdCtx {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (adtCodec : AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64))
    (copyOracle : SymTy → Bool) : PolyTyCtx Eff krate fd :=
  { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts, dicts := dicts,
    adtMap := adtMap, aliasFuel := aliasFuel, adtCodec := adtCodec, copyOracle := copyOracle }

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem fnTop_eval_body_args {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {tyCarriers : Fin fd.generics.numTypes → Type}
    {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtCodec : AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64)}
    {copyOracle : SymTy → Bool}
    {ctx sc_ctx : PolyTyCtx Eff krate fd}
    {opaqueAdts : List TypeDeclId} {initRes : InitSymResult}
    {info : InferredSigSlots} (_hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hstd : ctx = { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts, dicts := dicts,
                    adtMap := adtMap, aliasFuel := aliasFuel, adtCodec := adtCodec, copyOracle := copyOracle })
    (hsc : sc_ctx = ctx)
    {sglobSig : StaticGlobalSig Eff krate fd
      { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts, dicts := dicts,
        adtMap := adtMap, aliasFuel := aliasFuel, adtCodec := adtCodec, copyOracle := copyOracle }}
    (hinfI : inferSigSlots? krate aliasFuel fd = some initRes.info)
    (a_args_spec : rightProdType (info.sig.inputs.map ctx.carrier))
    (env₀ : SymExecEnv sc_ctx)
    (hio : (@cast (SymExecEnv sc_ctx) (SymExecEnv ctx) (congrArg SymExecEnv hsc) env₀).innerOrigin = id)
    (hused : ∀ ℓ ∈ initRes.state.allLoans,
      ℓ ∈ (@cast (SymExecEnv sc_ctx) (SymExecEnv ctx) (congrArg SymExecEnv hsc) env₀).usedOrigins)
    (hbacks : (@cast (SymExecEnv sc_ctx) (SymExecEnv ctx) (congrArg SymExecEnv hsc) env₀).backs =
      initParamBacks ctx initRes)
    (h_args_eq :
      rightProdType (info.sig.inputs.map ctx.carrier) =
        ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
    (hparam :
      InitParamEnv krate opaqueAdts ctx
        (hstd.symm ▸ sglobSig) initRes.state initRes.info initRes.paramVals
        (cast (by rw [Option.some.inj (hinfI.symm.trans _hinf)]) a_args_spec)
        (@cast (SymExecEnv sc_ctx) (SymExecEnv ctx) (congrArg SymExecEnv hsc) env₀).vals)
    (h_param_std :
      ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel =
        rightProdType (initRes.info.sig.inputs.map
          (PolyTyCtx.mk tyCarriers constVals layouts dicts adtMap 64 aliasFuel adtCodec copyOracle).carrier)) :
    let e_std := @cast (SymExecEnv sc_ctx)
      (SymExecEnv (PolyTyCtx.mk tyCarriers constVals layouts dicts adtMap 64 aliasFuel adtCodec copyOracle))
      (congrArg SymExecEnv (hsc.trans hstd)) env₀
    let a_std : ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel :=
      @cast (ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
        (ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel)
        (by rw [hstd])
        (@cast (rightProdType (info.sig.inputs.map ctx.carrier))
          (ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
          h_args_eq a_args_spec)
    e_std.innerOrigin = id ∧
    (∀ ℓ ∈ initRes.state.allLoans, ℓ ∈ e_std.usedOrigins) ∧
    e_std.backs = initParamBacks
      (PolyTyCtx.mk tyCarriers constVals layouts dicts adtMap 64 aliasFuel adtCodec copyOracle) initRes ∧
    InitParamEnv krate opaqueAdts
      (PolyTyCtx.mk tyCarriers constVals layouts dicts adtMap 64 aliasFuel adtCodec copyOracle)
      sglobSig initRes.state initRes.info initRes.paramVals (cast h_param_std a_std) e_std.vals := by
  cases hstd; cases hsc
  refine ⟨hio, hused, hbacks, ?_⟩
  have hcast_p :
      @cast (ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel) _ h_param_std
        (@cast (ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel) _ (by rfl)
          (@cast (rightProdType (info.sig.inputs.map
              (PolyTyCtx.mk tyCarriers constVals layouts dicts adtMap 64 aliasFuel adtCodec copyOracle).carrier))
            (ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel) h_args_eq a_args_spec)) =
      cast (by rw [Option.some.inj (hinfI.symm.trans _hinf)]) a_args_spec := by
    refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
  rw [hcast_p]
  exact hparam

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_fModel_heq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {tyCarriers : Fin fd.generics.numTypes → Type}
    {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtCodec : AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64)}
    {copyOracle : SymTy → Bool}
    {ctx : PolyTyCtx Eff krate fd} {info : InferredSigSlots}
    (hstd : ctx = { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts, dicts := dicts,
                    adtMap := adtMap, aliasFuel := aliasFuel, adtCodec := adtCodec, copyOracle := copyOracle })
    (fModel : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (a_args_spec : rightProdType (info.sig.inputs.map ctx.carrier))
    (h_args_eq :
      rightProdType (info.sig.inputs.map ctx.carrier) =
        ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
    (q :
      rightProdType (List.map ctx.carrier info.sig.inputs) =
        ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel) :
    HEq (fModel ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts (cast q a_args_spec))
      (fModel tyCarriers constVals layouts dicts
        (@cast (ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
          (ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel)
          (by rw [hstd])
          (@cast (rightProdType (info.sig.inputs.map ctx.carrier))
            (ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
            h_args_eq a_args_spec))) := by
  cases hstd
  exact heq_of_eq (congrArg (fModel _ _ _ _)
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))

private theorem fnTop_bind_match_congr {E : _root_.ITree.Effect.{0}} {A B : Type}
    (t₁ t₂ : _root_.ITree.ITree E A) (k₁ k₂ : A → _root_.ITree.ITree E B)
    (ht : t₁ = t₂) (hk : ∀ x, k₁ x = k₂ x) :
    (t₁ >>= k₁) = (t₂ >>= k₂) := by
  subst ht; exact congrArg (t₁ >>= ·) (funext hk)

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_heq_wp_aux {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {stdCtx ctx : PolyTyCtx Eff krate fd}
    (hstd : ctx = stdCtx)
    (fModel : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    {info : InferredSigSlots}
    (a_args : rightProdType (info.sig.inputs.map ctx.carrier))
    (h_args_eq :
      rightProdType (info.sig.inputs.map ctx.carrier) =
        ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
    {body : _root_.ITree.ITree (termE ⊕ₑ Eff)
      (ReturnAndBackTuple Eff krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts
        stdCtx.adtMap stdCtx.aliasFuel)}
    (hmodel :
      HEq (fModel stdCtx.tyCarriers stdCtx.constVals stdCtx.layouts stdCtx.dicts
        (@cast (ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
          (ParamTuple krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts adtMap aliasFuel)
          (by rw [hstd])
          (@cast (rightProdType (info.sig.inputs.map ctx.carrier))
            (ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
            h_args_eq a_args))) body)
    (h1 :
      ReturnAndBackTuple Eff krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts
          stdCtx.adtMap stdCtx.aliasFuel =
        ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
    (h2 :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
          (ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel) =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
          else ctx.carrier info.sig.output))
    (p :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
          (ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel) =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
          else ctx.carrier info.sig.output))
    (q :
      rightProdType (List.map ctx.carrier info.sig.inputs) =
        ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel) :
    cast p (fModel ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts (cast q a_args)) =
      cast h2 (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h1) body) := by
  cases hstd
  have hfm :
      HEq (fModel stdCtx.tyCarriers stdCtx.constVals stdCtx.layouts stdCtx.dicts (cast q a_args))
        (fModel stdCtx.tyCarriers stdCtx.constVals stdCtx.layouts stdCtx.dicts
          (@cast (ParamTuple krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts adtMap aliasFuel)
            (ParamTuple krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts adtMap aliasFuel)
            (by rfl)
            (@cast (rightProdType (info.sig.inputs.map stdCtx.carrier))
              (ParamTuple krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts adtMap aliasFuel)
              h_args_eq a_args))) :=
    heq_of_eq (congrArg (fModel _ _ _ _)
      (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
  exact eq_of_heq
    ((cast_heq p _).trans (hfm.trans (hmodel.trans
      ((cast_heq (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h1) body).symm.trans
        (cast_heq h2 _).symm))))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_symEval_transport {krate : Crate} {fd : FunDecl}
    {opaqueAdts opaqueAdts' : List TypeDeclId}
    {sc_ctx stdCtx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd sc_ctx}
    {sglobStd : StaticGlobalSig Eff krate fd stdCtx}
    {dropOracle callOracle dropOut callOut : _} {argCount argCount' : Nat}
    {Ω₀ Ω_end : SymState} {stmts stmts' : List MiniRust.LLBC.Statement}
    {it : SymExecEnv stdCtx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv stdCtx))}
    {it_sc : SymExecEnv sc_ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc_ctx))}
    (hsc : sc_ctx = stdCtx)
    (hsglob : HEq sglobSig sglobStd)
    (hopq : opaqueAdts' = opaqueAdts)
    (harg : argCount' = argCount)
    (hstmts : stmts' = stmts)
    (hdrop : dropOut = hsc.symm ▸ dropOracle)
    (hcall : callOut = hsc.symm ▸ callOracle)
    (hit_sc : ∀ env, it_sc env = cast (by rw [hsc]) (it (cast (by rw [hsc]) env)))
    (hev : SymEvalStmtsCharon krate opaqueAdts stdCtx sglobStd dropOracle callOracle argCount Ω₀ stmts
      (SymPost.ofRet Ω_end) it) :
    SymEvalStmtsCharon krate opaqueAdts' sc_ctx sglobSig
      dropOut callOut argCount' Ω₀ stmts' (SymPost.ofRet Ω_end) it_sc := by
  have h : it_sc = fun env => cast (by rw [hsc]) (it (cast (by rw [hsc]) env)) := funext hit_sc
  rw [h, hdrop, hcall]
  subst hsc hsglob hopq harg hstmts
  exact hev

private theorem fnTop_ub_cast_eq {Eff : _root_.ITree.Effect.{0}} {A B : Type}
    (h : A = B) (msg : String) :
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) (Aeneas.ITree.ub msg) =
      Aeneas.ITree.ub msg := by
  subst h; rfl

private theorem fnTop_itree_cast_irrel {Eff : _root_.ITree.Effect.{0}} {A B : Type}
    (h₁ h₂ : A = B) (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A) :
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h₁) t =
      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h₂) t := by
  subst h₁; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_finalRetExtract_transport {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId}
    {ctx stdCtx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {sglobStd : StaticGlobalSig Eff krate fd stdCtx}
    {Ω_end : SymState} {contract : FinalSymContract}
    {valOf : SymExecEnv stdCtx → Option (stdCtx.carrier contract.info.sig.output)}
    {valOf_ctx : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output)}
    (hstd : ctx = stdCtx)
    (hsglob : sglob = hstd.symm ▸ sglobStd)
    (hval : valOf_ctx = cast (congrArg (fun c : PolyTyCtx Eff krate fd =>
      SymExecEnv c → Option (c.carrier contract.info.sig.output)) hstd.symm) valOf)
    (hret : FinalRetExtract krate opaqueAdts fd stdCtx sglobStd Ω_end contract valOf) :
    FinalRetExtract krate opaqueAdts fd ctx sglob Ω_end contract valOf_ctx := by
  subst hstd hsglob hval
  exact hret

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_ret_match_cast_eq {krate : Crate} {fd : FunDecl}
    {ctx sc_ctx : PolyTyCtx Eff krate fd} (hsc : sc_ctx = ctx)
    (env_end : SymExecEnv sc_ctx)
    {A B C : Type} (h1 : A = B) (h2 : B = C)
    (f : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) A)
    (ub_t : _root_.ITree.ITree (termE ⊕ₑ Eff) B) :
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h2)
      (match cast (congrArg (fun c : PolyTyCtx Eff krate fd => SymExitVal (SymExecEnv c)) hsc)
          (SymExitVal.ret env_end) with
       | .ret e => cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h1) (f e)
       | _ => ub_t) =
      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (h1.trans h2))
        (f (cast (congrArg SymExecEnv hsc) env_end)) := by
  subst hsc h1 h2; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_wpWith_split_body {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {stdCtx ctx sc_ctx : PolyTyCtx Eff krate fd}
    {initRes : InitSymResult} {info : InferredSigSlots}
    (_hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hstd : ctx = stdCtx)
    (hsc : sc_ctx = ctx)
    (hadt : ctx.adtMap = adtMap)
    (hal : stdCtx.aliasFuel = aliasFuel)
    {contract : FinalSymContract}
    (hinfC : inferSigSlots? krate stdCtx.aliasFuel fd = some contract.info)
    {it : SymExecEnv stdCtx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv stdCtx))}
    {valOf : SymExecEnv stdCtx → Option (stdCtx.carrier contract.info.sig.output)}
    (env₀ : SymExecEnv sc_ctx)
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (Φ_ret :
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) → IProp GF)
    (hret_eq1 :
      ReturnAndBackTuple Eff krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts
          stdCtx.adtMap stdCtx.aliasFuel =
        ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel)
    (hret_eq2 :
      ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel =
        if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output)
    {k : SymExitVal (SymExecEnv stdCtx) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (ReturnAndBackTuple Eff krate fd stdCtx.tyCarriers stdCtx.constVals stdCtx.dicts
          stdCtx.adtMap stdCtx.aliasFuel)}
    (hk : ∀ ex, k ex =
      match ex with
      | .ret env_end => evalFinalRetAndBacks krate fd stdCtx initRes contract hinfC valOf env_end
      | _ => Aeneas.ITree.ub "non-return exit in fn body")
    {it_in :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output)}
    (h_it_in :
      it_in =
        cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_eq2)
          (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_eq1)
            (it (@cast (SymExecEnv sc_ctx) (SymExecEnv stdCtx)
              (congrArg SymExecEnv (hsc.trans hstd)) env₀) >>= k))) :
    wpWith MSpecs ⊤ TermPost it_in Φ_ret ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost
        (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff))
            (congrArg (fun c : PolyTyCtx Eff krate fd => SymExitVal (SymExecEnv c)) (hsc.trans hstd).symm))
          (it (@cast (SymExecEnv sc_ctx) (SymExecEnv stdCtx)
            (congrArg SymExecEnv (hsc.trans hstd)) env₀)))
        (fun ex =>
          wpWith MSpecs ⊤ TermPost
            (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_eq2)
              (match cast (congrArg (fun c : PolyTyCtx Eff krate fd => SymExitVal (SymExecEnv c)) hsc) ex with
               | .ret env_end =>
                 cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (by subst hstd; exact hret_eq1))
                   (evalFinalRetAndBacks krate fd ctx initRes contract (by subst hstd; exact hinfC)
                     (cast (by subst hstd; rfl) valOf) env_end)
               | _ => Aeneas.ITree.ub "non-return exit in fn body")) Φ_ret) := by
  have _ := hal
  subst h_it_in hstd hsc
  rw [wpWith_cast hret_eq2, wpWith_cast hret_eq1]
  simp only [cast_eq]
  iintro Hwp
  ihave Hsp := wpWith_bind_inv (it env₀) _ _ $$ Hwp
  iapply (wpWith_wand (MSpecs := MSpecs) (TermPost := TermPost)) $$ [] Hsp
  iintro %ex Hpost
  irevert Hpost; rw [hk ex]; iintro Hpost
  rw [wpWith_cast hret_eq2]
  cases ex <;> dsimp only
  · rw [← fnTop_ub_cast_eq hret_eq1, wpWith_cast hret_eq1]; iexact Hpost
  · rw [← fnTop_ub_cast_eq hret_eq1, wpWith_cast hret_eq1]; iexact Hpost
  · rw [← fnTop_ub_cast_eq hret_eq1, wpWith_cast hret_eq1]; iexact Hpost
  · rw [fnTop_itree_cast_irrel _ hret_eq1, wpWith_cast hret_eq1]
    · iexact Hpost
    · exact hret_eq1

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem fnTop_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun (τ : SymTy) => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
      hvalid.ctx.dicts τ adtMap 64) = hvalid.ctx.carrier := by
  funext x
  unfold PolyTyCtx.carrier
  rw [hadt]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem fnTop_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple
  rw [hinf]
  dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (fnTop_carrier_adtMap_eq hvalid hadt)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem fnTop_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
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
  have hc := congrFun (fnTop_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢
  rw [hadt]

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_returnAndBackTuple_eq_mut
    {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    {info : InferredSigSlots}
    (hinf : inferSigSlots? krate ctx.aliasFuel fd = some info)
    (hmut : info.sig.hasNonStaticMutSignature = true) :
    ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap ctx.aliasFuel =
      (ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) := by
  unfold ReturnAndBackTuple PolyTyCtx.carrier
  rw [hinf]
  simp [hmut]

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fnTop_returnAndBackTuple_eq_nonmut
    {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    {info : InferredSigSlots}
    (hinf : inferSigSlots? krate ctx.aliasFuel fd = some info)
    (hno : info.sig.hasNonStaticMutSignature = false) :
    ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap ctx.aliasFuel =
      ctx.carrier info.sig.output := by
  unfold ReturnAndBackTuple PolyTyCtx.carrier
  rw [hinf]
  simp [hno]

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Reduce `wpWith ... (cast h (evalFinalRetAndBacks ...)) Φ` cleanly after `SymEvalStmtsCharon`
    reaches `.ret env_end`, eliminating `valOf = none` via `hNoUb` and resolving `some a_ret`
    directly to `Φ res_spec` at `info` (`contract.info = info` by `inferSigSlots?` determinism). -/
private theorem evalFinalRetAndBacks_wpWith_elim
    {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult)
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (adtMap : AdtCarrierMap) (hadt : ctx.adtMap = adtMap)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate ctx.aliasFuel fd = some info)
    (contract : FinalSymContract)
    (hinfC : inferSigSlots? krate ctx.aliasFuel fd = some contract.info)
    (valOf : SymExecEnv ctx → Option (ctx.carrier contract.info.sig.output))
    (env_end : SymExecEnv ctx)
    (hretTy :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap ctx.aliasFuel) =
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info adtMap
        else ctx.carrier info.sig.output))
    (Φ :
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info adtMap
      else ctx.carrier info.sig.output) → IProp GF) :
    wpWith MSpecs ⊤ TermPost
        (cast hretTy (evalFinalRetAndBacks krate fd ctx initRes contract hinfC valOf env_end)) Φ ⊢@{IProp GF}
      |={⊤}=> ∃ (a_ret : ctx.carrier contract.info.sig.output)
          (res_spec :
            if info.sig.hasNonStaticMutSignature then
              ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info adtMap
            else ctx.carrier info.sig.output),
        ⌜valOf env_end = some a_ret ∧
          (∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
            ∃ hinf_eq : contract.info = info,
              res_spec = cast (by subst hinf_eq; simp [hadt, hmut])
                (a_ret, synthesizeFinalBackTuple ctx initRes contract env_end)) ∧
          (∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
            ∃ hinf_eq : contract.info = info,
              res_spec = cast (by subst hinf_eq; simp [hno]) a_ret)⌝ ∗
        Φ res_spec := by
  have hinfo_eq : contract.info = info := Option.some.inj (hinfC.symm.trans hinf)
  cases hval : valOf env_end with
  | none =>
    have hret_val_eq :
        ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap ctx.aliasFuel =
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info adtMap
        else ctx.carrier info.sig.output) := by
      unfold ReturnAndBackTuple
      rw [hinf]
      dsimp only [PolyTyCtx.carrier]
      rw [hadt]
    have hcast_eq : hretTy = congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_val_eq := by
      apply Subsingleton.elim
    rw [hcast_eq, wpWith_cast hret_val_eq]
    simp only [evalFinalRetAndBacks, hval]
    iintro Hwp
    ihave Hfalse := fnTop_wpWith_ub_elim MSpecs TermPost hNoUb "missing sym ret"
      (fun a => Φ (cast hret_val_eq a)) $$ Hwp
    imod Hfalse with %hf
    exact False.elim hf
  | some a_ret =>
    subst adtMap
    have hmut_c : contract.info.sig.hasNonStaticMutSignature = info.sig.hasNonStaticMutSignature := by
      rw [hinfo_eq]
    have hret_val_eq :
        ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap ctx.aliasFuel =
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output) := by
      unfold ReturnAndBackTuple
      rw [hinf]
    have hcast_eq : hretTy = congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hret_val_eq := by
      apply Subsingleton.elim
    rw [hcast_eq, wpWith_cast hret_val_eq]
    simp only [evalFinalRetAndBacks, hval]
    by_cases hmut : info.sig.hasNonStaticMutSignature = true
    · have hmut' : contract.info.sig.hasNonStaticMutSignature = true := hmut_c.trans hmut
      simp only [hmut', ↓reduceDIte, wpWith_pure]
      iintro Hupd
      imod Hupd with Hφ
      imodintro
      let r_raw := cast
        (fnTop_returnAndBackTuple_eq_mut ctx hinfC hmut').symm
        (a_ret, synthesizeFinalBackTuple ctx initRes contract env_end)
      let r_spec := cast hret_val_eq r_raw
      iexists a_ret, r_spec
      isplitr
      · ipureintro
        refine ⟨rfl, ?_, ?_⟩
        · intro _
          refine ⟨hinfo_eq, ?_⟩
          subst hinfo_eq
          dsimp only [r_spec, r_raw]
          exact (fnTop_cast_cast _ hret_val_eq _).trans (by
            have heq : (by simp [hmut'] :
                (ctx.carrier contract.info.sig.output ×
                  BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap) =
                if contract.info.sig.hasNonStaticMutSignature = true then
                  ctx.carrier contract.info.sig.output ×
                    BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap
                else ctx.carrier contract.info.sig.output) =
                (fnTop_returnAndBackTuple_eq_mut ctx hinfC hmut').symm.trans hret_val_eq := by
              apply Subsingleton.elim
            rw [heq])
        · intro hno; cases hno
      · iexact Hφ
    · have hno : info.sig.hasNonStaticMutSignature = false := Bool.eq_false_iff.mpr hmut
      have hno' : contract.info.sig.hasNonStaticMutSignature = false := hmut_c.trans hno
      simp only [hno', Bool.false_eq_true, ↓reduceDIte, wpWith_pure]
      iintro Hupd
      imod Hupd with Hφ
      imodintro
      let r_raw := cast
        (fnTop_returnAndBackTuple_eq_nonmut ctx hinfC hno').symm
        a_ret
      let r_spec := cast hret_val_eq r_raw
      iexists a_ret, r_spec
      isplitr
      · ipureintro
        refine ⟨rfl, ?_, ?_⟩
        · intro hm; cases hm
        · intro _
          refine ⟨hinfo_eq, ?_⟩
          subst hinfo_eq
          dsimp only [r_spec, r_raw]
          exact (fnTop_cast_cast _ hret_val_eq _).trans (by
            have heq : (by simp [hno'] :
                ctx.carrier contract.info.sig.output =
                if contract.info.sig.hasNonStaticMutSignature = true then
                  ctx.carrier contract.info.sig.output ×
                    BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts contract.info ctx.adtMap
                else ctx.carrier contract.info.sig.output) =
                (fnTop_returnAndBackTuple_eq_nonmut ctx hinfC hno').symm.trans hret_val_eq := by
              apply Subsingleton.elim
            rw [heq])
      · iexact Hφ

end Helpers

/-! ## Section 2: Parametric Body Execution & `M64` Init/Final Contracts -/

section ParametricContracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Abstract Wave-3C statement-list soundness contract (discharged by `M59..M63` for
    `SymEvalStmtsCharon`), parameterized by `hvalid` and `sc` cleanly. -/
def SymEvalStmtsSoundHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel) : Prop :=
  ∀ (ci : AstCallerInfo T ac)
    (fr₀ : StackFrame (BasicMem T))
    (st₀ : AstState T ac ci ac.sb.body.statements)
    (Ω₀ Ω_end : SymState)
    (env₀ : SymExecEnv sc.ctx)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees),
    ac.krate = krate →
    ac.fd = fd →
    sc.env.hκ.toInstCtx = ac.κ →
    SymEvalStmtsCharon krate sc.opaqueAdts sc.ctx sc.sglobSig
      ((hsc_ctx.trans hcallees.hstd).symm ▸
        callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      ((hsc_ctx.trans hcallees.hstd).symm ▸
        callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      ac.sb.argCount
      Ω₀ ac.sb.body.statements (SymPost.ofRet Ω_end) it →
    StateWF krate sc.opaqueAdts sc.ext Ω₀ →
    sc.MSpecs = MSpecs →
    □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv -∗
    CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ env₀ -∗
    NaPool ci.γt (↑unsyncN) -∗
    wpWith (MSpecs ci.γt) ⊤ TermPost (it env₀) Φ_ex -∗
    (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
       (st_ret : AstState T ac ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
       (laPost_r : LAstPost T GF),
      ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
        fr_end.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
      CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end -∗
      NaPool ci.γt (↑unsyncN) -∗
      Φ_ex (.ret env_end) -∗
      LAstWP ac ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
    LAstWP ac ci TermPost ci.entryMask ac.sb.body.statements LAstPost.empty st₀

/-- `M64` function entry initialization and exit finalization contract for `BorrowChecksCharonGen`,
    consuming `OwnCallArgs` at entry (via `lfn_wp_of_AstFun_entryReg_ctx`) and discharging
    `last_return_general` + `OwnCallRetAndBacks` at `FinalSymDag` exit. -/
structure FnInitAndFinalHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (info : InferredSigSlots)
    (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  hsc_ctx : sc.ctx = hvalid.ctx
  hstd    : hvalid.ctx = hvalid.stdCtx
  extPin  : IProp GF
  entryInit :
    ∀ (ci : AstCallerInfo T ac)
      (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty))
      (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info),
      arg_ptrs.length = ac.sb.argCount →
      args.length = ac.sb.argCount →
      ∀ (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
          initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state),
      StaticGlobalSigValid initRes.state
        (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) →
      ⊢@{IProp GF}
        OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds ci.γt args -∗
        sc.sglob.inv -∗
        ∃ D : IProp GF,
          ⌜AstEntryDerefAll pc TermPost ci.tid ac.mfn D ac.mfn.args args⌝ ∗
          D ∗
          (∀ (fr0 : StackFrame (BasicMem T))
             (st0 : AstState T ac ci ac.sb.body.statements),
            ⌜st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } ∧
              fr0.func = ac.mfn ∧
              fr0.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
              fr0.extra = () ∧
              List.Perm fr0.locals.entries ((ac.mfn.ret, ret_ptr) :: ac.mfn.args.zip arg_ptrs) ∧
              LLBC.IrisExt.specMapSorted fr0.locals ∧
              (∀ l p, fr0.locals.get l = some p →
                ∃ lid pty, (lid, pty) ∈ ac.pf.locals ∧ l = ⟨mkName lid⟩)⌝ -∗
            AstEntryFrame ac ci ∅ -∗
            live_frame_ret_pts T pc.env fr0 ret_ptr ci.callee_ret_ty -∗
            live_frame_args_pts T pc.env fr0 ac.mfn.args arg_ptrs args -∗
            D -∗
            |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (env₀ : SymExecEnv sc.ctx),
              ⌜let env₀_v : SymExecEnv hvalid.ctx := cast (by rw [hsc_ctx]) env₀
               let hieq : initRes.info = info :=
                 Option.some.inj ((initSymDag_inferSigSlots_eq hinit).symm.trans hinf)
               env₀_v.innerOrigin = id ∧
               (∀ ℓ ∈ initRes.state.allLoans, ℓ ∈ env₀_v.usedOrigins) ∧
               env₀_v.backs = initParamBacks hvalid.ctx initRes ∧
               InitParamEnv krate opaqueAdts hvalid.ctx
                 (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
                 initRes.state initRes.info initRes.paramVals
                 (cast (by rw [hieq]) binds.a_args)
                 env₀_v.vals⌝ ∗
              AstEntryFrame ac ci Ω_rt ∗
              LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
                (iprop(CharonStateInterp sc ci.γt ci.γf fr0 initRes.state env₀ ∗ extPin)))
  finalTeardown :
    ∀ (ci : AstCallerInfo T ac)
      (fr_end : StackFrame (BasicMem T))
      (Ω_end Ω_fin : SymState) (contract : FinalSymContract)
      (valOf : SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output))
      (env_end : SymExecEnv sc.ctx)
      (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
      (a_ret : hvalid.ctx.carrier contract.info.sig.output)
      (res_spec :
        if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
        else hvalid.ctx.carrier info.sig.output),
      fr_end.func = ac.mfn →
      LLBC.IrisExt.specMapSorted fr_end.locals →
      FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract →
      FinalRetExtract krate opaqueAdts fd hvalid.ctx
        (hstd.symm ▸ l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        Ω_end contract valOf →
      (∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
        ∃ hinf_eq : contract.info = info,
          res_spec = cast (by subst hinf_eq; simp [hadt, hmut])
            (a_ret, synthesizeFinalBackTuple hvalid.ctx initRes contract (cast (by rw [hsc_ctx]) env_end))) →
      (∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
        ∃ hinf_eq : contract.info = info,
          res_spec = cast (by subst hinf_eq; simp [hno]) a_ret) →
      valOf (cast (by rw [hsc_ctx]) env_end) = some a_ret →
      CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end -∗
      extPin -∗
      NaPool ci.γt (↑unsyncN) -∗
      LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (ret_val : MrValue)
            (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
            (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)))
            (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc hvalid.ctx)
            (D_ret : IProp GF),
          ⌜List.Perm fr_end.locals.entries ((ac.mfn.ret, ret_local_ptr) :: rest_slots) ∧
            ret_local_ptr.provenance = some (ret_id, ()) ∧
            ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
            ci.callee_ret_ty.Wf T pc.env.prog ∧
            (D_ret ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D_ret }})⌝ ∗
          D_ret ∗
          stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1)
            ret_val ci.callee_ret_ty ∗
          listSep (live_local_slot_res T pc.env ac.mfn) rest_slots ∗
          (D_ret -∗
            NaPool ci.γt (↑unsyncN) ∗
            OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
              binds retCur wirePreds ci.γt (cast (by rw [hadt]) res_spec) ret_val)))

/-- Abstract `M65` drop-glue soundness interface matching `FnSoundDropGlue.crateDropGlue_fn_sound`,
    preventing any circular import while allowing `crateFnSpecsCharon_sound` to link `M65` in 1 line. -/
def DropGlueSoundHyp
    (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (sglob : StaticGlobalEnv T GF Eff pc) (e : CrateDropGlueEntry T GF Eff pc) : Prop :=
  ∀ (mfn : Function) (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF),
    pc.env.prog.functions.get e.fnName = some mfn →
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost mfn (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ)

end ParametricContracts

/-! ## Section 3: Top-Level Mode-1 (`fn_sound_charon_poly`) & Mode-2 (`fn_sound_charon_mode2`) Soundness -/

section TopLevelFnSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Universal polymorphic function soundness theorem for any `fd : FunDecl` certified by
    `BorrowChecksCharonGen`: given `AstFunCtx`, `SymEvalStmtsSoundHyp` (`M59..M63`),
    `FnInitAndFinalHyp` (`M64`), `CalleeSpecsSound`, and `hNoUb`, proves `lfn_wp` at
    `aeneasPolyFnSpec`. -/
theorem fn_sound_of_borrowChecks
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {fModel : PolyFnITreeModel Eff krate fd adtMap aliasFuel}
    {opaqueAdts : List TypeDeclId} {callees : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (bc : BorrowChecksCharonGen krate fd adtMap aliasFuel fModel opaqueAdts callees l1Env)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (hac_krate : ac.krate = krate) (hac_fd : ac.fd = fd)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees)
    (hInitFinal : FnInitAndFinalHyp hvalid opaqueAdts bc.initRes sc ac TermPost MSpecs
      fnEnv.opaqueSpec info hinf hadt) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf fModel binds hadt fnEnv.opaqueSpec) := by
  obtain ⟨hsglob_val, Ω_end, Ω_fin, contract, it, valOf, hsymEval, hfin, hretEx, hmodel⟩ :=
    bc.hcert hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts
  iapply (lfn_wp_of_AstFun_entryReg_ctx ac TermPost
    (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf fModel binds hadt fnEnv.opaqueSpec)
    iprop(sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv))
  intro ci ret_ptr arg_ptrs args hap_len hargs_len
  iintro ⟨#Hsglob, #Hcrate⟩ Hpre
  unfold aeneasPolyFnSpec aeneasSigFnSpec
  icases Hpre with ⟨HcallArgs, Hpool, Hwp_model⟩
  ihave HinitD := hInitFinal.entryInit ci ret_ptr arg_ptrs args binds hap_len hargs_len
    bc.hinit hsglob_val $$ HcallArgs Hsglob
  icases HinitD with ⟨%D, %hDeref, HD, Hrun_entry⟩
  iexists D
  isplitr; · ipureintro; exact hDeref
  isplitl [HD]; · iexact HD
  iintro %fr0 %st0 %hp Hef0 Hret0 Hargs0 HtokRet HD'
  ihave Hentry_upd := Hrun_entry $$ %fr0 %st0 [] Hef0 Hret0 Hargs0 HD'
  · ipureintro; exact hp
  imod Hentry_upd with ⟨%Ω_rt, %env₀, %⟨hio, hused, hbacks, hparam⟩, Hef_rt, Hfinish⟩
  imodintro
  iexists Ω_rt
  isplitl [Hef_rt]; · iexact Hef_rt
  iapply last_lupd'
  have hp_eq : hInitFinal.hstd = hcallees.hstd := Subsingleton.elim _ _
  let stdRaw : PolyTyCtx Eff krate fd :=
    { tyCarriers := hvalid.tyCarriers, constVals := hvalid.constVals, layouts := hvalid.layouts,
      dicts := hvalid.dicts, adtMap := adtMap, aliasFuel := aliasFuel,
      adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts,
      copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts }
  have hstd_raw : hvalid.ctx = stdRaw := hcallees.hstd
  have hsc_raw : sc.ctx = stdRaw := hsc_ctx.trans hstd_raw
  obtain ⟨hio_s, hused_s, hbacks_s, hparam_s⟩ := fnTop_eval_body_args hinf hstd_raw hsc_ctx
    (initSymDag_inferSigSlots_eq bc.hinit) binds.a_args env₀ hio hused hbacks
    (fnTop_paramTuple_eq_of_hinf hinf hadt).symm (hp_eq ▸ hparam)
    (by unfold ParamTuple PolyTyCtx.carrier; rw [initSymDag_inferSigSlots_eq bc.hinit])
  have hmodel_std := hmodel _ _ hio_s hused_s hbacks_s ⟨initSymDag_inferSigSlots_eq bc.hinit, hparam_s⟩ hretEx.hinf
  have hal_eq : hvalid.ctx.aliasFuel = aliasFuel := by
    have hh := hcallees.hstd
    dsimp only [ValidHiInst.stdCtx] at hh
    rw [hh]
  have h_std_to_ctx_ret :
      ReturnAndBackTuple Eff krate fd stdRaw.tyCarriers stdRaw.constVals stdRaw.dicts
          stdRaw.adtMap stdRaw.aliasFuel =
        ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          adtMap aliasFuel := by
    rw [← hstd_raw, hadt, hal_eq]
  have heq_wp :
      ∀ p q,
        cast p (fModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          (cast q binds.a_args)) =
        cast (fnTop_itree_returnAndBack_eq_of_hinf hinf hadt)
          (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_std_to_ctx_ret)
            (it (@cast (SymExecEnv sc.ctx) (SymExecEnv stdRaw)
              (congrArg SymExecEnv hsc_raw) env₀) >>= fun
              | .ret env_end =>
                evalFinalRetAndBacks krate fd stdRaw bc.initRes contract hretEx.hinf valOf env_end
              | _ => Aeneas.ITree.ub "non-return exit in fn body")) := by
    intro p q
    let body_raw :
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (ReturnAndBackTuple Eff krate fd stdRaw.tyCarriers stdRaw.constVals stdRaw.dicts
            stdRaw.adtMap stdRaw.aliasFuel) :=
      (it (@cast (SymExecEnv sc.ctx) (SymExecEnv stdRaw)
        (congrArg SymExecEnv hsc_raw) env₀) >>= fun
        | .ret env_end =>
          evalFinalRetAndBacks krate fd stdRaw bc.initRes contract hretEx.hinf valOf env_end
        | _ => Aeneas.ITree.ub "non-return exit in fn body")
    have hm_raw :
        fModel stdRaw.tyCarriers stdRaw.constVals stdRaw.layouts stdRaw.dicts
          (@cast (ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel)
            (ParamTuple krate fd stdRaw.tyCarriers stdRaw.constVals stdRaw.dicts adtMap aliasFuel)
            (by rw [hstd_raw])
            (@cast (rightProdType (info.sig.inputs.map hvalid.ctx.carrier))
              (ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel)
              (fnTop_paramTuple_eq_of_hinf hinf hadt).symm binds.a_args)) =
        body_raw := by
      rw [hmodel_std]
      exact fnTop_bind_match_congr _ _ _ _ rfl (fun ex => by cases ex <;> rfl)
    exact fnTop_heq_wp_aux (body := body_raw) hstd_raw fModel binds.a_args
      (fnTop_paramTuple_eq_of_hinf hinf hadt).symm (heq_of_eq hm_raw)
      h_std_to_ctx_ret (fnTop_itree_returnAndBack_eq_of_hinf hinf hadt) p q
  irevert Hwp_model; dsimp only; rw [heq_wp _ _]; iintro Hwp_model
  let hstd_sc : hvalid.stdCtx = sc.ctx := (hsc_ctx.trans hcallees.hstd).symm
  let it_sc : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun env => cast (by rw [hsc_raw]) (it (cast (by rw [hsc_raw]) env))
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hpool Hwp_model HtokRet] Hfinish
  iintro ⟨Hcsi0, Hpin⟩
  have hsymEval_sc :
      SymEvalStmtsCharon krate sc.opaqueAdts sc.ctx sc.sglobSig
        (hstd_sc ▸
          callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        (hstd_sc ▸
          callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        ac.sb.argCount bc.initRes.state ac.sb.body.statements (SymPost.ofRet Ω_end) it_sc := by
    have hac_sb : ac.sb = bc.sb := by
      have h1 := ac.hsb; rw [hac_fd, bc.hsb] at h1; exact (Option.some.inj h1).symm
    exact fnTop_symEval_transport
      (dropOracle := callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      (callOracle := callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      (hsc_ctx.trans hcallees.hstd) hsc_sglob hsc_opaque
      (congrArg StructuredBody.argCount hac_sb)
      (congrArg (fun b => b.body.statements) hac_sb)
      rfl rfl (fun _ => rfl) hsymEval
  icases CharonStateInterp_stateWF sc ci.γt ci.γf fr0 bc.initRes.state env₀ $$ Hcsi0 with ⟨%hwf₀, Hcsi0'⟩
  have h_ctx_to_res :
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          adtMap aliasFuel =
        if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
            info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (fnTop_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  have h_eq_split :
      cast (fnTop_itree_returnAndBack_eq_of_hinf hinf hadt)
        (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_std_to_ctx_ret)
          (it (@cast (SymExecEnv sc.ctx) (SymExecEnv stdRaw)
            (congrArg SymExecEnv hsc_raw) env₀) >>= fun
            | .ret env_end =>
              evalFinalRetAndBacks krate fd stdRaw bc.initRes contract hretEx.hinf valOf env_end
            | _ => Aeneas.ITree.ub "non-return exit in fn body")) =
      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ctx_to_res)
        (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_std_to_ctx_ret)
          (it (@cast (SymExecEnv sc.ctx) (SymExecEnv stdRaw)
            (congrArg SymExecEnv hsc_raw) env₀) >>= fun
            | .ret env_end =>
              evalFinalRetAndBacks krate fd stdRaw bc.initRes contract hretEx.hinf valOf env_end
            | _ => Aeneas.ITree.ub "non-return exit in fn body")) :=
    congrArg (fun p => cast p _) (Subsingleton.elim _ _)
  iapply (hStmts ci fr0 st0 bc.initRes.state Ω_end env₀ it_sc _ hsc_ctx hcallees
    hac_krate hac_fd hsc_κ hsymEval_sc hwf₀ hsc_mspecs) $$ Hcrate Hcsi0' Hpool [Hwp_model]
  · iapply (fnTop_wpWith_split_body (initRes := bc.initRes) (it := it) (valOf := valOf)
      hinf hstd_raw hsc_ctx hadt rfl hretEx.hinf env₀
      (MSpecs ci.γt) TermPost binds.Ψ h_std_to_ctx_ret h_ctx_to_res
      (fun ex => by cases ex <;> rfl) h_eq_split)
    iexact Hwp_model
  · iintro %fr_end %deadRest %st_ret %env_end %laPost_r
      %⟨hth_ret, hfr_end_func, hfr_end_sort⟩ Hcsi_end Hpool_end Hwp_ret
    let valOf_ctx : SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output) :=
      cast (congrArg (fun c : PolyTyCtx Eff krate fd => SymExecEnv c → Option (c.carrier contract.info.sig.output))
        hcallees.hstd.symm) valOf
    have hwp_elim := evalFinalRetAndBacks_wpWith_elim hvalid.ctx bc.initRes (MSpecs ci.γt) TermPost hNoUb
      hvalid.ctx.adtMap rfl info (hal_eq.symm ▸ hinf) contract (hal_eq.symm ▸ hretEx.hinf) valOf_ctx
      (cast (congrArg SymExecEnv hsc_ctx) env_end)
      (by unfold ReturnAndBackTuple PolyTyCtx.carrier; rw [hal_eq, hinf]) binds.Ψ
    irevert Hwp_ret
    rw [fnTop_ret_match_cast_eq hsc_ctx env_end
      (by rw [hadt, hal_eq] :
        ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
            hvalid.ctx.adtMap hvalid.ctx.aliasFuel =
          ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
            adtMap aliasFuel)
      h_ctx_to_res
      (fun e => evalFinalRetAndBacks krate fd hvalid.ctx bc.initRes contract (hal_eq.symm ▸ hretEx.hinf)
        (cast (by rw [hstd_raw]) valOf) e)
      (Aeneas.ITree.ub "non-return exit in fn body")]
    have hval_ctx_eq :
        (cast (by rw [hstd_raw]) valOf :
          SymExecEnv hvalid.ctx → Option (hvalid.ctx.carrier contract.info.sig.output)) = valOf_ctx :=
      congrArg (fun q => cast q valOf) (Subsingleton.elim _ _)
    rw [hval_ctx_eq]
    have hty_irrel :
        congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff))
            (Eq.trans (by rw [hadt, hal_eq] :
              ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                  hvalid.ctx.adtMap hvalid.ctx.aliasFuel =
                ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                  adtMap aliasFuel) h_ctx_to_res) =
          (by unfold ReturnAndBackTuple PolyTyCtx.carrier; rw [hal_eq, hinf] :
            _root_.ITree.ITree (termE ⊕ₑ Eff)
              (ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                hvalid.ctx.adtMap hvalid.ctx.aliasFuel) =
            _root_.ITree.ITree (termE ⊕ₑ Eff)
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info
                  hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output)) :=
      Subsingleton.elim _ _
    rw [hty_irrel]
    iintro Hwp_ret
    ihave Hret_fupd := hwp_elim $$ Hwp_ret
    iapply last_fupd
    imod Hret_fupd with ⟨%a_ret, %res_spec, %⟨hval_eq, hmut_spec, hno_spec⟩, Hψ⟩
    imodintro
    iapply last_lupd'
    let res_adt :
        if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
        else hvalid.ctx.carrier info.sig.output :=
      cast (by rw [hadt]) res_spec
    have hmut_adt :
        ∀ hmut : contract.info.sig.hasNonStaticMutSignature = true,
          ∃ hinf_eq : contract.info = info,
            res_adt = cast (by subst hinf_eq; simp [hadt, hmut])
              (a_ret, synthesizeFinalBackTuple hvalid.ctx bc.initRes contract (cast (by rw [hsc_ctx]) env_end)) := by
      intro hmut
      obtain ⟨hinf_eq, hres⟩ := hmut_spec hmut
      refine ⟨hinf_eq, ?_⟩
      exact (congrArg (cast _) hres).trans
        ((fnTop_cast_cast _ _ _).trans (congrArg (fun p => cast p _) (Subsingleton.elim _ _)))
    have hno_adt :
        ∀ hno : contract.info.sig.hasNonStaticMutSignature = false,
          ∃ hinf_eq : contract.info = info,
            res_adt = cast (by subst hinf_eq; simp [hno]) a_ret := by
      intro hno
      obtain ⟨hinf_eq, hres⟩ := hno_spec hno
      refine ⟨hinf_eq, ?_⟩
      exact (congrArg (cast _) hres).trans
        ((fnTop_cast_cast _ _ _).trans (congrArg (fun p => cast p _) (Subsingleton.elim _ _)))
    ihave Htear := hInitFinal.finalTeardown ci fr_end Ω_end Ω_fin contract valOf_ctx env_end binds
      a_ret res_adt hfr_end_func hfr_end_sort hfin
      (fnTop_finalRetExtract_transport hInitFinal.hstd rfl (by rw [hp_eq]) hretEx)
      hmut_adt hno_adt hval_eq
      $$ Hcsi_end Hpin Hpool_end
    iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [Hψ HtokRet] Htear
    iintro ⟨%ret_local_ptr, %ret_val, %ret_id, %ret_sz, %ret_al, %rest_slots, %retCur, %wirePreds,
      %D_ret, %⟨hperm_end, hprov_end, hlay_end, hwf_ret, hDeref_ret⟩,
      HD_ret, Hrtok, Hrpts, Hrest_slots, Hpost_fn⟩
    have hDeref_full :
        iprop(D_ret ∗ binds.Ψ res_spec) ⊢@{IProp GF}
          WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
            langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
            {{ fun () => iprop(D_ret ∗ binds.Ψ res_spec) }} := by
      iintro ⟨HD0, Hψ0⟩
      ihave Hdf := hDeref_ret $$ HD0
      iapply wpi_wand $$ Hdf [Hψ0]
      iintro %u HD'; cases u; iframe HD' Hψ0
    iapply (last_return_general (ctx := ac) (ci := ci) (TermPost := TermPost)
      (F := ci.entryMask)
      (Post := (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf fModel binds hadt fnEnv.opaqueSpec).Post ci.γt)
      CoPset.subseteq_refl fr_end (by rw [hth_ret]; simp) ret_local_ptr ret_val ret_id ret_sz ret_al
      rest_slots iprop(D_ret ∗ binds.Ψ res_spec) hperm_end hprov_end hlay_end hwf_ret hDeref_full)
    isplitl [HD_ret Hψ]; · iframe HD_ret Hψ
    isplitl [Hrtok]; · iexact Hrtok
    isplitl [Hrpts]; · iexact Hrpts
    isplitl [Hrest_slots]; · iexact Hrest_slots
    isplitl [HtokRet]; · unfold aeneasPolyFnSpec aeneasSigFnSpec; dsimp only; iexact HtokRet
    iintro ⟨HD0, Hψ0⟩
    ihave ⟨Hpool_fin, HretBacks⟩ := Hpost_fn $$ HD0
    have hres_id : cast (by rw [hadt]) res_adt = res_spec := by
      dsimp only [res_adt]; rw [fnTop_cast_cast, cast_eq]
    irevert HretBacks; rw [hres_id]; iintro HretBacks
    unfold aeneasPolyFnSpec aeneasSigFnSpec
    dsimp only
    iexists res_spec, retCur, wirePreds
    iframe Hψ0 Hpool_fin HretBacks

/-- Top-level Mode-1 soundness theorem (`fn_sound_charon_poly`) for a `CratePolyFnEntry`:
    links `BorrowChecksCharonGen`, `SymEvalStmtsSoundHyp`, `FnInitAndFinalHyp`, and
    `CalleeSpecsSound` directly into `lfn_wp pc TermPost ac.mfn (aeneasPolyFnSpec ...)`. -/
theorem fn_sound_charon_poly
    {krate : Crate} (e : CratePolyFnEntry Eff krate)
    {opaqueAdts : List TypeDeclId}
    {callees : CalleeSpecTable Eff krate e.fd e.adtMap e.aliasFuel}
    (bc : BorrowChecksCharonGen krate e.fd e.adtMap e.aliasFuel e.fModel opaqueAdts callees e.l1Env)
    (sc : CharonStateCtx T GF Eff pc krate e.fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    (hadt : hvalid.ctx.adtMap = e.adtMap)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hac_krate : ac.krate = krate) (hac_fd : ac.fd = e.fd)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (e.l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees)
    (hInitFinal : FnInitAndFinalHyp hvalid opaqueAdts bc.initRes sc ac TermPost MSpecs
      fnEnv.opaqueSpec e.info e.hinf hadt) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec) :=
  fn_sound_of_borrowChecks bc sc ac tbl MSpecs TermPost hNoUb fnEnv hvalid hadt e.info e.hinf binds
    hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees hStmts hInitFinal

/-! ### Mode-2 Poly-Model Adapter, `Gen.Nested2LoweredCert` Bridge, & `fn_sound_charon_mode2` -/

/-- Lift a Mode-2 `CrateMode2FnEntry.fModel` to a `PolyFnITreeModel` over the instantiated
    declaration `e.fd_inst` once `inferSigSlots? krate e.aliasFuel e.fd_inst` matches `mode2SigInfo`. -/
noncomputable def mode2PolyITreeModel {krate : Crate} (e : CrateMode2FnEntry Eff krate)
    (hinf_inst : inferSigSlots? krate e.aliasFuel e.fd_inst =
      some (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)) :
    PolyFnITreeModel Eff krate e.fd_inst e.adtMap e.aliasFuel :=
  fun tyCarriers constVals layouts dicts args =>
    let info := mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives
    let hIn : ParamTuple krate e.fd_inst tyCarriers constVals dicts e.adtMap e.aliasFuel =
        rightProdType (info.sig.inputs.map (evalHiCarrier krate e.fd_inst tyCarriers constVals dicts · e.adtMap 64)) := by
      unfold ParamTuple; rw [hinf_inst]
    let hOut :
        (if info.sig.hasNonStaticMutSignature then
          evalHiCarrier krate e.fd_inst tyCarriers constVals dicts info.sig.output e.adtMap 64 ×
          BackClosureTuple Eff krate e.fd_inst tyCarriers constVals dicts info e.adtMap
        else evalHiCarrier krate e.fd_inst tyCarriers constVals dicts info.sig.output e.adtMap 64) =
        ReturnAndBackTuple Eff krate e.fd_inst tyCarriers constVals dicts e.adtMap e.aliasFuel := by
      unfold ReturnAndBackTuple; rw [hinf_inst]
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hOut)
      (e.fModel tyCarriers constVals layouts dicts (cast hIn args))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem aeneasPolyFnSpec_mode2_eq {krate : Crate} (e : CrateMode2FnEntry Eff krate)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    (hadt : hvalid.ctx.adtMap = e.adtMap)
    (hinf_inst : inferSigSlots? krate e.aliasFuel e.fd_inst =
      some (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    aeneasPolyFnSpec MSpecs TermPost hvalid
        (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)
        hinf_inst (mode2PolyITreeModel e hinf_inst) binds hadt opaqueSpec =
      aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs
        e.fd_poly.generics.numTraitClauses e.callerOutlives
        (e.evalWith pc hvalid hadt) binds opaqueSpec := by
  unfold aeneasPolyFnSpec aeneasMode2FnSpec
  congr 1
  funext a_args
  dsimp only [mode2PolyITreeModel, CrateMode2FnEntry.evalWith]
  have hc_in :
      rightProdType
        ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map
          hvalid.ctx.carrier) =
      rightProdType
        ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map
          (evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · e.adtMap 64)) := by
    unfold PolyTyCtx.carrier; rw [hadt]
  have hcast_in :
      ∀ {mid : Type}
        (h1 : rightProdType
          ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map
            hvalid.ctx.carrier) = mid)
        (h2 : mid = rightProdType
          ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map
            (evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · e.adtMap 64))),
        cast h2 (cast h1 a_args) = cast hc_in a_args := by
    intro mid h1 h2
    exact (fnTop_cast_cast h1 h2 a_args).trans (by congr 1)
  rw [fnTop_cast_cast, hcast_in]

/-- Construct a full `BorrowChecksCharonGen` certificate on a Mode-2 instantiated function
    `fd_inst` directly from a Stage-4 `Gen.Nested2LoweredCert` (`Gen.lowerNested2Cert?_sound`)
    paired with body `SymEvalStmtsCharon` + `FinalRetExtract` + ITree model refinement (`M35 → M66`). -/
noncomputable def BorrowChecksCharonGen.ofNested2Cert
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel ntc : Nat}
    {callerOutlives : List (RegionVar × RegionVar)}
    {gs : Gen.GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    {info_gen : InferredSigSlots} {extraLocals_poly : List (LocalId × SymTy)}
    {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option Gen.PendingSplitPlan}
    {polyReorgTrace : List ReorgStep} {bodySteps : List Gen.Nested2BodyStep}
    {exitRelTrace : List StateRelStep} {fuel : Nat} {cert : Gen.Nested2LoweredCert}
    (hcert_n2 : Gen.lowerNested2Cert? krate opaqueAdts fd_poly fd_inst aliasFuel ntc
      callerOutlives gs carrierPairs info_gen extraLocals_poly tyVarsOfReg pipeOfOuter?
      polyReorgTrace bodySteps exitRelTrace fuel = some cert)
    {sb : StructuredBody} (hsb : fd_inst.body = some sb)
    {f_poly_itree : PolyFnITreeModel Eff krate fd_inst adtMap aliasFuel}
    {callees : CalleeSpecTable Eff krate fd_inst adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (hbody :
      ∀ (tyCarriers : Fin fd_inst.generics.numTypes → Type)
        (constVals : Fin fd_inst.generics.numConsts → Int)
        (layouts : Fin fd_inst.generics.numTypes → RustLayout)
        (dicts : TraitDictTuple Eff krate fd_inst tyCarriers constVals layouts),
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd_inst :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        StaticGlobalSigValid cert.initRes.state sglob ∧
        ∃ (it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
          (valOf : SymExecEnv ctx → Option (ctx.carrier cert.contract.info.sig.output)),
          SymEvalStmtsCharon krate opaqueAdts ctx sglob
            callees.dropOracle callees.callOracle sb.argCount
            cert.initRes.state sb.body.statements (SymPost.ofRet cert.exitState) it ∧
          FinalRetExtract krate opaqueAdts fd_inst ctx sglob cert.exitState cert.contract valOf ∧
          ∀ (args : ParamTuple krate fd_inst tyCarriers constVals dicts adtMap aliasFuel)
            (env₀ : SymExecEnv ctx),
            env₀.innerOrigin = id →
            (∀ ℓ ∈ cert.initRes.state.allLoans, ℓ ∈ env₀.usedOrigins) →
            env₀.backs = initParamBacks ctx cert.initRes →
            (∃ hinf : inferSigSlots? krate aliasFuel fd_inst = some cert.initRes.info,
              InitParamEnv krate opaqueAdts ctx sglob cert.initRes.state cert.initRes.info cert.initRes.paramVals
                (cast (by simp only [ParamTuple, hinf]; rfl) args) env₀.vals) →
            ∀ (hinfC : inferSigSlots? krate aliasFuel fd_inst = some cert.contract.info),
              f_poly_itree tyCarriers constVals layouts dicts args =
                (it env₀ >>= fun
                  | .ret env_end => evalFinalRetAndBacks krate fd_inst ctx cert.initRes cert.contract hinfC valOf env_end
                  | _ => Aeneas.ITree.ub "non-return exit in fn body")) :
    BorrowChecksCharonGen krate fd_inst adtMap aliasFuel f_poly_itree opaqueAdts callees l1Env where
  sb      := sb
  hsb     := hsb
  initRes := cert.initRes
  hinit   := (Gen.lowerNested2Cert?_sound hcert_n2).2.2.2.1
  hcert   := fun tyCarriers constVals layouts dicts =>
    let hs := Gen.lowerNested2Cert?_sound hcert_n2
    let hb := hbody tyCarriers constVals layouts dicts
    ⟨hb.1, by
      rcases hb.2 with ⟨it, valOf, hsym, hret, hmod⟩
      exact ⟨cert.exitState, cert.finalState, cert.contract, it, valOf, hsym, hs.2.2.2.2.2.2.2,
        hret, hmod⟩⟩

/-- Top-level Mode-2 soundness theorem (`fn_sound_charon_mode2`) for `e : CrateMode2FnEntry Eff krate`:
    proves `lfn_wp pc TermPost ac.mfn (aeneasMode2FnSpec ...)` directly from a Mode-2
    `BorrowChecksCharonGen` certificate on `e.fd_inst` (constructed e.g. via
    `BorrowChecksCharonGen.ofNested2Cert` or direct `fd_inst` borrow-checking). -/
theorem fn_sound_charon_mode2
    {krate : Crate} (e : CrateMode2FnEntry Eff krate)
    (hinf_inst : inferSigSlots? krate e.aliasFuel e.fd_inst =
      some (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    {opaqueAdts : List TypeDeclId}
    {callees : CalleeSpecTable Eff krate e.fd_inst e.adtMap e.aliasFuel}
    (bc : BorrowChecksCharonGen krate e.fd_inst e.adtMap e.aliasFuel
      (mode2PolyITreeModel e hinf_inst) opaqueAdts callees e.l1Env)
    (sc : CharonStateCtx T GF Eff pc krate e.fd_inst)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    (hadt : hvalid.ctx.adtMap = e.adtMap)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (hac_krate : ac.krate = krate) (hac_fd : ac.fd = e.fd_inst)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hsc_opaque : sc.opaqueAdts = opaqueAdts)
    (hsc_sglob : HEq sc.sglobSig (e.l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
    (hsc_κ : sc.env.hκ.toInstCtx = ac.κ)
    (hsc_mspecs : sc.MSpecs = MSpecs)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees)
    (hStmts : SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees)
    (hInitFinal : FnInitAndFinalHyp hvalid opaqueAdts bc.initRes sc ac TermPost MSpecs
      fnEnv.opaqueSpec
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)
      hinf_inst hadt) :
    sc.sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_wp pc TermPost ac.mfn
        (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs
          e.fd_poly.generics.numTraitClauses e.callerOutlives
          (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) := by
  rw [← aeneasPolyFnSpec_mode2_eq e MSpecs TermPost hvalid hadt hinf_inst binds fnEnv.opaqueSpec]
  exact fn_sound_of_borrowChecks bc sc ac tbl MSpecs TermPost hNoUb fnEnv hvalid hadt _ hinf_inst binds
    hac_krate hac_fd hsc_ctx hsc_opaque hsc_sglob hsc_κ hsc_mspecs hcallees hStmts hInitFinal

end TopLevelFnSound

/-! ## Section 4: Whole-Crate Mutual Löb Fixpoint (`CrateVerificationBundle` & `crateFnSpecsCharon_sound`) -/

section WholeCrateSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Per-function Mode-1 verification certificate for `e ∈ fnEnv.safeFns`. -/
structure SafePolyFnCert
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CratePolyFnEntry Eff krate) : Type 2 where
  opaqueAdts : List TypeDeclId
  callees    : CalleeSpecTable Eff krate e.fd e.adtMap e.aliasFuel
  bc         : BorrowChecksCharonGen krate e.fd e.adtMap e.aliasFuel e.fModel opaqueAdts callees e.l1Env
  forInst :
    ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
      (hadt : hvalid.ctx.adtMap = e.adtMap)
      (fnName : FnName) (mfn : Function),
      tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn →
      Σ (sc : CharonStateCtx T GF Eff pc krate e.fd) (ac : AstFunCtx T GF pc SemCtx.empty),
        PLift (sc.sglob = sglob ∧ ac.mfn = mfn ∧ ac.krate = krate ∧ ac.fd = e.fd ∧
          sc.ctx = hvalid.ctx ∧ sc.opaqueAdts = opaqueAdts ∧
          HEq sc.sglobSig (e.l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
          sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = MSpecs ∧
          SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees) ×
        CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees ×
        FnInitAndFinalHyp hvalid opaqueAdts bc.initRes sc ac TermPost MSpecs fnEnv.opaqueSpec e.info e.hinf hadt

/-- Per-function Mode-2 verification certificate for `e ∈ fnEnv.mode2Fns`. -/
structure Mode2FnCert
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (e : CrateMode2FnEntry Eff krate) : Type 2 where
  hinf_inst  : inferSigSlots? krate e.aliasFuel e.fd_inst =
    some (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)
  opaqueAdts : List TypeDeclId
  callees    : CalleeSpecTable Eff krate e.fd_inst e.adtMap e.aliasFuel
  bc         : BorrowChecksCharonGen krate e.fd_inst e.adtMap e.aliasFuel
    (mode2PolyITreeModel e hinf_inst) opaqueAdts callees e.l1Env
  forInst :
    ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
      (hadt : hvalid.ctx.adtMap = e.adtMap)
      (mfn : Function),
      pc.env.prog.functions.get e.fnName = some mfn →
      Σ (sc : CharonStateCtx T GF Eff pc krate e.fd_inst) (ac : AstFunCtx T GF pc SemCtx.empty),
        PLift (sc.sglob = sglob ∧ ac.mfn = mfn ∧ ac.krate = krate ∧ ac.fd = e.fd_inst ∧
          sc.ctx = hvalid.ctx ∧ sc.opaqueAdts = opaqueAdts ∧
          HEq sc.sglobSig (e.l1Env.sglobOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) ∧
          sc.env.hκ.toInstCtx = ac.κ ∧ sc.MSpecs = MSpecs ∧
          SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees) ×
        CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees ×
        FnInitAndFinalHyp hvalid opaqueAdts bc.initRes sc ac TermPost MSpecs fnEnv.opaqueSpec
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)
          hinf_inst hadt

/-- Whole-crate non-circular verification certificate bundle covering all 6 function categories
    of `fnEnv : CrateFnEnv` (`safeFns`, `externFns`, `mode2Fns`, `dropGlues`, `shallowBoxDrops`,
    `rawUnsafeSpecs`) under strict No-UB (`hNoUb`). -/
structure CrateVerificationBundle
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) : Type 2 where
  hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝
  safeCert : ∀ e ∈ fnEnv.safeFns, SafePolyFnCert pc sglob tbl TermPost MSpecs krate fnEnv e
  externCert : ∀ e ∈ fnEnv.externFns,
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
        (hadt : hvalid.ctx.adtMap = e.adtMap)
        (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info),
        ⌜tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)
  mode2Cert : ∀ e ∈ fnEnv.mode2Fns, Mode2FnCert pc sglob tbl TermPost MSpecs krate fnEnv e
  dropGlueCert : ∀ e ∈ fnEnv.dropGlues, DropGlueSoundHyp pc tbl TermPost MSpecs krate fnEnv sglob e
  shallowBoxDropCert : ∀ e ∈ fnEnv.shallowBoxDrops,
    ∀ (mfn : Function) (p_b : MrPlace),
      pc.env.prog.functions.get e.fnName = some mfn →
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_spec pc TermPost mfn (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b)
  rawUnsafeCert : ∀ fnName spec, (fnName, spec) ∈ fnEnv.rawUnsafeSpecs →
    ∀ mfn, pc.env.prog.functions.get fnName = some mfn →
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost mfn spec

/-- Helper constructor converting a verified `ExternFunCharon` directly into the `externCert`
    obligation of `CrateVerificationBundle`. -/
theorem externPolyFnCert_of_externFunCharon
    {pc : ProgCtx T} {sglob : StaticGlobalEnv T GF Eff pc}
    {tbl : MonoTables} {TermPost : TerminationInfo → IProp GF}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {krate : Crate}
    {fnEnv : CrateFnEnv T GF Eff pc krate}
    (ext : ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv) :
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate ext.toEntry.fd ext.toEntry.adtMap ext.toEntry.aliasFuel ext.toEntry.l1Env)
        (hadt : hvalid.ctx.adtMap = ext.toEntry.adtMap)
        (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx ext.toEntry.info),
        ⌜tbl.fnOfKey { funId := ext.toEntry.funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasPolyFnSpec MSpecs TermPost hvalid ext.toEntry.info ext.toEntry.hinf
            ext.toEntry.fModel binds hadt fnEnv.opaqueSpec) :=
  ext.hSound

/-- **Whole-Crate Mutual Löb Soundness (`crateFnSpecsCharon_sound`)**:
    Given `sglob.inv` and `CrateVerificationBundle`, derives `CrateFnSpecsCharon pc tbl TermPost
    MSpecs krate fnEnv` via `CrateFnSpecsCharon_loeb`, simultaneously verifying mutually recursive
    Mode-1 polymorphic functions (`safeFns`), verified stdlib/extern functions (`externFns`),
    Mode-2 nested-borrow instantiations (`mode2Fns`), recursive `<Ty as Destruct>::drop_glue`
    (`dropGlues` via `M65`), shallow `Box::drop` (`shallowBoxDrops`), and unsafe primitives! -/
theorem crateFnSpecsCharon_sound
    (pc : ProgCtx T) (sglob : StaticGlobalEnv T GF Eff pc)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (vb : CrateVerificationBundle pc sglob tbl TermPost MSpecs krate fnEnv) :
    sglob.inv ⊢@{IProp GF} CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv := by
  iintro #Hsglob
  iapply (CrateFnSpecsCharon_loeb pc tbl TermPost MSpecs krate fnEnv)
  imodintro
  iintro #Hlater
  isplit
  · iintro %e %he %hvalid %hadt %fnName %mfn %binds %⟨hkey, hfn⟩
    let cert := vb.safeCert e he
    rcases cert.forInst hvalid hadt fnName mfn hkey hfn with
      ⟨sc, ac, ⟨hsglob, hmfn, hkrate, hfd, hctx, hopaque, hsglobSig, hκ, hmspecs, hStmts⟩, hcallees, hInitFinal⟩
    rw [← hmfn]
    iapply (fn_sound_charon_poly e cert.bc sc ac tbl MSpecs TermPost vb.hNoUb fnEnv
      hvalid hadt binds hkrate hfd hctx hopaque hsglobSig hκ hmspecs hcallees hStmts hInitFinal)
    isplitr
    · rw [hsglob]; iexact Hsglob
    · imodintro; iexact Hlater
  isplit
  · iintro %e %he %hvalid %hadt %fnName %mfn %binds %hp
    iapply (vb.externCert e he) $$ [Hsglob Hlater] %hvalid %hadt %fnName %mfn %binds []
    · isplitr; · iexact Hsglob
      imodintro; iexact Hlater
    · ipureintro; exact hp
  isplit
  · iintro %e %he %hvalid %hadt %mfn %binds %hfn
    let cert := vb.mode2Cert e he
    rcases cert.forInst hvalid hadt mfn hfn with
      ⟨sc, ac, ⟨hsglob, hmfn, hkrate, hfd, hctx, hopaque, hsglobSig, hκ, hmspecs, hStmts⟩, hcallees, hInitFinal⟩
    rw [← hmfn]
    iapply (fn_sound_charon_mode2 e cert.hinf_inst cert.bc sc ac tbl MSpecs TermPost vb.hNoUb fnEnv
      hvalid hadt binds hkrate hfd hctx hopaque hsglobSig hκ hmspecs hcallees hStmts hInitFinal)
    isplitr
    · rw [hsglob]; iexact Hsglob
    · imodintro; iexact Hlater
  isplit
  · iintro %e %he %mfn %p %a %Ψ %hfn
    iapply (vb.dropGlueCert e he mfn p a Ψ hfn) $$ [Hsglob Hlater]
    isplitr; · iexact Hsglob
    imodintro; iexact Hlater
  isplit
  · iintro %e %he %mfn %p_b %hfn
    iapply (crateShallowBoxDropEntry_lfn_wp_of_core TermPost e mfn p_b)
    iapply (vb.shallowBoxDropCert e he mfn p_b hfn) $$ [Hsglob Hlater]
    isplitr; · iexact Hsglob
    imodintro; iexact Hlater
  · iintro %fnName %spec %hp %mfn %hfn
    iapply (vb.rawUnsafeCert fnName spec hp mfn hfn) $$ [Hsglob Hlater]
    isplitr; · iexact Hsglob
    imodintro; iexact Hlater

end WholeCrateSound

end Aeneas.IrisWP
