/-
  Phase-2 Concrete Place-Pin Core, `BundleFuelStable` Wrapper, `HiTypeEnv` Coherence,
  & Semantic Place Bridges (`Aeneas.IrisWP.CharonPlacePinCompat`, Wave-3C Static-WF Part 1).

  Re-exports the fast zero-Iris static certificates from `CharonBundleStaticCerts`
  (`checkBundleFuelStable`, `checkPinCrateBundleCompat`, `checkBundleOracleDeterministic`,
  `operandLoad_inv_core`) and provides:
  - `bundleFuelStable_of_check` bridging `bundleFuelStable_raw_of_check` to `BundleFuelStable`.
  - `HiEnvPolyCoherentSized`, `HiEnvSizedDeinitCoh`, `AdtCodecPackTotalForEnv`,
    `resolve?_ownPlace_bot_iff`, `compat_ownPlace_bot_iff_core`, `compat_ownPlace_to_ownHiPlace_core`,
    `HiEnvUnsizedOnlySlice`, `hiEnvUnsizedOnlySlice_of_resolvers`, `slice_sem_bridge_of_env`,
    and `slice_elem_coh_of_env`.
-/
import Proofs.Aeneas.IrisWP.CharonBundleStaticCerts
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.OwnValReorgAux
import Proofs.Aeneas.HiRel.DeinitRaw
import Proofs.LLBC.ExprValWP
import Proofs.LLBC.AstTactics
import Proofs.LLBC.CallWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `BundleFuelStable` Wrapper (`c1f2ac7` 5-arg `resolvePoly?`) -/

/-- Soundness of `checkBundleFuelStable`: a `true` result discharges `BundleFuelStable T bundle`
    for every `Target T` via pure kernel computation. -/
theorem bundleFuelStable_of_check {T : Type} [Target T] {bundle : PolyBundle}
    (h : checkBundleFuelStable bundle = true) :
    BundleFuelStable T bundle :=
  bundleFuelStable_raw_of_check h

/-! ## Section 2: `HiEnvPolyCoherentSized`, `HiTypeEnv` Inversions, & Semantic Place Bridges -/

section HiTypeEnvCoherenceAndBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Sized-guarded `HiTypeEnv` ↔ `SymTyAppCompat` coherence (`[P0-HISEM-RESOLVEDTY]`, `[P0-SLICE-COH]`):
    - Every compatible `TyApp` `t` for `env.resolve? τ = some H` resolves at fuel 64 to `rty`
      matching `(H.semInterp.resolvedTy.ty, H.semInterp.resolvedTy.pointee)`.
    - Whenever `H.semInterp.resolvedTy.pointee.layout.isSized = true`, `evalTyAppPreds` and
      `concretizesApp` agree with `H.semInterp` (`ownPlace`, `shrPlace`, `ownNoAddr`, `concretizes`). -/
def HiEnvPolyCoherentSized (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (τ : SymTy) (t : TyApp) (H : HiTyRel T GF Eff pc),
    SymTyAppCompat env τ t →
    env.resolve? τ = some H →
    (∃ rty : ResolvedTy,
      TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty ∧
      rty.ty = H.semInterp.resolvedTy.ty ∧
      rty.pointee = H.semInterp.resolvedTy.pointee) ∧
    (H.semInterp.resolvedTy.pointee.layout.isSized = true →
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊣⊢@{IProp GF}
        H.semInterp.ownPlace γt p v) ∧
      (∀ γt q p v, (evalTyAppPreds env.hκ.toInstCtx t).shrPlace γt q p v ⊣⊢@{IProp GF}
        H.semInterp.shrPlace γt q p v) ∧
      (∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊣⊢@{IProp GF}
        H.semInterp.ownNoAddr γt v) ∧
      (∀ v mv, concretizesApp env.hκ.toInstCtx t v mv 64 ⊣⊢@{IProp GF}
        H.semInterp.concretizes v mv))

/-- Deinitialization compatibility for sized `HiTyRel`s resolved by `env`.
    Holds by `BIBase.BiEntails.rfl` for all primitive, box, array, raw-pointer, struct, enum,
    `Vec`, `Cell`, `Arc`, `SpinMutex`, and `SpinMutexGuard` `HiTyRel`s. -/
def HiEnvSizedDeinitCoh (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (τ : SymTy) (H : HiTyRel T GF Eff pc),
    env.resolve? τ = some H →
    H.semInterp.resolvedTy.pointee.layout.isSized = true →
    ∀ p : MrPlace,
      H.deinitPlace p ⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) H.semInterp.resolvedTy.ty

/-- Packing totality for `ctx.adtCodec` gated on `env.resolve? (.adt ...) = some _`
    (vacuously `True` on `HiTypeEnv.ofCtx krate hκ`). -/
def AdtCodecPackTotalForEnv {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId) (env : HiTypeEnv T GF Eff pc)
    (ctx : PolyTyCtx Eff krate fd) : Prop :=
  (∀ id rs ts cs trs fieldTys H,
    env.resolve? (.adt id rs ts cs trs) = some H →
    structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
    ∀ tup : rightProdType (fieldTys.map ctx.carrier),
      (ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup).isSome = true) ∧
  (∀ id rs ts cs trs vid disc vd fieldTys H,
    env.resolve? (.adt id rs ts cs trs) = some H →
    enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel =
      some (vd, fieldTys) →
    ∀ tup : rightProdType (fieldTys.map ctx.carrier),
      (ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup).isSome = true)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem cppc_except_bind_ok {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem cppc_resolve?_polyWith_parts {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {allowPo : Bool} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) allowPo 64 = .ok rty) :
    ∃ (rTys : List ResolvedTy) (rTrs : List ResolvedTraitRef) (pty : PolyTyDef),
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok pty := by
  rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs allowPo 64] at hres
  obtain ⟨rTys, hrl, hrest⟩ := cppc_except_bind_ok hres
  obtain ⟨rTrs, htrs, hpoly⟩ := cppc_except_bind_ok hrest
  unfold MiniRust.Poly.resolvePoly? at hpoly
  dsimp only at hpoly
  obtain ⟨pty, hgp, _⟩ := cppc_except_bind_ok hpoly
  exact ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- General `.bot` place-ownership equivalence for any resolved sized `TyApp`. -/
theorem resolve?_ownPlace_bot_iff {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) :
    ∀ (a : TyApp) {rty : ResolvedTy},
      TyApp.resolve? T pc κ a false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      (evalTyAppPreds κ a).ownPlace γt p .bot ⊣⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) rty.ty
  | .base i, _, hres, hsized => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      simp only [hi] at hres; split at hres
      · simp [throw, throwThe, MonadExceptOf.throw] at hres
      · simp only [Pure.pure, Except.pure] at hres
        injection hres with hr; subst hr
        exact I.ownPlace_bot γt p hsized
  | .assoc c aid, _, hres, hsized => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres
    | some I =>
      simp only [ha] at hres; split at hres
      · simp [throw, throwThe, MonadExceptOf.throw] at hres
      · simp only [Pure.pure, Except.pure] at hres
        injection hres with hr; subst hr
        exact I.ownPlace_bot γt p hsized
  | .poly _ _ _ _, _, hres, _ => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := cppc_resolve?_polyWith_parts κ (nst := true) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl
  | .polyNoTrees _ _ _ _, _, hres, _ => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := cppc_resolve?_polyWith_parts κ (nst := false) hres
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `compat_ownPlace_bot_iff` directly from `resolve?_ownPlace_bot_iff`. -/
theorem compat_ownPlace_bot_iff_core {env : HiTypeEnv T GF Eff pc}
    {τ : SymTy} {t : TyApp} {rty : ResolvedTy}
    (_hcomp : SymTyAppCompat env τ t)
    (hres : TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot ⊣⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) rty.ty :=
  resolve?_ownPlace_bot_iff env.hκ.toInstCtx γt p t hres hsized

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `compat_ownPlace_to_ownHiPlace` combining `HiEnvPolyCoherentSized`, `HiEnvSizedDeinitCoh`,
    and `compat_ownPlace_bot_iff_core`. -/
theorem compat_ownPlace_to_ownHiPlace_core {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherentSized env)
    (hdeinit : HiEnvSizedDeinitCoh env)
    {τ : SymTy} {t : TyApp} {H : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat env τ t)
    (hresH : env.resolve? τ = some H)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    (∀ γt p a_hi v_llbc,
      H.ownRel γt a_hi v_llbc ∗ (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v_llbc ⊢@{IProp GF}
        H.ownHiPlace γt p a_hi v_llbc) ∧
    (∀ γt p, H.deinitPlace p ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot) := by
  obtain ⟨⟨rty, hres_t, hty_eq, hpt_eq⟩, hpreds⟩ := hcoh τ t H hcomp hresH
  have hown_iff := (hpreds hsized).1
  refine ⟨fun γt p a_hi v_llbc => ?_, fun γt p => ?_⟩
  · unfold HiTyRel.ownHiPlace
    exact BI.sep_mono .rfl (hown_iff γt p v_llbc).mp
  · have hsz_rty : rty.pointee.layout.isSized = true := by rwa [hpt_eq]
    have hbot := compat_ownPlace_bot_iff_core hcomp hres_t hsz_rty γt p
    refine (hdeinit τ H hresH hsized p).trans ?_
    rw [← hty_eq]
    exact hbot.mpr

/-- Environment invariant stating that the ONLY unsized `SemTyInterp`s resolved by `env`
    have `ovsStripPatternsCore τ = .slice el`. -/
def HiEnvUnsizedOnlySlice (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (τ : SymTy) (I : SemTyInterp T GF pc),
    env.resolveSem? τ = some I →
    I.resolvedTy.pointee.layout.isSized = false →
    ∃ el, ovsStripPatternsCore τ = .slice el

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem isUnsizedTarget_only_slice_of_env {env : HiTypeEnv T GF Eff pc}
    (huns_env : HiEnvUnsizedOnlySlice env) :
    ∀ τ_u : SymTy, isUnsizedTarget env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el := by
  intro τ_u huns
  dsimp only [isUnsizedTarget] at huns
  cases hsem : env.resolveSem? τ_u with
  | some I =>
    rw [hsem] at huns
    simp only [Bool.not_eq_true'] at huns
    exact huns_env τ_u I hsem huns
  | none =>
    rw [hsem] at huns
    cases hst : ovsStripPatternsCore τ_u <;> simp [hst] at huns
    exact ⟨_, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem cppc_hiEnvResolve_unsized_only_slice {env : HiTypeEnv T GF Eff pc}
    (hfloat : ∀ name H, env.floatResolver? name = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (htup : ∀ elems hs H, env.tupleResolver elems hs = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hadt : ∀ id rs ts hs cs trs H, env.adtResolver id rs ts hs cs trs = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hpat : ∀ base pat H_b H_p, env.patternResolver base pat H_b = some H_p →
      H_p.semInterp.resolvedTy.pointee.layout.isSized =
        H_b.semInterp.resolvedTy.pointee.layout.isSized)
    (hκ_ty : ∀ vid H, env.hκ.getTy? vid = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (htrait : ∀ tr aid H, env.resolve? (.traitType tr aid) = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    ∀ (τ : SymTy) {H : HiTyRel T GF Eff pc},
      env.resolve? τ = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = false →
      ∃ el, ovsStripPatternsCore τ = .slice el
  | .scalar s, H, h, huns => by
    cases s with
    | Integer it =>
      cases it with
      | Unsigned uty =>
        dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_uint] at h
        unfold resolveUScalarHiTyRel? at h
        by_cases hv : Target.validSize T (UIntTy.toMiniIntType T uty).size = true
        · simp only [hv, ↓reduceDIte] at h
          split at h <;> cases h
          simp [uScalarHiTyRel_resolvedTy, intResolvedTy, LayoutStrategy.isSized] at huns
        · simp [hv] at h
      | Signed ity =>
        dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_int] at h
        unfold resolveIScalarHiTyRel? at h
        by_cases hv : Target.validSize T (IntTy.toMiniIntType T ity).size = true
        · simp only [hv, ↓reduceDIte] at h
          split at h <;> cases h
          simp [intResolvedTy, LayoutStrategy.isSized] at huns
        · simp [hv] at h
    | Bool =>
      dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_bool] at h
      cases h; cases huns
    | Char =>
      dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_char] at h
      cases h; cases huns
    | Float name =>
      dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_float] at h
      rw [hfloat name H h] at huns; cases huns
  | .fnDef _ _, H, h, huns => by
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_fnDef] at h
    cases h; cases huns
  | .tuple elems, H, h, huns => by
    cases elems with
    | nil =>
      dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_unit] at h
      cases h; cases huns
    | cons e es =>
      dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_tuple_cons] at h
      rw [htup (e :: es) _ H h] at huns; cases huns
  | .array elem N, H, h, huns => by
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_array] at h
    cases hr : resolveSymHiTyRel? env elem with
    | none => rw [hr] at h; cases h
    | some H_el =>
      rw [hr] at h; dsimp only at h
      split at h
      · split at h
        · injection h with hH; subst hH
          dsimp [arrayHiTyRel, arrayHiTyRelWithSem, arraySemTyInterp, arrayResolvedTy,
            LayoutStrategy.isSized] at huns
          cases huns
        · cases h
      · cases h
  | .slice elem, _, _, _ => ⟨elem, rfl⟩
  | .box _, _, h, huns => by
    rw [resolveSymHiTyRel?_box_sized env h] at huns; cases huns
  | .rawPtr inner _, H, h, huns => by
    have hraw : ∀ (mk : PointerMetaKind),
        resolveRawPtrHiTyRel? pc mk = some H →
        H.semInterp.resolvedTy.pointee.layout.isSized = true := by
      intro mk hr
      unfold resolveRawPtrHiTyRel? at hr
      split at hr
      · injection hr with hH; subst hH
        simp only [rawPtrHiTyRel_resolvedTy, rawPtrResolvedTy]
        cases mk <;> rfl
      · cases hr
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?.eq_def] at h
    rw [hraw _ h] at huns; cases huns
  | .pattern base pat, H, h, huns => by
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_pattern] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨H_b, hb, hp⟩ := h
    rw [hpat base pat H_b H hp] at huns
    have ih := cppc_hiEnvResolve_unsized_only_slice hfloat htup hadt hpat hκ_ty htrait base hb huns
    simpa [ovsStripPatternsCore] using ih
  | .typeVar vid, H, h, huns => by
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_typeVar] at h
    rw [hκ_ty vid H h] at huns; cases huns
  | .traitType tr aid, H, h, huns => by
    rw [htrait tr aid H h] at huns; cases huns
  | .adt id rs ts cs trs, H, h, huns => by
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?_adt] at h
    rw [hadt id rs ts _ cs trs H h] at huns; cases huns
  | .ref _ _ _, _, h, _ | .fnPtr _ _, _, h, _ | .never, _, h, _ => by
    dsimp only [HiTypeEnv.resolve?] at h; rw [resolveSymHiTyRel?.eq_def] at h; cases h
termination_by τ => sizeOf τ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Generic `HiEnvUnsizedOnlySlice` constructor for any `env` whose custom hooks only return
    sized interpretations (apart from `.slice` and `.pattern` over `.slice`). -/
theorem hiEnvUnsizedOnlySlice_of_resolvers {env : HiTypeEnv T GF Eff pc}
    (hfloat : ∀ name H, env.floatResolver? name = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (htup : ∀ elems hs H, env.tupleResolver elems hs = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hadt : ∀ id rs ts hs cs trs H, env.adtResolver id rs ts hs cs trs = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hpat : ∀ base pat H_b H_p, env.patternResolver base pat H_b = some H_p →
      H_p.semInterp.resolvedTy.pointee.layout.isSized =
        H_b.semInterp.resolvedTy.pointee.layout.isSized)
    (hκ_ty : ∀ vid H, env.hκ.getTy? vid = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (htrait : ∀ tr aid H, env.resolve? (.traitType tr aid) = some H →
      H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hsem : ∀ τ I, env.semResolver? τ = some I →
      I.resolvedTy.pointee.layout.isSized = false →
      ∃ el, ovsStripPatternsCore τ = .slice el) :
    HiEnvUnsizedOnlySlice env := by
  intro τ I hresSem huns
  dsimp only [HiTypeEnv.resolveSem?, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hresSem
  cases hr : env.resolve? τ with
  | some H =>
    simp only [hr, Option.map_some, Option.some.injEq] at hresSem
    subst hresSem
    exact cppc_hiEnvResolve_unsized_only_slice hfloat htup hadt hpat hκ_ty htrait τ hr huns
  | none =>
    simp only [hr, Option.map_none] at hresSem
    exact hsem τ I hresSem huns

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Full slice-element `SemTyInterp` coherence (`CbSliceSemBridgeCoh.sliceCoh` +
    `CharonPlaceStepPinFocusWf.slice_elem_coh`) from `HiEnvPolyCoherentSized`. -/
theorem slice_sem_bridge_of_env {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherentSized env)
    (hsem_slice : ∀ elemTy, env.semResolver? (.slice elemTy) = none)
    {elemTy : SymTy} {I_slice : SemTyInterp T GF pc}
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice) :
    I_slice.resolvedTy.pointee.layout.isSized = false ∧
    ∃ (I_elem : SemTyInterp T GF pc) (_br : SliceSemBridge pc I_elem I_slice),
      I_slice.resolvedTy.ty = .Slice I_elem.resolvedTy.ty ∧
      (∀ (t_elem : TyApp), SymTyAppCompat env elemTy t_elem →
        (∀ (rty_el : ResolvedTy),
          TyApp.resolve? T pc env.hκ.toInstCtx t_elem false 64 = .ok rty_el →
          I_elem.resolvedTy.ty = rty_el.ty) ∧
        (∀ γt p_e u, I_elem.ownPlace γt p_e u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx t_elem).ownPlace γt p_e u)) := by
  dsimp only [HiTypeEnv.resolveSem?, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hsem
  rw [hsem_slice elemTy] at hsem
  cases hr : env.resolve? (.slice elemTy) with
  | none => simp [hr] at hsem
  | some H_sl =>
    simp only [hr, Option.map_some, Option.some.injEq] at hsem
    subst hsem
    have huns := resolveSymHiTyRel?_slice_unsized env hr
    dsimp only [HiTypeEnv.resolve?] at hr
    rw [resolveSymHiTyRel?_slice] at hr
    cases hel : resolveSymHiTyRel? env elemTy with
    | none => rw [hel] at hr; cases hr
    | some H_el =>
      rw [hel] at hr; dsimp only at hr
      by_cases hsz : H_el.semInterp.resolvedTy.pointee.layout.isSized = true
      · simp only [hsz, ↓reduceDIte, Option.some.injEq] at hr
        subst hr
        refine ⟨huns, H_el.semInterp,
          sliceSemBridge_direct pc H_el.semInterp hsz H_el.zeroShareSteps,
          rfl, fun t_elem hcomp_el => ?_⟩
        obtain ⟨⟨rty₀, hres₀, hty₀, _⟩, hpreds⟩ := hcoh elemTy t_elem H_el hcomp_el hel
        refine ⟨fun rty_el hres_el => ?_, fun γt p_e u => ((hpreds hsz).1 γt p_e u).symm⟩
        have hr_eq : rty₀ = rty_el := Except.ok.inj (hres₀.symm.trans hres_el)
        exact hr_eq ▸ hty₀.symm
      · simp [hsz] at hr

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_elem_coh_of_env {env : HiTypeEnv T GF Eff pc}
    (hcoh : HiEnvPolyCoherentSized env)
    (hsem_slice : ∀ elemTy, env.semResolver? (.slice elemTy) = none)
    {elemTy : SymTy} {I_slice : SemTyInterp T GF pc} {t_elem : TyApp} {rty_el : ResolvedTy}
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hcomp_el : SymTyAppCompat env elemTy t_elem)
    (hres_el : TyApp.resolve? T pc env.hκ.toInstCtx t_elem false 64 = .ok rty_el) :
    I_slice.resolvedTy.ty = .Slice rty_el.ty ∧
    ∃ (I_elem : SemTyInterp T GF pc) (_br : SliceSemBridge pc I_elem I_slice),
      I_elem.resolvedTy.ty = rty_el.ty ∧
      (∀ γt p_e u, I_elem.ownPlace γt p_e u ⊣⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t_elem).ownPlace γt p_e u) := by
  obtain ⟨_, I_elem, br, hsl_ty, hfn⟩ := slice_sem_bridge_of_env hcoh hsem_slice hsem
  obtain ⟨hrel_ty, hown⟩ := hfn t_elem hcomp_el
  have hty := hrel_ty rty_el hres_el
  exact ⟨hsl_ty.trans (congrArg _root_.MiniRust.Ty.Slice hty), I_elem, br, hty, hown⟩

end HiTypeEnvCoherenceAndBridges

end Aeneas.IrisWP
