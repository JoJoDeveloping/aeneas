/-
  Phase-2 Wave-3C Concrete Flat Function Call Soundness Top-Level Orchestration
  (`Aeneas.IrisWP.StmtSoundCallFlatTop`, Milestone `M62` Concrete Closing Companion).

  Provides:
  - **Section 1 (`mkCallRetPlaceBridge`)**: Concrete `CallRetPlaceBridge GF env` implementation
    (`storeBorrowFree`, `storeBorrowFreeNilTuple`, `unpackBorrowFreeTuple`, `storeRefMut`,
    `storeRefShr`, `storeBox`, `storeTuple`) under `HiEnvPolyCoherent env` and
    `HiEnvTupleStandard env` (`0` unproved `*Bridge` hooks).
  - **Section 2 (Stage 3 `evalCallArgs_pending_sound` & `extractCallArgs_from_pending`)**:
    Left-to-right `EvalOperands` + `CallArgsLowers` + `ListRel ArgInst` lockstep execution into
    `LArgListWP` and pending-slot extraction into `CallArgValListRes` with `F_args` fraction
    conservation.
  - **Section 3 (Stage 7b Return Token Withdrawal, Destination Write, & `CharonExtPinInvData`)**:
    `absLedger_mid` pending `some 1 → none` withdrawal for `callRetShrLoans v_ret`, destination
    place write via `CallRetPlaceWand` + `OwnLocalHole_focus_acc`, `CharonStateInterpBody_join_ledgers`,
    and 25-field `CharonExtPinInvData` preservation.
  - **Section 4 (`stmtSound_callFlat`)**: End-to-end concrete flat-signature `.Call` soundness.
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatCore
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound
import Proofs.Aeneas.IrisWP.FnSoundInitAndFinalCore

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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Concrete `CallRetPlaceBridge` (`mkCallRetPlaceBridge`) -/

section ConcreteCallRetPlaceBridge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Standard non-empty tuple resolution invariant for `HiTypeEnv`: every non-empty borrow-free
    tuple resolved by `env.resolve? (.tuple elems) = some H` is a `tupleHiTyRel` whose element
    `FieldHiList` resolves `elems` pointwise (`FieldHiListResolved env elems fs`). -/
def HiEnvTupleStandard (env : HiTypeEnv T GF Eff pc) : Prop :=
  ∀ (elems : List SymTy) (H : HiTyRel T GF Eff pc),
    elems ≠ [] →
    env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (sizedFields : List (Offset × _root_.MiniRust.Ty))
      (head : TupleHeadLayout) (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
      (htys : sizedFields.map (·.2) = fs.tys)
      (hnp : NonPackedTy T (_root_.MiniRust.Ty.Tuple sizedFields head none) = true),
      H = tupleHiTyRel fs sizedFields head hwf htys hnp ∧
      FieldHiListResolved env elems fs

/-- Extract `H.semInterp.resolvedTy.pointee.layout.isSized = true` from `live_place_pts` at
    `H.semInterp.resolvedTy.ty`. -/
private theorem cft_live_place_pts_hi_isSized (H : HiTyRel T GF Eff pc)
    (p : MrPlace) (dq : DFrac) (rv : MrValue) :
    live_place_pts T pc.env p dq rv H.semInterp.resolvedTy.ty ⊢@{IProp GF}
      ⌜H.semInterp.resolvedTy.pointee.layout.isSized = true⌝ ∗
        live_place_pts T pc.env p dq rv H.semInterp.resolvedTy.ty := by
  unfold live_place_pts live_place_pts_raw
  iintro ⟨%bs, %hdec, ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al,
    ⟨%h1, %h2, %h3, %hlay, %h5, %h6, %h7⟩, Hinfo, Hsl⟩, Hvv⟩
  have hwf_eq := H.semInterp.tyWf.layout_eq
  rw [hlay, Option.some.injEq] at hwf_eq
  have hsz : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
    rw [← hwf_eq]; rfl
  isplitr
  · ipureintro; exact hsz
  · iexists bs
    isplitr; · ipureintro; exact hdec
    isplitl [Hinfo Hsl]
    · iexists id, kind, ba, asz, aal, off, sz, al
      isplitr [Hinfo Hsl]
      · ipureintro; exact ⟨h1, h2, h3, hlay, h5, h6, h7⟩
      · iframe Hinfo Hsl
    · iexact Hvv

/-- Pointwise unpacking of `fs.hiOwnValList` + `FieldHiListCarrierRel` into `OwnBorrowFreeArg`s. -/
private theorem cft_hiOwnValList_to_ownBorrowFreeArgs
    {krate : Crate} {fd : FunDecl} {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} (bridge : HiCarrierBridge env ctx) (γt : LLBCThreadId) :
    ∀ (τs : List SymTy) (fs : FieldHiList T GF Eff pc)
      (hres_fs : FieldHiListResolved env τs fs)
      (a_tup : rightProdType (τs.map ctx.carrier)) (a_hi : fs.HiTy) (mvs : List MrValue),
      FieldHiListCarrierRel env ctx bridge.rel τs fs hres_fs a_tup a_hi →
      fs.hiOwnValList γt a_hi mvs ⊢@{IProp GF}
        ⌜mvs.length = fs.tys.length ∧ τs.length = fs.tys.length⌝ ∗
        ([∗list] p ∈ (unpackRightProd ctx τs a_tup).zip (mvs.zip fs.tys),
          OwnBorrowFreeArg env ctx bridge γt p.1.1 p.1.2 p.2.1 p.2.2)
  | [], .nil, _, _, (), [] => fun _ => by
    simp only [FieldHiList.hiOwnValList, FieldHiList.tys, FieldHiList.semInterps,
      unpackRightProd, List.map, List.zip, List.zipWith]
    iintro _
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [], .nil, _, _, (), _ :: _ => fun _ => by
    dsimp only [FieldHiList.hiOwnValList]; iintro %hf; cases hf
  | [], .cons _ _, hres, _, _, _ => by cases hres
  | _ :: _, .nil, hres, _, _, _ => by cases hres
  | [τ], .cons H .nil, hres, a, (b, ()), [mv] => fun hrel => by
    dsimp only [FieldHiList.hiOwnValList, FieldHiList.tys, FieldHiList.semInterps,
      unpackRightProd, List.map, List.zip, List.zipWith]
    iintro ⟨Hmv, _⟩
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
    have hrel0 : bridge.rel τ H hres.1 a b := hrel
    unfold OwnBorrowFreeArg
    split
    · rename_i hn; rw [hres.1] at hn; cases hn
    · rename_i H' hres'
      have hHeq : H' = H := Option.some.inj (hres'.symm.trans hres.1)
      subst hHeq
      iexists b
      isplitr; · ipureintro; exact ⟨rfl, hrel0⟩
      iexact Hmv
  | [_], .cons _ .nil, _, _, (_, ()), [] => fun _ => by
    dsimp only [FieldHiList.hiOwnValList]; iintro %hf; cases hf
  | [_], .cons _ .nil, _, _, (_, ()), _ :: _ :: _ => fun _ => by
    dsimp only [FieldHiList.hiOwnValList]; iintro ⟨_, %hf⟩; cases hf
  | [_], .cons _ (.cons _ _), hres, _, _, _ => by cases hres.2
  | _ :: _ :: _, .cons _ .nil, hres, _, _, _ => by cases hres.2
  | τ₁ :: τ₂ :: τs, .cons H₁ (.cons H₂ rest), hres, (a₁, a_rest), (b₁, b_rest), [] => fun _ => by
    dsimp only [FieldHiList.hiOwnValList]; iintro %hf; cases hf
  | τ₁ :: τ₂ :: τs, .cons H₁ (.cons H₂ rest), hres, (a₁, a_rest), (b₁, b_rest), mv₁ :: mvs => fun hrel => by
    dsimp only [FieldHiList.hiOwnValList]
    iintro ⟨Hmv₁, Hrest⟩
    ihave Hih := cft_hiOwnValList_to_ownBorrowFreeArgs bridge γt (τ₂ :: τs) (.cons H₂ rest)
      hres.2 a_rest b_rest mvs hrel.2 $$ Hrest
    icases Hih with ⟨%⟨hlen_mv, hlen_τ⟩, Hlist⟩
    have hftys : (FieldHiList.cons H₁ (.cons H₂ rest)).tys =
        H₁.semInterp.resolvedTy.ty :: (FieldHiList.cons H₂ rest).tys := rfl
    rw [hftys]
    have hunp : unpackRightProd ctx (τ₁ :: τ₂ :: τs) (a₁, a_rest) =
        ⟨τ₁, a₁⟩ :: unpackRightProd ctx (τ₂ :: τs) a_rest := rfl
    rw [hunp]
    dsimp only [List.zip, List.zipWith]
    isplitr
    · ipureintro; exact ⟨congrArg Nat.succ hlen_mv, congrArg Nat.succ hlen_τ⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hmv₁]
    · have hrel1 : bridge.rel τ₁ H₁ hres.1 a₁ b₁ := hrel.1
      unfold OwnBorrowFreeArg
      split
      · rename_i hn; rw [hres.1] at hn; cases hn
      · rename_i H₁' hres1'
        have hHeq : H₁' = H₁ := Option.some.inj (hres1'.symm.trans hres.1)
        subst hHeq
        iexists b₁
        isplitr; · ipureintro; exact ⟨rfl, hrel1⟩
        iexact Hmv₁
    · iexact Hlist

/-- Strip `.typeVar` / `.adtAlias` / `.patternPoly` wrappers on `SymTyAppCompat env (.ref ρ τ_in .Mut) t`. -/
private theorem cft_strip_refMut_compat {env : HiTypeEnv T GF Eff pc}
    {ρ : RegionVar} {τ_in : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env (.ref ρ τ_in .Mut) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs inner,
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) ∧
      SymTyAppCompat env τ_in (.poly inner tyApps cArgs trArgs) ∧
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt p v ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v) := by
  generalize hτ : SymTy.ref ρ τ_in .Mut = τ' at hcomp
  induction hcomp with
  | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hcin, hown⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      hrl, htrs, hgp, hcin, fun γt p v => (hown γt p v).trans ?_⟩
    exact (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w γt p v).mpr
  | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hcin, hown⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      hrl, htrs, hgp, hcin, fun γt p v => (hown γt p v).trans ?_⟩
    have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a γt p v
    dsimp only at heq0; rw [heq0]; exact (hfOwn γt p v).mpr
  | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_b hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hcin, hown⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact (hty_eq rty_b hr_b).trans hty_b,
      hrl, htrs, hgp, hcin, fun γt p v => (hown γt p v).trans (hfOwn γt p v).mpr⟩
  | @refMut _ _ id tyApps cArgs trArgs rty rTys rTrs inner _ _ hr hrl htrs hgp _ hcin =>
    injection hτ with _ h_in _; subst h_in
    exact ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr] at h0; cases h0; rfl,
      hrl, htrs, hgp, hcin, fun _ _ _ => .rfl⟩
  | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
    subst hτ
    cases τ₀ with
    | ref _ _ rk =>
      cases rk
      · simp [SymTyIsLeafOrOpaque] at hleaf
      · unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
    | _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
  | _ => cases hτ

/-- Strip `.typeVar` / `.adtAlias` / `.patternPoly` wrappers on `SymTyAppCompat env (.ref ρ τ_in .Shared) t`. -/
private theorem cft_strip_refShr_compat {env : HiTypeEnv T GF Eff pc}
    {ρ : RegionVar} {τ_in : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env (.ref ρ τ_in .Shared) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs inner,
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner) ∧
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt p v ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v) := by
  generalize hτ : SymTy.ref ρ τ_in .Shared = τ' at hcomp
  induction hcomp with
  | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hown⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      hrl, htrs, hgp, fun γt p v => (hown γt p v).trans ?_⟩
    exact (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w γt p v).mpr
  | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hown⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      hrl, htrs, hgp, fun γt p v => (hown γt p v).trans ?_⟩
    have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a γt p v
    dsimp only at heq0; rw [heq0]; exact (hfOwn γt p v).mpr
  | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_b hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hown⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact (hty_eq rty_b hr_b).trans hty_b,
      hrl, htrs, hgp, fun γt p v => (hown γt p v).trans (hfOwn γt p v).mpr⟩
  | @refShr _ _ id tyApps cArgs trArgs rty rTys rTrs inner _ _ hr hrl htrs hgp _ _ =>
    exact ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr,
      fun rty₀ h0 => by rw [hr] at h0; cases h0; rfl,
      hrl, htrs, hgp, fun _ _ _ => .rfl⟩
  | @hiResolved τ₀ _ _ _ _ _ hsh hres_hi _ _ _ _ _ _ _ =>
    subst hτ
    cases τ₀ with
    | ref _ _ _ => simp [HiTypeEnv.resolve?] at hres_hi
    | _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
  | _ => cases hτ

/-- Strip `.typeVar` / `.adtAlias` / `.patternPoly` wrappers on `SymTyAppCompat env (.box τ_in) t`
    down to `.box` or `.adtBox`, returning the inner `TyApp` and a uniform `ownPlace` packer. -/
private theorem cft_strip_box_compat {env : HiTypeEnv T GF Eff pc}
    {τ_in : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env (.box τ_in) t) :
    ∃ (innerApp : TyApp) (rty : ResolvedTy),
      (∀ rty₀, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      SymTyAppCompat env τ_in innerApp ∧
      (∀ (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal)
         (bid : AllocId) (sz : Size) (al : Align) (irty : ResolvedTy),
        p'.ptr.thin_pointer.provenance = some (bid, ()) →
        p'.ptr.metadata = none →
        p'.aligned = true →
        0 < p'.ptr.thin_pointer.addr →
        al.isAligned p'.ptr.thin_pointer.addr = true →
        TyApp.resolve? T pc env.hκ.toInstCtx innerApp false 64 = .ok irty →
        irty.ty.layout? T = some (.Sized sz al) →
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
          stackSlotTok T bid .Heap p'.ptr.thin_pointer.addr sz al ∗
          (evalTyAppPreds env.hκ.toInstCtx innerApp).ownPlace γt p' inner_v ⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.box p' inner_v)) := by
  generalize hτ : SymTy.box τ_in = τ' at hcomp
  induction hcomp with
  | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w _ ih =>
    rcases ih hτ with ⟨innerApp, rty, hty_eq, hcin, hpack⟩
    refine ⟨innerApp, rty,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      hcin, fun γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7 =>
        (hpack γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7).trans ?_⟩
    exact (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w γt p (.box p' inner_v)).mpr
  | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨innerApp, rty, hty_eq, hcin, hpack⟩
    refine ⟨innerApp, rty,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      hcin, fun γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7 =>
        (hpack γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7).trans ?_⟩
    have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a γt p (.box p' inner_v)
    dsimp only at heq0; rw [heq0]; exact (hfOwn γt p (.box p' inner_v)).mpr
  | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_b hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨innerApp, rty, hty_eq, hcin, hpack⟩
    refine ⟨innerApp, rty,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact (hty_eq rty_b hr_b).trans hty_b,
      hcin, fun γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7 =>
        (hpack γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7).trans
          (hfOwn γt p (.box p' inner_v)).mpr⟩
  | @box _ id tyApps cArgs trArgs rty rTys rTrs inner alloc? _ _ hr hrl htrs hgp _ hcin =>
    injection hτ with h_in; subst h_in
    refine ⟨.poly inner tyApps cArgs trArgs, rty,
      fun rty₀ h0 => by rw [hr] at h0; cases h0; rfl,
      hcin, fun γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    rw [evalTyAppPreds_poly_ownPlace_box env.hκ.toInstCtx hr hrl htrs hgp γt p p' inner_v]
    iintro ⟨Hpts, Htok, Hin⟩
    iexists bid, sz, al
    isplitr
    · ipureintro; simp only [h6]; exact ⟨h1, h2, h3, h4, h5, h7⟩
    iframe Hpts Htok Hin
  | @adtBox _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt mConsts' rTraits'
      inner _ _ hr hrl htrs hgp hadt hna hct hnone hbox ht0 _ hcin =>
    injection hτ with h_in; subst h_in
    refine ⟨.poly inner tyApps cArgs trArgs, rty,
      fun rty₀ h0 => by rw [hr] at h0; cases h0; rfl,
      hcin, fun γt p p' inner_v bid sz al irty h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    rw [evalTyAppPreds_poly_ownPlace_adtBox env.hκ.toInstCtx hr hrl htrs hgp hadt hna hct hnone hbox ht0 γt p p' inner_v]
    iintro ⟨Hpts, Htok, Hin⟩
    iexists bid, sz, al
    isplitr
    · ipureintro; simp only [h6]; exact ⟨h1, h2, h3, h4, h5, h7⟩
    iframe Hpts Htok Hin
  | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
    subst hτ
    cases τ₀ with
    | box _ => simp [SymTyIsLeafOrOpaque] at hleaf
    | _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
  | _ => cases hτ

/-- Strip wrappers on `SymTyAppCompat env (.tuple []) t` down to `.structTuple` (`fields = []`)
    or `.hiResolved` (`unitHiTyRel pc`), carrying the exact `ownPlace` back-transport. -/
private theorem cft_strip_unit_tuple_compat {env : HiTypeEnv T GF Eff pc}
    {t : TyApp} (hcomp : SymTyAppCompat env (.tuple []) t) :
    (∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt mConsts' rTraits' head,
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
      findAdt? pc.bundle declId = .ok adt ∧
      adt.kind = .Struct [] ∧
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') ∧
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
      adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
      rty.ty = .Tuple [] head none ∧
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt p v ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v)) ∨
    (∃ (H : HiTyRel T GF Eff pc),
      env.resolve? (.tuple []) = some H ∧
      H.semInterp.resolvedTy.pointee.layout.isSized = true ∧
      (∀ rty₀, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty₀ →
        rty₀.ty = H.semInterp.resolvedTy.ty) ∧
      (∀ γt p v, H.semInterp.ownPlace γt p v ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v)) := by
  generalize hτ : SymTy.tuple ([] : List SymTy) = τ' at hcomp
  induction hcomp with
  | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hr, hty_eq, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup, hown⟩ |
      ⟨H, hresH, hszH, htyH, hownH⟩
    · refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hr,
        fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup,
        fun γt p v => (hown γt p v).trans
          (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w γt p v).mpr⟩
    · refine Or.inr ⟨H, hresH, hszH,
        fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact htyH rty_w hr_a,
        fun γt p v => (hownH γt p v).trans
          (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w γt p v).mpr⟩
  | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hr, hty_eq, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup, hown⟩ |
      ⟨H, hresH, hszH, htyH, hownH⟩
    · refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hr,
        fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup,
        fun γt p v => (hown γt p v).trans ?_⟩
      have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a γt p v
      dsimp only at heq0; rw [heq0]; exact (hfOwn γt p v).mpr
    · refine Or.inr ⟨H, hresH, hszH,
        fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact htyH rty_w hr_a,
        fun γt p v => (hownH γt p v).trans ?_⟩
      have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a γt p v
      dsimp only at heq0; rw [heq0]; exact (hfOwn γt p v).mpr
  | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_b hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hr, hty_eq, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup, hown⟩ |
      ⟨H, hresH, hszH, htyH, hownH⟩
    · refine Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, mConsts', rTraits', head, hr,
        fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact (hty_eq rty_b hr_b).trans hty_b,
        hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup,
        fun γt p v => (hown γt p v).trans (hfOwn γt p v).mpr⟩
    · refine Or.inr ⟨H, hresH, hszH,
        fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_b.symm.trans (htyH rty_b hr_b),
        fun γt p v => (hownH γt p v).trans (hfOwn γt p v).mpr⟩
  | @structTuple _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
      mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
      htup _ hlen_sf hlen_f _ _ =>
    injection hτ with h_ts; subst h_ts
    have hsf0 : sizedFields = [] := by cases sizedFields with | nil => rfl | cons _ _ => cases hlen_sf
    have hf0 : fields = [] := by cases fields with | nil => rfl | cons _ _ => cases hlen_f
    subst hsf0; subst hf0
    exact Or.inl ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, mConsts', rTraits', head, hres,
      fun rty₀ h0 => by rw [hres] at h0; cases h0; rfl,
      hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC, htup, fun _ _ _ => .rfl⟩
  | @hiResolved τ₀ _ t₀ H rty_hi _ hsh hresH hszH hres_hi hty_hi _ hownH _ _ =>
    subst hτ
    cases τ₀ with
    | tuple τs' =>
      cases τs' with
      | nil =>
        exact Or.inr ⟨H, hresH, hszH,
          fun rty₀ hr₀ => by rw [hres_hi] at hr₀; cases hr₀; exact hty_hi,
          fun γt p v => (hownH γt p v).mpr⟩
      | cons _ _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
    | _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
  | _ => cases hτ

/-- Strip wrappers on `SymTyAppCompat env (.tuple τs) t` for non-empty `τs ≠ []` down to `.structTuple`. -/
private theorem cft_strip_nonempty_tuple_compat {env : HiTypeEnv T GF Eff pc}
    {τs : List SymTy} {t : TyApp} (hne : τs ≠ [])
    (hcomp : SymTyAppCompat env (.tuple τs) t) :
    ∃ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
      mConsts' rTraits' sizedFields head,
      TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty ∧
      (∀ rty₀, TyApp.resolve? T pc env.hκ.toInstCtx t false 64 = .ok rty₀ → rty.ty = rty₀.ty) ∧
      TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') ∧
      findAdt? pc.bundle declId = .ok adt ∧
      adt.kind = .Struct fields ∧
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') ∧
      (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none ∧
      adt.isBox = false ∧ (adt.isUnsafeCell || adt.isUnsafePinned) = false ∧
      rty.ty = .Tuple sizedFields head none ∧ NonPackedTy T rty.ty = true ∧
      τs.length = sizedFields.length ∧ τs.length = fields.length ∧
      (let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
       ∀ (i : Nat) off fty τᵢ ti,
         sizedFields[i]? = some (off, fty) → τs[i]? = some τᵢ → fieldApps[i]? = some ti →
         SymTyAppCompat env τᵢ ti ∧
         ∃ rty_i subSz subAl,
           TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
           rty_i.ty = fty ∧ fty.layout? T = some (.Sized subSz subAl) ∧
           off.raw + subSz.raw ≤ head.headSizeAndAlign.1.raw) ∧
      (∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt p v ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v) := by
  generalize hτ : SymTy.tuple τs = τ' at hcomp
  induction hcomp with
  | @typeVar _ _ _ _ _ _ _ rty_w _ _ hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hr, hty_eq, rest⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun γt p v => (rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2 γt p v).trans
        (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w harg_w hr_a hsz_w γt p v).mpr⟩
  | @adtAlias _ _ _ _ _ rty_w _ _ _ _ _ _ _ _ _ _ hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hr, hty_eq, rest⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact hty_eq rty_w hr_a,
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun γt p v => (rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2 γt p v).trans ?_⟩
    have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hr_w hrl_w htrs_w hgp_w hadt_w hkind_w hct_w hr_a γt p v
    dsimp only at heq0; rw [heq0]; exact (hfOwn γt p v).mpr
  | @patternPoly _ _ _ _ _ _ _ rty_w rty_b _ _ hr_w _ _ _ hr_b hty_b hfOwn _ _ _ ih =>
    rcases ih hτ with ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hr, hty_eq, rest⟩
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hr,
      fun rty₀ h0 => by rw [hr_w] at h0; cases h0; exact (hty_eq rty_b hr_b).trans hty_b,
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun γt p v => (rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2 γt p v).trans (hfOwn γt p v).mpr⟩
  | @structTuple _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt fields
      mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
      htup hnp hlen_sf hlen_f hlay_fn hf_comp =>
    injection hτ with h_ts; subst h_ts
    refine ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
      adt, fields, mConsts', rTraits', sizedFields, head, hres,
      fun rty₀ h0 => by rw [hres] at h0; cases h0; rfl,
      hrl, htrs, hgp, hadt, hkind, hct, hnone, hnotBox, hnotUC, htup, hnp, hlen_sf, hlen_f,
      fun i off fty τᵢ ti hsf hτi hfa => ⟨hf_comp i τᵢ ti hτi hfa, hlay_fn i ti off fty hfa hsf⟩,
      fun _ _ _ => .rfl⟩
  | @hiResolved τ₀ _ _ _ _ hleaf hsh _ _ _ _ _ _ _ _ =>
    subst hτ
    cases τ₀ with
    | tuple τs' =>
      cases τs' with
      | nil =>
        cases τs with
        | nil => exact absurd rfl hne
        | cons _ _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
      | cons _ _ => simp [SymTyIsLeafOrOpaque] at hleaf
    | _ => unfold RegionShapeEq at hsh; simp [ophShapeErase] at hsh
  | _ => cases hτ

/-- Field-by-field return tuple materialization turning per-field `CallRetPlaceWand`s,
    `[∗list₂]` field points-to, and `callRetShrLoansList` tokens into `evalOwnPlaceFieldList`
    + `OwnValLoanFracList`. -/
private theorem cft_storeTuple_fields
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest : MrPlace) {parentSz : Size} {parentAl : Align}
    (hal_dest : p_dest.aligned = true)
    (hparent_bnds : SizedPlaceAddrBounds T p_dest parentSz parentAl) :
    ∀ (k : Nat) (fieldApps : List TyApp) (sizedFields : List (Offset × _root_.MiniRust.Ty))
      (mvs : List MrValue) (vs : List SymVal) (τs : List SymTy),
      vs.length = τs.length →
      τs.length = sizedFields.length →
      mvs.length = sizedFields.length →
      fieldApps.length = sizedFields.length →
      (∀ (i : Nat) off fty τᵢ ti,
        sizedFields[i]? = some (off, fty) → τs[i]? = some τᵢ → fieldApps[i]? = some ti →
        ∃ rty_i subSz subAl,
          SymTyAppCompat env τᵢ ti ∧
          TyApp.resolve? T pc env.hκ.toInstCtx ti false 64 = .ok rty_i ∧
          rty_i.ty = fty ∧ fty.Wf T pc.env.prog ∧
          fty.layout? T = some (.Sized subSz subAl) ∧
          off.raw + subSz.raw ≤ parentSz.raw ∧
          subAl.isAligned (p_dest.ptr.thin_pointer.addr + off.bytes) = true) →
      live_place_inbounds T p_dest parentSz ∗
      ([∗list] f; mv ∈ sizedFields; mvs, live_place_pts T pc.env (placeOffset p_dest f.1) (.own 1) mv f.2) ∗
      ([∗list] i ↦ p ∈ vs.zip (τs.zip (mvs.zip (sizedFields.map Prod.snd))),
        ∀ (p_i : MrPlace) (pt_i : TyApp),
          ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
          PlaceInboundsForTy T p.2.2.2 p_i -∗
          live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
          ([∗list] ℓ ∈ callRetShrLoans p.1,
            match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
          |={⊤}=> ∃ v_llbc_i : LLBCVal,
            OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (i + k)) p_i p.1 p.2.1 pt_i v_llbc_i) ∗
      ([∗list] ℓ ∈ callRetShrLoansList vs,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) ⊢@{IProp GF}
      |={⊤}=> ∃ vs_llbc : List LLBCVal,
        ⌜vs_llbc.length = vs.length⌝ ∗
        evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          fieldApps p_dest sizedFields γt vs_llbc 64 ∗
        OwnValLoanFracList env L Γ Γ_symB S γt F k vs τs vs_llbc
  | k, [], [], [], [], [] => fun _ _ _ _ _ => by
    iintro _
    imodintro; iexists []
    isplitr; · ipureintro; rfl
    isplitr
    · rw [evalOwnPlaceFieldList.eq_def]; itrivial
    · iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).mpr; itrivial
  | k, ti :: fApps, (off, fty) :: sfs, mv :: mvs, v :: vs, τ :: τs =>
      fun hlen_vs hlen_τs hlen_mvs hlen_fa hfields => by
    obtain ⟨rty_0, subSz, subAl, hcomp_0, hres_0, hty_0, hwf_0, hlay_0, hfit_0, hal_0⟩ :=
      hfields 0 off fty τ ti rfl rfl rfl
    dsimp only [List.map, List.zip, List.zipWith, callRetShrLoansList]
    iintro ⟨#Hinb_p, Hpts_all, Hwands_all, Htoks_all⟩
    icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hpts_all with ⟨Hpts_0, Hpts_tl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hwands_all with ⟨Hwand_0, Hwands_tl⟩
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Htoks_all with ⟨Htoks_0, Htoks_tl⟩
    let p_0 := placeOffset p_dest off
    have hal_p0 : p_0.aligned = true := by simp [p_0, placeOffset, hal_dest]
    have hcompat_0 : CallRetAppCompat env τ fty p_0 ti :=
      ⟨hcomp_0, hal_p0, rty_0, hres_0, hty_0, hwf_0⟩
    have hbnds_0 : SizedPlaceAddrBounds T p_0 subSz subAl :=
      hparent_bnds.sub_place (by simp only [Size.bytes, Int.ofNat_eq_natCast]; omega) hal_0
    ihave #Hinb_0_live := live_place_inbounds_offset p_dest parentSz off subSz hfit_0 $$ Hinb_p
    ihave #Hinb_0 : PlaceInboundsForTy T fty p_0 $$ []
    · unfold PlaceInboundsForTy; simp only [hlay_0]
      isplitr; · ipureintro; exact hbnds_0
      iexact Hinb_0_live
    ihave Hgo_0 := Hwand_0 $$ %p_0 %ti %hcompat_0 Hinb_0 Hpts_0 Htoks_0
    imod Hgo_0 with ⟨%v_llbc_0, Hvap_0⟩
    icases (show OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (0 + k)) p_0 v τ ti v_llbc_0 ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx k) v τ v_llbc_0 ∗
        (evalTyAppPreds env.hκ.toInstCtx ti).ownPlace γt p_0 v_llbc_0 from by
      rw [Nat.zero_add]; exact .rfl) $$ Hvap_0
      with ⟨Hfrac_0, Hown_0⟩
    have hshift :
        ([∗list] i ↦ p ∈ List.zipWith Prod.mk vs (List.zipWith Prod.mk τs (List.zipWith Prod.mk mvs (sfs.map Prod.snd))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx ((i + 1) + k)) p_i p.1 p.2.1 pt_i v_llbc_i) ⊢@{IProp GF}
        ([∗list] i ↦ p ∈ vs.zip (τs.zip (mvs.zip (sfs.map Prod.snd))),
          ∀ (p_i : MrPlace) (pt_i : TyApp),
            ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
            PlaceInboundsForTy T p.2.2.2 p_i -∗
            live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
            ([∗list] ℓ ∈ callRetShrLoans p.1,
              match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
            |={⊤}=> ∃ v_llbc_i : LLBCVal,
              OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (i + (k + 1))) p_i p.1 p.2.1 pt_i v_llbc_i) := by
      dsimp only [List.zip]
      have hfn :
          (fun (i : Nat) (p : SymVal × SymTy × MrValue × _root_.MiniRust.Ty) =>
            iprop(∀ (p_i : MrPlace) (pt_i : TyApp),
              ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
              PlaceInboundsForTy T p.2.2.2 p_i -∗
              live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
              ([∗list] ℓ ∈ callRetShrLoans p.1,
                match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
              |={⊤}=> ∃ v_llbc_i : LLBCVal,
                OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx ((i + 1) + k)) p_i p.1 p.2.1 pt_i v_llbc_i)) =
          (fun (i : Nat) (p : SymVal × SymTy × MrValue × _root_.MiniRust.Ty) =>
            iprop(∀ (p_i : MrPlace) (pt_i : TyApp),
              ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
              PlaceInboundsForTy T p.2.2.2 p_i -∗
              live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
              ([∗list] ℓ ∈ callRetShrLoans p.1,
                match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
              |={⊤}=> ∃ v_llbc_i : LLBCVal,
                OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx (i + (k + 1))) p_i p.1 p.2.1 pt_i v_llbc_i)) := by
        funext i p
        rw [show (i + 1) + k = i + (k + 1) by omega]
      rw [hfn]
    ihave Hwands_tl' := hshift $$ Hwands_tl
    imod (cft_storeTuple_fields env L Γ Γ_symB S γt F p_dest hal_dest hparent_bnds
      (k + 1) fApps sfs mvs vs τs
      (Nat.succ.inj hlen_vs) (Nat.succ.inj hlen_τs) (Nat.succ.inj hlen_mvs) (Nat.succ.inj hlen_fa)
      (fun i off' fty' τᵢ ti' h1 h2 h3 => hfields (i + 1) off' fty' τᵢ ti' h1 h2 h3))
      $$ [Hinb_p Hpts_tl Hwands_tl' Htoks_tl] with ⟨%vs_tl, %hlen_tl, Hown_tl, Hfrac_tl⟩
    · iframe Hinb_p Hpts_tl Hwands_tl' Htoks_tl
    imodintro; iexists (v_llbc_0 :: vs_tl)
    isplitr; · ipureintro; exact congrArg Nat.succ hlen_tl
    isplitl [Hown_0 Hown_tl]
    · have heq_fl : evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (ti :: fApps) p_dest ((off, fty) :: sfs) γt (v_llbc_0 :: vs_tl) 64 =
        iprop((evalTyAppPreds env.hκ.toInstCtx ti).ownPlace γt p_0 v_llbc_0 ∗
          evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
            fApps p_dest sfs γt vs_tl 64) := by
        rw [evalOwnPlaceFieldList.eq_def]
        dsimp only
        rw [← evalTyAppPreds_ownPlace]
      rw [heq_fl]
      iframe Hown_0 Hown_tl
    · iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v vs τ τs v_llbc_0 vs_tl).mpr
      iframe Hfrac_0 Hfrac_tl
  | _, [], _ :: _, _, _, _ => fun _ _ _ h => by cases h
  | _, _ :: _, [], _, _, _ => fun _ _ _ h => by cases h
  | _, _ :: _, _ :: _, [], _, _ => fun _ _ h _ => by cases h
  | _, _ :: _, _ :: _, _ :: _, _, [] => fun _ h _ _ => by cases h
  | _, _ :: _, _ :: _, _ :: _, [], _ :: _ => fun h _ _ _ => by cases h
  | _, [], [], _ :: _, _, _ => fun _ _ h _ => by cases h
  | _, [], [], [], _, _ :: _ => fun _ h _ _ => by cases h
  | _, [], [], [], _ :: _, [] => fun h _ _ _ => by cases h

/-- Concrete `CallRetPlaceBridge` instantiation for `env : HiTypeEnv T GF Eff pc` under
    `HiEnvPolyCoherent env` and `HiEnvTupleStandard env` (`[P1-B133-4]` closed). -/
noncomputable def mkCallRetPlaceBridge
    {env : HiTypeEnv T GF Eff pc}
    (hpoly : HiEnvPolyCoherent env)
    (htupStd : HiEnvTupleStandard env) :
    CallRetPlaceBridge GF env where
  storeBorrowFree {krate} {fd} {ctx} {bridge} L Γ Γ_symB S γt F p_dest σ τ destApp {H} hres _a_l1 a_hi rv hcompat hbinds _hrel := by
    iintro _Hinb Hpts Hval
    icases cft_live_place_pts_hi_isSized H p_dest (.own 1) rv $$ Hpts with ⟨%hsized, Hpts⟩
    imod (H.hi_store_val_hiPlace γt p_dest a_hi rv ⊤ hsized CoPset.subseteq_top) $$ [Hpts Hval]
      with ⟨%v_llbc, HownHi⟩
    · iframe Hpts Hval
    icases (show H.ownHiPlace γt p_dest a_hi v_llbc ⊢@{IProp GF}
        H.ownRel γt a_hi v_llbc ∗ H.semInterp.ownPlace γt p_dest v_llbc from .rfl) $$ HownHi
      with ⟨Hrel, Hpl⟩
    imodintro; iexists v_llbc
    unfold OwnValAppPlace
    isplitl [Hrel]
    · iapply (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ τ τ v_llbc a_hi hres hbinds).mpr
      iexact Hrel
    · iapply (hcompat.1.ownPlace_to_hiSem hpoly hres γt p_dest v_llbc).mpr
      iexact Hpl
  storeBorrowFreeNilTuple L Γ Γ_symB S γt F p_dest destApp {H} a_hi rv hres hcompat := by
    have hH_eq : H = unitHiTyRel pc := by
      rw [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def] at hres
      simp at hres; exact hres.symm
    subst hH_eq
    iintro _Hinb Hpts Hval
    have hsized : (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.pointee.layout.isSized = true := rfl
    imod ((unitHiTyRel (GF := GF) (Eff := Eff) pc).hi_store_val_hiPlace γt p_dest a_hi rv ⊤ hsized CoPset.subseteq_top) $$ [Hpts Hval]
      with ⟨%v_llbc, HownHi⟩
    · iframe Hpts Hval
    icases (show (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownHiPlace γt p_dest a_hi v_llbc ⊢@{IProp GF}
        ⌜v_llbc = .unit⌝ ∗ (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.ownPlace γt p_dest v_llbc from .rfl) $$ HownHi
      with ⟨%hv_eq, Hpl⟩
    subst hv_eq
    imodintro; iexists .unit
    unfold OwnValAppPlace
    isplitr [Hpl]
    · unfold LLBCVal.unit
      iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F [] [] []).mpr
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F 0).mpr; itrivial
    · iapply (hcompat.1.ownPlace_to_hiSem hpoly hres γt p_dest .unit).mpr
      iexact Hpl
  unpackBorrowFreeTuple {krate} {fd} {ctx} {bridge} γt τs {H} hres a_l1 a_hi rv hrel := by
    cases τs with
    | nil =>
      have hH_eq : H = unitHiTyRel pc := by
        rw [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def] at hres
        simp at hres; exact hres.symm
      subst hH_eq
      iintro Hval
      icases (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt a_hi rv).mp $$ Hval with %hrv
      subst hrv
      iexists []
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      · dsimp only [unpackRightProd, List.zip, List.zipWith]
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons τ₀ τs_tl =>
      have hne : τ₀ :: τs_tl ≠ [] := List.cons_ne_nil _ _
      obtain ⟨fs, sizedFields, head, hwf, htys, hnp, hH_eq, hres_fs⟩ := htupStd (τ₀ :: τs_tl) H hne hres
      subst hH_eq
      have hfrel : FieldHiListCarrierRel env ctx bridge.rel (τ₀ :: τs_tl) fs hres_fs
          (cast (ctx.carrier_tuple (τ₀ :: τs_tl)) a_l1) a_hi :=
        bridge.rel_tuple (τ₀ :: τs_tl) fs sizedFields head hwf htys hnp hres_fs hres a_l1 a_hi hrel
      cases rv with
      | Tuple mvs =>
        dsimp only [tupleHiTyRel, tupleHiTyRelWithSem]
        iintro Hval
        icases cft_hiOwnValList_to_ownBorrowFreeArgs bridge γt (τ₀ :: τs_tl) fs hres_fs
          (cast (ctx.carrier_tuple (τ₀ :: τs_tl)) a_l1) a_hi mvs hfrel $$ Hval
          with ⟨%⟨hlen_mv, hlen_τ⟩, Hargs⟩
        have hlen_sf : mvs.length = sizedFields.length := by
          have h1 : (sizedFields.map (·.2)).length = fs.tys.length := congrArg List.length htys
          rw [List.length_map] at h1; omega
        iexists (mvs.zip (sizedFields.map (·.2)))
        isplitr [Hargs]
        · ipureintro
          have hmr : mrTupleParts? (.Tuple mvs) (.Tuple sizedFields head none) =
              some (mvs.zip (sizedFields.map (·.2))) := by
            simp [mrTupleParts?, hlen_sf]
          refine ⟨hmr, ?_⟩
          simp [List.length_zip, hlen_mv, ← htys, hlen_τ]
        · rw [htys]; iexact Hargs
      | _ =>
        dsimp only [tupleHiTyRel, tupleHiTyRelWithSem]
        iintro %hf; cases hf
  storeRefMut L Γ Γ_symB S γt F p_dest p_in ℓ σ ρ τ_in destApp {H_in} a_hi v_in
      hcompat hres_in hbinds hsized_in := by
    obtain ⟨hcomp, _hal, rty_d, hres_d, hty_d, _⟩ := hcompat
    obtain ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hcin, hown⟩ :=
      cft_strip_refMut_compat hcomp
    have hrty_eq : rty.ty = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) :=
      (hty_eq rty_d hres_d).trans hty_d
    iintro _Hinb Hpts #Haddr HownHi _Hinb_in
    icases (show H_in.ownHiPlace γt p_in a_hi v_in ⊢@{IProp GF}
        H_in.ownRel γt a_hi v_in ∗ H_in.semInterp.ownPlace γt p_in v_in from .rfl) $$ HownHi
      with ⟨Hrel_in, Hpl_in⟩
    imodintro; iexists (.borrowMut (L ℓ) v_in)
    unfold OwnValAppPlace
    isplitl [Hrel_in]
    · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (.sym σ τ_in) ρ τ_in
        (.borrowMut (L ℓ) v_in) hsized_in).mpr
      iexists v_in
      isplitr; · ipureintro; rfl
      iapply (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F.atInner σ τ_in τ_in v_in a_hi hres_in hbinds).mpr
      iexact Hrel_in
    · iapply hown γt p_dest (.borrowMut (L ℓ) v_in)
      rw [evalTyAppPreds_poly_ownPlace_refMut env.hκ.toInstCtx hr hrl htrs hgp γt p_dest (L ℓ) v_in]
      iexists p_in
      rw [hrty_eq]
      isplitl [Hpts]; · iexact Hpts
      isplitr; · iexact Haddr
      iapply (hcin.ownPlace_to_hiSem hpoly hres_in γt p_in v_in).mpr
      iexact Hpl_in
  storeRefShr L Γ Γ_symB S γt F p_dest p_in ℓ ρ τ_in destApp {H_in} {e_pin} {q}
      hcompat hS hF hsized_in := by
    obtain ⟨hcomp, _hal, rty_d, hres_d, hty_d, _⟩ := hcompat
    obtain ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, inner, hr, hty_eq, hrl, htrs, hgp, hown⟩ :=
      cft_strip_refShr_compat hcomp
    have hrty_eq : rty.ty = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) :=
      (hty_eq rty_d hres_d).trans hty_d
    iintro _Hinb Hpts #Haddr Htok
    imodintro; iexists (.borrowShr (L ℓ))
    unfold OwnValAppPlace
    isplitl [Htok]
    · iapply (OwnValLoanFrac_borrowShr_sized_iff env L Γ Γ_symB S γt F ℓ τ_in ρ τ_in
        (.borrowShr (L ℓ)) hsized_in hF hS).mpr
      isplitr; · ipureintro; rfl
      iexact Htok
    · iapply hown γt p_dest (.borrowShr (L ℓ))
      rw [evalTyAppPreds_poly_ownPlace_refShr env.hκ.toInstCtx hr hrl htrs hgp γt p_dest
        (v := .borrowShr (L ℓ)) (by intro h; cases h) rfl]
      iexists (L ℓ), p_in
      isplitr; · ipureintro; rfl
      rw [hrty_eq]
      iframe Hpts Haddr
  storeBox L Γ Γ_symB S γt F p_dest p_heap bid mv_in ty_in ty_box v_in τ_in destApp
      hcompat hinner_ok := by
    obtain ⟨hcomp, _hal, rty_d, hres_d, hty_d, _⟩ := hcompat
    obtain ⟨innerApp, rty, hty_eq, hcin, hpack⟩ := cft_strip_box_compat hcomp
    obtain ⟨irty, hres_in⟩ := hcin.resolve?_ok
    obtain ⟨hirty_eq, hno_slice, hwf_in⟩ := hinner_ok innerApp irty hcin hres_in
    have hrty_eq : rty.ty = ty_box := (hty_eq rty_d hres_d).trans hty_d
    iintro _Hinb Hpts Hbox Hcont Htoks
    have hbox_ent : boxHeapPointeeRes (GF := GF) pc p_heap bid mv_in ty_in ⊢@{IProp GF}
        ∃ (sz_in : Size) (al_in : Align),
          ⌜p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
            p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
            0 < p_heap.ptr.thin_pointer.addr ∧
            al_in.isAligned p_heap.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_heap.ptr.thin_pointer.addr + sz_in.bytes) .Unsigned (Target.ptrSize T) = true ∧
            ty_in.layout? T = some (.Sized sz_in al_in)⌝ ∗
          stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in ∗
          live_place_pts T pc.env p_heap (.own 1) mv_in ty_in := by
      unfold boxHeapPointeeRes
      cases ty_in with
      | Slice el => exact False.elim (hno_slice el rfl)
      | _ => exact .rfl
    icases hbox_ent $$ Hbox
      with ⟨%sz_in, %al_in, %⟨hprov, hmeta, hal_h, hpos, hal_in, hinb_u, hlay_in⟩, Hslot, Hpts_in⟩
    icases stackSlotTok_to_live_place_inbounds bid .Heap p_heap.ptr.thin_pointer.addr sz_in al_in $$ Hslot
      with ⟨Hslot, #Hinb_raw⟩
    have hp_eq : ({ ptr := ({ addr := p_heap.ptr.thin_pointer.addr, provenance := some (bid, ()) } :
        ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = p_heap := by
      rcases p_heap with ⟨⟨⟨addr, prov⟩, meta_h⟩, al_fl⟩
      dsimp only at hprov hmeta hal_h
      subst hprov; subst hmeta; subst hal_h
      rfl
    have hcompat_in : CallRetAppCompat env τ_in ty_in p_heap innerApp :=
      ⟨hcin, hal_h, irty, hres_in, hirty_eq, hwf_in⟩
    ihave #Hinb_in : PlaceInboundsForTy T ty_in p_heap $$ []
    · unfold PlaceInboundsForTy; simp only [hlay_in]
      isplitr
      · ipureintro; exact ⟨hpos, hal_in, hinb_u⟩
      · iapply (show live_place_inbounds T
            { ptr := ({ addr := p_heap.ptr.thin_pointer.addr, provenance := some (bid, ()) } :
                ThinPointer (BasicProvenance Unit)).widen none, aligned := true } sz_in ⊢@{IProp GF}
          live_place_inbounds T p_heap sz_in from by rw [hp_eq])
        iexact Hinb_raw
    ihave Hgo_in := Hcont $$ %innerApp %hcompat_in Hinb_in Hpts_in Htoks
    imod Hgo_in with ⟨%v_llbc_in, Hvap_in⟩
    icases (show OwnValAppPlace env L Γ Γ_symB S γt F.atInner p_heap v_in τ_in innerApp v_llbc_in ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_in τ_in v_llbc_in ∗
        (evalTyAppPreds env.hκ.toInstCtx innerApp).ownPlace γt p_heap v_llbc_in from .rfl) $$ Hvap_in
      with ⟨Hfrac_in, Hown_in⟩
    imodintro; iexists (.box p_heap v_llbc_in)
    unfold OwnValAppPlace
    isplitl [Hfrac_in]
    · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in τ_in p_heap v_llbc_in).mpr
      iexact Hfrac_in
    · iapply (hpack γt p_dest p_heap v_llbc_in bid sz_in al_in irty hprov hmeta hal_h hpos hal_in
        hres_in (by rw [hirty_eq]; exact hlay_in))
      rw [hrty_eq]
      iframe Hpts Hslot Hown_in
  storeTuple L Γ Γ_symB S γt F p_dest rv ty_tup vs τs mrParts destApp
      hcompat hmr hlen_vs hlen_τs := by
    obtain ⟨hcomp, hal_dest, rty_d, hres_d, hty_d, hwf_tup⟩ := hcompat
    cases τs with
    | nil =>
      have hvs_nil : vs = [] := List.eq_nil_of_length_eq_zero hlen_vs
      have hmr_nil : mrParts = [] := List.eq_nil_of_length_eq_zero hlen_τs.symm
      subst hvs_nil; subst hmr_nil
      iintro _Hinb Hpts _Hwands _Htoks
      rcases cft_strip_unit_tuple_compat hcomp with
        ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
         adt, mConsts', rTraits', head, hr, hty_eq, hrl, htrs, hgp, hadt, hkind, hct, hnone, hnb, hnuc, htup, hown⟩ |
        ⟨H, hresH, hszH, htyH, hownH⟩
      · have hty_tup_eq : ty_tup = .Tuple [] head none :=
          hty_d.symm.trans ((hty_eq rty_d hres_d).symm.trans htup)
        subst hty_tup_eq
        have hrv_eq : rv = .Tuple [] := by
          cases rv with
          | Tuple mvs =>
            simp only [mrTupleParts?, List.length_nil] at hmr
            split at hmr <;> try cases hmr
            rename_i hlen_m
            simp only [beq_iff_eq] at hlen_m
            exact congrArg Value.Tuple (List.eq_nil_of_length_eq_zero hlen_m)
          | _ => simp [mrTupleParts?] at hmr
        subst hrv_eq
        have hal_list : ∀ f ∈ ([] : List (Offset × _root_.MiniRust.Ty)), ∀ fsz fal,
            f.2.layout? T = some (.Sized fsz fal) →
            fal.isAligned (p_dest.ptr.thin_pointer.addr + f.1.bytes) = true :=
          fun _ hf => False.elim (List.not_mem_nil hf)
        icases (live_place_pts_tuple_split (GF := GF) pc.env p_dest (.own 1) [] [] head hwf_tup hal_list).mp $$ Hpts
          with ⟨%id_m, %off_m, Hmeta, _, _, Hgaps⟩
        imodintro; iexists (.tuple [])
        unfold OwnValAppPlace
        isplitr [Hmeta Hgaps]
        · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F [] [] []).mpr
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F 0).mpr; itrivial
        · iapply hown γt p_dest (.tuple [])
          rw [evalTyAppPreds_poly_ownPlace_struct_aligned env.hκ.toInstCtx hr hrl htrs hgp hadt hkind hct
            hnone hnb hnuc htup γt p_dest [] ⟨rfl, rfl⟩ rfl]
          rw [htup]
          iexists id_m, off_m
          isplitl [Hmeta]; · iexact Hmeta
          isplitr [Hgaps]
          · dsimp only [List.map]; rw [evalOwnPlaceFieldList.eq_def]; itrivial
          · iexact Hgaps
      · have hH_eq : H = unitHiTyRel pc := by
          rw [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def] at hresH
          simp at hresH; exact hresH.symm
        subst hH_eq
        have hty_tup_eq : ty_tup = (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.ty :=
          hty_d.symm.trans (htyH rty_d hres_d)
        subst hty_tup_eq
        have hrv_eq : rv = .Tuple [] := by
          cases rv with
          | Tuple mvs =>
            dsimp only [unitHiTyRel_resolvedTy, unitResolvedTy, MiniRust.Poly.unitTy, mrTupleParts?] at hmr
            split at hmr <;> try cases hmr
            rename_i hlen_m
            simp only [List.length_nil, beq_iff_eq] at hlen_m
            exact congrArg Value.Tuple (List.eq_nil_of_length_eq_zero hlen_m)
          | _ => dsimp only [unitHiTyRel_resolvedTy, unitResolvedTy, MiniRust.Poly.unitTy, mrTupleParts?] at hmr; cases hmr
        subst hrv_eq
        ihave Hval : (unitHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt () (.Tuple []) $$ []
        · iapply (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () (.Tuple [])).mpr
          ipureintro; rfl
        imod ((unitHiTyRel (GF := GF) (Eff := Eff) pc).hi_store_val_hiPlace γt p_dest () (.Tuple []) ⊤ hszH CoPset.subseteq_top)
          $$ [Hpts Hval] with ⟨%v_llbc, HownHi⟩
        · iframe Hpts Hval
        icases (show (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownHiPlace γt p_dest () v_llbc ⊢@{IProp GF}
            ⌜v_llbc = .unit⌝ ∗ (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.ownPlace γt p_dest v_llbc from .rfl) $$ HownHi
          with ⟨%hv_eq, Hpl⟩
        subst hv_eq
        imodintro; iexists .unit
        unfold OwnValAppPlace
        isplitr [Hpl]
        · unfold LLBCVal.unit
          iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F [] [] []).mpr
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F 0).mpr; itrivial
        · iapply hownH γt p_dest .unit; iexact Hpl
    | cons τ₀ τs_tl =>
      let τs := τ₀ :: τs_tl
      have hne : τs ≠ [] := List.cons_ne_nil _ _
      obtain ⟨id, tyApps, cArgs, trArgs, rty, rTys, rTrs, declId, tArgs, cArgs', trArgs',
        adt, fields, mConsts', rTraits', sizedFields, head, hr, hty_eq, hrl, htrs, hgp, hadt,
        hkind, hct, hnone, hnb, hnuc, htup, hnp, hlen_sf, hlen_f, hf_info, hown⟩ :=
        cft_strip_nonempty_tuple_compat hne hcomp
      have hty_tup_eq : ty_tup = .Tuple sizedFields head none :=
        hty_d.symm.trans ((hty_eq rty_d hres_d).symm.trans htup)
      subst hty_tup_eq
      have hrv_mvs : ∃ mvs : List MrValue,
          rv = .Tuple mvs ∧ mvs.length = sizedFields.length ∧
          mrParts = mvs.zip (sizedFields.map Prod.snd) := by
        cases rv with
        | Tuple mvs =>
          dsimp only [mrTupleParts?] at hmr
          split at hmr <;> try cases hmr
          rename_i hlen_m
          simp only [beq_iff_eq] at hlen_m
          exact ⟨mvs, rfl, hlen_m, rfl⟩
        | _ => simp [mrTupleParts?] at hmr
      rcases hrv_mvs with ⟨mvs, rfl, hlen_mvs, rfl⟩
      obtain ⟨hf_wf, _⟩ := _root_.MiniRust.Ty.wf_tuple_none T pc.env.prog sizedFields head hwf_tup
      iintro #Hinb Hpts Hwands Htoks
      have hlay_tup : (_root_.MiniRust.Ty.Tuple sizedFields head none).layout? T =
          some (.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) := rfl
      icases (show PlaceInboundsForTy T (.Tuple sizedFields head none) p_dest ⊢@{IProp GF}
          ⌜SizedPlaceAddrBounds T p_dest head.headSizeAndAlign.1 head.headSizeAndAlign.2⌝ ∗
          live_place_inbounds T p_dest head.headSizeAndAlign.1 from by
        unfold PlaceInboundsForTy; simp only [hlay_tup]; exact .rfl) $$ Hinb
        with ⟨%hbnds_p, #Hinb_p⟩
      ihave %hal_p := live_place_pts_tuple_aligned pc.env p_dest (.own 1)
        (.Tuple mvs) sizedFields head $$ Hpts
      have hnp_t : NonPackedTy T (.Tuple sizedFields head none) = true := by rw [← htup]; exact hnp
      have hal_fields := tupleFieldsAligned_of_nonPacked T p_dest sizedFields head hnp_t hal_p
      have hal_list : ∀ f ∈ sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
          fal.isAligned (p_dest.ptr.thin_pointer.addr + f.1.bytes) = true :=
        tupleFieldsAligned_implies p_dest sizedFields hal_fields
      icases (live_place_pts_tuple_split (GF := GF) pc.env p_dest (.own 1) mvs sizedFields head hwf_tup hal_list).mp $$ Hpts
        with ⟨%id_m, %off_m, Hmeta, _, Helems, Hgaps⟩
      let fieldApps := fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      imod (cft_storeTuple_fields (hlc := hlc) env L Γ Γ_symB S γt F p_dest hal_dest hbnds_p
        0 fieldApps sizedFields mvs vs τs hlen_vs hlen_sf hlen_mvs
        (by simp [fieldApps, ← hlen_f, hlen_sf])
        (fun i off fty τᵢ ti hsf hτi hfa => by
          obtain ⟨hcomp_i, rty_i, subSz, subAl, hres_i, hty_i, hlay_i, hfit_i⟩ :=
            hf_info i off fty τᵢ ti hsf hτi hfa
          have hf_mem : (off, fty) ∈ sizedFields := List.mem_of_getElem? hsf
          obtain ⟨hwf_i, _, _, _, _⟩ := hf_wf (off, fty) hf_mem
          exact ⟨rty_i, subSz, subAl, hcomp_i, hres_i, hty_i, hwf_i, hlay_i, hfit_i,
            hal_list (off, fty) hf_mem subSz subAl hlay_i⟩))
        $$ [Hinb_p Helems Hwands Htoks] with ⟨%vs_llbc, %hlen_vl, Hown_el, Hfrac_el⟩
      · isplitr [Helems Hwands Htoks]; · iexact Hinb_p
        isplitl [Helems]; · iexact Helems
        isplitl [Hwands]
        · iclear Hinb Hinb_p; istop; exact .rfl
        · iclear Hinb Hinb_p; istop; exact .rfl
      imodintro; iexists (.tuple vs_llbc)
      unfold OwnValAppPlace
      isplitl [Hfrac_el]
      · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F vs τs vs_llbc).mpr
        isplitr; · ipureintro; exact ⟨hlen_vs, hlen_vl⟩
        iexact Hfrac_el
      · iapply hown γt p_dest (.tuple vs_llbc)
        rw [evalTyAppPreds_poly_ownPlace_struct_aligned env.hκ.toInstCtx hr hrl htrs hgp hadt hkind hct
          hnone hnb hnuc htup γt p_dest vs_llbc
          ⟨by rw [hlen_vl, hlen_vs, hlen_sf], by rw [hlen_vl, hlen_vs, hlen_f]⟩ hal_fields]
        rw [htup]
        iexists id_m, off_m
        iframe Hmeta Hown_el Hgaps

end ConcreteCallRetPlaceBridge

end Aeneas.IrisWP
