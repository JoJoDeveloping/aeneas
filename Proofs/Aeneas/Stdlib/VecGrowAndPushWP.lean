/-
  High-Level `aeneasPolyFnSpec` & `ExternFunCharon` Bridges for `Vec<T, Global>::push`
  and `RawVecInner::grow_amortized` (`Aeneas.Stdlib.VecGrowAndPushWP`, Milestone `M70`).

  Wave-4A module connecting `VecGrowAndPushWPCore` (`M70a`) directly to `OwnStateSpecs` (`M47`):
  - **Section 1**: `ParamTuple` / `ReturnAndBackTuple` / `PlaceInboundsFor` / `VecBridgeRel` /
      `VecEraseCompat` helpers, `live_frame_args_pts` extraction, and polymorphic Layer-1
      `vecPushPolyITreeModel` (`vec_push_itree` covering both non-ZST `T` and ZST `T` `Vec<()>`).
  - **Section 2**: `vecPushCoreSpec` → `aeneasPolyFnSpec` lifting theorem
      (`vecPush_aeneasPolyFnSpec_of_core`) and unified three-path `vecPush_aeneasPolyFnSpec_of_threePath`
      covering both `vecPushSafeBound = true` and `vecPushSafeBound = false` (`TermPost .Abort`).
  - **Section 3**: Path-2 fast-write `vecHiTyRelWithSem_push_fast_step`, end-to-end three-path
      `Vec::push` assembly (`vecPush_threePath_from_steps`), standalone `RawVecInner::grow_amortized`
      wrapper, and ready-to-register `mkVecPushExternFunCharon` / `mkVecPushExternFunCharon_threePath`.
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens, projection-only on `ValidHiInst`).
-/
import Proofs.Aeneas.Stdlib.VecGrowAndPushWPCore
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `ParamTuple` / `ReturnAndBackTuple` / `PlaceInboundsFor` & `VecBridgeRel` Helpers -/

private theorem list_attach_map_idem {α : Type _} (xs : List α)
    (f : α → α) (h : ∀ x ∈ xs, f (f x) = f x) :
    (xs.attach.map fun ⟨x, _⟩ => f x).attach.map (fun ⟨x, _⟩ => f x) =
      xs.attach.map (fun ⟨x, _⟩ => f x) := by
  have h1 : ∀ (ys : List α), ys.attach.map (fun ⟨y, _⟩ => f y) = ys.map f := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys _ => simp [List.attach_cons]
  rw [h1, h1, List.map_map]
  exact List.map_congr_left (fun x hx => h x hx)

mutual
  private theorem symTraitRef_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b cid =>
      subst htr
      have ih := symTraitRef_eraseSlotRegions_idem b
      simpa [SymTraitRef.eraseSlotRegions] using ih
    | itemClause b aid cid =>
      subst htr
      have ih := symTraitRef_eraseSlotRegions_idem b
      simpa [SymTraitRef.eraseSlotRegions] using ih
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.eraseSlotRegions]
      rw [show (List.map (fun _ => RegionVar.erased) (List.map (fun _ => RegionVar.erased) rs)) =
          List.map (fun _ => RegionVar.erased) rs by simp [Function.comp]]
      congr 1
      · refine list_attach_map_idem ts SymTy.eraseSlotTy (fun t ht => ?_)
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact symTy_eraseSlotTy_idem t
      · refine list_attach_map_idem trs SymTraitRef.eraseSlotRegions (fun r hr => ?_)
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact symTraitRef_eraseSlotRegions_idem r
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.eraseSlotRegions]
      refine congrArg (SymTraitRef.builtinOrAuto tid) ?_
      refine list_attach_map_idem assocTys (fun p => (p.1, p.2.eraseSlotTy)) (fun ⟨aid, t⟩ ht => ?_)
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact Prod.ext rfl (symTy_eraseSlotTy_idem t)
  termination_by sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [SymTraitRef.traitImpl.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec] at *
    all_goals omega

  private theorem symTy_eraseSlotTy_idem (τ : SymTy) :
      τ.eraseSlotTy.eraseSlotTy = τ.eraseSlotTy := by
    cases hτ : τ with
    | scalar _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | rawPtr inner kind =>
      subst hτ
      have ih := symTy_eraseSlotTy_idem inner
      simpa [SymTy.eraseSlotTy] using ih
    | box inner =>
      subst hτ
      have ih := symTy_eraseSlotTy_idem inner
      simpa [SymTy.eraseSlotTy] using ih
    | ref _ inner _ =>
      subst hτ
      have ih := symTy_eraseSlotTy_idem inner
      simpa [SymTy.eraseSlotTy] using ih
    | array elem len =>
      subst hτ
      have ih := symTy_eraseSlotTy_idem elem
      simpa [SymTy.eraseSlotTy] using ih
    | slice elem =>
      subst hτ
      have ih := symTy_eraseSlotTy_idem elem
      simpa [SymTy.eraseSlotTy] using ih
    | pattern base pat =>
      subst hτ
      have ih := symTy_eraseSlotTy_idem base
      simpa [SymTy.eraseSlotTy] using ih
    | fnDef fp rs =>
      subst hτ
      simp [SymTy.eraseSlotTy, Function.comp]
    | traitType tr aid =>
      subst hτ
      have ih := symTraitRef_eraseSlotRegions_idem tr
      simpa [SymTy.eraseSlotTy] using ih
    | tuple elems =>
      subst hτ
      simp only [SymTy.eraseSlotTy]
      refine congrArg SymTy.tuple ?_
      refine list_attach_map_idem elems SymTy.eraseSlotTy (fun e he => ?_)
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact symTy_eraseSlotTy_idem e
    | fnPtr inputs output =>
      subst hτ
      simp only [SymTy.eraseSlotTy]
      congr 1
      · refine list_attach_map_idem inputs SymTy.eraseSlotTy (fun e he => ?_)
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact symTy_eraseSlotTy_idem e
      · exact symTy_eraseSlotTy_idem output
    | adt id rs ts cs trs =>
      subst hτ
      simp only [SymTy.eraseSlotTy]
      rw [show (List.map (fun _ => RegionVar.erased) (List.map (fun _ => RegionVar.erased) rs)) =
          List.map (fun _ => RegionVar.erased) rs by simp [Function.comp]]
      congr 1
      · refine list_attach_map_idem ts SymTy.eraseSlotTy (fun t ht => ?_)
        have : sizeOf t < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt ht
        exact symTy_eraseSlotTy_idem t
      · refine list_attach_map_idem trs SymTraitRef.eraseSlotRegions (fun r hr => ?_)
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact symTraitRef_eraseSlotRegions_idem r
  termination_by sizeOf τ
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [SymTy.tuple.sizeOf_spec, SymTy.fnPtr.sizeOf_spec, SymTy.adt.sizeOf_spec] at *
    all_goals omega
end

section VecPushHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem vec_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x; unfold PolyTyCtx.carrier; rw [hadt]

private theorem vec_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple; rw [hinf]; dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (vec_carrier_adtMap_eq hvalid hadt)

private theorem vec_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel) =
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
  unfold ReturnAndBackTuple; rw [hinf]; dsimp only
  have hc := congrFun (vec_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Evaluate `evalHiCarrier` on any `Vec<T, ...>` ADT symbolic type whose first generic argument
    is `.typeVar 0` and whose `adtMap` defers to the built-in `isVecTypeDecl` branch (`List`). -/
theorem evalHiCarrier_vec_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtMap : AdtCarrierMap}
    {vecId : TypeDeclId} {rs : List RegionVar} {ts_rest : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {td : TypeDecl}
    (hnt : 0 < fd.generics.numTypes)
    (htd : (krate.typeDecls[vecId]?).join = some td)
    (hisVec : isVecTypeDecl krate td = true)
    (hadtNone : ∀ argCarriers, adtMap vecId argCarriers cs = none) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt vecId rs (.typeVar 0 :: ts_rest) cs trs) adtMap 64 =
      List (tyCarriers ⟨0, hnt⟩) := by
  simp only [evalHiCarrier]
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  dsimp only
  rw [hadtNone, htd]
  simp only [hisVec, ↓reduceIte]
  rw [List.attach_cons, List.map_cons]
  dsimp only [List.headD]
  congr 1
  rw [evalHiCarrierCore.eq_def]
  simp [hnt]

/-- Derive `hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl` automatically from
    `hvalid.layoutsEq` when `hvalid.ctx = hvalid.stdCtx` and `env.resolve? (.typeVar 0) = some H_T`. -/
theorem vec_ctx_layouts_eq_of_std {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hstd : hvalid.ctx = hvalid.stdCtx) (hnt : 0 < fd.generics.numTypes)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    {elemSz : Size} {elemAl : Align}
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)) :
    hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl := by
  dsimp only [HiTypeEnv.resolve?] at hres_T
  rw [resolveSymHiTyRel?_typeVar, hvalid.henv_hκ] at hres_T
  obtain ⟨H_0, hget0, hleq⟩ := hvalid.layoutsEq ⟨0, hnt⟩
  have hget' : hvalid.hκ.hiTyArgs[0]? = some H_T := hres_T
  rw [hget0] at hget'; cases hget'
  have hpt : H_T.semInterp.resolvedTy.pointee.layout = .Sized elemSz elemAl :=
    (Option.some.inj (hlay_el.symm.trans H_T.semInterp.tyWf.layout_eq)).symm
  rw [hpt] at hleq
  rw [hstd]; dsimp only [ValidHiInst.stdCtx, vecRustLayout]
  cases hl : hvalid.layouts ⟨0, hnt⟩
  simp only [hl] at hleq
  exact congr (congrArg RustLayout.mk hleq.1.symm) hleq.2.symm

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalHiCarrier_ref_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalHiCarrier_typeVar_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {vid : TypeVarId} (h : vid < fd.generics.numTypes) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar vid) adtMap = tyCarriers ⟨vid, h⟩ := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalHiCarrier_unit_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts .unit adtMap = Unit := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symTy_giveBackSlotTy?_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.giveBackSlotTy? R = none
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ => by simp [SymTy.giveBackSlotTy?]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    simp only [SymTy.giveBackSlotTy?]
    exact symTy_giveBackSlotTy?_none_of_hasBorrows_false R inner (by simpa [SymTy.hasBorrows] using h)
  | .array elem _, h => by
    simp only [SymTy.giveBackSlotTy?]
    rw [symTy_giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .slice elem, h => by
    simp only [SymTy.giveBackSlotTy?]
    rw [symTy_giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (elems.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      exact symTy_giveBackSlotTy?_none_of_hasBorrows_false R e (h ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, hem, combineTupleBackTys]
  | .adt id rs ts cs trs, h => by
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (ts.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he
      exact symTy_giveBackSlotTy?_none_of_hasBorrows_false R e (h.1.2 ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, h.1.1, List.any_nil, hem, List.isEmpty_nil, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
termination_by τ => sizeOf τ
decreasing_by
  all_goals simp_wf
  all_goals try exact SymTy.mem_tuple_sizeOf_lt _
  all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_adt_types_sizeOf_lt _) (by omega)
  all_goals omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symTy_slotLists_nil_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false →
      τ.directMutSlotTysAt ρ = [] ∧ τ.projMutSlotTysAt ρ = [] ∧ τ.nestedMutInnerSlotsAt ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ => by
    simp [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    simpa [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt] using
      symTy_slotLists_nil_of_hasBorrows_false ρ inner (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt,
      List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
    refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩ <;>
    · have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      have ih := symTy_slotLists_nil_of_hasBorrows_false ρ e (h ⟨e, he⟩)
      first | exact ih.1 | exact ih.2.1 | exact ih.2.2
  | .adt id rs ts cs trs, h => by
    have hgb := symTy_giveBackSlotTy?_none_of_hasBorrows_false [ρ] (.adt id rs ts cs trs) h
    exact ⟨by rw [SymTy.directMutSlotTysAt.eq_def],
      by simp [SymTy.projMutSlotTysAt, hgb],
      by rw [SymTy.nestedMutInnerSlotsAt.eq_def]⟩
termination_by τ => sizeOf τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symTy_collectNestedOuterRegions_nil_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.collectNestedOuterRegions ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.collectNestedOuterRegions]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact symTy_collectNestedOuterRegions_nil_of_hasBorrows_false ρ inner
      (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    rw [SymTy.collectNestedOuterRegions.eq_def]
    have hem : (elems.attach.flatMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.collectNestedOuterRegions ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact symTy_collectNestedOuterRegions_nil_of_hasBorrows_false ρ e (h ⟨e, he⟩)
    simp [hem]
termination_by τ => sizeOf τ

/-- Extract `PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v`. -/
theorem placeInboundsFor_vecHiTyRelWithSem
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (p_v : MrPlace) :
    PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v =
      iprop(⌜SizedPlaceAddrBounds T p_v ((Target.ptrSize T).mulNat 3) vecAl⌝ ∗
        live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)) := by
  have hlay : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).semInterp.resolvedTy.ty.layout? T =
      some (.Sized ((Target.ptrSize T).mulNat 3) vecAl) := hlay_vec
  exact PlaceInboundsFor_sized hlay

theorem placeInboundsFor_vecHiTyRelWithSem_live
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (p_v : MrPlace) :
    PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v ⊢@{IProp GF}
      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) := by
  rw [placeInboundsFor_vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst vecAl hlay_vec]
  iintro ⟨_, #H⟩; iexact H

/-- `HiCarrierBridge` element-wise compatibility for `Vec<T, ...>`: relates `xs_l1 : List (ctx.carrier elemTy)`
    with `xs_hi : List H_T.HiTy` via `List.Forall₂ (bridge.rel elemTy H_T hres_T)`. -/
def VecBridgeRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (vecTy elemTy : SymTy) (H_T H_vec : HiTyRel T GF Eff pc)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_vec : env.resolve? vecTy = some H_vec)
    (hcar_vec : ctx.carrier vecTy = List (ctx.carrier elemTy))
    (hHi_vec : H_vec.HiTy = List H_T.HiTy) : Prop :=
  ∀ (xs_l1 : ctx.carrier vecTy) (xs_hi : H_vec.HiTy),
    bridge.rel vecTy H_vec hres_vec xs_l1 xs_hi ↔
      List.Forall₂ (bridge.rel elemTy H_T hres_T) (cast hcar_vec xs_l1) (cast hHi_vec xs_hi)

/-- `eraseSlotTy`-invariance of `HiCarrierBridge` / `env.resolve?` at `vecTy` on borrow-free
    types (`τ'.hasBorrows = false`), ensuring that any caller `MutPlaceBind` with
    `b.innerTy.hasBorrows = false` and `b.innerTy.eraseSlotTy = vecTy.eraseSlotTy` resolves to
    `some H_vec` and agrees with `bridge.rel vecTy H_vec`. -/
def VecEraseCompat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (vecTy : SymTy) (H_vec : HiTyRel T GF Eff pc) : Prop :=
  ∀ (τ' : SymTy) (_hb : τ'.hasBorrows = false)
    (her : τ'.eraseSlotTy = vecTy.eraseSlotTy),
    ∃ (hres' : env.resolve? τ' = some H_vec),
      ∀ (a : ctx.carrier vecTy) (b : H_vec.HiTy),
        (∃ hres_v, bridge.rel vecTy H_vec hres_v a b) →
        bridge.rel τ' H_vec hres' (cast (ctx.carrier_eq_of_eraseSlotTy_eq her.symm) a) b

omit [LLBCBaseGS GF] in
private theorem extract_vecPush_args_meta_and_val_valid
    (vecPt : PointeeInfo) (hmk : vecPt.layout.metaKind = .None)
    (elemTy : _root_.MiniRust.Ty)
    (callee_fr : StackFrame (BasicMem T)) (argLoc0 argLoc1 : LocalName)
    (arg_ptr0 arg_ptr1 : ThinPointer (BasicProvenance Unit))
    (p_v : MrPlace) (val_mv : MrValue) :
    live_frame_args_pts T pc.env callee_fr [argLoc0, argLoc1] [arg_ptr0, arg_ptr1]
        [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable vecPt)), (val_mv, elemTy)] ⊢@{IProp GF}
      ⌜p_v.ptr.metadata = none ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
      val_valid T pc.env val_mv elemTy ∗
      live_frame_args_pts T pc.env callee_fr [argLoc0, argLoc1] [arg_ptr0, arg_ptr1]
        [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable vecPt)), (val_mv, elemTy)] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg0, Harg1, Hnil⟩
  iunfold live_frame_arg_pts at Harg0
  icases Harg0 with ⟨%id0, %sz0, %al0, %cty0, %hp0, Htok0, Hpts0⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p_v.ptr)
      (.Ptr (.Ref .Mutable vecPt)) $$ Hpts0 with ⟨Hpts0', #Hv0⟩
  have h_meta_ent :
      val_valid T pc.env (.Ptr p_v.ptr) (.Ptr (.Ref .Mutable vecPt)) ⊢@{IProp GF}
        ⌜p_v.ptr.metadata = none ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ := by
    simp only [val_valid, ptr_valid, PtrType.metaKind, PtrType.safePointee, hmk]
    iintro ⟨_, %hnone, %sz, %al, %⟨_, _, _, hnz, _, _⟩⟩
    rcases hme : p_v.ptr.metadata with _ | _
    · ipureintro; exact ⟨rfl, hnz⟩
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_ent $$ Hv0 with %hm
  iunfold live_frame_arg_pts at Harg1
  icases Harg1 with ⟨%id1, %sz1, %al1, %cty1, %hp1, Htok1, Hpts1⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) val_mv elemTy $$ Hpts1 with ⟨Hpts1', #Hv1⟩
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hv1
  isplitl [Htok0 Hpts0']
  · iunfold live_frame_arg_pts; iexists id0, sz0, al0, cty0
    isplitr; · ipureintro; exact hp0
    iframe Htok0 Hpts0'
  isplitl [Htok1 Hpts1']
  · iunfold live_frame_arg_pts; iexists id1, sz1, al1, cty1
    isplitr; · ipureintro; exact hp1
    iframe Htok1 Hpts1'
  · iexact Hnil

private def vecPushSig (vecTy : SymTy) : SymFunSig :=
  { regions := [.free 0],
    inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
    output := .unit,
    outlives := [] }

private theorem vecPushSig_activeRegions (vecTy : SymTy) :
    (vecPushSig vecTy).activeRegions = [.free 0] := by
  dsimp only [SymFunSig.activeRegions, vecPushSig]
  decide

private theorem vecPushSig_hasNonStaticMut (vecTy : SymTy) :
    (vecPushSig vecTy).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature
  rw [vecPushSig_activeRegions]
  simp only [List.isEmpty_cons, Bool.not_false, List.any_cons, Bool.true_and, vecPushSig]
  rw [SymTy.hasMutBorrowIn.eq_def]
  simp

private theorem vecPushSig_nestedInnerRegions (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false) :
    (vecPushSig vecTy).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [vecPushSig_activeRegions]
  simp only [List.filter_cons, List.filter_nil, vecPushSig]
  have hv := symTy_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) vecTy hvec_nobor
  have h0 : (SymTy.ref (.free 0) vecTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [hv, hvec_nobor]
  have ht : (SymTy.typeVar 0).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have hu : SymTy.unit.collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; simp
  simp [h0, ht, hu]

private theorem vecPushSig_outlivesDagOrder (vecTy : SymTy) :
    (inferSigSlots (vecPushSig vecTy)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [vecPushSig_activeRegions]
  rw [show outlivesChildrenFor (vecPushSig vecTy) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor vecPushSig; rfl]
  rfl

private theorem vecPushSig_directIn (vecTy : SymTy) :
    ((vecPushSig vecTy).output.directMutSlotTysAt (.free 0)) = [] := by
  unfold vecPushSig SymTy.unit; rw [SymTy.directMutSlotTysAt.eq_def]; simp

private theorem vecPushSig_projIn (vecTy : SymTy) :
    ((vecPushSig vecTy).output.projMutSlotTysAt (.free 0)) = [] := by
  unfold vecPushSig SymTy.unit; rw [SymTy.projMutSlotTysAt.eq_def]; simp

private theorem vecPushSig_directOut (vecTy : SymTy) :
    ((vecPushSig vecTy).inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))) = [vecTy.eraseSlotTy] := by
  unfold vecPushSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.directMutSlotTysAt.eq_def]
  conv => lhs; arg 2; rw [SymTy.directMutSlotTysAt.eq_def]
  simp

private theorem vecPushSig_projOut (vecTy : SymTy) :
    ((vecPushSig vecTy).inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))) = [] := by
  unfold vecPushSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.projMutSlotTysAt.eq_def]
  conv => lhs; arg 2; rw [SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem vecPushSig_mainInSlotTys (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (vecPushSig vecTy)) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  simp only [inferSigSlots, vecPushSig_directIn, vecPushSig_projIn,
    vecPushSig_nestedInnerRegions vecTy hvec_nobor]
  simp [vecPushSig]

private theorem vecPushSig_mainOutSlotTys (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (vecPushSig vecTy)) (.free 0) = [vecTy.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  simp only [inferSigSlots, vecPushSig_directOut, vecPushSig_projOut,
    vecPushSig_nestedInnerRegions vecTy hvec_nobor]
  simp [vecPushSig]

/-- Polymorphic Layer-1 `ITree` model for `Vec<T, Global>::push(&'0 mut self, value: T)`:
    checks `vecPushSafeBound (layouts ⟨0, hnt⟩) xs.length`, returning `((), fun () => pure (xs ++ [x]))`
    on `true` and emitting deterministic `panic` (`TermE.term .Abort`) on `false` (`P0-G`, `D3`). -/
noncomputable def vecPushPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    have hcar_in : ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel =
        (List (tyCarriers ⟨0, hnt⟩) × tyCarriers ⟨0, hnt⟩) := by
      simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt,
        hvec_car tyCarriers constVals layouts dicts]
    let pair : List (tyCarriers ⟨0, hnt⟩) × tyCarriers ⟨0, hnt⟩ := cast hcar_in param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (Unit × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))) :=
      do
        let (u, xs') ← vec_push_itree (layouts ⟨0, hnt⟩) pair.1 pair.2
        pure (u, fun _ => pure xs')
    have hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts vecTy.eraseSlotTy adtMap 64 =
        List (tyCarriers ⟨0, hnt⟩) := by
      let ctx0 : PolyTyCtx Eff krate fd := { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel }
      have h1 : ctx0.carrier vecTy.eraseSlotTy = ctx0.carrier vecTy :=
        ctx0.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
      simpa [ctx0, PolyTyCtx.carrier, hvec_car tyCarriers constVals layouts dicts] using h1
    have hcar_out : ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap aliasFuel =
        (Unit × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))) := by
      rw [ReturnAndBackTuple, hinf]; dsimp only
      rw [hinfo_eq, hsig]
      change (if (vecPushSig vecTy).hasNonStaticMutSignature then
        evalHiCarrier krate fd tyCarriers constVals dicts (vecPushSig vecTy).output adtMap ×
        BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots (vecPushSig vecTy)) adtMap
      else evalHiCarrier krate fd tyCarriers constVals dicts (vecPushSig vecTy).output adtMap) = _
      rw [vecPushSig_hasNonStaticMut vecTy]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [vecPushSig_outlivesDagOrder vecTy]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (vecPushSig vecTy)).sig.nestedInnerRegions = [] from
        vecPushSig_nestedInnerRegions vecTy hvec_nobor]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [vecPushSig_mainInSlotTys vecTy hvec_nobor, vecPushSig_mainOutSlotTys vecTy hvec_nobor]
      simp [vecPushSig, rightProdType, evalHiCarrier_unit_adt, hcar_er]
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hcar_out.symm) it

end VecPushHelpers

/-- Specialized `X86_64` `PlaceInboundsFor (vecHiTyRel H_T elemSz elemAl hZst) p_v`. -/
theorem placeInboundsFor_vecHiTyRel
    {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (p_v : MrPlace) :
    PlaceInboundsFor (vecHiTyRel H_T elemSz elemAl hZst) p_v =
      iprop(⌜SizedPlaceAddrBounds X86_64 p_v ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)⌝ ∗
        live_place_inbounds X86_64 p_v ((Target.ptrSize X86_64).mulNat 3)) := by
  have hlay : (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty.layout? X86_64 =
      some (.Sized ((Target.ptrSize X86_64).mulNat 3) (Target.ptrAlign X86_64)) :=
    (vecResolvedTy_wf_x86_64 pc).layout_eq
  exact placeInboundsFor_vecHiTyRelWithSem H_T elemSz elemAl (vecSemTyInterp_x86_64 pc)
    (vecSemBridge_x86_64 pc) hZst (Target.ptrAlign X86_64) hlay p_v

/-! ## Section 2: `vecPushCoreSpec` → `aeneasPolyFnSpec` Bridge (`M70`) -/

section VecPushAeneasPolyBridge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem itree_bind_panic_eq {E : _root_.ITree.Effect.{0}} [termE -< E] {α β : Type}
    (k : α → _root_.ITree.ITree E β) :
    ((_root_.Aeneas.ITree.panic : _root_.ITree.ITree E α) >>= k) = _root_.Aeneas.ITree.panic :=
  panic_bind k

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem cast_itree_eq_pure {E : _root_.ITree.Effect.{0}} {α β : Type}
    (h : α = β) (a : α) :
    cast (congrArg (_root_.ITree.ITree E) h) (Pure.pure a) = Pure.pure (cast h a) := by
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem cast_itree_eq_panic {E : _root_.ITree.Effect.{0}} [termE -< E] {α β : Type}
    (h : α = β) :
    cast (congrArg (_root_.ITree.ITree E) h) (_root_.Aeneas.ITree.panic : _root_.ITree.ITree E α) =
      _root_.Aeneas.ITree.panic := by
  subst h; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownCallArgs_congr_sigInputs {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (cur₀ : CallBindCursor T GF Eff pc)
    (τs₁ τs₂ : List SymTy) (hτ : τs₁ = τs₂)
    (a₁ : rightProdType (τs₁.map ctx.carrier)) :
    let (ok₁, cur_rem₁) := popCallValListBindsVal ctx opaqueSpec γt false τs₁ (unpackRightProd ctx τs₁ a₁) cur₀
    iprop(⌜ok₁ = true ∧ ∀ ρ, cur_rem₁.mutBinds ρ = [] ∧ cur_rem₁.nestedMutBinds ρ = [] ∧
        cur_rem₁.shrBinds ρ = [] ∧ cur_rem₁.compoundShrBinds ρ = [] ∧
        cur_rem₁.projMutBinds ρ = [] ∧ cur_rem₁.nestedProjMutBinds ρ = []⌝ ∗
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false τs₁ (unpackRightProd ctx τs₁ a₁) args cur₀) =
    let (ok₂, cur_rem₂) := popCallValListBindsVal ctx opaqueSpec γt false τs₂
      (unpackRightProd ctx τs₂ (cast (by rw [hτ]) a₁)) cur₀
    iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
        cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
        cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false τs₂
        (unpackRightProd ctx τs₂ (cast (by rw [hτ]) a₁)) args cur₀) := by
  subst hτ; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownMutBindPlace_vec_typeVar_of_vecHiTyRel
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (vecTy : SymTy)
    (H_T H_vec : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : env.resolve? vecTy = some H_vec)
    (hcar_vec : ctx.carrier vecTy = List (ctx.carrier (.typeVar 0)))
    (hHi_vec : H_vec.HiTy = List H_T.HiTy)
    (hbr_vec : VecBridgeRel env ctx bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec hcar_vec hHi_vec)
    (her_vec : VecEraseCompat env ctx bridge vecTy H_vec)
    (b : MutPlaceBind T GF Eff pc)
    (her_b : b.innerTy.eraseSlotTy = vecTy.eraseSlotTy)
    (hb_b : b.innerTy.hasBorrows = false)
    (hal_b : b.place.aligned = true)
    (v_vec' : LLBCVal)
    (xs_l1' : List (ctx.carrier (.typeVar 0)))
    (xs_hi' : List H_T.HiTy)
    (hrel' : List.Forall₂ (bridge.rel (.typeVar 0) H_T hres_T) xs_l1' xs_hi')
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    (b.loan ↦addr b.place) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi' v_vec' ∗
      PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b vecTy.eraseSlotTy
        (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec).symm xs_l1')
        shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at her_b hb_b hal_b ⊢
  obtain ⟨hres_b_some, hrel_compat⟩ := her_vec b_inner hb_b her_b
  unfold OwnMutBindPlace
  dsimp only
  split
  · rename_i H_in hres_b
    have hH_eq : H_in = H_vec := by
      rw [hres_b_some] at hres_b; exact (Option.some.inj hres_b).symm
    cases hH_eq
    have he : vecTy.eraseSlotTy.eraseSlotTy = b_inner.eraseSlotTy :=
      (symTy_eraseSlotTy_idem vecTy).trans her_b.symm
    simp only [he, ↓reduceDIte]
    iintro ⟨Haddr, Hhi, #Hinb⟩
    let b_hi : H_vec.HiTy := cast hHi_vec.symm xs_hi'
    let a_vec : ctx.carrier vecTy := cast hcar_vec.symm xs_l1'
    have hrel_v : bridge.rel vecTy H_vec hres_vec a_vec b_hi :=
      (hbr_vec a_vec b_hi).mpr (by simpa [a_vec, b_hi] using hrel')
    have hrel_b : bridge.rel b_inner H_vec hres_b
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq he)
          (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec).symm xs_l1'))
        b_hi := by
      have hcast_eq :
          (cast (ctx.carrier_eq_of_eraseSlotTy_eq he)
            (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec).symm xs_l1')) =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq her_b.symm) a_vec := by
        apply eq_of_heq
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
      rw [hcast_eq]
      exact hrel_compat a_vec b_hi ⟨hres_vec, hrel_v⟩
    iexists v_vec', b_hi
    isplitr; · ipureintro; exact ⟨hal_b, hrel_b⟩
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hhi]
    · have Hhi_eq : H_vec.ownHiPlace γt b_pl b_hi v_vec' =
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b_pl xs_hi' v_vec' := by
        subst hH_vec; rfl
      rw [Hhi_eq]; iexact Hhi
    · iexact Hinb
  · rename_i hres_b
    rw [hres_b_some] at hres_b; cases hres_b

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vecPush_wpWith_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (elemSz : Size) (elemAl : Align)
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl)
    (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
    (x_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩)
    (a_args : rightProdType (info.sig.inputs.map hvalid.ctx.carrier))
    (ha_pair : (cast (by
        simp [hsig, rightProdType, PolyTyCtx.carrier, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt,
          hadt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts] :
        rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × hvalid.ctx.tyCarriers ⟨0, hnt⟩)) a_args) = (xs_l1, x_l1))
    {α : Type} (xs_hi : List α) (x_hi : α) (hlen : xs_l1.length = xs_hi.length)
    (Ψ : (if info.sig.hasNonStaticMutSignature then
      hvalid.ctx.carrier info.sig.output ×
      BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
    else hvalid.ctx.carrier info.sig.output) → IProp GF)
    (γt : LLBCThreadId) :
    let hcar_er : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
        vecTy.eraseSlotTy adtMap 64 = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
      have h1 : hvalid.ctx.carrier vecTy.eraseSlotTy = hvalid.ctx.carrier vecTy :=
        hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
      simpa [PolyTyCtx.carrier, hadt,
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts] using h1
    let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
        info hvalid.ctx.adtMap :=
      cast (by
        rw [hinfo_eq, hsig]
        change _ = BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          (inferSigSlots (vecPushSig vecTy)) hvalid.ctx.adtMap
        dsimp only [BackClosureTuple]
        rw [vecPushSig_outlivesDagOrder vecTy]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (vecPushSig vecTy)).sig.nestedInnerRegions = [] from
          vecPushSig_nestedInnerRegions vecTy hvec_nobor]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [vecPushSig_mainInSlotTys vecTy hvec_nobor, vecPushSig_mainOutSlotTys vecTy hvec_nobor]
        simp [rightProdType, hadt] at hcar_er ⊢
        rw [hcar_er])
        (fun (_ : Unit) => (pure (xs_l1 ++ [x_l1]) :
          _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
    let u_l1 : hvalid.ctx.carrier info.sig.output :=
      cast (by rw [hsig]; simp [PolyTyCtx.carrier, evalHiCarrier_unit_adt]) ()
    let res_val :
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output) :=
      cast (by rw [hsig]; exact (ite_eq_left_of_eq_true _ _ (eq_true (vecPushSig_hasNonStaticMut vecTy))).symm)
        (u_l1, bk_raw)
    wpWith (MSpecs γt) ⊤ TermPost
      (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
        (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)))
      Ψ =
    wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs_hi x_hi)
      (fun _ => Ψ res_val) := by
  intro hcar_er bk_raw u_l1 res_val
  have hmut : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact vecPushSig_hasNonStaticMut vecTy
  have hpair_eq :
      (cast (by
        simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt,
          hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts])
        (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
      (xs_l1, x_l1) := by
    rw [← ha_pair]
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
  have hcar_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (Unit × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) := by
    rw [ReturnAndBackTuple, hinf]; dsimp only
    rw [hinfo_eq, hsig]
    change (if (vecPushSig vecTy).hasNonStaticMutSignature then
      evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (vecPushSig vecTy).output adtMap ×
      BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (inferSigSlots (vecPushSig vecTy)) adtMap
    else evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (vecPushSig vecTy).output adtMap) = _
    rw [vecPushSig_hasNonStaticMut vecTy]
    dsimp only [↓reduceIte, BackClosureTuple]
    rw [vecPushSig_outlivesDagOrder vecTy]
    dsimp only [List.map, rightProdType, BackRegionClosure]
    rw [show (inferSigSlots (vecPushSig vecTy)).sig.nestedInnerRegions = [] from
      vecPushSig_nestedInnerRegions vecTy hvec_nobor]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
    rw [vecPushSig_mainInSlotTys vecTy hvec_nobor, vecPushSig_mainOutSlotTys vecTy hvec_nobor]
    simp [vecPushSig, rightProdType, evalHiCarrier_unit_adt, hcar_er]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (vec_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  cases hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs_hi.length
  · have hsafe_l1 : vecPushSafeBound (hvalid.ctx.layouts ⟨0, hnt⟩) xs_l1.length = false := by
      rw [hlay_ctx, hlen, hsafe]
    have he_it :
        (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) = _root_.Aeneas.ITree.panic := by
      unfold vecPushPolyITreeModel
      dsimp only
      rw [hpair_eq, vec_push_itree_unsafe hsafe_l1, itree_bind_panic_eq]
      rw [cast_itree_eq_panic hcar_out.symm, cast_itree_eq_panic hT_out]
    rw [he_it, vec_push_itree_unsafe hsafe, wpWith_panic, wpWith_panic]
  · have hsafe_l1 : vecPushSafeBound (hvalid.ctx.layouts ⟨0, hnt⟩) xs_l1.length = true := by
      rw [hlay_ctx, hlen, hsafe]
    have he_it :
        (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) = Pure.pure res_val := by
      unfold vecPushPolyITreeModel
      dsimp only
      rw [hpair_eq, vec_push_itree_safe hsafe_l1, LawfulMonad.pure_bind]
      dsimp only
      rw [cast_itree_eq_pure hcar_out.symm, cast_itree_eq_pure hT_out]
      refine congrArg Pure.pure ?_
      apply eq_of_heq
      have h1 : HEq ((), fun (_ : Unit) => (pure (xs_l1 ++ [x_l1]) :
          _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) res_val := by
        have hp1 : HEq ((), fun (_ : Unit) => (pure (xs_l1 ++ [x_l1]) :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
            (u_l1, bk_raw) := by
          have ha : HEq (() : Unit) u_l1 := (cast_heq _ _).symm
          have hb : HEq (fun (_ : Unit) => (pure (xs_l1 ++ [x_l1]) :
              _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) bk_raw :=
            (cast_heq _ _).symm
          have hprod : ∀ {A B A' B' : Type} (a : A) (a' : A') (b : B) (b' : B'),
              HEq a a' → HEq b b' → HEq (a, b) (a', b') := by
            intro A B A' B' a a' b b' ha' hb'
            cases ha'; cases hb'; rfl
          exact hprod _ _ _ _ ha hb
        exact hp1.trans (cast_heq _ _).symm
      exact (cast_heq _ _).trans ((cast_heq _ _).trans h1)
    rw [he_it, vec_push_itree_safe hsafe, wpWith_pure, wpWith_pure]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem prod_cast_components {A A' B B' : Type} (hA : A = A') (hB : B = B') (p : A × B) :
    (cast (congr (congrArg Prod hA) hB) p).1 = cast hA p.1 ∧
    (cast (congr (congrArg Prod hA) hB) p).2 = cast hB p.2 := by
  subst hA hB; exact ⟨rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem heq_ite_pair_snd {A B D : Type} (h : D = (A × B)) (a : A) (b : B) :
    HEq (cast h (cast h.symm (a, b))).2 b := by
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem heq_unit_app {A B B' : Type} (hA : A = Unit) (hB : B = B')
    {f : A → B} {f' : Unit → B'} (hf : HEq f f') (a : A) :
    HEq (f a) (f' ()) := by
  subst hA hB; cases hf; cases a; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem backTupleSpecAux_congr_regs {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (r₁ r₂ : List RegionVar) (hr : r₁ = r₂)
    (b₁ : rightProdType (r₁.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))) :
    BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt r₁ b₁ =
    BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt r₂ (cast (by rw [hr]) b₁) := by
  subst hr; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownCallRet_unit_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (γt : LLBCThreadId)
    (hτ : info.sig.output = .unit) (a_ret : ctx.carrier info.sig.output)
    (hres_u : env.resolve? .unit = some (unitHiTyRel pc)) :
    ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec ({} : CallBindCursor T GF Eff pc) γt a_ret (.Tuple []) := by
  unfold OwnCallRet
  have hb_out : info.sig.output.hasBorrows = false := by
    rw [hτ, SymTy.hasBorrows.eq_def]; simp
  rw [popCallValBindsVal_borrowFree ctx opaqueSpec γt false info.sig.output a_ret {} hb_out]
  iexists (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.ty
  rw [ownCallValCore.eq_def]
  simp only [hb_out, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.and_self, ↓reduceIte]
  isplitr; · ipureintro; exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  have h_bf :
      ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (a₁ : ctx.carrier τ₁),
        OwnBorrowFreeArg env ctx bridge γt τ₁ a₁ (.Tuple [])
          (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.ty =
        OwnBorrowFreeArg env ctx bridge γt τ₂ (cast (by rw [h]) a₁) (.Tuple [])
          (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy.ty := by
    rintro _ _ rfl _; rfl
  rw [h_bf info.sig.output .unit hτ a_ret]
  unfold OwnBorrowFreeArg
  split
  · rename_i hnone; rw [hres_u] at hnone; cases hnone
  · rename_i H hres
    rw [hres_u] at hres
    have hEq : H = unitHiTyRel pc := (Option.some.inj hres).symm
    subst hEq
    iexists ()
    isplitr
    · ipureintro; refine ⟨rfl, (bridge.rel_unit hres_u _ ()).mpr trivial⟩
    · iapply (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () (.Tuple [])).mpr
      ipureintro; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownCallValListCore_vecPush_unpack {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false)
    {H_T H_vec : HiTyRel T GF Eff pc}
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : env.resolve? vecTy = some H_vec)
    (cur₀ : CallBindCursor T GF Eff pc)
    (a₀ : ctx.carrier (.ref (.free 0) vecTy .Mut)) (a₁ : ctx.carrier (.typeVar 0))
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false
        [.ref (.free 0) vecTy .Mut, .typeVar 0]
        [⟨.ref (.free 0) vecTy .Mut, a₀⟩, ⟨.typeVar 0, a₁⟩] args cur₀ ⊢@{IProp GF}
      ∃ (mv₀ mv₁ : MrValue) (ty₀ ty₁ : _root_.MiniRust.Ty)
        (b : MutPlaceBind T GF Eff pc) (cur₁ : CallBindCursor T GF Eff pc)
        (v_vec : LLBCVal) (xs_hi_raw : H_vec.HiTy) (x_hi : H_T.HiTy),
        ⌜args = [(mv₀, ty₀), (mv₁, ty₁)] ∧
          popCallMutBind false cur₀ (.free 0) = (some b, cur₁) ∧
          mv₀ = .Ptr b.place.ptr ∧
          ty₀ = .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧
          b.innerTy.eraseSlotTy = vecTy.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧
          b.H_in = H_vec ∧
          bridge.rel vecTy H_vec hres_vec (cast (ctx.carrier_ref (.free 0) vecTy .Mut) a₀) xs_hi_raw ∧
          ty₁ = H_T.semInterp.resolvedTy.ty ∧
          bridge.rel (.typeVar 0) H_T hres_T a₁ x_hi⌝ ∗
        (b.loan ↦addr b.place) ∗
        H_vec.ownHiPlace γt b.place xs_hi_raw v_vec ∗
        PlaceInboundsFor H_vec b.place ∗
        H_T.hiOwnVal γt x_hi mv₁ := by
  rcases args with _ | ⟨⟨mv₀, ty₀⟩, _ | ⟨⟨mv₁, ty₁⟩, _ | _⟩⟩
  · rw [ownCallValListCore.eq_def]; iintro %hf; exact False.elim hf
  · rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte]
    rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
  · rw [ownCallValListCore.eq_def]
    have hb_mut : (SymTy.ref (.free 0) vecTy .Mut).hasBorrows = true := by
      rw [SymTy.hasBorrows.eq_def]
    have hne_er : (RegionVar.free 0 == .erased) = false := rfl
    have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by
      rw [SymTy.hasBorrows.eq_def]
    simp only [↓reduceDIte]
    rw [ownCallValCore.eq_def]
    simp only [hb_mut, hvec_nobor, hne_er, Option.isSome_none, Bool.false_and,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, cast_eq]
    cases hpop : popCallMutBind false cur₀ (.free 0) with
    | mk ob cur₁ =>
      cases ob with
      | none =>
        iintro ⟨%hf, _⟩; exact False.elim hf
      | some b =>
        dsimp only
        split
        · rename_i hnone; rw [hres_vec] at hnone; cases hnone
        · rename_i H_in hres
          rw [hres_vec] at hres
          have hHeq : H_in = H_vec := (Option.some.inj hres).symm
          subst hHeq
          rw [ownCallValListCore.eq_def]
          simp only [↓reduceDIte]
          rw [ownCallValCore.eq_def]
          simp only [hb_tv, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.and_self,
            ↓reduceIte, OwnBorrowFreeArg]
          split
          · rename_i hnoneT; rw [hres_T] at hnoneT; cases hnoneT
          · rename_i H_inT hresT
            rw [hres_T] at hresT
            have hHeqT : H_inT = H_T := (Option.some.inj hresT).symm
            subst hHeqT
            rw [ownCallValListCore.eq_def]
            iintro ⟨⟨%v_vec, %xs_hi_raw, %⟨hmv₀, hty₀, hal_b, her_b, hb_b, hH_b, hrel_xs⟩,
                #Haddr_b, Hown_b, #Hinb_b⟩, ⟨%x_hi, %⟨hty₁, hrel_x⟩, Hmv_x⟩, _⟩
            iexists mv₀, mv₁, ty₀, ty₁, b, cur₁, v_vec, xs_hi_raw, x_hi
            isplitr
            · ipureintro
              exact ⟨rfl, rfl, hmv₀, hty₀, hal_b, her_b, hb_b, hH_b, hrel_xs, hty₁, hrel_x⟩
            iframe Haddr_b Hown_b Hinb_b Hmv_x
  · rw [ownCallValListCore.eq_def]
    simp only [↓reduceDIte]
    rw [ownCallValListCore.eq_def]
    simp only [↓reduceDIte]
    rw [ownCallValListCore.eq_def]
    iintro ⟨_, _, %hf⟩; exact False.elim hf

/-- Lift `vecPushCoreSpec` (covering both non-ZST and ZST `Vec<T, Global>::push` as well as
    safe and `vecPushSafeBound = false` panic paths) directly into `OwnStateSpecs.aeneasPolyFnSpec`
    for `vecPushPolyITreeModel` (`M70`). -/
theorem vecPush_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel T GF Eff pc}
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (elemSz : Size) (elemAl : Align)
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (hbr_vec : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec
      hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      (by rw [hH_vec]; rfl))
    (her_vec : VecEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ argLoc0 argLoc1, func.args = [argLoc0, argLoc1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy) (Ψ : Unit × List H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (vecPushCoreSpec H_T elemSz elemAl vecSem br hZst
          (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee) MSpecs TermPost p_v xs x Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car)
          binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact vecPushSig_hasNonStaticMut vecTy
  have hact_eq : info.sig.activeRegions = [.free 0] := by
    rw [hsig]; exact vecPushSig_activeRegions vecTy
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact vecPushSig_outlivesDagOrder vecTy
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (vecPushSig vecTy).nestedInnerRegions.contains (.free 0) = false
    rw [vecPushSig_nestedInnerRegions vecTy hvec_nobor]; rfl
  have hmk_vec : H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hlay2 := hlay_vec.symm.trans vecSem.tyWf.layout_eq
    have hpt : H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) vecAl := by
      rw [hH_vec]; exact (Option.some.inj hlay2).symm
    rw [hpt]; rfl
  have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    simpa [PolyTyCtx.carrier, hadt] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
  have hcar_vec_tv : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by
    simpa [PolyTyCtx.carrier, evalHiCarrier_typeVar_adt hnt] using hcar_vec
  have hcar_tv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
    simp [PolyTyCtx.carrier, evalHiCarrier_typeVar_adt hnt]
  have hcar_er : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
      vecTy.eraseSlotTy adtMap 64 = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    have h1 : hvalid.ctx.carrier vecTy.eraseSlotTy = hvalid.ctx.carrier vecTy :=
      hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
    rw [hcar_vec] at h1
    simpa [PolyTyCtx.carrier, hadt] using h1
  have hHi_vec : H_vec.HiTy = List H_T.HiTy := by rw [hH_vec]; rfl
  have hmi : mainInSlotTysAt info (.free 0) = [] := by
    rw [hinfo_eq, hsig]; exact vecPushSig_mainInSlotTys vecTy hvec_nobor
  have hmo : mainOutSlotTysAt info (.free 0) = [vecTy.eraseSlotTy] := by
    rw [hinfo_eq, hsig]; exact vecPushSig_mainOutSlotTys vecTy hvec_nobor
  have hdir_in : (info.sig.output.directMutSlotTysAt (.free 0)).length = 0 := by
    rw [hsig]; change ((vecPushSig vecTy).output.directMutSlotTysAt (.free 0)).length = 0
    rw [vecPushSig_directIn]; rfl
  have hproj_in : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
    rw [hsig]; change ((vecPushSig vecTy).output.projMutSlotTysAt (.free 0)).length = 0
    rw [vecPushSig_projIn]; rfl
  have hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
    rw [hsig]; change ((vecPushSig vecTy).inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1
    rw [vecPushSig_directOut]; rfl
  have hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
    rw [hsig]; change ((vecPushSig vecTy).inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0
    rw [vecPushSig_projOut]; rfl
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  have hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Mut, .typeVar 0] := by rw [hsig]
  have hown_rw := ownCallArgs_congr_sigInputs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt args
    binds.toCursor info.sig.inputs [.ref (.free 0) vecTy .Mut, .typeVar 0] hsigIn binds.a_args
  let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × hvalid.ctx.tyCarriers ⟨0, hnt⟩ :=
    cast (by
      simp [hsig, rightProdType, PolyTyCtx.carrier, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt,
        hadt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts])
      binds.a_args
  let a_prod : hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 0) :=
    cast (by rw [hsigIn]; rfl) binds.a_args
  have hA : hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    rw [hvalid.ctx.carrier_ref, hcar_vec]
  have hB : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := hcar_tv
  have hpair_prod : pair_l1 = cast (congr (congrArg Prod hA) hB) a_prod := by
    dsimp only [pair_l1, a_prod]
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm |>.trans (cast_heq _ _).symm)
  have hcomp := prod_cast_components hA hB a_prod
  rw [← hpair_prod] at hcomp
  have h_unp :
      unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Mut, .typeVar 0] (cast (by rw [hsigIn]) binds.a_args) =
      [⟨.ref (.free 0) vecTy .Mut, a_prod.1⟩,
       ⟨.typeVar 0, a_prod.2⟩] := rfl
  have h_own_eq : OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args =
      let (ok₂, cur_rem₂) := popCallValListBindsVal hvalid.ctx opaqueSpec γt false
        [.ref (.free 0) vecTy .Mut, .typeVar 0]
        [⟨.ref (.free 0) vecTy .Mut, a_prod.1⟩, ⟨.typeVar 0, a_prod.2⟩] binds.toCursor
      iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
          cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
          cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
        ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
          [.ref (.free 0) vecTy .Mut, .typeVar 0]
          [⟨.ref (.free 0) vecTy .Mut, a_prod.1⟩, ⟨.typeVar 0, a_prod.2⟩] args binds.toCursor) := by
    dsimp only [OwnCallArgs]; rw [hown_rw, h_unp]
  have h_own_ent : OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args ⊢@{IProp GF}
      let (ok₂, cur_rem₂) := popCallValListBindsVal hvalid.ctx opaqueSpec γt false
        [.ref (.free 0) vecTy .Mut, .typeVar 0]
        [⟨.ref (.free 0) vecTy .Mut, a_prod.1⟩, ⟨.typeVar 0, a_prod.2⟩] binds.toCursor
      iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
          cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
          cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
        ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
          [.ref (.free 0) vecTy .Mut, .typeVar 0]
          [⟨.ref (.free 0) vecTy .Mut, a_prod.1⟩, ⟨.typeVar 0, a_prod.2⟩] args binds.toCursor) := by
    rw [h_own_eq]
  ihave HownArgs' := h_own_ent $$ HownArgs
  icases HownArgs' with ⟨%hrem, Harg_list⟩
  icases (ownCallValListCore_vecPush_unpack hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt
      vecTy hvec_nobor hres_T hres_vec binds.toCursor a_prod.1 a_prod.2 args) $$ Harg_list with
    ⟨%mv₀, %mv₁, %ty₀, %ty₁, %b, %cur₁, %v_vec, %xs_hi_raw, %x_hi,
      %⟨hargs_eq, hpop, hmv₀, hty₀, hal_b, her_b, hb_b, _hH_b, hrel_xs, hty₁, hrel_x⟩,
      #Haddr_b, Hown_b, #Hinb_b, Hmv_x⟩
  subst hargs_eq; subst hmv₀; subst hty₀; subst hty₁
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]
  have hpop_all :
      popCallValListBindsVal hvalid.ctx opaqueSpec γt false
        [.ref (.free 0) vecTy .Mut, .typeVar 0]
        [⟨.ref (.free 0) vecTy .Mut, a_prod.1⟩, ⟨.typeVar 0, a_prod.2⟩] binds.toCursor =
        (true, cur₁) := by
    rw [popCallValListBindsVal_cons,
        popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hvec_nobor,
        hpop]
    dsimp only
    rw [popCallValListBindsVal_cons,
        popCallValBindsVal_borrowFree _ _ _ _ _ _ _ hb_tv]
    dsimp only
    rw [popCallValListBindsVal_nil]
    rfl
  have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
      cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
      cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
    rw [hpop_all] at hrem
    exact hrem.2
  have hcur₁_other :
      cur₁.nestedMutBinds = binds.nestedMutBinds ∧
      cur₁.shrBinds = binds.shrBinds ∧
      cur₁.compoundShrBinds = binds.compoundShrBinds ∧
      cur₁.projMutBinds = binds.projMutBinds ∧
      cur₁.nestedProjMutBinds = binds.nestedProjMutBinds := by
    unfold popCallMutBind AeneasCallBinds.toCursor at hpop
    dsimp only at hpop
    cases hlist : binds.mutBinds (.free 0) with
    | nil => rw [hlist] at hpop; cases hpop
    | cons _ _ =>
      rw [hlist] at hpop; dsimp only at hpop; injection hpop with _ hcur₁
      rw [← hcur₁]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hmut_eq : binds.mutBinds (.free 0) = [b] := by
    unfold popCallMutBind AeneasCallBinds.toCursor at hpop
    dsimp only at hpop
    cases hlist : binds.mutBinds (.free 0) with
    | nil => rw [hlist] at hpop; cases hpop
    | cons b' tl =>
      rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
      have htl_nil : tl = [] := by
        have := (hrem' (.free 0)).1
        rw [← hcur₁] at this; simpa using this
      injection hb' with hb'_eq
      subst hb'_eq; subst htl_nil; rfl
  have hnest_eq : binds.nestedMutBinds (.free 0) = [] := by
    rw [← hcur₁_other.1]; exact (hrem' (.free 0)).2.1
  have hshr_eq : binds.shrBinds (.free 0) = [] := by
    rw [← hcur₁_other.2.1]; exact (hrem' (.free 0)).2.2.1
  have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
    rw [← hcur₁_other.2.2.1]; exact (hrem' (.free 0)).2.2.2.1
  have hproj_b_eq : binds.projMutBinds (.free 0) = [] := by
    rw [← hcur₁_other.2.2.2.1]; exact (hrem' (.free 0)).2.2.2.2.1
  have hnproj_b_eq : binds.nestedProjMutBinds (.free 0) = [] := by
    rw [← hcur₁_other.2.2.2.2]; exact (hrem' (.free 0)).2.2.2.2.2
  -- Extract `metadata = none`, `addr ≠ 0`, and `val_valid` from `live_frame_args_pts`
  rcases hargs_fn with ⟨argLoc0, argLoc1, hfloc_eq⟩
  have hlen_ap : arg_ptrs.length = 2 := by simpa using hp.2.2.2.2.2.2.2.2.2.1
  rcases arg_ptrs with _ | ⟨arg_ptr0, _ | ⟨arg_ptr1, _ | _⟩⟩ <;> simp at hlen_ap
  have hargs_ent :
      live_frame_args_pts T pc.env callee_fr func.args [arg_ptr0, arg_ptr1]
          [(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
           (mv₁, H_T.semInterp.resolvedTy.ty)] ⊢@{IProp GF}
        live_frame_args_pts T pc.env callee_fr [argLoc0, argLoc1] [arg_ptr0, arg_ptr1]
          [(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
           (mv₁, H_T.semInterp.resolvedTy.ty)] := by
    rw [hfloc_eq]
  have hargs_ent_back :
      live_frame_args_pts T pc.env callee_fr [argLoc0, argLoc1] [arg_ptr0, arg_ptr1]
          [(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
           (mv₁, H_T.semInterp.resolvedTy.ty)] ⊢@{IProp GF}
        live_frame_args_pts T pc.env callee_fr func.args [arg_ptr0, arg_ptr1]
          [(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
           (mv₁, H_T.semInterp.resolvedTy.ty)] := by
    rw [hfloc_eq]
  ihave Hargs1 := hargs_ent $$ Hargs
  iapply threadWP_fupd
  icases (extract_vecPush_args_meta_and_val_valid H_vec.semInterp.resolvedTy.pointee hmk_vec
      H_T.semInterp.resolvedTy.ty callee_fr argLoc0 argLoc1 arg_ptr0 arg_ptr1
      b.place mv₁) $$ Hargs1 with ⟨%⟨hmeta_b, hnz_b⟩, #Hval₁, Hargs2⟩
  ihave Hargs' := hargs_ent_back $$ Hargs2
  -- Relate Layer-1 lists & `wpWith`
  let xs_hi : List H_T.HiTy := cast hHi_vec xs_hi_raw
  let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) :=
    cast (congrArg List hcar_tv.symm) pair_l1.1
  have hrel_xs_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T) xs_l1_tv xs_hi := by
    have hc := (hbr_vec (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) a_prod.1) xs_hi_raw).mp hrel_xs
    have heq_l : cast hcar_vec_tv (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) a_prod.1) = xs_l1_tv := by
      dsimp only [xs_l1_tv]
      have h1 : HEq (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) a_prod.1) pair_l1.1 := by
        refine (cast_heq _ _).trans ?_
        rw [hcomp.1]; exact (cast_heq _ _).symm
      exact eq_of_heq ((cast_heq _ _).trans (h1.trans (cast_heq _ _).symm))
    rw [heq_l] at hc
    exact hc
  have hrel_x_tv : hvalid.bridge.rel (.typeVar 0) H_T hres_T
      (cast hcar_tv.symm pair_l1.2) x_hi := by
    have heq_x : a_prod.2 = cast hcar_tv.symm pair_l1.2 := by
      rw [hcomp.2]
      exact eq_of_heq ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    simpa [heq_x] using hrel_x
  have hlen_xs : pair_l1.1.length = xs_hi.length := by
    have hl := List.Forall₂.length_eq hrel_xs_f2
    have hlen_l : xs_l1_tv.length = pair_l1.1.length := by
      dsimp only [xs_l1_tv]
      have hlen_c : ∀ {A B : Type} (h : A = B) (xs : List A), (cast (congrArg List h) xs).length = xs.length := by
        rintro _ _ rfl xs; rfl
      exact hlen_c hcar_tv.symm pair_l1.1
    rw [← hlen_l, hl]
  let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
      hvalid.ctx.dicts info hvalid.ctx.adtMap :=
    cast (by
      rw [hinfo_eq, hsig]
      change _ = BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
        (inferSigSlots (vecPushSig vecTy)) hvalid.ctx.adtMap
      dsimp only [BackClosureTuple]
      rw [vecPushSig_outlivesDagOrder vecTy]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (vecPushSig vecTy)).sig.nestedInnerRegions = [] from
        vecPushSig_nestedInnerRegions vecTy hvec_nobor]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [vecPushSig_mainInSlotTys vecTy hvec_nobor, vecPushSig_mainOutSlotTys vecTy hvec_nobor]
      simp [rightProdType, hadt] at hcar_er ⊢
      rw [hcar_er])
      (fun (_ : Unit) => (pure (pair_l1.1 ++ [pair_l1.2]) :
        _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
  let u_l1 : hvalid.ctx.carrier info.sig.output :=
    cast (by rw [hsig]; simp [PolyTyCtx.carrier, evalHiCarrier_unit_adt]) ()
  let res_val :
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) :=
    cast (by rw [hsig]; exact (ite_eq_left_of_eq_true _ _ (eq_true (vecPushSig_hasNonStaticMut vecTy))).symm)
      (u_l1, bk_raw)
  have ha_pair : (cast (by
      simp [hsig, rightProdType, PolyTyCtx.carrier, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt,
        hadt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts] :
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × hvalid.ctx.tyCarriers ⟨0, hnt⟩)) binds.a_args) =
      (pair_l1.1, pair_l1.2) := rfl
  have hwp_eq := vecPush_wpWith_eq MSpecs TermPost hvalid info hinf vecTy hsig hinfo_eq
    hvec_nobor hnt hadt hvec_car elemSz elemAl hlay_ctx pair_l1.1 pair_l1.2 binds.a_args
    ha_pair xs_hi x_hi hlen_xs binds.Ψ γt
  dsimp only at hwp_eq
  have hwp_ent :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
        binds.Ψ ⊢@{IProp GF}
      wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs_hi x_hi)
        (fun _ => binds.Ψ res_val) := by
    rw [hwp_eq]
  ihave Hwp' := hwp_ent $$ Hwp
  imodintro
  have Hown_b' : H_vec.ownHiPlace γt b.place xs_hi_raw v_vec ⊢@{IProp GF}
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec := by
    dsimp only [xs_hi]; subst hH_vec; exact .rfl
  have Hinb_b' : PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
      live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3) := by
    rw [hH_vec]
    exact placeInboundsFor_vecHiTyRelWithSem_live H_T elemSz elemAl vecSem br hZst vecAl hlay_vec b.place
  icases Hown_b' $$ Hown_b with Hown_vec
  icases Hinb_b' $$ Hinb_b with #Hinb_vec
  ihave Hcore_p := Hcore $$ %b.place %xs_hi %x_hi %(fun _ => binds.Ψ res_val)
  iapply Hcore_p $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %([arg_ptr0, arg_ptr1])
    %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
       (mv₁, H_T.semInterp.resolvedTy.ty)])
    %callee_ret_ty [] [Hown_vec Hmv_x Hpool_u Hwp' Hpool] Hret Hargs' Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold vecPushCoreSpec
      iexists v_vec, mv₁
      isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
      iframe Hown_vec Hinb_vec Hmv_x Hval₁ Hpool_u Hwp'
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold vecPushCoreSpec at Hpost
    icases Hpost with ⟨%v_vec', %hrv, Hown_vec', _, Hpool_u', Hψ⟩
    subst hrv
    iapply Hcont $$ %(.Tuple []) %cth [] [Hψ Hpool_u' Hown_vec' Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec
        iunfold aeneasSigFnSpec
        iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u']; · iexact Hpool_u'
        unfold OwnCallRetAndBacks
        split
        · rename_i hmut
          dsimp only
          have hpair_eq : (cast (OwnCallRetAndBacks._proof_1 hvalid.ctx hmut) res_val) = (u_l1, bk_raw) := by
            apply eq_of_heq
            exact (cast_heq _ _).trans (cast_heq _ _)
          have hpair_snd : (cast (OwnCallRetAndBacks._proof_1 hvalid.ctx hmut) res_val).2 = bk_raw :=
            congrArg Prod.snd hpair_eq
          isplitr [Hown_vec']
          · have hsigOut : info.sig.output = .unit := by rw [hsig]
            have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by
              dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_unit]
            iapply (ownCallRet_unit_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt hsigOut _ hres_u)
          isplitl [Hown_vec']
          · unfold BackTupleSpec
            rw [hpair_snd]
            rw [backTupleSpecAux_congr_regs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost binds
              ({} : CallBindCursor T GF Eff pc) ({} : DagWirePreds T GF Eff pc hvalid.ctx) γt
              info.outlivesDagOrder [.free 0] hdag_eq bk_raw]
            conv => rhs; rw [BackTupleSpecAux.eq_def]
            dsimp only
            simp only [hno_ni, Bool.false_eq_true, ↓reduceDIte]
            unfold MainBackClosureSpec
            iintro %_TermPost' %a_in %Ψ_back Hpool_b _Hmain_in Hk_back
            have h_out_eq :
                rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) =
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
              rw [hmo]; simp only [List.map, rightProdType, PolyTyCtx.carrier, hadt]; exact hcar_er
            let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
              cast h_out_eq.symm (pair_l1.1 ++ [pair_l1.2])
            have h_bk_type :
                rightProdType (List.map (BackRegionClosure Eff krate fd hvalid.ctx.tyCarriers
                  hvalid.ctx.constVals hvalid.ctx.dicts info · hvalid.ctx.adtMap) [.free 0]) =
                BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                  (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) hvalid.ctx.adtMap := by
              dsimp only [List.map, rightProdType, BackRegionClosure]
              exact ite_eq_right_of_eq_false _ _ (eq_false (Bool.eq_false_iff.mp hno_ni))
            have h_dag_cast :
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap =
                rightProdType (List.map (BackRegionClosure Eff krate fd hvalid.ctx.tyCarriers
                  hvalid.ctx.constVals hvalid.ctx.dicts info · hvalid.ctx.adtMap) [.free 0]) := by
              unfold BackClosureTuple; rw [hdag_eq]
            have hcl_eq :
                ((cast h_bk_type (cast h_dag_cast bk_raw)) a_in) = pure a_out := by
              have hA_in : rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) = Unit := by
                rw [hmi]; rfl
              have hB_out :
                  _root_.ITree.ITree (termE ⊕ₑ Eff)
                    (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier)) =
                  _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) :=
                congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_out_eq
              have hfn_heq : HEq (cast h_bk_type (cast h_dag_cast bk_raw))
                  (fun (_ : Unit) => (pure (pair_l1.1 ++ [pair_l1.2]) :
                    _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) :=
                (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
              have hbody : HEq ((cast h_bk_type (cast h_dag_cast bk_raw)) a_in)
                  (pure (pair_l1.1 ++ [pair_l1.2]) :
                    _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) :=
                heq_unit_app hA_in hB_out hfn_heq a_in
              apply eq_of_heq
              exact hbody.trans (by
                dsimp only [a_out]
                have hc := cast_itree_eq_pure (E := termE ⊕ₑ Eff) h_out_eq.symm (pair_l1.1 ++ [pair_l1.2])
                exact (cast_heq _ _).symm.trans (heq_of_eq hc))
            irevert Hk_back; rw [hcl_eq, wpWith_pure]; iintro Hψ_fupd
            imod Hψ_fupd with Hψ_back
            imodintro
            iexists a_out
            isplitl [Hpool_b]; · iexact Hpool_b
            isplitr [Hψ_back]
            · let xs_l1_next_tv : List (hvalid.ctx.carrier (.typeVar 0)) :=
                cast (congrArg List hcar_tv.symm) (pair_l1.1 ++ [pair_l1.2])
              have h_out_list : unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                  [⟨vecTy.eraseSlotTy,
                    cast ((hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans
                      hcar_vec_tv).symm xs_l1_next_tv⟩] := by
                have h_unp_out : ∀ (mo : List SymTy) (hmo' : mo = [vecTy.eraseSlotTy])
                    (v : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                    (hv : rightProdType (mo.map hvalid.ctx.carrier) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                    (hv2 : hvalid.ctx.carrier vecTy.eraseSlotTy = List (hvalid.ctx.carrier (.typeVar 0))),
                    unpackRightProd hvalid.ctx mo (cast hv.symm v) =
                      [⟨vecTy.eraseSlotTy, cast hv2.symm (cast (congrArg List hcar_tv.symm) v)⟩] := by
                  rintro _ rfl v hv hv2
                  apply List.ext_getElem (by rfl)
                  intro i h1 h2
                  have hi : i = 0 := Nat.lt_one_iff.mp (by simpa [unpackRightProd] using h1)
                  subst hi
                  dsimp only [unpackRightProd]
                  exact Sigma.ext rfl ((cast_heq (Eq.symm hv) v).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
                exact h_unp_out (mainOutSlotTysAt info (.free 0)) hmo (pair_l1.1 ++ [pair_l1.2])
                  h_out_eq ((hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec_tv)
              have hrel_next : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
                  xs_l1_next_tv (xs_hi ++ [x_hi]) := by
                have hcons : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
                    [cast hcar_tv.symm pair_l1.2] [x_hi] :=
                  List.Forall₂.cons hrel_x_tv .nil
                have happ := List.Forall₂.append hrel_xs_f2 hcons
                have heq_next : xs_l1_tv ++ [cast hcar_tv.symm pair_l1.2] = xs_l1_next_tv := by
                  dsimp only [xs_l1_tv, xs_l1_next_tv]
                  have h_app_cast : ∀ {A B : Type} (h : A = B) (xs : List A) (x : A),
                      cast (congrArg List h) xs ++ [cast h x] = cast (congrArg List h) (xs ++ [x]) := by
                    rintro _ _ rfl xs x; rfl
                  exact h_app_cast hcar_tv.symm pair_l1.1 pair_l1.2
                rw [← heq_next]; exact happ
              have hprojOrig_out : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] := by
                rw [hsig]; change (vecPushSig vecTy).inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = []
                unfold vecPushSig; dsimp only [List.flatMap, List.map, List.flatten]
                rw [SymTy.projMutOrigAdtTysAt.eq_def]
                conv => lhs; arg 2; rw [SymTy.projMutOrigAdtTysAt.eq_def]
                rfl
              dsimp only [OwnMainSlotTuple]
              rw [hdir_out, hproj_out, hprojOrig_out, hno_ni, hmut_eq, hproj_b_eq, hnest_eq, hnproj_b_eq, h_out_list]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
              dsimp only [List.take, List.drop, OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
              isplitl [Hown_vec']
              · isplitl [Hown_vec']
                · iapply (ownMutBindPlace_vec_typeVar_of_vecHiTyRel hvalid.env hvalid.ctx hvalid.bridge γt
                    vecTy H_T H_vec elemSz elemAl vecSem br hZst hH_vec
                    hres_T hres_vec hcar_vec_tv hHi_vec hbr_vec her_vec b her_b hb_b hal_b
                    v_vec' xs_l1_next_tv (xs_hi ++ [x_hi]) hrel_next)
                  isplitr; · iexact Haddr_b
                  isplitl [Hown_vec']; · iexact Hown_vec'
                  iexact Hinb_b
                · itrivial
              · isplitr; · itrivial
                isplitr; · itrivial
                iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · iexact Hψ_back
          · iapply (ShrReturnWands_of_noCompound binds {} γt (by
              rw [hact_eq]; intro r hr; simp at hr; subst hr; exact hcomp_eq))
            rw [hact_eq]
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            iintro _
            rw [hshr_eq]
            iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
            itrivial
        · rename_i hmut; rw [hmut_true] at hmut; cases hmut
      · iexact Hpool'

end VecPushAeneasPolyBridge

/-! ## Section 3: Three-Path `Vec::push` Assembly, `RawVecInner::grow_amortized`, & `ExternFunCharon` -/

section VecPushThreePathAndExtern

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Peek pure `(ptr, cap, len)` header fields and branch invariants (`cap = 0` for ZST,
    `len ≤ cap` & `xs.length ≤ cap.toNat` for non-ZST) from `ownHiPlace` without consuming it. -/
theorem vecHiTyRelWithSem_peek_fields
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ⊢@{IProp GF}
      ⌜∃ ptr cap len,
        extractVecFields? v_vec = some (ptr, cap, len) ∧
        VecHeaderPure T elemAl ptr cap len xs.length ∧
        (elemSz.bytesNat = 0 → cap = 0) ∧
        (elemSz.bytesNat ≠ 0 → len ≤ cap ∧ xs.length ≤ cap.toNat)⌝ ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec := by
  iintro Hhi
  icases (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_vec).mp $$ Hhi with
    ⟨Hown, Hpl⟩
  cases hex : extractVecFields? v_vec with
  | none =>
    have hfalse : vecOwnRel H_T elemSz elemAl γt xs v_vec ⊢@{IProp GF} ⌜False⌝ := by
      unfold vecOwnRel; rw [hex]
    icases hfalse $$ Hown with %hf; exact False.elim hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    by_cases hz : elemSz.bytesNat = 0
    · have hz_b : (elemSz.bytesNat == 0) = true := beq_iff_eq.mpr hz
      have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_vec =
          iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜cap = 0⌝ ∗
            [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
              H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) := by
        unfold vecOwnRel; rw [hex]; dsimp only; simp only [hz_b, ↓reduceIte]
      have hold_ent : vecOwnRel H_T elemSz elemAl γt xs v_vec ⊢@{IProp GF}
          (⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜cap = 0⌝ ∗
            [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
              H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) := by
        rw [hold_eq]
      icases hold_ent $$ Hown with ⟨%hp, %hc0, Helems⟩
      isplitr
      · ipureintro
        refine ⟨ptr, cap, len, rfl, hp, fun _ => hc0, fun hne => False.elim (hne hz)⟩
      · iapply (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_vec).mpr
        isplitr [Hpl]
        · rw [hold_eq]
          isplitr; · ipureintro; exact hp
          isplitr; · ipureintro; exact hc0
          iexact Helems
        · iexact Hpl
    · have hz_b : (elemSz.bytesNat == 0) = false := beq_false_of_ne hz
      by_cases hcap0 : cap == 0
      · have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_vec =
            iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗ ⌜xs = []⌝) := by
          unfold vecOwnRel; rw [hex]; dsimp only; simp only [hz_b, hcap0, Bool.false_eq_true, ↓reduceIte]
        have hold_ent : vecOwnRel H_T elemSz elemAl γt xs v_vec ⊢@{IProp GF}
            (⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗ ⌜xs = []⌝) := by
          rw [hold_eq]
        icases hold_ent $$ Hown with ⟨%hp, %hle, %hxs⟩
        have hlen_le_nat : xs.length ≤ cap.toNat := by subst hxs; exact Nat.zero_le _
        isplitr
        · ipureintro
          refine ⟨ptr, cap, len, rfl, hp, fun hz' => False.elim (hz hz'), fun _ => ⟨hle, hlen_le_nat⟩⟩
        · iapply (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_vec).mpr
          isplitr [Hpl]
          · rw [hold_eq]
            isplitr; · ipureintro; exact hp
            isplitr; · ipureintro; exact hle
            ipureintro; exact hxs
          · iexact Hpl
      · have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_vec =
            iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗
              ∃ (id : AllocId) (allocSz : Size),
                ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
                alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
                liveSlicePtsUninit T id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                  ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
                [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
                  H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) := by
          unfold vecOwnRel; rw [hex]; dsimp only; simp only [hz_b, hcap0, Bool.false_eq_true, ↓reduceIte]
        have hold_ent : vecOwnRel H_T elemSz elemAl γt xs v_vec ⊢@{IProp GF}
            (⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗
              ∃ (id : AllocId) (allocSz : Size),
                ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
                alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
                liveSlicePtsUninit T id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                  ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
                [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
                  H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) := by
          rw [hold_eq]
        icases hold_ent $$ Hown with ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun_tail, Helems⟩
        have hlen_le_nat : xs.length ≤ cap.toNat := by
          have h1 : len = Int.ofNat xs.length := hp.1
          have h2 : 0 ≤ cap := hp.2.1
          have hle' : (xs.length : Int) ≤ cap := by simpa [h1, Int.ofNat_eq_natCast] using hle
          omega
        isplitr
        · ipureintro
          refine ⟨ptr, cap, len, rfl, hp, fun hz' => False.elim (hz hz'), fun _ => ⟨hle, hlen_le_nat⟩⟩
        · iapply (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_vec).mpr
          isplitr [Hpl]
          · rw [hold_eq]
            isplitr; · ipureintro; exact hp
            isplitr; · ipureintro; exact hle
            iexists id, allocSz
            isplitr; · ipureintro; exact hal
            iframe Hi Hun_tail Helems
          · iexact Hpl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Direct `vecHiTyRelWithSem`-level Path-2 (non-ZST Fast In-Capacity `xs.length < cap.toNat`)
    `push` update theorem (`vecOwnRel_split_push_slot` + write + `vecOwnRel_finish_push_slot`). -/
theorem vecHiTyRelWithSem_push_fast_step
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_new : LLBCVal) (ptr : MrPtr) (cap len : Int)
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, cap, Int.ofNat (xs.length + 1)))
    (hlt : xs.length < cap.toNat) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_old ∗
      (vecSem.ownPlace γt p_v v_old -∗ |={⊤}=> vecSem.ownPlace γt p_v v_new) ∗
      H_T.hiOwnVal γt x val_mv ∗
      (live_place_pts_uninit T pc.env (elemPlace ptr elemSz xs.length) (.own 1) H_T.semInterp.resolvedTy.ty -∗
        |={⊤}=> live_place_pts T pc.env (elemPlace ptr elemSz xs.length) (.own 1) val_mv H_T.semInterp.resolvedTy.ty) ⊢@{IProp GF}
      |={⊤}=> (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_new := by
  iintro ⟨Hhi, Hhdr, Hmv, Hwrite⟩
  icases (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_old).mp $$ Hhi with
    ⟨Hown, Hpl⟩
  icases vecOwnRel_split_push_slot H_T elemSz elemAl hlay hdvd hnz γt xs v_old ptr cap len
      hex_old hlt $$ Hown with ⟨%id, %asz, %⟨hp, hal, _, _⟩, #Hi, Hun_slot, Hun_tail, Helems⟩
  ihave Hw_upd := Hwrite $$ Hun_slot
  imod Hw_upd with Hpts_slot
  imod (vecOwnRel_finish_push_slot hptrSize H_T elemSz elemAl hsized hnz γt xs x val_mv hsafe
      v_new ptr cap len id asz hp hal hlt hex_new) $$ [Hpts_slot Hmv Hun_tail Helems] with Hown'
  · iframe Hi Hpts_slot Hmv Hun_tail Helems
  ihave Hhdr_upd := Hhdr $$ Hpl
  imod Hhdr_upd with Hpl'
  imodintro
  iapply (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v (xs ++ [x]) v_new).mpr
  iframe Hown' Hpl'

/-- **End-to-End Three-Path Branch Assembly for `vecPushCoreSpec`**:
    splits the safe execution (`vecPushSafeBound = true`) cleanly into the three mutually
    exhaustive runtime paths (`Path 1` ZST `elemSz = 0`, `Path 2` fast write `len < cap`,
    `Path 3` grow `len = cap`), plus `Path 4` overflow abort (`vecPushSafeBound = false`). -/
theorem vecPushCore_threePath_branch_lfn_spec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) :
    (if vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length then
      ∀ (γt : LLBCThreadId) (v_vec : LLBCVal) (ptr : MrPtr) (cap len : Int),
        (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
            VecHeaderPure T elemAl ptr cap len xs.length ∧ elemSz.bytesNat = 0⌝ -∗
          live_fn_spec pc.env TermPost func
            (fun args => iprop(∃ val_mv : MrValue,
              ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
                p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
              H_T.hiOwnVal γt x val_mv ∗
              val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
            (fun rv => iprop(∃ v_vec' : LLBCVal,
              ⌜rv = .Tuple []⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
        (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
            VecHeaderPure T elemAl ptr cap len xs.length ∧
            elemSz.bytesNat ≠ 0 ∧ xs.length < cap.toNat⌝ -∗
          live_fn_spec pc.env TermPost func
            (fun args => iprop(∃ val_mv : MrValue,
              ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
                p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
              H_T.hiOwnVal γt x val_mv ∗
              val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
            (fun rv => iprop(∃ v_vec' : LLBCVal,
              ⌜rv = .Tuple []⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
        (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
            VecHeaderPure T elemAl ptr cap len xs.length ∧
            elemSz.bytesNat ≠ 0 ∧ cap.toNat = xs.length⌝ -∗
          live_fn_spec pc.env TermPost func
            (fun args => iprop(∃ val_mv : MrValue,
              ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
                p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
              H_T.hiOwnVal γt x val_mv ∗
              val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
            (fun rv => iprop(∃ v_vec' : LLBCVal,
              ⌜rv = .Tuple []⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3))))
    else
      ldiverging_fn_spec pc TermPost func (fun _ _ => iprop(TermPost .Abort))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecPushCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ) := by
  refine BI.entails_trans ?_ (vecPushCore_threePath_lfn_spec H_T elemSz elemAl vecSem br hZst
    callerPtrTy MSpecs TermPost func p_v xs x Ψ)
  cases hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.entails_refl
  · simp only [↓reduceIte]
    iintro #Hbranches %γt
    unfold live_fn_spec live_fn_wp
    imodintro
    iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨%v_vec, %val_mv, %harg, Hhi, #Hinb, Hmv, #Hval⟩
      Hret Hargs Hdst Hcont
    icases vecHiTyRelWithSem_peek_fields H_T elemSz elemAl vecSem br hZst γt p_v xs v_vec $$ Hhi with
      ⟨%⟨ptr, cap, len, hex, hp_hdr, _hz_cap, hnz_le⟩, Hhi⟩
    ihave Hpath := Hbranches $$ %γt %v_vec %ptr %cap %len
    by_cases hz : elemSz.bytesNat = 0
    · ihave H1w := BI.and_elim_l $$ Hpath
      ihave #H1 := H1w $$ []
      · ipureintro; exact ⟨hex, hp_hdr, hz⟩
      iapply H1 $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi Hmv] Hret Hargs Hdst Hcont
      · ipureintro; exact hp
      · iexists val_mv; isplitr; · ipureintro; exact harg
        iframe Hhi Hinb Hmv Hval
    · by_cases hlt : xs.length < cap.toNat
      · ihave H23 := BI.and_elim_r $$ Hpath
        ihave H2w := BI.and_elim_l $$ H23
        ihave #H2 := H2w $$ []
        · ipureintro; exact ⟨hex, hp_hdr, hz, hlt⟩
        iapply H2 $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi Hmv] Hret Hargs Hdst Hcont
        · ipureintro; exact hp
        · iexists val_mv; isplitr; · ipureintro; exact harg
          iframe Hhi Hinb Hmv Hval
      · have hcap_eq : cap.toNat = xs.length := by
          have hle := (hnz_le hz).2
          omega
        ihave H23 := BI.and_elim_r $$ Hpath
        ihave H3w := BI.and_elim_r $$ H23
        ihave #H3 := H3w $$ []
        · ipureintro; exact ⟨hex, hp_hdr, hz, hcap_eq⟩
        iapply H3 $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi Hmv] Hret Hargs Hdst Hcont
        · ipureintro; exact hp
        · iexists val_mv; isplitr; · ipureintro; exact harg
          iframe Hhi Hinb Hmv Hval

/-- End-to-end three-path `lfn_wp` bridge into `OwnStateSpecs.aeneasPolyFnSpec` for
    `vecPushPolyITreeModel`, combining `vecPushCore_threePath_branch_lfn_spec` and
    `vecPush_aeneasPolyFnSpec_of_core`. -/
theorem vecPush_threePath_aeneasPolyFnSpec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel T GF Eff pc}
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (elemSz : Size) (elemAl : Align)
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (hbr_vec : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec
      hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      (by rw [hH_vec]; rfl))
    (her_vec : VecEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ argLoc0 argLoc1, func.args = [argLoc0, argLoc1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy),
      (if vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length then
        ∀ (γt : LLBCThreadId) (v_vec : LLBCVal) (ptr : MrPtr) (cap len : Int),
          (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
              VecHeaderPure T elemAl ptr cap len xs.length ∧ elemSz.bytesNat = 0⌝ -∗
            live_fn_spec pc.env TermPost func
              (fun args => iprop(∃ val_mv : MrValue,
                ⌜args = [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
                    (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
                  p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
                (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
                live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
                H_T.hiOwnVal γt x val_mv ∗
                val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
              (fun rv => iprop(∃ v_vec' : LLBCVal,
                ⌜rv = .Tuple []⌝ ∗
                (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
                live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
          (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
              VecHeaderPure T elemAl ptr cap len xs.length ∧
              elemSz.bytesNat ≠ 0 ∧ xs.length < cap.toNat⌝ -∗
            live_fn_spec pc.env TermPost func
              (fun args => iprop(∃ val_mv : MrValue,
                ⌜args = [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
                    (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
                  p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
                (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
                live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
                H_T.hiOwnVal γt x val_mv ∗
                val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
              (fun rv => iprop(∃ v_vec' : LLBCVal,
                ⌜rv = .Tuple []⌝ ∗
                (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
                live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
          (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
              VecHeaderPure T elemAl ptr cap len xs.length ∧
              elemSz.bytesNat ≠ 0 ∧ cap.toNat = xs.length⌝ -∗
            live_fn_spec pc.env TermPost func
              (fun args => iprop(∃ val_mv : MrValue,
                ⌜args = [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
                    (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
                  p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
                (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
                live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
                H_T.hiOwnVal γt x val_mv ∗
                val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
              (fun rv => iprop(∃ v_vec' : LLBCVal,
                ⌜rv = .Tuple []⌝ ∗
                (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
                live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3))))
      else
        ldiverging_fn_spec pc TermPost func (fun _ _ => iprop(TermPost .Abort)))) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car)
          binds hadt opaqueSpec) := by
  refine BI.entails_trans ?_ (vecPush_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
    vecTy hsig hinfo_eq hvec_nobor hnt hadt hvec_car hres_T hres_vec elemSz elemAl hlay_ctx
    vecSem br hZst hH_vec vecAl hlay_vec hbr_vec her_vec binds func hargs_fn opaqueSpec)
  iintro Hbranches %p_v %xs %x %Ψ
  iapply ((vecPushCore_threePath_branch_lfn_spec H_T elemSz elemAl vecSem br hZst
    (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee) MSpecs TermPost func p_v xs x Ψ).trans
    BI.intuitionistically_elim)
  iapply Hbranches $$ %p_v %xs %x

/-- Standalone `RawVecInner::grow_amortized` helper splitting `rawVecGrowAmortizedCoreSpec`
    cleanly into initial allocation (`cap_old = 0`), reallocation (`cap_old ≠ 0`), and
    `vecPushSafeBound = false` capacity-overflow abort (`M82` modular linking helper). -/
theorem rawVecGrowAmortized_branch_lfn_spec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) :
    (if vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length then
      ∀ (γt : LLBCThreadId) (v_vec : LLBCVal) (ptr : MrPtr) (cap len : Int),
        (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
            VecHeaderPure T elemAl ptr cap len xs.length ∧ elemSz.bytesNat ≠ 0 ∧ cap = 0⌝ -∗
          live_fn_spec pc.env TermPost func
            (fun args => iprop(
              ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy),
                  (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T)),
                  (.Int 1, .Int (IntType.usizeTy T))] ∧
                p_v.ptr.metadata = none ∧ p_v.aligned = true ∧
                p_v.ptr.thin_pointer.addr ≠ 0 ∧ elemSz.bytesNat ≠ 0⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))
            (fun rv => iprop(∃ (v_vec' : LLBCVal) (ptr' : MrPtr) (cap' : Int),
              ⌜rv = .Tuple [] ∧
                extractVecFields? v_vec' = some (ptr', cap', Int.ofNat xs.length) ∧
                Int.ofNat xs.length < cap' ∧
                cap'.toNat = growAmortizedCap elemSz.bytesNat xs.length⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec' ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
        (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
            VecHeaderPure T elemAl ptr cap len xs.length ∧ elemSz.bytesNat ≠ 0 ∧ cap ≠ 0⌝ -∗
          live_fn_spec pc.env TermPost func
            (fun args => iprop(
              ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy),
                  (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T)),
                  (.Int 1, .Int (IntType.usizeTy T))] ∧
                p_v.ptr.metadata = none ∧ p_v.aligned = true ∧
                p_v.ptr.thin_pointer.addr ≠ 0 ∧ elemSz.bytesNat ≠ 0⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))
            (fun rv => iprop(∃ (v_vec' : LLBCVal) (ptr' : MrPtr) (cap' : Int),
              ⌜rv = .Tuple [] ∧
                extractVecFields? v_vec' = some (ptr', cap', Int.ofNat xs.length) ∧
                Int.ofNat xs.length < cap' ∧
                cap'.toNat = growAmortizedCap elemSz.bytesNat xs.length⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec' ∗
              live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3))))
    else
      ldiverging_fn_spec pc TermPost func (fun _ _ => iprop(TermPost .Abort))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ) := by
  refine BI.entails_trans ?_ (rawVecGrowAmortized_lfn_spec H_T elemSz elemAl vecSem br hZst
    callerPtrTy MSpecs TermPost func p_v xs x Ψ)
  cases hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.entails_refl
  · simp only [↓reduceIte]
    iintro #Hbranches %γt
    unfold live_fn_spec live_fn_wp
    imodintro
    iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨%v_vec, %harg, Hhi, #Hinb⟩
      Hret Hargs Hdst Hcont
    icases vecHiTyRelWithSem_peek_fields H_T elemSz elemAl vecSem br hZst γt p_v xs v_vec $$ Hhi with
      ⟨%⟨ptr, cap, len, hex, hp_hdr, _⟩, Hhi⟩
    ihave Hpath := Hbranches $$ %γt %v_vec %ptr %cap %len
    by_cases hcap0 : cap = 0
    · ihave H1w := BI.and_elim_l $$ Hpath
      ihave #H1 := H1w $$ []
      · ipureintro; exact ⟨hex, hp_hdr, harg.2.2.2.2, hcap0⟩
      iapply H1 $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi] Hret Hargs Hdst Hcont
      · ipureintro; exact hp
      · isplitr; · ipureintro; exact harg
        iframe Hhi Hinb
    · ihave H2w := BI.and_elim_r $$ Hpath
      ihave #H2 := H2w $$ []
      · ipureintro; exact ⟨hex, hp_hdr, harg.2.2.2.2, hcap0⟩
      iapply H2 $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi] Hret Hargs Hdst Hcont
      · ipureintro; exact hp
      · isplitr; · ipureintro; exact harg
        iframe Hhi Hinb

/-- Extract a registered `rawVecGrowAmortizedCoreSpec` from `CrateFnSpecsCharon` when linked
    into `fnEnv.rawUnsafeSpecs`. -/
theorem rawVecGrowAmortized_lookup_raw
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (fnName : FnName) (mfn : Function)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF)
    (hmem : (fnName, rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst
      callerPtrTy MSpecs TermPost p_v xs x Ψ) ∈ fnEnv.rawUnsafeSpecs)
    (hfn : pc.env.prog.functions.get fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ) :=
  CrateFnSpecsCharon.lookup_raw pc tbl TermPost MSpecs krate fnEnv hmem hfn

/-- Per-instantiation resolution witness bundle for `Vec<T, Global>::push` at a given
    `hvalid : ValidHiInst ...`, bundling `H_T`, `H_vec`, `elemSz`/`elemAl`, `vecSem`, `br`,
    `VecBridgeRel`, and `VecEraseCompat`. -/
structure VecPushInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  H_T      : HiTyRel T GF Eff pc
  H_vec    : HiTyRel T GF Eff pc
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec : hvalid.env.resolve? vecTy = some H_vec
  elemSz   : Size
  elemAl   : Align
  hlay_el  : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)
  hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl
  vecSem   : SemTyInterp T GF pc
  br       : VecSemBridge pc vecSem
  hZst     : elemSz.bytesNat = 0 → VecZstShareSpec H_T
  hH_vec   : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst
  vecAl    : Align
  hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl)
  hbr_vec  : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec
    hres_T hres_vec
    (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
    (by rw [hH_vec]; rfl)
  her_vec  : VecEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec

/-- Package `Vec<T, Global>::push` as a ready-to-register `ExternFunCharon` from any
    `vecPushCoreSpec` soundness obligation (`hCore`). -/
noncomputable def mkVecPushExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecPushInstResolved vecTy hnt hvec_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (x : rw.H_T.HiTy)
            (Ψ : Unit × List rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (vecPushCoreSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
                (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) MSpecs TermPost p_v xs x Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecPushInstResolved vecTy hnt hvec_car hvalid hadt)
    (hargs_fn :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ argLoc0 argLoc1, mfn.args = [argLoc0, argLoc1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (vecPush_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy hsig hinfo_eq
      hvec_nobor hnt hadt hvec_car rw.hres_T rw.hres_vec rw.elemSz rw.elemAl rw.hlay_ctx
      rw.vecSem rw.br rw.hZst rw.hH_vec rw.vecAl rw.hlay_vec rw.hbr_vec rw.her_vec binds mfn
      (hargs_fn hvalid fnName mfn hkey hfn) fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Package `Vec<T, Global>::push` as a ready-to-register `ExternFunCharon` directly from
    the three runtime branch obligations (`Path 1` ZST, `Path 2` fast write, `Path 3` grow)
    and overflow `ldiverging_fn_spec` (`vecPushSafeBound = false`). -/
noncomputable def mkVecPushExternFunCharon_threePath
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hBranches :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecPushInstResolved vecTy hnt hvec_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (x : rw.H_T.HiTy),
            (if vecPushSafeBound (vecRustLayout rw.elemSz rw.elemAl) xs.length then
              ∀ (γt : LLBCThreadId) (v_vec : LLBCVal) (ptr : MrPtr) (cap len : Int),
                (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
                    VecHeaderPure T rw.elemAl ptr cap len xs.length ∧ rw.elemSz.bytesNat = 0⌝ -∗
                  live_fn_spec pc.env TermPost mfn
                    (fun args => iprop(∃ val_mv : MrValue,
                      ⌜args = [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee)),
                          (val_mv, rw.H_T.semInterp.resolvedTy.ty)] ∧
                        p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_v xs v_vec ∗
                      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
                      rw.H_T.hiOwnVal γt x val_mv ∗
                      val_valid T pc.env val_mv rw.H_T.semInterp.resolvedTy.ty))
                    (fun rv => iprop(∃ v_vec' : LLBCVal,
                      ⌜rv = .Tuple []⌝ ∗
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
                      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
                (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
                    VecHeaderPure T rw.elemAl ptr cap len xs.length ∧
                    rw.elemSz.bytesNat ≠ 0 ∧ xs.length < cap.toNat⌝ -∗
                  live_fn_spec pc.env TermPost mfn
                    (fun args => iprop(∃ val_mv : MrValue,
                      ⌜args = [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee)),
                          (val_mv, rw.H_T.semInterp.resolvedTy.ty)] ∧
                        p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_v xs v_vec ∗
                      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
                      rw.H_T.hiOwnVal γt x val_mv ∗
                      val_valid T pc.env val_mv rw.H_T.semInterp.resolvedTy.ty))
                    (fun rv => iprop(∃ v_vec' : LLBCVal,
                      ⌜rv = .Tuple []⌝ ∗
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
                      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))) ∧
                (⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
                    VecHeaderPure T rw.elemAl ptr cap len xs.length ∧
                    rw.elemSz.bytesNat ≠ 0 ∧ cap.toNat = xs.length⌝ -∗
                  live_fn_spec pc.env TermPost mfn
                    (fun args => iprop(∃ val_mv : MrValue,
                      ⌜args = [(.Ptr p_v.ptr, .Ptr (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee)),
                          (val_mv, rw.H_T.semInterp.resolvedTy.ty)] ∧
                        p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_v xs v_vec ∗
                      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
                      rw.H_T.hiOwnVal γt x val_mv ∗
                      val_valid T pc.env val_mv rw.H_T.semInterp.resolvedTy.ty))
                    (fun rv => iprop(∃ v_vec' : LLBCVal,
                      ⌜rv = .Tuple []⌝ ∗
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
                      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3))))
            else
              ldiverging_fn_spec pc TermPost mfn (fun _ _ => iprop(TermPost .Abort))))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecPushInstResolved vecTy hnt hvec_car hvalid hadt)
    (hargs_fn :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ argLoc0 argLoc1, mfn.args = [argLoc0, argLoc1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkVecPushExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel
    l1Env info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
    (by
      iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %rw %hp %p_v %xs %x %Ψ
      ihave Hbr := hBranches $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw [] %p_v %xs %x
      · isplitr; · iexact Hsglob
        iexact Hspecs
      · ipureintro; exact hp
      iapply ((vecPushCore_threePath_branch_lfn_spec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
        (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) MSpecs TermPost mfn p_v xs x Ψ).trans
        BI.intuitionistically_elim)
      iexact Hbr)
    hResolved hargs_fn

end VecPushThreePathAndExtern

/-! ## Section 4: Silent Kernel Sanity Canaries (`0` Banned Tokens, Projection-Only `ValidHiInst`) -/

section VecPushSanityCanaries

-- Parametric `Vec<T, Global>::push` `aeneasPolyFnSpec` canary (projection-only on `ValidHiInst`)
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel T GF Eff pc}
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (elemSz : Size) (elemAl : Align)
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout elemSz elemAl)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (hbr_vec : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec
      hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      (by rw [hH_vec]; rfl))
    (her_vec : VecEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ argLoc0 argLoc1, func.args = [argLoc0, argLoc1]) :
    (∀ (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy) (Ψ : Unit × List H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (vecPushCoreSpec H_T elemSz elemAl vecSem br hZst
          (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee) MSpecs TermPost p_v xs x Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car)
          binds hadt) :=
  vecPush_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy hsig hinfo_eq
    hvec_nobor hnt hadt hvec_car hres_T hres_vec elemSz elemAl hlay_ctx vecSem br hZst
    hH_vec vecAl hlay_vec hbr_vec her_vec binds func hargs_fn

-- Concrete non-ZST `Vec<u64, Global>::push` canary on `X86_64`
private example {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hsz_u64 : Target.validSize X86_64 (UIntTy.toMiniIntType X86_64 .U64).size = true)
    (hal_u64 : (UIntTy.toMiniIntType X86_64 .U64).align? X86_64 = some ⟨3⟩)
    (hres_T : hvalid.env.resolve? (.typeVar 0) =
      some (uScalarHiTyRel pc .U64 ⟨3⟩ hsz_u64 hal_u64))
    (hres_vec : hvalid.env.resolve? vecTy =
      some (vecHiTyRel (uScalarHiTyRel pc .U64 ⟨3⟩ hsz_u64 hal_u64)
        (Size.fromBytesConst 8) ⟨3⟩ (fun hz => by cases hz)))
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ =
      vecRustLayout (Size.fromBytesConst 8) ⟨3⟩)
    (hbr_vec : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0)
      (uScalarHiTyRel pc .U64 ⟨3⟩ hsz_u64 hal_u64)
      (vecHiTyRel (uScalarHiTyRel pc .U64 ⟨3⟩ hsz_u64 hal_u64)
        (Size.fromBytesConst 8) ⟨3⟩ (fun hz => by cases hz))
      hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      rfl)
    (her_vec : VecEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy
      (vecHiTyRel (uScalarHiTyRel pc .U64 ⟨3⟩ hsz_u64 hal_u64)
        (Size.fromBytesConst 8) ⟨3⟩ (fun hz => by cases hz)))
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ argLoc0 argLoc1, func.args = [argLoc0, argLoc1]) :
    (∀ (p_v : MrPlace) (xs : List (_root_.Aeneas.Std.U64)) (x : _root_.Aeneas.Std.U64)
        (Ψ : Unit × List (_root_.Aeneas.Std.U64) → IProp GF),
      lfn_wp pc TermPost func
        (vecPushVecHiTyRelSpec (uScalarHiTyRel pc .U64 ⟨3⟩ hsz_u64 hal_u64)
          (Size.fromBytesConst 8) ⟨3⟩ (fun hz => by cases hz)
          (.Ref .Mutable (vecResolvedTy X86_64).pointee) MSpecs TermPost p_v xs x Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car)
          binds hadt) :=
  vecPush_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy hsig hinfo_eq
    hvec_nobor hnt hadt hvec_car hres_T hres_vec (Size.fromBytesConst 8) ⟨3⟩
    hlay_ctx (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) (fun hz => by cases hz)
    rfl (Target.ptrAlign X86_64) (vecResolvedTy_wf_x86_64 pc).layout_eq
    hbr_vec her_vec binds func hargs_fn

-- Concrete ZST `Vec<(), Global>::push` canary on `X86_64` (`elemSz = Size.ZERO`)
private example {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some (unitHiTyRel pc))
    (hres_vec : hvalid.env.resolve? vecTy =
      some (vecHiTyRel (unitHiTyRel pc) Size.ZERO Align.ONE (fun _ => unitHiTyRel_vecZstShareSpec pc)))
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = vecRustLayout Size.ZERO Align.ONE)
    (hbr_vec : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0)
      (unitHiTyRel pc)
      (vecHiTyRel (unitHiTyRel pc) Size.ZERO Align.ONE (fun _ => unitHiTyRel_vecZstShareSpec pc))
      hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      rfl)
    (her_vec : VecEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy
      (vecHiTyRel (unitHiTyRel pc) Size.ZERO Align.ONE (fun _ => unitHiTyRel_vecZstShareSpec pc)))
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ argLoc0 argLoc1, func.args = [argLoc0, argLoc1]) :
    (∀ (p_v : MrPlace) (xs : List Unit) (x : Unit) (Ψ : Unit × List Unit → IProp GF),
      lfn_wp pc TermPost func
        (vecPushVecHiTyRelSpec (unitHiTyRel pc) Size.ZERO Align.ONE
          (fun _ => unitHiTyRel_vecZstShareSpec pc)
          (.Ref .Mutable (vecResolvedTy X86_64).pointee) MSpecs TermPost p_v xs x Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecPushPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car)
          binds hadt) :=
  vecPush_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy hsig hinfo_eq
    hvec_nobor hnt hadt hvec_car hres_T hres_vec Size.ZERO Align.ONE hlay_ctx
    (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) (fun _ => unitHiTyRel_vecZstShareSpec pc)
    rfl (Target.ptrAlign X86_64) (vecResolvedTy_wf_x86_64 pc).layout_eq
    hbr_vec her_vec binds func hargs_fn

private noncomputable def vecPushCharonSanity {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (info : InferredSigSlots) (hinf : inferSigSlots? krate 64 fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) vecTy .Mut, .typeVar 0],
      output := .unit,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig) (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy (fun _ _ _ => none) 64 = List (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecPushInstResolved vecTy hnt hvec_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (x : rw.H_T.HiTy)
            (Ψ : Unit × List rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (vecPushCoreSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
                (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) MSpecs TermPost p_v xs x Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecPushInstResolved vecTy hnt hvec_car hvalid hadt)
    (hargs_fn :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ argLoc0 argLoc1, mfn.args = [argLoc0, argLoc1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkVecPushExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind (fun _ _ _ => none) 64 {}
    info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car hCore hResolved hargs_fn

end VecPushSanityCanaries

end Aeneas.Stdlib
