/-
  High-Level `aeneasPolyFnSpec` & `ExternFunCharon` Bridges for `Vec<T, Global>::pop`,
  `Index<usize>::index`, and `IndexMut<usize>::index_mut` (`Aeneas.Stdlib.VecPopIndexDropWP`, `M71`).

  Wave-4A module connecting `VecPopIndexDropWPCore` (`M71a1`) directly to `OwnStateSpecs` (`M47`):
  - **Section 0 (`VecPopIdxHelpers`)**: `ParamTuple` / `ReturnAndBackTuple`, `evalHiCarrier` for
      `Vec` / `usize` / `&` / `&mut`, `PlaceInboundsFor`, `VecPopIdxBridgeRel`, `VecPopIdxEraseCompat`,
      `VecOptBridgeRel`, `ownMutBindPlace_vec_typeVar_of_vecHiTyRel`, and `live_frame_args_pts` helpers.
  - **Section 1**: `Vec<T, Global>::pop(&'0 mut self) -> Option<T>` (`vecPopPolyITreeModel`,
      `vecPop_aeneasPolyFnSpec_of_core`, and `mkVecPopExternFunCharon`).
  - **Section 2**: `<Vec<T, Global> as Index<usize>>::index(&'0 self, usize) -> &'0 T` and
      `<Vec<T, Global> as IndexMut<usize>>::index_mut(&'0 mut self, usize) -> &'0 mut T`
      (`vecIndexShrPolyITreeModel`, `vecIndexMutPolyITreeModel`, `aeneasPolyFnSpec` bridges covering
      both in-bounds borrows and `R4-P1-3` ZST/OOB `TermPost .Abort`, and `ExternFunCharon` builders).
  - **Section 3**: Silent kernel sanity canaries (`0` banned tokens, strictly projection-only on
      `ValidHiInst`).

  Companion module `Proofs.Aeneas.Stdlib.VecDropWP` (`M71b`) provides `<Vec<T, Global> as Destruct>::drop_glue`
  and recursive `Node` `drop_glue` `dropGlueFnSpec` / `CrateDropGlueEntry` bridges.
-/
import Proofs.Aeneas.Stdlib.VecPopIndexDropWPCore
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
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 0: Local `ParamTuple` / `ReturnAndBackTuple` / `PlaceInboundsFor` & Bridge Helpers -/

section VecPopIdxHelpers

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
      subst htr; have ih := symTraitRef_eraseSlotRegions_idem b
      simpa [SymTraitRef.eraseSlotRegions] using ih
    | itemClause b aid cid =>
      subst htr; have ih := symTraitRef_eraseSlotRegions_idem b
      simpa [SymTraitRef.eraseSlotRegions] using ih
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.eraseSlotRegions]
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
      subst htr; simp only [SymTraitRef.eraseSlotRegions]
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
      subst hτ; have ih := symTy_eraseSlotTy_idem inner; simpa [SymTy.eraseSlotTy] using ih
    | box inner =>
      subst hτ; have ih := symTy_eraseSlotTy_idem inner; simpa [SymTy.eraseSlotTy] using ih
    | ref _ inner _ =>
      subst hτ; have ih := symTy_eraseSlotTy_idem inner; simpa [SymTy.eraseSlotTy] using ih
    | array elem len =>
      subst hτ; have ih := symTy_eraseSlotTy_idem elem; simpa [SymTy.eraseSlotTy] using ih
    | slice elem =>
      subst hτ; have ih := symTy_eraseSlotTy_idem elem; simpa [SymTy.eraseSlotTy] using ih
    | pattern base pat =>
      subst hτ; have ih := symTy_eraseSlotTy_idem base; simpa [SymTy.eraseSlotTy] using ih
    | fnDef fp rs =>
      subst hτ; simp [SymTy.eraseSlotTy, Function.comp]
    | traitType tr aid =>
      subst hτ; have ih := symTraitRef_eraseSlotRegions_idem tr; simpa [SymTy.eraseSlotTy] using ih
    | tuple elems =>
      subst hτ; simp only [SymTy.eraseSlotTy]; refine congrArg SymTy.tuple ?_
      refine list_attach_map_idem elems SymTy.eraseSlotTy (fun e he => ?_)
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact symTy_eraseSlotTy_idem e
    | fnPtr inputs output =>
      subst hτ; simp only [SymTy.eraseSlotTy]; congr 1
      · refine list_attach_map_idem inputs SymTy.eraseSlotTy (fun e he => ?_)
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact symTy_eraseSlotTy_idem e
      · exact symTy_eraseSlotTy_idem output
    | adt id rs ts cs trs =>
      subst hτ; simp only [SymTy.eraseSlotTy]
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
      rw [List.filterMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      exact symTy_giveBackSlotTy?_none_of_hasBorrows_false R e (h ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, hem, combineTupleBackTys]
  | .adt id rs ts cs trs, h => by
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (ts.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ⟨e, he⟩ _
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

private theorem symTy_collectNestedOuterRegions_nil_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.collectNestedOuterRegions ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.collectNestedOuterRegions]
  | .ref _ _ .Mut, h => by simp [SymTy.hasBorrows] at h
  | .ref _ inner .Shared, h | .box inner, h | .pattern inner _, h => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact symTy_collectNestedOuterRegions_nil_of_hasBorrows_false ρ inner
      (by simp [SymTy.hasBorrows] at h; try exact h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    rw [SymTy.collectNestedOuterRegions.eq_def]
    have hem : (elems.attach.flatMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.collectNestedOuterRegions ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact symTy_collectNestedOuterRegions_nil_of_hasBorrows_false ρ e (h ⟨e, he⟩)
    simp [hem]
termination_by τ => sizeOf τ

section CarrierAndWPHelpers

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
private theorem evalHiCarrier_usize_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.scalar (.Integer (.Unsigned .Usize))) adtMap = Usize := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem itree_cast_eq_pure {E : _root_.ITree.Effect.{0}} {α β : Type}
    (h : α = β) (a : α) :
    cast (congrArg (_root_.ITree.ITree E) h) (Pure.pure a) = Pure.pure (cast h a) := by
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem itree_cast_eq_term {α β : Type} (h_ty : α = β)
    (h : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (t : TerminationInfo) :
    cast h (MiniRust.Iris.TermE.term t) = MiniRust.Iris.TermE.term t := by
  subst h_ty; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem prod_cast_components {A A' B B' : Type} (hA : A = A') (hB : B = B') (p : A × B) :
    (cast (congr (congrArg Prod hA) hB) p).1 = cast hA p.1 ∧
    (cast (congr (congrArg Prod hA) hB) p).2 = cast hB p.2 := by
  subst hA hB; exact ⟨rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem heq_ite_pair_snd {c : Bool} {A B C : Type} (hc : c = true) (a : A) (b : B) :
    HEq (cast (by rw [hc]; rfl : (if c = true then (A × B) else C) = (A × B))
      (cast (by rw [hc]; rfl : (A × B) = (if c = true then (A × B) else C)) (a, b))).2 b := by
  subst hc; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem heq_unit_app {A B B' : Type} (hA : A = Unit) (hB : B = B')
    {f : A → B} {f' : Unit → B'} (hf : HEq f f') (a : A) :
    HEq (f a) (f' ()) := by
  subst hA hB; cases hf; cases a; rfl

/-- Extract `PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v ⊢
    live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)`. -/
theorem placeInboundsFor_vecHiTyRelWithSem_wp
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (p_v : MrPlace) :
    PlaceInboundsFor (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) p_v ⊢@{IProp GF}
      live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) := by
  have hlay : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).semInterp.resolvedTy.ty.layout? T =
      some (.Sized ((Target.ptrSize T).mulNat 3) vecAl) := hlay_vec
  exact PlaceInboundsFor_sized_live hlay

/-- `PlaceInboundsFor H p = iprop(⌜SizedPlaceAddrBounds T p sz al⌝ ∗ live_place_inbounds T p sz)`
    for any sized `HiTyRel`. -/
theorem placeInboundsFor_elem_sized
    {H : HiTyRel T GF Eff pc} {sz : Size} {al : Align}
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)) (p : MrPlace) :
    PlaceInboundsFor H p = iprop(⌜SizedPlaceAddrBounds T p sz al⌝ ∗ live_place_inbounds T p sz) :=
  PlaceInboundsFor_sized hlay

private theorem elemPlace_sizedBounds_of_header
    (H_T : HiTyRel T GF Eff pc) {elemSz : Size} {elemAl : Align}
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    {ptr : MrPtr} (hal : elemAl.isAligned ptr.thin_pointer.addr = true) (idx : Nat)
    (hpos : 0 < (elemPlace ptr elemSz idx).ptr.thin_pointer.addr)
    (hinb : SpecInt.inBounds ((elemPlace ptr elemSz idx).ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true) :
    SizedPlaceAddrBounds T (elemPlace ptr elemSz idx) elemSz elemAl := by
  refine ⟨hpos, ?_, hinb⟩
  have hmod : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty
      elemSz elemAl H_T.semInterp.tyWf.ty_wf hlay
  exact Align.isAligned_add_of_dvd hal (Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hmod))

/-- `HiCarrierBridge` element-wise compatibility for `Vec<T, ...>`: relates `xs_l1 : List (ctx.carrier elemTy)`
    with `xs_hi : List H_T.HiTy` via `List.Forall₂ (bridge.rel elemTy H_T hres_T)`. -/
def VecPopIdxBridgeRel {krate : Crate} {fd : FunDecl}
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

/-- `eraseSlotTy`-invariance of `HiCarrierBridge` / `env.resolve?` at `vecTy`. -/
def VecPopIdxEraseCompat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (vecTy : SymTy) (H_vec : HiTyRel T GF Eff pc) : Prop :=
  ∀ (τ' : SymTy) (her : τ'.eraseSlotTy = vecTy.eraseSlotTy),
    τ'.hasBorrows = false →
    ∃ (H' : HiTyRel T GF Eff pc) (hres' : env.resolve? τ' = some H') (hH : H' = H_vec),
      ∀ (a : ctx.carrier vecTy) (b : H_vec.HiTy),
        (∃ hres_v, bridge.rel vecTy H_vec hres_v a b) →
        bridge.rel τ' H' hres' (cast (ctx.carrier_eq_of_eraseSlotTy_eq her.symm) a) (hH ▸ b)

/-- `HiCarrierBridge` compatibility for `Option<T>` paired with `VecPopOptionSpec H_T H_opt`. -/
def VecOptBridgeRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (optTy elemTy : SymTy) (H_T H_opt : HiTyRel T GF Eff pc)
    (optSpec : VecPopOptionSpec H_T H_opt)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_opt : env.resolve? optTy = some H_opt)
    (hcar_opt : ctx.carrier optTy = Option (ctx.carrier elemTy)) : Prop :=
  ∀ (a_l1 : Option (ctx.carrier elemTy)) (res : Option H_T.HiTy),
    (match a_l1, res with
     | none, none => True
     | some a, some b => bridge.rel elemTy H_T hres_T a b
     | _, _ => False) →
    bridge.rel optTy H_opt hres_opt (cast hcar_opt.symm a_l1) (optSpec.toOpt res)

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

omit [LLBCBaseGS GF] in
private theorem live_frame_args_pts_congr {env : GlobalEnv (BasicMem T)} {fr : StackFrame (BasicMem T)}
    {locs₁ locs₂ : List LocalName} {ptrs₁ ptrs₂ : List (ThinPointer (BasicProvenance Unit))}
    {args₁ args₂ : SpecList (MrValue × _root_.MiniRust.Ty)}
    (hl : locs₁ = locs₂) (hp : ptrs₁ = ptrs₂) (ha : args₁ = args₂) :
    live_frame_args_pts T env fr locs₁ ptrs₁ args₁ ⊢@{IProp GF}
      live_frame_args_pts T env fr locs₂ ptrs₂ args₂ := by
  subst hl hp ha; exact BI.entails_refl

private theorem ownCallValCore_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut τ a_l1 mv ty_mr cur =
      OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr := by
  rw [ownCallValCore.eq_def]; simp [hnb]

private theorem ownCallValCore_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (ρ : RegionVar) (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut (.ref ρ inner .Shared) a_l1 mv ty_mr cur =
      let (ob, _) := popCallShrBind cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ hH : b.H_in = H_in,
            ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
            (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  have h_sh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]; simp [h_sh, hnb]; cases popCallShrBind cur ρ; rfl

private theorem ownCallValCore_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (underMut : Bool) (ρ : RegionVar) (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut (.ref ρ inner .Mut) a_l1 mv ty_mr cur =
      let (ob, _) := popCallMutBind underMut cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
            ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧ b.H_in = H_in ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
            (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place) := by
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [ownCallValCore.eq_def]; simp [h_mut, hne_er, hnb]; cases popCallMutBind underMut cur ρ; rfl

private theorem ownCallValCore_ref_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : ShrPlaceBind T GF Eff pc) (hnb : inner.hasBorrows = false)
    (hpop : popCallShrBind cur ρ = (some b, cur₁)) {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ hH : b.H_in = H_in, ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
        b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧ b.innerTy.hasBorrows = false ∧
        bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  rw [ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]
  dsimp only; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact BI.entails_refl

private theorem ownCallValCore_ref_shr_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false)
    (hpop : popCallShrBind cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF} ⌜False⌝ := by
  rw [ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]

private theorem ownCallValCore_ref_mut_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : MutPlaceBind T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (some b, cur₁)) {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧ b.H_in = H_in ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place) := by
  rw [ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]
  dsimp only; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact BI.entails_refl

private theorem ownCallValCore_ref_mut_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF} ⌜False⌝ := by
  rw [ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]

private theorem popCallValBindsVal_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    {underMut : Bool} {ρ : RegionVar} {inner : SymTy} (hnb : inner.hasBorrows = false)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (cur : CallBindCursor T GF Eff pc) :
    popCallValBindsVal ctx opaqueSpec γt underMut (.ref ρ inner .Shared) a_l1 cur =
      let (ob, cur₁) := popCallShrBind cur ρ; (ob.isSome, cur₁) := by
  have h_sh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBindsVal.eq_def]; simp [h_sh, hnb]

private theorem popCallValBindsVal_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    {underMut : Bool} {ρ : RegionVar} {inner : SymTy} (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (cur : CallBindCursor T GF Eff pc) :
    popCallValBindsVal ctx opaqueSpec γt underMut (.ref ρ inner .Mut) a_l1 cur =
      let (ob, cur₁) := popCallMutBind underMut cur ρ
      match ob with | none => (false, cur₁) | some _ => (true, cur₁) := by
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [popCallValBindsVal.eq_def]; simp [h_mut, hne_er, hnb]; cases popCallMutBind underMut cur ρ; rfl

omit [LLBCBaseGS GF] in
private theorem extract_vec_ptr_meta_nz_of_frame_args1
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (argLoc : LocalName)
    (arg_ptr : ThinPointer (BasicProvenance Unit)) (p_v : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_v.ptr, .Ptr (.Ref rk pi))] ⊢@{IProp GF}
      ⌜p_v.ptr.metadata = none ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_v.ptr, .Ptr (.Ref rk pi))] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩
  iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p_v.ptr)
      (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_meta_nz :
      val_valid T pc.env (.Ptr p_v.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF}
        ⌜p_v.ptr.metadata = none ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
    dsimp only; rw [hmk]
    rcases hme : p_v.ptr.metadata with _ | _
    · dsimp only
      iintro ⟨_, _, %sz', %al', %⟨_, _, _, hnz, _, _⟩⟩
      ipureintro; exact ⟨rfl, hnz⟩
    · dsimp only
      iintro ⟨_, %hnone, _⟩
      exact False.elim hnone
  icases h_meta_nz $$ Hv with %hm
  isplitr; · ipureintro; exact hm
  · isplitl [Htok Hpts']
    · iunfold live_frame_arg_pts; iexists id, sz, al, cty
      isplitr; · ipureintro; exact hp
      iframe Htok Hpts'
    · iexact Hnil

omit [LLBCBaseGS GF] in
private theorem extract_vec_ptr_meta_nz_of_frame_args2_fst
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 a1 : LocalName)
    (ap0 ap1 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace)
    (v1 : MrValue × _root_.MiniRust.Ty) :
    live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1]
        [(.Ptr p0.ptr, .Ptr (.Ref rk pi)), v1] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1]
        [(.Ptr p0.ptr, .Ptr (.Ref rk pi)), v1] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg0, Hrest⟩
  iunfold live_frame_arg_pts at Harg0
  icases Harg0 with ⟨%id0, %sz0, %al0, %cty0, %hp0, Htok0, Hpts0⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr)
      (.Ptr (.Ref rk pi)) $$ Hpts0 with ⟨Hpts0', #Hv0⟩
  have h_meta_nz :
      val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF}
        ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
    dsimp only; rw [hmk]
    rcases hme : p0.ptr.metadata with _ | _
    · dsimp only
      iintro ⟨_, _, %sz', %al', %⟨_, _, _, hnz, _, _⟩⟩
      ipureintro; exact ⟨rfl, hnz⟩
    · dsimp only
      iintro ⟨_, %hnone, _⟩
      exact False.elim hnone
  icases h_meta_nz $$ Hv0 with %hm
  isplitr; · ipureintro; exact hm
  · isplitl [Htok0 Hpts0']
    · iunfold live_frame_arg_pts; iexists id0, sz0, al0, cty0
      isplitr; · ipureintro; exact hp0
      iframe Htok0 Hpts0'
    · iexact Hrest

private theorem ownMutBindPlace_vec_typeVar_of_vecHiTyRel
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (vecTy : SymTy)
    (H_T H_vec : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (_hsized_vec : vecSem.resolvedTy.pointee.layout.isSized = true)
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : env.resolve? vecTy = some H_vec)
    (hcar_vec : ctx.carrier vecTy = List (ctx.carrier (.typeVar 0)))
    (hHi_vec : H_vec.HiTy = List H_T.HiTy)
    (hbr_vec : VecPopIdxBridgeRel env ctx bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec hcar_vec hHi_vec)
    (her_vec : VecPopIdxEraseCompat env ctx bridge vecTy H_vec)
    (b : MutPlaceBind T GF Eff pc)
    (her_b : b.innerTy.eraseSlotTy = vecTy.eraseSlotTy)
    (hb_nb : b.innerTy.hasBorrows = false)
    (hH_b : b.H_in = H_vec)
    (hal_b : b.place.aligned = true)
    (v_vec' : LLBCVal)
    (xs_l1' : List (ctx.carrier (.typeVar 0)))
    (xs_hi' : List H_T.HiTy)
    (hrel' : List.Forall₂ (bridge.rel (.typeVar 0) H_T hres_T) xs_l1' xs_hi')
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (b.loan ↦addr b.place) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi' v_vec' ∗
      PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b vecTy.eraseSlotTy
        (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec).symm xs_l1')
        shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty_mr⟩
  dsimp only at her_b hb_nb hH_b hal_b ⊢; subst b_H
  obtain ⟨H_in, hres_b_eq, hH_eq, hrel_compat⟩ := her_vec b_inner her_b hb_nb
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_in' hres_b'
    have hHe : H_in' = H_in := by rw [hres_b_eq] at hres_b'; cases hres_b'; rfl
    subst H_in'
    have he : vecTy.eraseSlotTy.eraseSlotTy = b_inner.eraseSlotTy :=
      (symTy_eraseSlotTy_idem vecTy).trans her_b.symm
    simp only [he, ↓reduceDIte]
    iintro ⟨Haddr, Hhi, #Hinb⟩
    let b_hi : H_vec.HiTy := cast hHi_vec.symm xs_hi'
    let a_vec : ctx.carrier vecTy := cast hcar_vec.symm xs_l1'
    have hrel_v : bridge.rel vecTy H_vec hres_vec a_vec b_hi :=
      (hbr_vec a_vec b_hi).mpr (by simpa [a_vec, b_hi] using hrel')
    have hrel_b : bridge.rel b_inner H_in hres_b'
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq he)
          (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec).symm xs_l1'))
        (hH_eq ▸ b_hi) := by
      have hcast_eq :
          (cast (ctx.carrier_eq_of_eraseSlotTy_eq he)
            (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec).symm xs_l1')) =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq her_b.symm) a_vec := by
        apply eq_of_heq
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
      rw [hcast_eq]
      have hrc := hrel_compat a_vec b_hi ⟨hres_vec, hrel_v⟩
      simpa using hrc
    iexists v_vec', (hH_eq ▸ b_hi)
    isplitr; · ipureintro; exact ⟨hal_b, hrel_b⟩
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hhi]
    · have Hhi_eq : H_in.ownHiPlace γt b_pl (hH_eq ▸ b_hi) v_vec' =
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b_pl xs_hi' v_vec' := by
        subst hH_eq hH_vec; rfl
      rw [Hhi_eq]; iexact Hhi
    · subst hH_eq; iexact Hinb
  · rename_i hnone; rw [hres_b_eq] at hnone; cases hnone

private theorem ownMutBindPlace_restore_typeVar {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (vid : TypeVarId)
    {H_T : HiTyRel T GF Eff pc} {sz : Size} {al : Align}
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hres_T : env.resolve? (.typeVar vid) = some H_T)
    (hb_H : b.H_in = H_T)
    (hb_er : b.innerTy.eraseSlotTy = (SymTy.typeVar vid).eraseSlotTy)
    (hb_nb : b.innerTy.hasBorrows = false)
    (a_slot : ctx.carrier (.typeVar vid)) (a_hi : H_T.HiTy) (v_in : LLBCVal)
    (hal : b.place.aligned = true)
    (hrel : bridge.rel (.typeVar vid) H_T hres_T a_slot a_hi) :
    (b.loan ↦addr b.place) ∗ H_T.ownHiPlace γt b.place a_hi v_in ∗
      PlaceInboundsFor H_T b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.typeVar vid) a_slot := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty_mr⟩
  dsimp only at hb_H hb_er hb_nb hal ⊢; subst b_H
  have hb_eq : b_inner = .typeVar vid := by
    cases b_inner with
    | typeVar v => simp [SymTy.eraseSlotTy] at hb_er; subst hb_er; rfl
    | ref _ _ _ => simp [SymTy.hasBorrows] at hb_nb
    | _ => simp [SymTy.eraseSlotTy] at hb_er
  subst hb_eq
  iintro ⟨Haddr, Hown, #Hinb⟩
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = H_T := by rw [hres_T] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : (SymTy.typeVar vid).eraseSlotTy = (SymTy.typeVar vid).eraseSlotTy := rfl
    rw [dite_eq_left he]
    iexists v_in, a_hi
    isplitr; · ipureintro; exact ⟨hal, by simpa using hrel⟩
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iexact Hinb
  · rename_i hnone; rw [hres_T] at hnone; cases hnone

private theorem vecIdx_unpack_usize_arg {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (a_us : ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))
    (mv₁ : MrValue) (ty₁ : _root_.MiniRust.Ty) :
    OwnBorrowFreeArg env ctx bridge γt (.scalar (.Integer (.Unsigned .Usize))) a_us mv₁ ty₁ ⊢@{IProp GF}
      ∃ idx_u : Usize,
        ⌜ty₁ = .Int (IntType.usizeTy T) ∧ mv₁ = .Int idx_u.val ∧
          (cast (ctx.carrier_uint .Usize) a_us).val = idx_u.val⌝ := by
  have h_usize_ty : UIntTy.toMiniIntType T .Usize = IntType.usizeTy T := by
    unfold UIntTy.toMiniIntType MiniRust.LLBC.IntegerTy.toMini MiniRust.LLBC.IntegerTy.byteSize
      IntType.usizeTy
    cases Target.ptrSize T; rfl
  unfold OwnBorrowFreeArg
  split
  · iintro %hf; exact False.elim hf
  · rename_i H_us hres_us
    have h_us_eq := hres_us
    dsimp only [HiTypeEnv.resolve?] at h_us_eq
    rw [resolveSymHiTyRel?_uint] at h_us_eq
    unfold resolveUScalarHiTyRel? at h_us_eq; dsimp only at h_us_eq
    split at h_us_eq <;> try cases h_us_eq
    rename_i hsz_u
    split at h_us_eq <;> try cases h_us_eq
    rename_i al_u hal_u
    iintro ⟨%idx_hi_raw, %⟨hty₁, hrel_idx⟩, Hmv_idx⟩
    icases (uScalarHiTyRel_hiOwnVal_iff pc .Usize al_u hsz_u hal_u γt idx_hi_raw mv₁).mp $$
      Hmv_idx with %hmv1
    have hty_eq : ty₁ = .Int (IntType.usizeTy T) := by
      rw [hty₁]; dsimp only [uScalarHiTyRel_resolvedTy, intResolvedTy]; rw [h_usize_ty]
    have hidx_val_eq : (cast (ctx.carrier_uint .Usize) a_us).val = idx_hi_raw.val :=
      (bridge.rel_uint .Usize al_u hsz_u hal_u hres_us a_us idx_hi_raw).mp hrel_idx
    have hbits_u : (Target.ptrSize T).bytesNat * 8 = 64 := bridge.hptr64
    let idx_u : Usize := cast (congrArg (fun k => UScalar k .Usize) hbits_u) idx_hi_raw
    have hidx_u_val : idx_u.val = idx_hi_raw.val := by
      dsimp only [idx_u]
      have : ∀ {m n : Nat} (h : m = n) (x : UScalar m .Usize),
          (cast (congrArg (fun k => UScalar k .Usize) h) x).val = x.val := by
        rintro m n rfl x; rfl
      exact this hbits_u idx_hi_raw
    iexists idx_u
    ipureintro; exact ⟨hty_eq, by rw [hmv1, hidx_u_val], by rw [hidx_val_eq, hidx_u_val]⟩

private theorem ownCallRetAndBacks_true_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : CallBindCursor T GF Eff pc)
    (wirePreds : DagWirePreds T GF Eff pc ctx) (γt : LLBCThreadId)
    (hmut : info.sig.hasNonStaticMutSignature = true)
    (res : if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv =
      let pair : ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
        cast (by rw [hmut]; rfl) res
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt pair.1 rv ∗
        BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt pair.2 ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split; · rfl
  · rename_i hf; rw [hmut] at hf; contradiction

private theorem ownCallRetAndBacks_false_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : CallBindCursor T GF Eff pc)
    (wirePreds : DagWirePreds T GF Eff pc ctx) (γt : LLBCThreadId)
    (hnomut : info.sig.hasNonStaticMutSignature = false)
    (res : if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv =
      let a_ret : ctx.carrier info.sig.output := cast (by rw [hnomut]; rfl) res
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · rename_i hf; rw [hnomut] at hf; contradiction
  · rfl

private theorem ownCallRet_borrowFree_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (τ_out : SymTy) (h_out : info.sig.output = τ_out) (hnb : τ_out.hasBorrows = false)
    {H_out : HiTyRel T GF Eff pc} (hres_out : env.resolve? τ_out = some H_out) (a_hi : H_out.HiTy)
    (hrel : bridge.rel τ_out H_out hres_out (cast (by rw [h_out]) a_ret) a_hi) :
    H_out.hiOwnVal γt a_hi rv ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec ({} : CallBindCursor T GF Eff pc) γt a_ret rv := by
  unfold OwnCallRet
  iintro Hown; iexists H_out.semInterp.resolvedTy.ty
  have hpop : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret ({} : CallBindCursor T GF Eff pc) =
      (true, {}) := by
    have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ ({} : CallBindCursor T GF Eff pc) =
        popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ ({} : CallBindCursor T GF Eff pc) := by
      rintro _ _ rfl _ _ he; cases he; rfl
    rw [h1 _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm]
    rw [popCallValBindsVal.eq_def]; simp [hnb]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            H_out.semInterp.resolvedTy.ty ({} : CallBindCursor T GF Eff pc) =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            H_out.semInterp.resolvedTy.ty ({} : CallBindCursor T GF Eff pc) := by
    rintro _ _ rfl _ _ he; cases he; rfl
  rw [hpop, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore.eq_def]; simp [hnb]
  isplitr; · ipureintro; trivial
  unfold OwnBorrowFreeArg; split
  · rename_i hnone; rw [hres_out] at hnone; cases hnone
  · rename_i H' h'; have hH_eq : H' = H_out := by rw [hres_out] at h'; cases h'; rfl
    subst hH_eq; iexists a_hi; isplitr; · ipureintro; exact ⟨rfl, hrel⟩
    iexact Hown

private theorem ownCallRet_ref_mut_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue) (b_ret : MutPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (h_out : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut)
    (h_b_in : b_ret.innerTy = .typeVar 0) (h_b_H : b_ret.H_in = H_T) (v_in : LLBCVal) (a_hi : H_T.HiTy)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel (.typeVar 0) H_T hres_T
        (cast (ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) (cast (by rw [h_out]) a_ret)) a_hi) :
    (b_ret.loan ↦addr b_ret.place) ∗ H_T.ownHiPlace γt b_ret.place a_hi v_in ∗ PlaceInboundsFor H_T b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { mutBinds := fun r => if r == .free 0 then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet; iintro ⟨#Haddr, Hown, #Hinb⟩
  iexists (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hpop_ret : popCallMutBind false retCur (.free 0) = (some b_ret, { mutBinds := fun _ => [] }) := by
    unfold popCallMutBind retCur; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r; split <;> simp_all
  have h_pop_eq : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
      (true, ({ mutBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ retCur =
        popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ retCur := by
      rintro _ _ rfl _ _ he; cases he; rfl
    rw [h1 _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt hne0 hb_tv, hpop_ret]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    rintro _ _ rfl _ _ he; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false (.free 0)
        (.typeVar 0) _ rv _ retCur hne0 hb_tv, hpop_ret]
  dsimp only; split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'; have hH_eq : H' = H_T := by rw [hres_T] at h'; cases h'; rfl
    subst hH_eq; isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists v_in, a_hi; isplitr
    · ipureintro; refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], by rw [h_b_in]; exact hb_tv, h_b_H, ?_⟩; simpa using hp.2.2
    · isplitr; · iexact Haddr
      isplitl [Hown]; · iexact Hown
      iexact Hinb

private theorem ownCallRet_ref_shr_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue) (b_ret : ShrPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (h_out : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared)
    (h_b_in : b_ret.innerTy = .typeVar 0) (h_b_H : b_ret.H_in = H_T)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel (.typeVar 0) H_T hres_T
        (cast (ctx.carrier_ref (.free 0) (.typeVar 0) .Shared) (cast (by rw [h_out]) a_ret))
        (h_b_H ▸ b_ret.a_hi)) :
    (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u ∗
      PlaceInboundsFor b_ret.H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { shrBinds := fun r => if r == .free 0 then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet; iintro ⟨#Haddr, Hshr, #Hinb⟩
  iexists (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_ret : popCallShrBind retCur (.free 0) = (some b_ret, { shrBinds := fun _ => [] }) := by
    unfold popCallShrBind retCur; simp only [beq_self_eq_true, ↓reduceIte]
    congr 2; funext r; split <;> simp_all
  have h_pop_eq : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
      (true, ({ shrBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ retCur =
        popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ retCur := by
      rintro _ _ rfl _ _ he; cases he; rfl
    rw [h1 _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt hb_tv, hpop_ret]; rfl
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    rintro _ _ rfl _ _ he; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false (.free 0)
        (.typeVar 0) _ rv _ retCur hb_tv, hpop_ret]
  dsimp only; split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'; have hH_eq : H' = H_T := by rw [hres_T] at h'; cases h'; rfl
    subst hH_eq; isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists h_b_H; isplitr; · ipureintro; exact ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], by rw [h_b_in]; exact hb_tv, hp.2.2⟩
    · isplitr; · iexact Haddr
      isplitl [Hshr]; · iexact Hshr
      iexact Hinb

private theorem backTupleSpec_singleton_free0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hdag : info.outlivesDagOrder = [.free 0])
    (hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) ctx.adtMap)
    (hcl : backs = cast (by
        dsimp only [BackClosureTuple]; rw [hdag]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl) :
    MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt (.free 0) cl ⊢@{IProp GF}
      BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt backs := by
  unfold BackTupleSpec; subst hcl
  have h_aux :
      ∀ (regs : List RegionVar) (h_r : regs = [.free 0])
        (h_eq : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) ctx.adtMap =
          rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
        BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs (cast h_eq cl) =
          MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt (.free 0) cl := by
    rintro _ rfl h_eq
    conv => lhs; rw [BackTupleSpecAux.eq_def]
    dsimp only; split
    · rename_i h_true; rw [hno_ni] at h_true; contradiction
    · congr 1; exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  rw [h_aux info.outlivesDagOrder hdag]

private theorem shrHiPlace_congr {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    H₁.shrHiPlace γt q p a w u ⊢@{IProp GF} H₂.shrHiPlace γt q p (h ▸ a) (h ▸ w) u := by
  subst h; exact BI.entails_refl

private theorem ownCallValListCore_oneArg_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (τ₀ : SymTy) (a₀ : ctx.carrier τ₀) (args : List (MrValue × _root_.MiniRust.Ty))
    (cur : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false [τ₀] [⟨τ₀, a₀⟩] args cur ⊢@{IProp GF}
      ∃ (mv₀ : MrValue) (ty₀ : _root_.MiniRust.Ty), ⌜args = [(mv₀, ty₀)]⌝ ∗
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₀ a₀ mv₀ ty₀ cur := by
  cases args with
  | nil => rw [ownCallValListCore.eq_def]; iintro %hf; exact False.elim hf
  | cons p₀ rest₀ =>
    cases rest₀ with
    | cons _ _ =>
      rw [ownCallValListCore.eq_def]; dsimp only; split
      · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
      · iintro %hf; exact False.elim hf
    | nil =>
      rcases p₀ with ⟨mv₀, ty₀⟩
      rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
      rw [ownCallValListCore.eq_def]; dsimp only
      iintro ⟨H0, _⟩; iexists mv₀, ty₀; isplitr; · ipureintro; rfl
      iexact H0

private theorem ownCallValListCore_twoArgs_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (τ₀ τ₁ : SymTy) (a₀ : ctx.carrier τ₀) (a₁ : ctx.carrier τ₁) (hb₁ : τ₁.hasBorrows = false)
    (args : List (MrValue × _root_.MiniRust.Ty)) (cur : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false
        [τ₀, τ₁] [⟨τ₀, a₀⟩, ⟨τ₁, a₁⟩] args cur ⊢@{IProp GF}
      ∃ (mv₀ : MrValue) (ty₀ : _root_.MiniRust.Ty) (mv₁ : MrValue) (ty₁ : _root_.MiniRust.Ty),
        ⌜args = [(mv₀, ty₀), (mv₁, ty₁)]⌝ ∗
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₀ a₀ mv₀ ty₀ cur ∗
        OwnBorrowFreeArg env ctx bridge γt τ₁ a₁ mv₁ ty₁ := by
  cases args with
  | nil => rw [ownCallValListCore.eq_def]; iintro %hf; exact False.elim hf
  | cons p₀ rest₀ =>
    cases rest₀ with
    | nil =>
      rw [ownCallValListCore.eq_def]; dsimp only; split
      · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
      · iintro %hf; exact False.elim hf
    | cons p₁ rest₁ =>
      cases rest₁ with
      | cons _ _ =>
        rw [ownCallValListCore.eq_def]; dsimp only; split
        · iintro ⟨_, Ht⟩; irevert Ht; rw [ownCallValListCore.eq_def]; dsimp only; split
          · rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
          · iintro %hf; exact False.elim hf
        · iintro %hf; exact False.elim hf
      | nil =>
        rcases p₀ with ⟨mv₀, ty₀⟩; rcases p₁ with ⟨mv₁, ty₁⟩
        rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
        rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
        rw [ownCallValListCore.eq_def]; dsimp only
        rw [ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false τ₁ a₁ mv₁ ty₁ _ hb₁]
        iintro ⟨H0, H1, _⟩; iexists mv₀, ty₀, mv₁, ty₁; isplitr; · ipureintro; rfl
        isplitl [H0]; · iexact H0
        iexact H1

private theorem popCallMutBind_singleton_inv {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    {b : MutPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hpop : popCallMutBind false binds.toCursor (.free 0) = (some b, cur₁))
    (hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = []) :
    binds.mutBinds (.free 0) = [b] ∧ binds.nestedMutBinds (.free 0) = [] ∧ binds.shrBinds (.free 0) = [] := by
  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hlist : binds.mutBinds (.free 0) with
  | nil => rw [hlist] at hpop; cases hpop
  | cons b' tl =>
    rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁; cases hb'
    have h1 : tl = [] := by have := (hrem (.free 0)).1; rw [← hcur₁] at this; simpa using this
    subst h1
    exact ⟨rfl, by have := (hrem (.free 0)).2.1; rw [← hcur₁] at this; exact this,
      by have := (hrem (.free 0)).2.2; rw [← hcur₁] at this; exact this⟩

private theorem popCallShrBind_singleton_inv {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    {b : ShrPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hpop : popCallShrBind binds.toCursor (.free 0) = (some b, cur₁))
    (hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = []) :
    binds.shrBinds (.free 0) = [b] := by
  unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hlist : binds.shrBinds (.free 0) with
  | nil => rw [hlist] at hpop; cases hpop
  | cons b' tl =>
    rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁; cases hb'
    have h1 : tl = [] := by have := (hrem (.free 0)).2.2; rw [← hcur₁] at this; simpa using this
    subst h1; rfl

end CarrierAndWPHelpers

end VecPopIdxHelpers

/-! ## Section 1: `Vec<T, Global>::pop` (`vecPopSpec` → `aeneasPolyFnSpec` & `ExternFunCharon`) -/

section VecPopSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def vecPopSig (vecTy optTy : SymTy) : SymFunSig :=
  { regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut], output := optTy, outlives := [] }

private theorem vecPopSig_activeRegions (vecTy optTy : SymTy) :
    (vecPopSig vecTy optTy).activeRegions = [.free 0] := by
  dsimp only [SymFunSig.activeRegions, vecPopSig]; decide

private theorem vecPopSig_hasNonStaticMut (vecTy optTy : SymTy) :
    (vecPopSig vecTy optTy).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature; rw [vecPopSig_activeRegions]
  simp only [List.isEmpty_cons, Bool.not_false, List.any_cons, Bool.true_and, vecPopSig]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

private theorem vecPopSig_nestedInnerRegions (vecTy optTy : SymTy)
    (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false) :
    (vecPopSig vecTy optTy).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [vecPopSig_activeRegions]; simp only [List.filter_cons, List.filter_nil, vecPopSig]
  have hv := symTy_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) vecTy hvec_nobor
  have h0 : (SymTy.ref (.free 0) vecTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; simp [hv, hvec_nobor]
  have ho := symTy_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) optTy hopt_nobor
  simp [h0, ho]

private theorem vecPopSig_outlivesDagOrder (vecTy optTy : SymTy) :
    (inferSigSlots (vecPopSig vecTy optTy)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]; rw [vecPopSig_activeRegions]
  rw [show outlivesChildrenFor (vecPopSig vecTy optTy) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor vecPopSig; rfl]
  rfl

private theorem vecPopSig_directIn (vecTy optTy : SymTy) (hopt_nobor : optTy.hasBorrows = false) :
    ((vecPopSig vecTy optTy).output.directMutSlotTysAt (.free 0)) = [] :=
  (symTy_slotLists_nil_of_hasBorrows_false (.free 0) optTy hopt_nobor).1

private theorem vecPopSig_projIn (vecTy optTy : SymTy) (hopt_nobor : optTy.hasBorrows = false) :
    ((vecPopSig vecTy optTy).output.projMutSlotTysAt (.free 0)) = [] :=
  (symTy_slotLists_nil_of_hasBorrows_false (.free 0) optTy hopt_nobor).2.1

private theorem vecPopSig_directOut (vecTy optTy : SymTy) :
    ((vecPopSig vecTy optTy).inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))) = [vecTy.eraseSlotTy] := by
  unfold vecPopSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp

private theorem vecPopSig_projOut (vecTy optTy : SymTy) :
    ((vecPopSig vecTy optTy).inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))) = [] := by
  unfold vecPopSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp

private theorem vecPopSig_mainInSlotTys (vecTy optTy : SymTy)
    (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (vecPopSig vecTy optTy)) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  simp only [inferSigSlots, vecPopSig_directIn vecTy optTy hopt_nobor,
    vecPopSig_projIn vecTy optTy hopt_nobor, vecPopSig_nestedInnerRegions vecTy optTy hvec_nobor hopt_nobor]
  simp [vecPopSig]

private theorem vecPopSig_mainOutSlotTys (vecTy optTy : SymTy)
    (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (vecPopSig vecTy optTy)) (.free 0) = [vecTy.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  simp only [inferSigSlots, vecPopSig_directOut, vecPopSig_projOut,
    vecPopSig_nestedInnerRegions vecTy optTy hvec_nobor hopt_nobor]
  simp [vecPopSig]

/-- Polymorphic Layer-1 `ITree` model for `Vec<T, Global>::pop(&'0 mut self) -> Option<T>`:
    delegates to `vec_pop_itree xs`, pairing `res : Option T` return with updated `xs' : List T`
    backward closure. -/
noncomputable def vecPopPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy optTy : SymTy)
    (hsig : info.sig = { regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut], output := optTy, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = Option (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    have hcar_in : ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel =
        List (tyCarriers ⟨0, hnt⟩) := by
      simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt,
        hvec_car tyCarriers constVals layouts dicts]
    let xs : List (tyCarriers ⟨0, hnt⟩) := cast hcar_in param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (Option (tyCarriers ⟨0, hnt⟩) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))) :=
      (vec_pop_itree xs) >>= fun (res, xs') => pure (res, fun _ => pure xs')
    have hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts vecTy.eraseSlotTy adtMap 64 =
        List (tyCarriers ⟨0, hnt⟩) := by
      let ctx0 : PolyTyCtx Eff krate fd := { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel }
      have h1 : ctx0.carrier vecTy.eraseSlotTy = ctx0.carrier vecTy :=
        ctx0.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
      simpa [ctx0, PolyTyCtx.carrier, hvec_car tyCarriers constVals layouts dicts] using h1
    have hcar_out : ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap aliasFuel =
        (Option (tyCarriers ⟨0, hnt⟩) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))) := by
      rw [ReturnAndBackTuple, hinf]; dsimp only; rw [hinfo_eq, hsig]
      change (if (vecPopSig vecTy optTy).hasNonStaticMutSignature then
        evalHiCarrier krate fd tyCarriers constVals dicts (vecPopSig vecTy optTy).output adtMap ×
        BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots (vecPopSig vecTy optTy)) adtMap
      else evalHiCarrier krate fd tyCarriers constVals dicts (vecPopSig vecTy optTy).output adtMap) = _
      rw [vecPopSig_hasNonStaticMut vecTy optTy]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [vecPopSig_outlivesDagOrder vecTy optTy]; dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (vecPopSig vecTy optTy)).sig.nestedInnerRegions = [] from
        vecPopSig_nestedInnerRegions vecTy optTy hvec_nobor hopt_nobor]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [vecPopSig_mainInSlotTys vecTy optTy hvec_nobor hopt_nobor,
        vecPopSig_mainOutSlotTys vecTy optTy hvec_nobor hopt_nobor]
      simp [vecPopSig, rightProdType, hopt_car tyCarriers constVals layouts dicts, hcar_er]
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hcar_out.symm) it

private def vecPopMatchRes {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    (bridge : HiCarrierBridge env ctx) {H_T : HiTyRel T GF Eff pc}
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (xs_l1 : List (ctx.carrier (.typeVar 0)))
    (pair_hi : Option H_T.HiTy × List H_T.HiTy) : Prop :=
  match xs_l1.reverse, pair_hi with
  | [], (none, []) => True
  | last_l1 :: revInit_l1, (some last_hi, init_hi) =>
    bridge.rel (.typeVar 0) H_T hres_T last_l1 last_hi ∧
    List.Forall₂ (bridge.rel (.typeVar 0) H_T hres_T) revInit_l1.reverse init_hi
  | _, _ => False

private theorem vecPop_forall2_snoc_inv {α β : Type} {R : α → β → Prop}
    {xs : List α} {init_b : List β} {last_b : β}
    (h : List.Forall₂ R xs (init_b ++ [last_b])) :
    ∃ (init_a : List α) (last_a : α),
      xs = init_a ++ [last_a] ∧ List.Forall₂ R init_a init_b ∧ R last_a last_b := by
  induction init_b generalizing xs with
  | nil =>
    cases h with
    | cons hr hnil => cases hnil; exact ⟨[], _, rfl, .nil, hr⟩
  | cons _ _ ih =>
    cases h with
    | cons hr hrest =>
      obtain ⟨init_a, last_a, heq, hinit, hlast⟩ := ih hrest
      exact ⟨_ :: init_a, last_a, by rw [heq]; rfl, .cons hr hinit, hlast⟩

/-- Lift `vecPopSpec` (both ZST and non-ZST `Vec<T, Global>::pop(&mut self) -> Option<T>`)
    directly into `OwnStateSpecs.aeneasPolyFnSpec` for `vecPopPolyITreeModel`. -/
theorem vecPop_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy optTy : SymTy)
    (hsig : info.sig = { regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut], output := optTy, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = Option (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec H_opt : HiTyRel T GF Eff pc} (optSpec : VecPopOptionSpec H_T H_opt)
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T) (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (hres_opt : hvalid.env.resolve? optTy = some H_opt) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (hbr_vec : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      (by rw [hH_vec]; rfl))
    (her_vec : VecPopIdxEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec)
    (hbr_opt : VecOptBridgeRel hvalid.env hvalid.ctx hvalid.bridge optTy (.typeVar 0) H_T H_opt optSpec hres_T hres_opt
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hopt_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Option H_T.HiTy × List H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (vecPopSpec H_T H_opt optSpec elemSz elemAl vecSem br hZst
        (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3) MSpecs TermPost p_v xs Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (vecPopPolyITreeModel info hinf vecTy optTy hsig hinfo_eq hvec_nobor hopt_nobor hnt hvec_car hopt_car)
        binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by rw [hsig]; exact vecPopSig_hasNonStaticMut vecTy optTy
  have hact_eq : info.sig.activeRegions = [.free 0] := by rw [hsig]; exact vecPopSig_activeRegions vecTy optTy
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by rw [hinfo_eq, hsig]; exact vecPopSig_outlivesDagOrder vecTy optTy
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (vecPopSig vecTy optTy).nestedInnerRegions.contains (.free 0) = false
    rw [vecPopSig_nestedInnerRegions vecTy optTy hvec_nobor hopt_nobor]; rfl
  have hsized_vec : vecSem.resolvedTy.pointee.layout.isSized = true := by
    have hpt : vecSem.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) vecAl :=
      (Option.some.inj (hlay_vec.symm.trans vecSem.tyWf.layout_eq)).symm
    rw [hpt]; simp [LayoutStrategy.isSized]
  have hmk_vec : H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hpt : H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) vecAl := by
      rw [hH_vec]; exact (Option.some.inj (hlay_vec.symm.trans vecSem.tyWf.layout_eq)).symm
    rw [hpt]; rfl
  have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    simpa [PolyTyCtx.carrier, hadt] using hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
  have hcar_opt : hvalid.ctx.carrier optTy = Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    simpa [PolyTyCtx.carrier, hadt] using hopt_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
  have hcar_tv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
    simp [PolyTyCtx.carrier, evalHiCarrier_typeVar_adt hnt]
  have hcar_vec_tv : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by rw [hcar_vec, hcar_tv]
  have hcar_er : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
      vecTy.eraseSlotTy adtMap 64 = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    have h1 : hvalid.ctx.carrier vecTy.eraseSlotTy = hvalid.ctx.carrier vecTy :=
      hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
    rw [hcar_vec] at h1; simpa [PolyTyCtx.carrier, hadt] using h1
  have hHi_vec : H_vec.HiTy = List H_T.HiTy := by rw [hH_vec]; rfl
  have hmi : mainInSlotTysAt info (.free 0) = [] := by
    rw [hinfo_eq, hsig]; exact vecPopSig_mainInSlotTys vecTy optTy hvec_nobor hopt_nobor
  have hmo : mainOutSlotTysAt info (.free 0) = [vecTy.eraseSlotTy] := by
    rw [hinfo_eq, hsig]; exact vecPopSig_mainOutSlotTys vecTy optTy hvec_nobor hopt_nobor
  have hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
    rw [hsig]; change ((vecPopSig vecTy optTy).inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1
    rw [vecPopSig_directOut]; rfl
  have hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
    rw [hsig]; change ((vecPopSig vecTy optTy).inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0
    rw [vecPopSig_projOut]; rfl
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  have hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Mut] := by rw [hsig]
  have hsigOut : info.sig.output = optTy := by rw [hsig]
  let xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := cast (by
    simp [hsig, rightProdType, PolyTyCtx.carrier, evalHiCarrier_ref_adt, hadt,
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts]) binds.a_args
  let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := cast (congrArg List hcar_tv.symm) xs_l1
  let xs_a : hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) :=
    cast (by rw [hsigIn]; simp [rightProdType]) binds.a_args
  have h_unp : unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Mut] (cast (by rw [hsigIn]) binds.a_args) =
      [⟨.ref (.free 0) vecTy .Mut, xs_a⟩] := by simp [unpackRightProd, xs_a]
  have hown_rw := ownCallArgs_congr_sigInputs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt args
    binds.toCursor info.sig.inputs [.ref (.free 0) vecTy .Mut] hsigIn binds.a_args
  have hown_ent :
      OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args ⊢@{IProp GF}
        let (ok₂, cur_rem₂) :=
          popCallValListBindsVal hvalid.ctx opaqueSpec γt false [.ref (.free 0) vecTy .Mut]
            [⟨.ref (.free 0) vecTy .Mut, xs_a⟩] binds.toCursor
        iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
            cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
            cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
          ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
            [.ref (.free 0) vecTy .Mut] [⟨.ref (.free 0) vecTy .Mut, xs_a⟩] args binds.toCursor) := by
    dsimp only [OwnCallArgs]; rw [hown_rw, h_unp]
  icases hown_ent $$ HownArgs with ⟨%hrem, Harg_list⟩
  icases (ownCallValListCore_oneArg_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt
    (.ref (.free 0) vecTy .Mut) xs_a args binds.toCursor) $$ Harg_list with ⟨%mv₀, %ty₀, %hargs_eq, Harg_v⟩
  subst hargs_eq
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        γt (.free 0) vecTy _ mv₀ ty₀ binds.toCursor cur₁ hne0 hvec_nobor hpop) $$ Harg_v with %hf
      exact False.elim hf
    | some b =>
      icases (ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        γt (.free 0) vecTy _ mv₀ ty₀ binds.toCursor cur₁ b hne0 hvec_nobor hpop hres_vec) $$ Harg_v with
        ⟨%v_vec, %xs_hi_raw, %⟨hmv₀, hty₀, hal_b, her_b, hb_nb, hH_b, hrel_xs⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv₀; subst hty₀
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = [] := by
        rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
        dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem
        exact fun r => ⟨(hrem.2 r).1, (hrem.2 r).2.1, (hrem.2 r).2.2.1⟩
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
        rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
        dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem
        have hc := (hrem.2 (.free 0)).2.2.2.1
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hl : binds.mutBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hc
      obtain ⟨hmut_eq, hnest_eq, hshr_eq⟩ := popCallMutBind_singleton_inv binds hpop hrem'
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩
      ihave Hargs := live_frame_args_pts_congr hfloc_eq rfl rfl $$ Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_vec_ptr_meta_nz_of_frame_args1 .Mutable H_vec.semInterp.resolvedTy.pointee hmk_vec
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      let xs_hi : List H_T.HiTy := cast hHi_vec xs_hi_raw
      have hrel_xs_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T) xs_l1_tv xs_hi := by
        have hc := (hbr_vec (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) xs_a) xs_hi_raw).mp hrel_xs
        have heq_l : cast hcar_vec_tv (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) xs_a) = xs_l1_tv := by
          dsimp only [xs_l1_tv, xs_l1, xs_a]
          exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
            ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
        rw [heq_l] at hc; exact hc
      let res_l1 : Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
        match xs_l1.reverse with | [] => none | last :: _ => some last
      let next_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
        match xs_l1.reverse with | [] => [] | _ :: revInit => revInit.reverse
      have hcar_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts adtMap aliasFuel =
          (Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩) ×
            (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) := by
        rw [ReturnAndBackTuple, hinf]; dsimp only
        rw [hinfo_eq, hsig]
        change (if (vecPopSig vecTy optTy).hasNonStaticMutSignature then
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (vecPopSig vecTy optTy).output adtMap ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (inferSigSlots (vecPopSig vecTy optTy)) adtMap
        else evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (vecPopSig vecTy optTy).output adtMap) = _
        rw [vecPopSig_hasNonStaticMut vecTy optTy]
        dsimp only [↓reduceIte, BackClosureTuple]
        rw [vecPopSig_outlivesDagOrder vecTy optTy]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (vecPopSig vecTy optTy)).sig.nestedInnerRegions = [] from
          vecPopSig_nestedInnerRegions vecTy optTy hvec_nobor hopt_nobor]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [vecPopSig_mainInSlotTys vecTy optTy hvec_nobor hopt_nobor,
          vecPopSig_mainOutSlotTys vecTy optTy hvec_nobor hopt_nobor]
        simp [vecPopSig, rightProdType,
          hopt_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts, hcar_er]
      have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts adtMap aliasFuel =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        unfold ReturnAndBackTuple; rw [hinf]; dsimp only
        have hc := congrFun (vec_carrier_adtMap_eq hvalid hadt) info.sig.output
        unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
      let cl_pop : BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) hvalid.ctx.adtMap :=
        cast (by
          rw [hmi, hmo]; dsimp only [BackSlotClosure, List.map, rightProdType]
          simp [hadt] at hcar_er ⊢; rw [hcar_er])
          (fun (_ : Unit) => (pure next_l1 :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
      let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts info hvalid.ctx.adtMap :=
        cast (by
          dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
          exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl_pop
      have h_out_opt_pop : Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩) = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut]; exact hcar_opt.symm
      have h_pair_out_pop :
          (hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap) =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        rw [hmut_true]; rfl
      let res_val := cast h_pair_out_pop (cast h_out_opt_pop res_l1, bk_raw)
      have he_it :
          (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (vecPopPolyITreeModel info hinf vecTy optTy hsig hinfo_eq hvec_nobor hopt_nobor
              hnt hvec_car hopt_car
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
          Pure.pure res_val := by
        unfold vecPopPolyITreeModel; dsimp only
        have hxs_eq :
            (cast (by
                simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt,
                  hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts])
              (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) = xs_l1 := by
          dsimp only [xs_l1]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
        rw [hxs_eq]
        have hpop_eq :
            ((vec_pop_itree (Eff := Eff) xs_l1) >>= fun (res, xs') => pure (res, fun _ => pure xs')) =
            Pure.pure (res_l1, fun (_ : Unit) => (pure next_l1 :
              _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) := by
          dsimp only [res_l1, next_l1, vec_pop_itree]
          cases hrev : xs_l1.reverse
          · dsimp only; rw [LawfulMonad.pure_bind]
          · dsimp only; rw [LawfulMonad.pure_bind]
        rw [hpop_eq]
        rw [itree_cast_eq_pure hcar_out.symm, itree_cast_eq_pure hT_out]
        refine congrArg Pure.pure ?_; apply eq_of_heq
        have hp1 : HEq (res_l1, fun (_ : Unit) => (pure next_l1 :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) res_val := by
          dsimp only [res_val]
          have hfst : HEq res_l1 (cast h_out_opt_pop res_l1) := (cast_heq _ _).symm
          have hsnd : HEq (fun (_ : Unit) => (pure next_l1 :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) bk_raw := by
            dsimp only [bk_raw, cl_pop]; exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
          have : ∀ {A B A' B' : Type} (a : A) (a' : A') (b : B) (b' : B'),
              HEq a a' → HEq b b' → HEq (a, b) (a', b') := by
            intro A B A' B' a a' b b' ha' hb'; cases ha'; cases hb'; rfl
          exact (this _ _ _ _ hfst hsnd).trans (cast_heq h_pair_out_pop _).symm
        exact (cast_heq hT_out _).trans ((cast_heq hcar_out.symm _).trans hp1)
      let Ψ_pop : Option H_T.HiTy × List H_T.HiTy → IProp GF := fun pair_hi =>
        iprop(⌜vecPopMatchRes hvalid.bridge hres_T xs_l1_tv pair_hi⌝ ∗ binds.Ψ res_val)
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (vecPopPolyITreeModel info hinf vecTy optTy hsig hinfo_eq hvec_nobor hopt_nobor
                hnt hvec_car hopt_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (Eff := Eff) xs_hi) Ψ_pop := by
        rw [he_it, wpWith_pure]
        cases hxs : xs_hi with
        | nil =>
          have hnil_tv : xs_l1_tv = [] := by
            rw [hxs] at hrel_xs_f2; exact List.eq_nil_of_length_eq_zero (List.Forall₂.length_eq hrel_xs_f2)
          rw [vec_pop_itree_nil, wpWith_pure]
          iintro Hψ; imod Hψ; imodintro
          isplitr; · ipureintro; dsimp only [vecPopMatchRes]; rw [hnil_tv]; trivial
          iexact Hψ
        | cons hd_hi tl_hi =>
          have hne : hd_hi :: tl_hi ≠ [] := by simp
          have hex_snoc : ∀ {α : Type} {l : List α}, l ≠ [] → ∃ (init : List α) (last : α), l = init ++ [last] := by
            intro α l hl
            cases hrev_p : l.reverse with
            | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev_p) hl
            | cons last revInit =>
              exact ⟨revInit.reverse, last, by have h := congrArg List.reverse hrev_p; simpa using h⟩
          obtain ⟨init_hi, last_hi, hsnoc_hi⟩ := hex_snoc hne
          rw [hxs, hsnoc_hi] at hrel_xs_f2
          obtain ⟨init_l1, last_l1, hsnoc_l1, hinit_f2, hlast_rel⟩ := vecPop_forall2_snoc_inv hrel_xs_f2
          rw [hsnoc_hi, vec_pop_itree_snoc, wpWith_pure]
          iintro Hψ; imod Hψ; imodintro
          isplitr
          · ipureintro
            dsimp only [vecPopMatchRes]
            rw [hsnoc_l1, List.reverse_append]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.reverse_reverse]
            exact ⟨hlast_rel, hinit_f2⟩
          · iexact Hψ
      ihave Hwp_pop := hwp_cast $$ Hwp
      imodintro
      have Hown_b' : H_vec.ownHiPlace γt b.place xs_hi_raw v_vec ⊢@{IProp GF}
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec := by
        dsimp only [xs_hi]; subst hH_vec; exact BI.entails_refl
      have Hinb_b' : PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3) := by
        rw [hH_vec]
        exact placeInboundsFor_vecHiTyRelWithSem_wp H_T elemSz elemAl vecSem br hZst vecAl hlay_vec b.place
      icases Hown_b' $$ Hown_b with Hown_vec
      icases Hinb_b' $$ Hinb_b with #Hinb_vec
      have hown_hdr :
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec := by
        iintro Ho
        iunfold HiTyRel.ownHiPlace at Ho
        icases Ho with ⟨Hrel, Hsem⟩
        have hrel_hdr : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownRel γt xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownRel γt xs_hi v_vec := by
          change vecOwnRel H_T elemSz elemAl γt xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            vecOwnRel H_T elemSz elemAl γt xs_hi v_vec
          unfold vecOwnRel
          cases extractVecFields? v_vec with
          | none => iintro %hf; exact False.elim hf
          | some p0 =>
            rcases p0 with ⟨p_v, c_v, l_v⟩
            iintro ⟨%hh, Hrest⟩
            isplitr; · ipureintro; intro ptr cap len he; cases he; exact hh.2.2.2.2.2.2.2
            isplitr; · ipureintro; exact hh
            iexact Hrest
        icases hrel_hdr $$ Hrel with ⟨%halign, Hrel'⟩
        isplitr; · ipureintro; exact halign
        iunfold HiTyRel.ownHiPlace; isplitl [Hrel']; { iexact Hrel' }; iexact Hsem
      icases hown_hdr $$ Hown_vec with ⟨%hptr_al, Hown_vec⟩
      ihave Hcore_p := Hcore $$ %b.place %xs_hi %Ψ_pop
      ihave Hargs := live_frame_args_pts_congr hfloc_eq.symm rfl rfl $$ Hargs
      iapply Hcore_p $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr])
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hown_vec Hpool_u Hwp_pop Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · iunfold vecPopSpec; iexists v_vec
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
          iframe Hown_vec Hinb_vec Hpool_u Hwp_pop
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold vecPopSpec at Hpost
        icases Hpost with ⟨%res_hi, %xs_hi', %v_vec', Hopt_ret, Hown_vec', #Hinb_vec', Hpool_u', %hmatch, Hψ⟩
        have hmatch_res :
            (match (generalizing := false) cast (congrArg Option hcar_tv.symm) res_l1, res_hi with
             | none, none => True
             | some a, some b => hvalid.bridge.rel (.typeVar 0) H_T hres_T a b
             | _, _ => False) ∧
            List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
              (cast (congrArg List hcar_tv.symm) next_l1) xs_hi' := by
          have hrev_eq : xs_l1_tv.reverse = xs_l1.reverse.map (cast hcar_tv.symm) := by
            dsimp only [xs_l1_tv]
            have : ∀ {α β : Type} (h : α = β) (l : List β),
                (cast (congrArg List h.symm) l).reverse = l.reverse.map (cast h.symm) := by
              rintro α _ rfl l
              have hci : (cast (Eq.symm (rfl : α = α))) = id := funext (fun _ => rfl)
              rw [hci, List.map_id, cast_eq]
            exact this hcar_tv xs_l1
          have hm' := hmatch
          dsimp only [vecPopMatchRes] at hm'
          rw [hrev_eq] at hm'
          revert hm'
          dsimp only [res_l1, next_l1]
          cases hrev : xs_l1.reverse with
          | nil =>
            intro hm'; dsimp only [List.map] at hm'
            rcases res_hi with _ | _ <;> rcases xs_hi' with _ | _ <;> try exact False.elim hm'
            have hnone_c : cast (congrArg Option hcar_tv.symm) (none : Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) = none := by
              have : ∀ {α β : Type} (h : α = β), cast (congrArg Option h.symm) (none : Option β) = none := by
                rintro _ _ rfl; rfl
              exact this hcar_tv
            have hnil_c : cast (congrArg List hcar_tv.symm) ([] : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) = [] := by
              have : ∀ {α β : Type} (h : α = β), cast (congrArg List h.symm) ([] : List β) = [] := by
                rintro _ _ rfl; rfl
              exact this hcar_tv
            rw [hnone_c, hnil_c]; exact ⟨trivial, .nil⟩
          | cons last_r revInit_r =>
            intro hm'; dsimp only [List.map] at hm'
            rcases res_hi with _ | last_hi
            · exact False.elim hm'
            · have hsome_c : cast (congrArg Option hcar_tv.symm) (some last_r) = some (cast hcar_tv.symm last_r) := by
                have : ∀ {α β : Type} (h : α = β) (x : β), cast (congrArg Option h.symm) (some x) = some (cast h.symm x) := by
                  rintro _ _ rfl _; rfl
                exact this hcar_tv last_r
              have hrev_c : cast (congrArg List hcar_tv.symm) revInit_r.reverse = (revInit_r.map (cast hcar_tv.symm)).reverse := by
                have : ∀ {α β : Type} (h : α = β) (l : List β),
                    cast (congrArg List h.symm) l.reverse = (l.map (cast h.symm)).reverse := by
                  rintro α _ rfl _
                  have hci : (cast (Eq.symm (rfl : α = α))) = id := funext (fun _ => rfl)
                  rw [hci, List.map_id, cast_eq]
                exact this hcar_tv revInit_r
              rw [hsome_c, hrev_c]; exact hm'
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hopt_ret Hown_vec' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [ownCallRetAndBacks_true_eq _ _ _ _ _ _ _ _ _ _ hmut_true]; dsimp only
            let res_pair : hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
              cast (by rw [hmut_true]; rfl) res_val
            have hp_id : res_pair = (cast h_out_opt_pop res_l1, bk_raw) := by
              dsimp only [res_pair, res_val]; apply eq_of_heq; exact (cast_heq _ _).trans (cast_heq _ _)
            isplitl [Hopt_ret]
            · have hrel_o := hbr_opt (cast (congrArg Option hcar_tv.symm) res_l1) res_hi (by
                have h1 := hmatch_res.1
                cases ho : cast (congrArg Option hcar_tv.symm) res_l1 with
                | none =>
                  cases res_hi with
                  | none => trivial
                  | some _ => rw [ho] at h1; exact False.elim h1
                | some _ =>
                  cases res_hi with
                  | none => rw [ho] at h1; exact False.elim h1
                  | some _ => rw [ho] at h1; exact h1)
              have hcast_opt :
                  cast (by rw [hsigOut]) res_pair.1 =
                  cast ((congrArg Option hcar_tv).trans hcar_opt.symm) (cast (congrArg Option hcar_tv.symm) res_l1) := by
                rw [congrArg Prod.fst hp_id]; apply eq_of_heq
                exact (cast_heq _ _).trans ((cast_heq h_out_opt_pop _).trans
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
              iapply (ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                res_pair.1 rv optTy hsigOut hopt_nobor hres_opt (optSpec.toOpt res_hi) (by rw [hcast_opt]; exact hrel_o))
              iexact Hopt_ret
            isplitl [Hown_vec']
            · have hbk_cast :
                  res_pair.2 =
                  cast (by
                    dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                    exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl_pop := by
                rw [congrArg Prod.snd hp_id]
              iapply (backTupleSpec_singleton_free0 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost binds
                {} {} γt hdag_eq hno_ni res_pair.2 cl_pop hbk_cast)
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
              let next_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := cast (congrArg List hcar_tv.symm) next_l1
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by
                  rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er]) next_l1
              have hcl_eq : (cl_pop a_in) = pure a_out := by
                have hA_in : rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) = Unit := by
                  rw [hmi]; rfl
                have hB_out :
                    _root_.ITree.ITree (termE ⊕ₑ Eff)
                      (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier)) =
                    _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) := by
                  rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er]
                have hfn_heq : HEq cl_pop
                    (fun (_ : Unit) => (pure next_l1 :
                      _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) := by
                  dsimp only [cl_pop]; exact cast_heq _ _
                have hbody : HEq (cl_pop a_in)
                    (pure next_l1 : _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) :=
                  heq_unit_app hA_in hB_out hfn_heq a_in
                have hpure_heq : ∀ {α β : Type} (h : α = β) (x : α),
                    HEq (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) α)
                        (Pure.pure (cast h x) : _root_.ITree.ITree (termE ⊕ₑ Eff) β) := by
                  rintro _ _ rfl _; rfl
                exact eq_of_heq (hbody.trans (hpure_heq _ next_l1))
              irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
              imod Hwp_back with Hψ_back
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_back]
              · have h_out_list : unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨vecTy.eraseSlotTy,
                      cast ((hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans
                        hcar_vec_tv).symm next_l1_tv⟩] := by
                  have h_unp_out : ∀ (mo : List SymTy) (_ : mo = [vecTy.eraseSlotTy])
                      (v : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                      (hv : rightProdType (mo.map hvalid.ctx.carrier) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                      (hv2 : hvalid.ctx.carrier vecTy.eraseSlotTy = List (hvalid.ctx.carrier (.typeVar 0))),
                      unpackRightProd hvalid.ctx mo (cast hv.symm v) =
                        [⟨vecTy.eraseSlotTy, cast hv2.symm (cast (congrArg List hcar_tv.symm) v)⟩] := by
                    rintro _ rfl v hv hv2; simp [unpackRightProd]
                  exact h_unp_out (mainOutSlotTysAt info (.free 0)) hmo next_l1
                    (by rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er])
                    ((hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec_tv)
                have hproj_orig_out : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] := by
                  simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rw [SymTy.projMutOrigAdtTysAt.eq_def]
                have hbp : binds.projMutBinds (.free 0) = [] := by
                  rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
                  rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
                  dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem
                  have hp := (hrem.2 (.free 0)).2.2.2.2.1
                  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                  cases hl : binds.mutBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hp
                have hbnp : binds.nestedProjMutBinds (.free 0) = [] := by
                  rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
                  rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
                  dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem
                  have hp := (hrem.2 (.free 0)).2.2.2.2.2
                  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                  cases hl : binds.mutBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hp
                dsimp only [OwnMainSlotTuple]
                rw [hdir_out, hproj_out, hno_ni, hmut_eq, hnest_eq, h_out_list, hproj_orig_out, hbp, hbnp]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.take_zero,
                  List.take_succ_cons, List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact,
                  OwnNestedMutSlotsExact]
                isplitl [Hown_vec']
                · isplitl [Hown_vec']
                  · iapply (ownMutBindPlace_vec_typeVar_of_vecHiTyRel hvalid.env hvalid.ctx hvalid.bridge γt
                      vecTy H_T H_vec elemSz elemAl vecSem br hZst hH_vec hsized_vec
                      hres_T hres_vec hcar_vec_tv hHi_vec hbr_vec her_vec b her_b hb_nb hH_b hal_b
                      v_vec' next_l1_tv xs_hi' hmatch_res.2
                      (fun r => binds.shrBinds r ++ []) (fun _ _ _ _ => iprop(emp)) opaqueSpec)
                    isplitr; · iexact Haddr_b
                    isplitl [Hown_vec']; · iexact Hown_vec'
                    have hinb_sz_eq : PlaceInboundsFor H_vec b.place =
                        iprop(⌜SizedPlaceAddrBounds T b.place ((Target.ptrSize T).mulNat 3) vecAl⌝ ∗
                          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3)) := by
                      rw [hH_vec]; exact PlaceInboundsFor_sized hlay_vec
                    have hsb : PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
                        ⌜SizedPlaceAddrBounds T b.place ((Target.ptrSize T).mulNat 3) vecAl⌝ := by
                      rw [hinb_sz_eq]; iintro ⟨%hsb, _⟩; ipureintro; exact hsb
                    icases hsb $$ Hinb_b with %hsb_b
                    subst hH_vec; rw [PlaceInboundsFor_sized hlay_vec]
                    isplitr; · ipureintro; exact hsb_b
                    iexact Hinb_vec'
                  · itrivial
                · isplitr; · itrivial
                  isplitr; · itrivial
                  itrivial
              · iexact Hψ_back
            · unfold ShrReturnWands; rw [hact_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hpool_s _
              have h_inp_emp : OwnOpaqueShrAdtInputs hvalid.ctx opaqueSpec binds γt (.free 0) = iprop(emp) := by
                unfold OwnOpaqueShrAdtInputs; rw [hcomp_eq]; rfl
              rw [hshr_eq, hcomp_eq, h_inp_emp]
              imodintro; isplitl [Hpool_s]; { iexact Hpool_s }
              isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
              isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
              itrivial
          · iexact Hpool'

/-- Per-instantiation resolution witness bundle for `Vec<T, Global>::pop` at a resolved
    monomorphized `mfn : MiniRust.Function`, bundling `H_T`, `H_vec`, `H_opt`, `optSpec`,
    `elemSz`/`elemAl` (`hlay_el`), `vecSem`, `br`, `VecPopIdxBridgeRel`, `VecPopIdxEraseCompat`,
    `VecOptBridgeRel`, and 1-argument `mfn.args = [argLoc]`. -/
structure VecPopInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy optTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = Option (tyCarriers ⟨0, hnt⟩))
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (mfn : MiniRust.Function) : Type 2 where
  H_T      : HiTyRel T GF Eff pc
  H_vec    : HiTyRel T GF Eff pc
  H_opt    : HiTyRel T GF Eff pc
  optSpec  : VecPopOptionSpec H_T H_opt
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec : hvalid.env.resolve? vecTy = some H_vec
  hres_opt : hvalid.env.resolve? optTy = some H_opt
  elemSz   : Size
  elemAl   : Align
  hlay_el  : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)
  vecSem   : SemTyInterp T GF pc
  br       : VecSemBridge pc vecSem
  hZst     : elemSz.bytesNat = 0 → VecZstShareSpec H_T
  hH_vec   : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst
  vecAl    : Align
  hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl)
  hbr_vec  : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
    (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
    (by rw [hH_vec]; rfl)
  her_vec  : VecPopIdxEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec
  hbr_opt  : VecOptBridgeRel hvalid.env hvalid.ctx hvalid.bridge optTy (.typeVar 0) H_T H_opt optSpec hres_T hres_opt
    (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
      hopt_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
  argLoc   : LocalName
  hargs_fn : mfn.args = [argLoc]

/-- Package `Vec<T, Global>::pop(&'0 mut self) -> Option<T>` as an `ExternFunCharon` with guarded
    `hCore` and `hResolved` parameterized by `VecPopInstResolved`. -/
noncomputable def mkVecPopExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy optTy : SymTy)
    (hsig : info.sig = { regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut], output := optTy, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hopt_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts optTy adtMap 64 = Option (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecPopInstResolved vecTy optTy hnt hvec_car hopt_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (Ψ : Option rw.H_T.HiTy × List rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn (vecPopSpec rw.H_T rw.H_opt rw.optSpec rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3) MSpecs TermPost p_v xs Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecPopInstResolved vecTy optTy hnt hvec_car hopt_car hvalid hadt mfn) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; pureShrOk := true
  fModel := vecPopPolyITreeModel info hinf vecTy optTy hsig hinfo_eq hvec_nobor hopt_nobor hnt hvec_car hopt_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (vecPop_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy optTy hsig hinfo_eq
      hvec_nobor hopt_nobor hnt hadt hvec_car hopt_car rw.optSpec rw.hres_T rw.hres_vec rw.hres_opt rw.elemSz rw.elemAl
      rw.vecSem rw.br rw.hZst rw.hH_vec rw.vecAl rw.hlay_vec rw.hbr_vec rw.her_vec rw.hbr_opt binds mfn
      ⟨rw.argLoc, rw.hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end VecPopSection

/-! ## Section 2: `<Vec<T, Global> as Index<usize>>::index` & `IndexMut<usize>::index_mut` -/

section VecIndexSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Polymorphic Layer-1 `ITree` model for `<Vec<T, Global> as Index<usize>>::index(&'0 self, usize) -> &'0 T`:
    enforces the `R4-P1-3` non-ZST guard (`(layouts ⟨0, hnt⟩).size > 0`) and bounds check
    (`idx.toNat < xs.length`), returning `pure xs[idx.toNat]` in-bounds and `TermE.term .Abort` otherwise. -/
noncomputable def vecIndexShrPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))])
    (hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    have hcar_in : ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel =
        (List (tyCarriers ⟨0, hnt⟩) × Usize) := by
      simp [ParamTuple, hinf, hsigIn, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_usize_adt,
        hvec_car tyCarriers constVals layouts dicts]
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize := cast hcar_in param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩) :=
      vec_index_shr_itree (layouts ⟨0, hnt⟩).size pair.1 pair.2
    cast (by simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt]) it

/-- Lift `vecIndexShrSpec` (`<Vec<T, Global> as Index<usize>>::index`) directly into
    `OwnStateSpecs.aeneasPolyFnSpec` for `vecIndexShrPolyITreeModel`, covering both in-bounds shared
    reborrows (`ShrReturnWands`) and ZST/OOB panics (`TermPost .Abort`). -/
theorem vecIndexShr_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))])
    (hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [.free 0])
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec) (elemSz : Size) (elemAl : Align)
    (hlay_ctx_sz : (hvalid.ctx.layouts ⟨0, hnt⟩).size = elemSz.bytesNat)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (hbr_vec : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      (by rw [hH_vec]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_v : MrPlace) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
        (u_vec : LLBCVal) (idx : Usize) (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (vecIndexShrSpec H_T elemSz elemAl vecSem br hZst
        (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
        MSpecs TermPost q p_v xs ws u_vec idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car) binds hadt opaqueSpec) := by
  have hmk_vec : H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hpt : H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) vecAl := by
      rw [hH_vec]; exact (Option.some.inj (hlay_vec.symm.trans vecSem.tyWf.layout_eq)).symm
    rw [hpt]; rfl
  have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    simpa [PolyTyCtx.carrier, hadt] using hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
  have hcar_tv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
    simp [PolyTyCtx.carrier, evalHiCarrier_typeVar_adt hnt]
  have hcar_vec_tv : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by rw [hcar_vec, hcar_tv]
  have hHi_vec : H_vec.HiTy = List H_T.HiTy := by rw [hH_vec]; rfl
  have hb_shr : (SymTy.ref (.free 0) vecTy .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hb_us : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize := cast (by
    simp [hsigIn, List.map, rightProdType, PolyTyCtx.carrier, evalHiCarrier_ref_adt, evalHiCarrier_usize_adt,
      hadt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts]) binds.a_args
  let args_raw : rightProdType ([SymTy.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))].map hvalid.ctx.carrier) :=
    cast (by rw [hsigIn]) binds.a_args
  let args_pair : hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) ×
      hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := args_raw
  have hA : hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    rw [hvalid.ctx.carrier_ref, hcar_vec]
  have hB : hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) = Usize := by simp [PolyTyCtx.carrier, evalHiCarrier_usize_adt]
  have hpair_prod : pair_l1 = cast (congr (congrArg Prod hA) hB) args_pair := by
    dsimp only [pair_l1, args_pair, args_raw]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  have hcomp := prod_cast_components hA hB args_pair; rw [← hpair_prod] at hcomp
  have h_unp : unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))] args_raw =
      [⟨.ref (.free 0) vecTy .Shared, args_pair.1⟩, ⟨.scalar (.Integer (.Unsigned .Usize)), args_pair.2⟩] := rfl
  have hown_rw := ownCallArgs_congr_sigInputs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt args
    binds.toCursor info.sig.inputs [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))] hsigIn binds.a_args
  have hown_ent :
      OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args ⊢@{IProp GF}
        let (ok₂, cur_rem₂) :=
          popCallValListBindsVal hvalid.ctx opaqueSpec γt false
            [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))]
            [⟨.ref (.free 0) vecTy .Shared, args_pair.1⟩, ⟨.scalar (.Integer (.Unsigned .Usize)), args_pair.2⟩]
            binds.toCursor
        iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
            cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
            cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
          ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
            [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))]
            [⟨.ref (.free 0) vecTy .Shared, args_pair.1⟩, ⟨.scalar (.Integer (.Unsigned .Usize)), args_pair.2⟩]
            args binds.toCursor) := by
    dsimp only [OwnCallArgs]
    change _ ⊢@{IProp GF}
      let (ok₂, cur_rem₂) :=
        popCallValListBindsVal hvalid.ctx opaqueSpec γt false
          [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))]
          (unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))] args_raw)
          binds.toCursor
      iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
          cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
          cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
        ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
          [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))]
          (unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))] args_raw)
          args binds.toCursor)
    rw [hown_rw]
  icases hown_ent $$ HownArgs with ⟨%hrem, Harg_list⟩
  icases (ownCallValListCore_twoArgs_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt
    (.ref (.free 0) vecTy .Shared) (.scalar (.Integer (.Unsigned .Usize)))
    args_pair.1 args_pair.2 hb_us args binds.toCursor) $$ Harg_list with
    ⟨%mv₀, %ty₀, %mv₁, %ty₁, %hargs_eq, Harg_v, Harg_us⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        γt (.free 0) vecTy _ mv₀ ty₀ binds.toCursor cur₁ hvec_nobor hpop) $$ Harg_v with %hf
      exact False.elim hf
    | some b =>
      icases (ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        γt (.free 0) vecTy _ mv₀ ty₀ binds.toCursor cur₁ b hvec_nobor hpop hres_vec) $$ Harg_v with
        ⟨%hH_b, %⟨hmv₀, hty₀, hal_b, her_b, hb_nb, hrel_xs⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv₀; subst hty₀
      icases (vecIdx_unpack_usize_arg hvalid.env hvalid.ctx hvalid.bridge γt args_pair.2 mv₁ ty₁) $$ Harg_us with
        ⟨%idx_u, %⟨hty₁, hmv₁, hidx_val_eq⟩⟩
      subst hty₁; subst hmv₁
      have hidx_eq_l1 : idx_u = pair_l1.2 := by
        have hcast_u : cast (hvalid.ctx.carrier_uint .Usize) args_pair.2 = pair_l1.2 := by
          have := hcomp.2
          apply eq_of_heq; refine (cast_heq _ _).trans ?_; rw [this]; exact (cast_heq _ _).symm
        rw [hcast_u] at hidx_val_eq
        exact (UScalar.eq_iff_val_eq idx_u pair_l1.2).mpr hidx_val_eq.symm
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = [] := by
        rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal_ref_shr_borrowFree hvalid.ctx opaqueSpec γt hvec_nobor, hpop] at hrem
        dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal.eq_def] at hrem; simp only [hb_us, Bool.not_false] at hrem
        rw [popCallValListBindsVal.eq_def] at hrem
        exact fun r => ⟨(hrem.2 r).1, (hrem.2 r).2.1, (hrem.2 r).2.2.1⟩
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
        rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal_ref_shr_borrowFree hvalid.ctx opaqueSpec γt hvec_nobor, hpop] at hrem
        dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal.eq_def] at hrem; simp only [hb_us, Bool.not_false] at hrem
        rw [popCallValListBindsVal.eq_def] at hrem
        have hc := (hrem.2 (.free 0)).2.2.2.1
        unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hl : binds.shrBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hc
      have hshr_eq := popCallShrBind_singleton_inv binds hpop hrem'
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      ihave Hargs := live_frame_args_pts_congr hfloc_eq rfl rfl $$ Hargs
      rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_vec_ptr_meta_nz_of_frame_args2_fst .Immutable H_vec.semInterp.resolvedTy.pointee hmk_vec
          callee_fr a0 a1 p0 p1 b.place (.Int idx_u.val, .Int (IntType.usizeTy T))) $$
          Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      -- Unpack shared `Vec` list and `ws`
      have hshr_heq_pack : ∀ (H₁ : HiTyRel T GF Eff pc)
          (h : H₁ = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
          (a : H₁.HiTy) (w : H₁.ShrWit),
          H₁.shrHiPlace γt b.q b.place a w b.u ⊢@{IProp GF}
            ∃ (xs : List H_T.HiTy) (ws' : List (LLBCVal × H_T.ShrWit)),
              ⌜HEq a xs ∧ HEq w ws'⌝ ∗
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt b.q b.place xs ws' b.u := by
        rintro _ rfl a w; iintro H; iexists a, w; isplitr; · ipureintro; exact ⟨HEq.rfl, HEq.rfl⟩
        iexact H
      icases (hshr_heq_pack b.H_in (hH_b.trans hH_vec) b.a_hi b.w) $$ Hshr_b with
        ⟨%xs_hi, %ws, %⟨ha_heq, hw_heq⟩, Hshr_vec⟩
      let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := cast (congrArg List hcar_tv.symm) pair_l1.1
      have hrel_xs_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T) xs_l1_tv xs_hi := by
        have hc := (hbr_vec (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Shared) args_pair.1) (hH_b ▸ b.a_hi)).mp hrel_xs
        have heq_l : cast hcar_vec_tv (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Shared) args_pair.1) = xs_l1_tv := by
          dsimp only [xs_l1_tv]
          have h1 : HEq (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Shared) args_pair.1) pair_l1.1 := by
            refine (cast_heq _ _).trans ?_; rw [hcomp.1]; exact (cast_heq _ _).symm
          exact eq_of_heq ((cast_heq _ _).trans (h1.trans (cast_heq _ _).symm))
        have heq_r : cast hHi_vec (hH_b ▸ b.a_hi) = xs_hi := by
          apply eq_of_heq; refine (cast_heq _ _).trans ?_
          have : ∀ (H₁ H₂ : HiTyRel T GF Eff pc) (h : H₁ = H₂) (a : H₁.HiTy), HEq (h ▸ a) a := by
            rintro _ _ rfl _; rfl
          exact (this b.H_in H_vec hH_b b.a_hi).trans ha_heq
        rw [heq_l, heq_r] at hc; exact hc
      have hlen_xs : pair_l1.1.length = xs_hi.length := by
        have hl := List.Forall₂.length_eq hrel_xs_f2
        have hlen_l : xs_l1_tv.length = pair_l1.1.length := by
          dsimp only [xs_l1_tv]
          exact (show ∀ {α β : Type} (h : α = β) (l : List β), (cast (congrArg List h.symm) l).length = l.length from by
            rintro _ _ rfl _; rfl) hcar_tv pair_l1.1
        rw [← hlen_l, hl]
      have hpair_in_eq : (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, evalHiCarrier_ref_adt,
            evalHiCarrier_usize_adt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts])
          (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) = pair_l1 := by
        dsimp only [pair_l1]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
      have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        unfold ReturnAndBackTuple; rw [hinf]; dsimp only
        have hc := congrFun (vec_carrier_adtMap_eq hvalid hadt) info.sig.output
        unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
      have hT0_out : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
          ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
        simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt adtMap]
      have h_out_el_shr : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref, hcar_tv]
      have h_ret_out_shr : hvalid.ctx.carrier info.sig.output =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by rw [hnoMut]; rfl
      let Ψ_shr : H_T.HiTy → IProp GF := fun a_hi =>
        if hix : idx_u.toNat < xs_hi.length then
          iprop(⌜a_hi = xs_hi[idx_u.toNat]'hix⌝ -∗ binds.Ψ (cast h_ret_out_shr (cast h_out_el_shr (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hix)))))
        else iprop(False)
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree elemSz.bytesNat xs_hi idx_u) Ψ_shr := by
        by_cases hcond : 0 < elemSz.bytesNat ∧ idx_u.toNat < xs_hi.length
        · have hcond_l1 : 0 < (hvalid.ctx.layouts ⟨0, hnt⟩).size ∧ pair_l1.2.toNat < pair_l1.1.length := by
            rw [hlay_ctx_sz, hlen_xs, ← hidx_eq_l1]; exact hcond
          have he_it :
              (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car
                  hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              Pure.pure (cast h_ret_out_shr (cast h_out_el_shr (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hcond.2)))) := by
            unfold vecIndexShrPolyITreeModel; dsimp only; rw [hpair_in_eq]
            rw [vec_index_shr_itree_inBounds (hvalid.ctx.layouts ⟨0, hnt⟩).size pair_l1.1 pair_l1.2 hcond_l1.1 hcond_l1.2]
            rw [itree_cast_eq_pure hT0_out, itree_cast_eq_pure hT_out]; refine congrArg Pure.pure ?_; apply eq_of_heq
            refine (cast_heq hT_out _).trans ((cast_heq hT0_out _).trans ?_)
            have hget_heq : HEq (pair_l1.1[pair_l1.2.toNat]'hcond_l1.2) (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hcond.2)) :=
              (show ∀ (i j : Usize) (hi : i.toNat < pair_l1.1.length) (hj : j.toNat < pair_l1.1.length),
                i = j → HEq (pair_l1.1[i.toNat]'hi) (pair_l1.1[j.toNat]'hj) from by rintro _ _ _ _ rfl; rfl)
                pair_l1.2 idx_u _ _ hidx_eq_l1.symm
            exact hget_heq.trans ((cast_heq h_out_el_shr _).symm.trans (cast_heq h_ret_out_shr _).symm)
          rw [he_it, vec_index_shr_itree_inBounds elemSz.bytesNat xs_hi idx_u hcond.1 hcond.2, wpWith_pure, wpWith_pure]
          iintro Hψ; imod Hψ; imodintro; dsimp only [Ψ_shr]; rw [dite_eq_left hcond.2]; iintro _; iexact Hψ
        · have hnot_l1 : ¬ (0 < (hvalid.ctx.layouts ⟨0, hnt⟩).size ∧ pair_l1.2.toNat < pair_l1.1.length) := by
            rw [hlay_ctx_sz, hlen_xs, ← hidx_eq_l1]; exact hcond
          have he_it :
              (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car
                  hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = MiniRust.Iris.TermE.term .Abort := by
            unfold vecIndexShrPolyITreeModel; dsimp only; rw [hpair_in_eq]
            simp only [vec_index_shr_itree, hnot_l1, ↓reduceDIte]; rw [itree_cast_eq_term hT0_out, itree_cast_eq_term hT_out]
          have he_hi : vec_index_shr_itree (Eff := Eff) elemSz.bytesNat xs_hi idx_u = MiniRust.Iris.TermE.term .Abort := by
            simp only [vec_index_shr_itree, hcond, ↓reduceDIte]
          rw [he_it, he_hi, wpWith_term_eq, wpWith_term_eq]; try exact BI.entails_refl
      ihave Hwp_shr := hwp_cast $$ Hwp
      have Hinb_b' : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3) := by
        rw [hH_b, hH_vec]
        exact placeInboundsFor_vecHiTyRelWithSem_wp H_T elemSz elemAl vecSem br hZst vecAl hlay_vec b.place
      icases Hinb_b' $$ Hinb_b with #Hinb_vec
      have hshr_hdr :
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt b.q b.place xs_hi ws b.u ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? b.u = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt b.q b.place xs_hi ws b.u := by
        iintro Hsh
        iunfold HiTyRel.shrHiPlace at Hsh
        icases Hsh with ⟨Hrel, Hsem⟩
        have hrel_hdr : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrRel γt b.q xs_hi ws b.u ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? b.u = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrRel γt b.q xs_hi ws b.u := by
          change vecShrRel H_T elemSz elemAl γt b.q xs_hi ws b.u ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? b.u = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            vecShrRel H_T elemSz elemAl γt b.q xs_hi ws b.u
          unfold vecShrRel
          cases extractVecFields? b.u with
          | none => iintro %hf; exact False.elim hf
          | some p0 =>
            rcases p0 with ⟨p_v, c_v, l_v⟩
            iintro ⟨%⟨hh, hlen⟩, Hrest⟩
            isplitr; · ipureintro; intro ptr cap len he; cases he; exact hh.2.2.2.2.2.2.2
            isplitr; · ipureintro; exact ⟨hh, hlen⟩
            iexact Hrest
        icases hrel_hdr $$ Hrel with ⟨%halign, Hrel'⟩
        isplitr; · ipureintro; exact halign
        iunfold HiTyRel.shrHiPlace; isplitl [Hrel']; { iexact Hrel' }; iexact Hsem
      icases hshr_hdr $$ Hshr_vec with ⟨%hptr_al, Hshr_vec⟩
      imodintro
      ihave Hds := Hcore $$ %b.q %b.place %xs_hi %ws %b.u %idx_u %Ψ_shr
      ihave Hargs := live_frame_args_pts_congr hfloc_eq.symm rfl rfl $$ Hargs
      iapply Hds $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([p0, p1])
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee)),
           (.Int idx_u.val, .Int (IntType.usizeTy T))])
        %callee_ret_ty [] [Hshr_vec Hpool_u Hwp_shr Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · iunfold vecIndexShrSpec
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
          iframe Hpool_u Hshr_vec Hinb_vec Hwp_shr
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold vecIndexShrSpec at Hpost
        icases Hpost with ⟨%ptr, %cap, %len, %hix, %hiw, %⟨hex, hrv, hpos_el, hinb_el⟩,
          Hpool_u', Hshr_el, #Hinb_el, Hclose, Hψ⟩
        irevert Hψ; dsimp only [Ψ_shr]; rw [dite_eq_left hix.2]; iintro Hψ
        ihave Hψ_res := Hψ $$ []
        · ipureintro; rfl
        let p_elem := elemPlace ptr elemSz idx_u.toNat
        iapply threadWP_fupd
        imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : ShrPlaceBind T GF Eff pc :=
          { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret,
            q := b.q, a_hi := xs_hi[idx_u.toNat]'hix.2,
            w := (ws[idx_u.toNat]'hiw).2, u := (ws[idx_u.toNat]'hiw).1 }
        let retCur : CallBindCursor T GF Eff pc :=
          { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
        let res_val := cast h_ret_out_shr (cast h_out_el_shr (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hix.2)))
        iapply Hcont $$ %rv %cth [] [Hψ_res Hpool_u' Hshr_el Hclose Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ_res]; · iexact Hψ_res
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [ownCallRetAndBacks_false_eq _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
            let res_el : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
            isplitl [Hshr_el]
            · have hget_f2 := List.Forall₂.getElem? hrel_xs_f2 idx_u.toNat
              have hlt_l1 : idx_u.toNat < xs_l1_tv.length := by
                have hl := List.Forall₂.length_eq hrel_xs_f2; omega
              rw [List.getElem?_eq_getElem hlt_l1, List.getElem?_eq_getElem hix.2] at hget_f2
              have hcar_eq :
                  (cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared)
                    (cast (by rw [hsigOut]) res_el)) = xs_l1_tv[idx_u.toNat]'hlt_l1 := by
                dsimp only [res_el, res_val, xs_l1_tv]; apply eq_of_heq
                refine (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
                  ((cast_heq h_ret_out_shr _).trans ((cast_heq h_out_el_shr _).trans ?_))))
                have : ∀ {α β : Type} (h : α = β) (l : List β) (i : Nat) (h1 : i < l.length)
                    (h2 : i < (cast (congrArg List h.symm) l).length),
                    HEq (l[i]'h1) ((cast (congrArg List h.symm) l)[i]'h2) := by rintro _ _ rfl _ _ _ _; rfl
                exact this hcar_tv pair_l1.1 idx_u.toNat _ _
              iapply (ownCallRet_ref_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                res_el rv b_ret H_T hres_T hsigOut rfl rfl ⟨hrv, rfl, by rw [hcar_eq]; exact hget_f2⟩)
              isplitr; · iexact Haddr_ret
              isplitl [Hshr_el]; · iexact Hshr_el
              rw [placeInboundsFor_elem_sized hlay_el]
              isplitr; · ipureintro; exact elemPlace_sizedBounds_of_header H_T hlay_el (hptr_al ptr cap len hex) idx_u.toNat hpos_el hinb_el
              iexact Hinb_el
            · unfold ShrReturnWands; rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hpool_s ⟨Hlist, _⟩
              have hlist_ret : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
              rw [hlist_ret, hshr_eq, hcomp_eq]
              have h_inp_emp : OwnOpaqueShrAdtInputs hvalid.ctx opaqueSpec binds γt (.free 0) = iprop(emp) := by
                unfold OwnOpaqueShrAdtInputs; rw [hcomp_eq]; rfl
              rw [h_inp_emp]
              icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
              imodintro; isplitl [Hpool_s]; { iexact Hpool_s }
              isplitl [Hclose Hshr_ret]
              · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                isplitr; · iexact Haddr_b
                have hback_shr :
                    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt b.q b.place xs_hi ws b.u ⊢@{IProp GF}
                      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                  have : ∀ (H₁ H₂ : HiTyRel T GF Eff pc) (h : H₁ = H₂) (a : H₁.HiTy) (w : H₁.ShrWit)
                      (a' : H₂.HiTy) (w' : H₂.ShrWit), HEq a a' → HEq w w' →
                      H₁.shrHiPlace γt b.q b.place a w b.u ⊢@{IProp GF}
                        H₂.shrHiPlace γt b.q b.place a' w' b.u := by
                    rintro _ _ rfl _ _ _ _ ha hw
                    cases eq_of_heq ha; cases eq_of_heq hw; exact BI.entails_refl
                  exact this (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) b.H_in
                    (hH_b.trans hH_vec).symm xs_hi ws b.a_hi b.w ha_heq.symm hw_heq.symm
                iapply hback_shr
                iapply Hclose
                iexact Hshr_ret
              · isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
                itrivial
          · iexact Hpool'

/-- Per-instantiation resolution witness bundle for `<Vec<T, Global> as Index<usize>>::index`
    and `<Vec<T, Global> as IndexMut<usize>>::index_mut` at a resolved monomorphized
    `mfn : MiniRust.Function`, bundling `H_T`, `H_vec`, `elemSz`/`elemAl` (`hlay_ctx_sz`, `hlay_el`),
    `vecSem`, `br`, `VecPopIdxBridgeRel`, `VecPopIdxEraseCompat`, and 2-argument `mfn.args = [a0, a1]`. -/
structure VecIndexInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (mfn : MiniRust.Function) : Type 2 where
  H_T         : HiTyRel T GF Eff pc
  H_vec       : HiTyRel T GF Eff pc
  hres_T      : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec    : hvalid.env.resolve? vecTy = some H_vec
  elemSz      : Size
  elemAl      : Align
  hlay_ctx_sz : (hvalid.ctx.layouts ⟨0, hnt⟩).size = elemSz.bytesNat
  hlay_el     : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)
  vecSem      : SemTyInterp T GF pc
  br          : VecSemBridge pc vecSem
  hZst        : elemSz.bytesNat = 0 → VecZstShareSpec H_T
  hH_vec      : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst
  vecAl       : Align
  hlay_vec    : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl)
  hbr_vec     : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
    (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
    (by rw [hH_vec]; rfl)
  her_vec     : VecPopIdxEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec
  a0          : LocalName
  a1          : LocalName
  hargs_fn    : mfn.args = [a0, a1]

/-- Package `<Vec<T, Global> as Index<usize>>::index(&'0 self, usize) -> &'0 T` as an `ExternFunCharon`
    with guarded `hCore` and `hResolved` parameterized by `VecIndexInstResolved`. -/
noncomputable def mkVecIndexExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))])
    (hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [.free 0])
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecIndexInstResolved vecTy hnt hvec_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (q : Qp) (p_v : MrPlace) (xs : List rw.H_T.HiTy) (ws : List (LLBCVal × rw.H_T.ShrWit))
            (u_vec : LLBCVal) (idx : Usize) (Ψ : rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn (vecIndexShrSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Immutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
              MSpecs TermPost q p_v xs ws u_vec idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecIndexInstResolved vecTy hnt hvec_car hvalid hadt mfn) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; pureShrOk := true
  fModel := vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (vecIndexShr_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy
      hsigIn hsigOut hnoMut hact hvec_nobor hnt hadt hvec_car rw.hres_T rw.hres_vec rw.elemSz rw.elemAl
      rw.hlay_ctx_sz rw.hlay_el rw.vecSem rw.br rw.hZst rw.hH_vec rw.vecAl rw.hlay_vec rw.hbr_vec binds mfn
      ⟨rw.a0, rw.a1, rw.hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

private def vecIndexMutSig (vecTy : SymTy) : SymFunSig :=
  { regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))],
    output := .ref (.free 0) (.typeVar 0) .Mut, outlives := [] }

private theorem vecIndexMutSig_activeRegions (vecTy : SymTy) :
    (vecIndexMutSig vecTy).activeRegions = [.free 0] := by
  dsimp only [SymFunSig.activeRegions, vecIndexMutSig]; decide

private theorem vecIndexMutSig_hasNonStaticMut (vecTy : SymTy) :
    (vecIndexMutSig vecTy).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature; rw [vecIndexMutSig_activeRegions]
  simp only [List.isEmpty_cons, Bool.not_false, List.any_cons, Bool.true_and, vecIndexMutSig]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

private theorem vecIndexMutSig_nestedInnerRegions (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false) :
    (vecIndexMutSig vecTy).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [vecIndexMutSig_activeRegions]; simp only [List.filter_cons, List.filter_nil, vecIndexMutSig]
  have hv := symTy_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) vecTy hvec_nobor
  have h0 : (SymTy.ref (.free 0) vecTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; simp [hv, hvec_nobor]
  have hu : (SymTy.scalar (.Integer (.Unsigned .Usize))).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have htv : (SymTy.typeVar 0).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have hout : (SymTy.ref (.free 0) (.typeVar 0) .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; simp [htv, show (SymTy.typeVar 0).hasBorrows = false by rw [SymTy.hasBorrows.eq_def]]
  simp [h0, hu, hout]

private theorem vecIndexMutSig_outlivesDagOrder (vecTy : SymTy) :
    (inferSigSlots (vecIndexMutSig vecTy)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]; rw [vecIndexMutSig_activeRegions]
  rw [show outlivesChildrenFor (vecIndexMutSig vecTy) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor vecIndexMutSig; rfl]
  rfl

private theorem vecIndexMutSig_directIn (vecTy : SymTy) :
    ((vecIndexMutSig vecTy).output.directMutSlotTysAt (.free 0)) = [.typeVar 0] := by
  unfold vecIndexMutSig; dsimp only; rw [SymTy.directMutSlotTysAt.eq_def]; simp [SymTy.eraseSlotTy.eq_def]

private theorem vecIndexMutSig_projIn (vecTy : SymTy) :
    ((vecIndexMutSig vecTy).output.projMutSlotTysAt (.free 0)) = [] := by
  unfold vecIndexMutSig; dsimp only; rw [SymTy.projMutSlotTysAt.eq_def]

private theorem vecIndexMutSig_directOut (vecTy : SymTy) :
    ((vecIndexMutSig vecTy).inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))) = [vecTy.eraseSlotTy] := by
  unfold vecIndexMutSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.directMutSlotTysAt.eq_def]; (conv => lhs; arg 2; rw [SymTy.directMutSlotTysAt.eq_def]); simp

private theorem vecIndexMutSig_projOut (vecTy : SymTy) :
    ((vecIndexMutSig vecTy).inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))) = [] := by
  unfold vecIndexMutSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.projMutSlotTysAt.eq_def]; (conv => lhs; arg 2; rw [SymTy.projMutSlotTysAt.eq_def]); simp

private theorem vecIndexMutSig_mainInSlotTys (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (vecIndexMutSig vecTy)) (.free 0) = [.typeVar 0] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  simp only [inferSigSlots, vecIndexMutSig_directIn, vecIndexMutSig_projIn,
    vecIndexMutSig_nestedInnerRegions vecTy hvec_nobor]
  simp [vecIndexMutSig]

private theorem vecIndexMutSig_mainOutSlotTys (vecTy : SymTy) (hvec_nobor : vecTy.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (vecIndexMutSig vecTy)) (.free 0) = [vecTy.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  simp only [inferSigSlots, vecIndexMutSig_directOut, vecIndexMutSig_projOut,
    vecIndexMutSig_nestedInnerRegions vecTy hvec_nobor]
  simp [vecIndexMutSig]

/-- Polymorphic Layer-1 `ITree` model for `<Vec<T, Global> as IndexMut<usize>>::index_mut(&'0 mut self, usize) -> &'0 mut T`:
    enforces `R4-P1-3` non-ZST guard (`(layouts ⟨0, hnt⟩).size > 0`) and bounds check (`idx.toNat < xs.length`),
    returning `(xs[idx], fun v' => pure (xs.set idx v'))` in-bounds and `TermE.term .Abort` otherwise. -/
noncomputable def vecIndexMutPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))],
      output := .ref (.free 0) (.typeVar 0) .Mut, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    have hcar_in : ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel =
        (List (tyCarriers ⟨0, hnt⟩) × Usize) := by
      simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_usize_adt,
        hvec_car tyCarriers constVals layouts dicts]
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize := cast hcar_in param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (tyCarriers ⟨0, hnt⟩ × (tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))) :=
      vec_index_mut_itree (layouts ⟨0, hnt⟩).size pair.1 pair.2
    have hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts vecTy.eraseSlotTy adtMap 64 =
        List (tyCarriers ⟨0, hnt⟩) := by
      let ctx0 : PolyTyCtx Eff krate fd := { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel }
      have h1 : ctx0.carrier vecTy.eraseSlotTy = ctx0.carrier vecTy :=
        ctx0.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
      simpa [ctx0, PolyTyCtx.carrier, hvec_car tyCarriers constVals layouts dicts] using h1
    have hcar_out : ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap aliasFuel =
        (tyCarriers ⟨0, hnt⟩ × (tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))) := by
      rw [ReturnAndBackTuple, hinf]; dsimp only; rw [hinfo_eq, hsig]
      change (if (vecIndexMutSig vecTy).hasNonStaticMutSignature then
        evalHiCarrier krate fd tyCarriers constVals dicts (vecIndexMutSig vecTy).output adtMap ×
        BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots (vecIndexMutSig vecTy)) adtMap
      else evalHiCarrier krate fd tyCarriers constVals dicts (vecIndexMutSig vecTy).output adtMap) = _
      rw [vecIndexMutSig_hasNonStaticMut vecTy]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [vecIndexMutSig_outlivesDagOrder vecTy]; dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (vecIndexMutSig vecTy)).sig.nestedInnerRegions = [] from
        vecIndexMutSig_nestedInnerRegions vecTy hvec_nobor]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [vecIndexMutSig_mainInSlotTys vecTy hvec_nobor, vecIndexMutSig_mainOutSlotTys vecTy hvec_nobor]
      simp [vecIndexMutSig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt, hcar_er]
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hcar_out.symm) it

/-- Lift `vecIndexMutSpec` (`<Vec<T, Global> as IndexMut<usize>>::index_mut`) directly into
    `OwnStateSpecs.aeneasPolyFnSpec` for `vecIndexMutPolyITreeModel`, covering both in-bounds mutable
    element borrows (`MainBackClosureSpec` updating `Vec<T>` via `List.set`) and ZST/OOB panics
    (`TermPost .Abort`). -/
theorem vecIndexMut_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))],
      output := .ref (.free 0) (.typeVar 0) .Mut, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig) (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec) (elemSz : Size) (elemAl : Align)
    (hlay_ctx_sz : (hvalid.ctx.layouts ⟨0, hnt⟩).size = elemSz.bytesNat)
    (hsized_el : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) (vecAl : Align)
    (hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl))
    (hbr_vec : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
      (by simpa [PolyTyCtx.carrier, hadt, evalHiCarrier_typeVar_adt hnt] using
        hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
      (by rw [hH_vec]; rfl))
    (her_vec : VecPopIdxEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (idx : Usize)
        (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost func (vecIndexMutSpec H_T elemSz elemAl vecSem br hZst
        (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3) MSpecs TermPost p_v xs v_vec idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car) binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact vecIndexMutSig_hasNonStaticMut vecTy
  have hact_eq : info.sig.activeRegions = [.free 0] := by
    rw [hsig]; exact vecIndexMutSig_activeRegions vecTy
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact vecIndexMutSig_outlivesDagOrder vecTy
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (vecIndexMutSig vecTy).nestedInnerRegions.contains (.free 0) = false
    rw [vecIndexMutSig_nestedInnerRegions vecTy hvec_nobor]; rfl
  have hsized_vec : vecSem.resolvedTy.pointee.layout.isSized = true := by
    have hlay2 := hlay_vec.symm.trans vecSem.tyWf.layout_eq
    have hpt : vecSem.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) vecAl :=
      (Option.some.inj hlay2).symm
    rw [hpt]; simp [LayoutStrategy.isSized]
  have hmk_vec : H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hlay2 := hlay_vec.symm.trans vecSem.tyWf.layout_eq
    have hpt : H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) vecAl := by
      rw [hH_vec]; exact (Option.some.inj hlay2).symm
    rw [hpt]; rfl
  have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    simpa [PolyTyCtx.carrier, hadt] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
  have hcar_tv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
    simp [PolyTyCtx.carrier, evalHiCarrier_typeVar_adt hnt]
  have hcar_vec_tv : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by
    rw [hcar_vec, hcar_tv]
  have hcar_er : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
      vecTy.eraseSlotTy adtMap 64 = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    have h1 : hvalid.ctx.carrier vecTy.eraseSlotTy = hvalid.ctx.carrier vecTy :=
      hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)
    rw [hcar_vec] at h1; simpa [PolyTyCtx.carrier, hadt] using h1
  have hHi_vec : H_vec.HiTy = List H_T.HiTy := by rw [hH_vec]; rfl
  have hmi : mainInSlotTysAt info (.free 0) = [.typeVar 0] := by
    rw [hinfo_eq, hsig]; exact vecIndexMutSig_mainInSlotTys vecTy hvec_nobor
  have hmo : mainOutSlotTysAt info (.free 0) = [vecTy.eraseSlotTy] := by
    rw [hinfo_eq, hsig]; exact vecIndexMutSig_mainOutSlotTys vecTy hvec_nobor
  have hdir_in : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
    rw [hsig]; change ((vecIndexMutSig vecTy).output.directMutSlotTysAt (.free 0)).length = 1; rw [vecIndexMutSig_directIn]; rfl
  have hproj_in : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
    rw [hsig]; change ((vecIndexMutSig vecTy).output.projMutSlotTysAt (.free 0)).length = 0; rw [vecIndexMutSig_projIn]; rfl
  have hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
    rw [hsig]; change ((vecIndexMutSig vecTy).inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1; rw [vecIndexMutSig_directOut]; rfl
  have hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
    rw [hsig]; change ((vecIndexMutSig vecTy).inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0; rw [vecIndexMutSig_projOut]; rfl
  have hb_mut : (SymTy.ref (.free 0) vecTy .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hb_us : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hne_er : (RegionVar.free 0 == .erased) = false := rfl
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  have hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))] := by rw [hsig]
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut := by rw [hsig]
  let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize := cast (by
    simp [hsig, List.map, rightProdType, PolyTyCtx.carrier, evalHiCarrier_ref_adt, evalHiCarrier_usize_adt,
      hadt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts]) binds.a_args
  let args_raw : rightProdType ([SymTy.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))].map hvalid.ctx.carrier) :=
    cast (by rw [hsigIn]) binds.a_args
  let args_pair : hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) ×
      hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := args_raw
  have hA : hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
    rw [hvalid.ctx.carrier_ref, hcar_vec]
  have hB : hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) = Usize := by simp [PolyTyCtx.carrier, evalHiCarrier_usize_adt]
  have hpair_prod : pair_l1 = cast (congr (congrArg Prod hA) hB) args_pair := by
    dsimp only [pair_l1, args_pair, args_raw]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  have hcomp := prod_cast_components hA hB args_pair; rw [← hpair_prod] at hcomp
  have hown_rw := ownCallArgs_congr_sigInputs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt args
    binds.toCursor info.sig.inputs [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))] hsigIn binds.a_args
  have hown_ent :
      OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args ⊢@{IProp GF}
        let (ok₂, cur_rem₂) :=
          popCallValListBindsVal hvalid.ctx opaqueSpec γt false
            [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))]
            [⟨.ref (.free 0) vecTy .Mut, args_pair.1⟩, ⟨.scalar (.Integer (.Unsigned .Usize)), args_pair.2⟩]
            binds.toCursor
        iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
            cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
            cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
          ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
            [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))]
            [⟨.ref (.free 0) vecTy .Mut, args_pair.1⟩, ⟨.scalar (.Integer (.Unsigned .Usize)), args_pair.2⟩]
            args binds.toCursor) := by
    dsimp only [OwnCallArgs]
    change _ ⊢@{IProp GF}
      let (ok₂, cur_rem₂) :=
        popCallValListBindsVal hvalid.ctx opaqueSpec γt false
          [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))]
          (unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))] args_raw)
          binds.toCursor
      iprop(⌜ok₂ = true ∧ ∀ ρ, cur_rem₂.mutBinds ρ = [] ∧ cur_rem₂.nestedMutBinds ρ = [] ∧
          cur_rem₂.shrBinds ρ = [] ∧ cur_rem₂.compoundShrBinds ρ = [] ∧
          cur_rem₂.projMutBinds ρ = [] ∧ cur_rem₂.nestedProjMutBinds ρ = []⌝ ∗
        ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt 32 false
          [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))]
          (unpackRightProd hvalid.ctx [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))] args_raw)
          args binds.toCursor)
    rw [hown_rw]
  icases hown_ent $$ HownArgs with ⟨%hrem, Harg_list⟩
  icases (ownCallValListCore_twoArgs_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt
    (.ref (.free 0) vecTy .Mut) (.scalar (.Integer (.Unsigned .Usize)))
    args_pair.1 args_pair.2 hb_us args binds.toCursor) $$ Harg_list with
    ⟨%mv₀, %ty₀, %mv₁, %ty₁, %hargs_eq, Harg_v, Harg_us⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        γt (.free 0) vecTy _ mv₀ ty₀ binds.toCursor cur₁ hne0 hvec_nobor hpop) $$ Harg_v with %hf
      exact False.elim hf
    | some b =>
      icases (ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
        γt (.free 0) vecTy _ mv₀ ty₀ binds.toCursor cur₁ b hne0 hvec_nobor hpop hres_vec) $$ Harg_v with
        ⟨%v_vec, %xs_hi_raw, %⟨hmv₀, hty₀, hal_b, her_b, hb_nb, hH_b, hrel_xs⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv₀; subst hty₀
      icases (vecIdx_unpack_usize_arg hvalid.env hvalid.ctx hvalid.bridge γt args_pair.2 mv₁ ty₁) $$ Harg_us with
        ⟨%idx_u, %⟨hty₁, hmv₁, hidx_val_eq⟩⟩
      subst hty₁; subst hmv₁
      have hidx_eq_l1 : idx_u = pair_l1.2 := by
        have hcast_u : cast (hvalid.ctx.carrier_uint .Usize) args_pair.2 = pair_l1.2 := by
          have := hcomp.2
          apply eq_of_heq; refine (cast_heq _ _).trans ?_; rw [this]; exact (cast_heq _ _).symm
        rw [hcast_u] at hidx_val_eq
        exact (UScalar.eq_iff_val_eq idx_u pair_l1.2).mpr hidx_val_eq.symm
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧ cur₁.shrBinds r = [] := by
        rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
        dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal.eq_def] at hrem; simp only [hb_us, Bool.not_false] at hrem
        rw [popCallValListBindsVal.eq_def] at hrem
        exact fun r => ⟨(hrem.2 r).1, (hrem.2 r).2.1, (hrem.2 r).2.2.1⟩
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
        rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
        dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
        rw [popCallValBindsVal.eq_def] at hrem; simp only [hb_us, Bool.not_false] at hrem
        rw [popCallValListBindsVal.eq_def] at hrem
        have hc := (hrem.2 (.free 0)).2.2.2.1
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hl : binds.mutBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hc
      obtain ⟨hmut_eq, hnest_eq, hshr_eq⟩ := popCallMutBind_singleton_inv binds hpop hrem'
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      ihave Hargs := live_frame_args_pts_congr hfloc_eq rfl rfl $$ Hargs
      rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_vec_ptr_meta_nz_of_frame_args2_fst .Mutable H_vec.semInterp.resolvedTy.pointee hmk_vec
          callee_fr a0 a1 p0 p1 b.place (.Int idx_u.val, .Int (IntType.usizeTy T))) $$
          Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      let xs_hi : List H_T.HiTy := cast hHi_vec xs_hi_raw
      let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := cast (congrArg List hcar_tv.symm) pair_l1.1
      have hrel_xs_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T) xs_l1_tv xs_hi := by
        have hc := (hbr_vec (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) args_pair.1) xs_hi_raw).mp hrel_xs
        have heq_l : cast hcar_vec_tv (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) args_pair.1) = xs_l1_tv := by
          dsimp only [xs_l1_tv]
          have h1 : HEq (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut) args_pair.1) pair_l1.1 := by
            refine (cast_heq _ _).trans ?_; rw [hcomp.1]; exact (cast_heq _ _).symm
          exact eq_of_heq ((cast_heq _ _).trans (h1.trans (cast_heq _ _).symm))
        rw [heq_l] at hc; exact hc
      have hlen_xs : pair_l1.1.length = xs_hi.length := by
        have hl := List.Forall₂.length_eq hrel_xs_f2
        have hlen_l : xs_l1_tv.length = pair_l1.1.length := by
          dsimp only [xs_l1_tv]
          exact (show ∀ {α β : Type} (h : α = β) (l : List β), (cast (congrArg List h.symm) l).length = l.length from by
            rintro _ _ rfl _; rfl) hcar_tv pair_l1.1
        rw [← hlen_l, hl]
      have hpair_in_eq : (cast (by simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt,
            evalHiCarrier_usize_adt, hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts])
          (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) = pair_l1 := by
        dsimp only [pair_l1]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
      have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        unfold ReturnAndBackTuple; rw [hinf]; dsimp only
        have hc := congrFun (vec_carrier_adtMap_eq hvalid hadt) info.sig.output
        unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
      have hcar_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (hvalid.ctx.tyCarriers ⟨0, hnt⟩ × (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) := by
        rw [ReturnAndBackTuple, hinf]; dsimp only; rw [hinfo_eq, hsig]
        change (if (vecIndexMutSig vecTy).hasNonStaticMutSignature then
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (vecIndexMutSig vecTy).output adtMap ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (inferSigSlots (vecIndexMutSig vecTy)) adtMap
        else evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (vecIndexMutSig vecTy).output adtMap) = _
        rw [vecIndexMutSig_hasNonStaticMut vecTy]; dsimp only [↓reduceIte, BackClosureTuple]
        rw [vecIndexMutSig_outlivesDagOrder vecTy]; dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (vecIndexMutSig vecTy)).sig.nestedInnerRegions = [] from vecIndexMutSig_nestedInnerRegions vecTy hvec_nobor]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [vecIndexMutSig_mainInSlotTys vecTy hvec_nobor, vecIndexMutSig_mainOutSlotTys vecTy hvec_nobor]
        simp [vecIndexMutSig, List.map, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt adtMap, hcar_er]
      let cl_mut : BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) hvalid.ctx.adtMap :=
        cast (by rw [hmi, hmo]; dsimp only [BackSlotClosure, List.map, rightProdType]
                 simp [evalHiCarrier_typeVar_adt hnt adtMap, hadt] at hcar_er ⊢; rw [hcar_er])
          (fun (x' : hvalid.ctx.tyCarriers ⟨0, hnt⟩) => (pure (pair_l1.1.set idx_u.toNat x') :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
      let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
        cast (by dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                 exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl_mut
      have h_out_el : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref, hcar_tv]
      have h_pair_out : (hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap) =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by rw [hmut_true]; rfl
      let Ψ_mut : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF := fun pair_hi =>
        if hix : idx_u.toNat < xs_hi.length then
          iprop(⌜pair_hi.1 = xs_hi[idx_u.toNat]'hix⌝ -∗ binds.Ψ (cast h_pair_out (cast h_out_el (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hix)), bk_raw)))
        else iprop(False)
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree elemSz.bytesNat xs_hi idx_u) Ψ_mut := by
        by_cases hcond : 0 < elemSz.bytesNat ∧ idx_u.toNat < xs_hi.length
        · have hcond_l1 : 0 < (hvalid.ctx.layouts ⟨0, hnt⟩).size ∧ pair_l1.2.toNat < pair_l1.1.length := by
            rw [hlay_ctx_sz, hlen_xs, ← hidx_eq_l1]; exact hcond
          let res_val := cast h_pair_out
            (cast h_out_el (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hcond.2)), bk_raw)
          have he_it :
              (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
                  hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              Pure.pure res_val := by
            unfold vecIndexMutPolyITreeModel; dsimp only; rw [hpair_in_eq]
            rw [vec_index_mut_itree_inBounds (hvalid.ctx.layouts ⟨0, hnt⟩).size pair_l1.1 pair_l1.2 hcond_l1.1 hcond_l1.2]
            rw [itree_cast_eq_pure hcar_out.symm, itree_cast_eq_pure hT_out]
            refine congrArg Pure.pure ?_; apply eq_of_heq
            have h_raw_heq :
                HEq (pair_l1.1[pair_l1.2.toNat]'hcond_l1.2,
                    fun (v' : hvalid.ctx.tyCarriers ⟨0, hnt⟩) =>
                      (Pure.pure (pair_l1.1.set pair_l1.2.toNat v') :
                        _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
                  res_val := by
              dsimp only [res_val]
              have hfst : HEq (pair_l1.1[pair_l1.2.toNat]'hcond_l1.2)
                  (cast h_out_el (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hcond.2))) := by
                have : HEq (pair_l1.1[pair_l1.2.toNat]'hcond_l1.2)
                    (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hcond.2)) := by
                  have hget : ∀ (i j : Usize) (hi : i.toNat < pair_l1.1.length) (hj : j.toNat < pair_l1.1.length),
                      i = j → HEq (pair_l1.1[i.toNat]'hi) (pair_l1.1[j.toNat]'hj) := by
                    rintro _ _ _ _ rfl; rfl
                  exact hget pair_l1.2 idx_u _ _ hidx_eq_l1.symm
                exact this.trans (cast_heq _ _).symm
              have hsnd : HEq (fun (v' : hvalid.ctx.tyCarriers ⟨0, hnt⟩) =>
                  (Pure.pure (pair_l1.1.set pair_l1.2.toNat v') :
                    _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) bk_raw := by
                dsimp only [bk_raw, cl_mut]; rw [hidx_eq_l1]
                exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
              have : ∀ {A B A' B' : Type} (a : A) (a' : A') (b : B) (b' : B'),
                  HEq a a' → HEq b b' → HEq (a, b) (a', b') := by
                intro A B A' B' a a' b b' ha' hb'; cases ha'; cases hb'; rfl
              exact (this _ _ _ _ hfst hsnd).trans (cast_heq h_pair_out _).symm
            exact (cast_heq hT_out _).trans ((cast_heq hcar_out.symm _).trans h_raw_heq)
          rw [he_it, vec_index_mut_itree_inBounds elemSz.bytesNat xs_hi idx_u hcond.1 hcond.2,
            wpWith_pure, wpWith_pure]
          iintro Hψ; imod Hψ; imodintro
          dsimp only [Ψ_mut]; rw [dite_eq_left hcond.2]; iintro _; iexact Hψ
        · have hnot_l1 : ¬ (0 < (hvalid.ctx.layouts ⟨0, hnt⟩).size ∧ pair_l1.2.toNat < pair_l1.1.length) := by
            rw [hlay_ctx_sz, hlen_xs, ← hidx_eq_l1]; exact hcond
          have he_it :
              (cast (vec_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
                  hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (vec_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              MiniRust.Iris.TermE.term .Abort := by
            unfold vecIndexMutPolyITreeModel; dsimp only; rw [hpair_in_eq]
            simp only [vec_index_mut_itree, hnot_l1, ↓reduceDIte]
            rw [itree_cast_eq_term hcar_out.symm, itree_cast_eq_term hT_out]
          have he_hi : vec_index_mut_itree (Eff := Eff) elemSz.bytesNat xs_hi idx_u =
              MiniRust.Iris.TermE.term .Abort := by
            simp only [vec_index_mut_itree, hcond, ↓reduceDIte]
          rw [he_it, he_hi, wpWith_term_eq, wpWith_term_eq]; try exact BI.entails_refl
      ihave Hwp_mut := hwp_cast $$ Hwp
      have Hown_b' : H_vec.ownHiPlace γt b.place xs_hi_raw v_vec ⊢@{IProp GF}
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec := by
        dsimp only [xs_hi]; subst hH_vec; exact BI.entails_refl
      have Hinb_b' : PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3) := by
        rw [hH_vec]
        exact placeInboundsFor_vecHiTyRelWithSem_wp H_T elemSz elemAl vecSem br hZst vecAl hlay_vec b.place
      icases Hown_b' $$ Hown_b with Hown_vec
      icases Hinb_b' $$ Hinb_b with #Hinb_vec
      have hown_hdr :
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt b.place xs_hi v_vec := by
        iintro Ho
        iunfold HiTyRel.ownHiPlace at Ho
        icases Ho with ⟨Hrel, Hsem⟩
        have hrel_hdr : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownRel γt xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownRel γt xs_hi v_vec := by
          change vecOwnRel H_T elemSz elemAl γt xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            vecOwnRel H_T elemSz elemAl γt xs_hi v_vec
          unfold vecOwnRel
          cases extractVecFields? v_vec with
          | none => iintro %hf; exact False.elim hf
          | some p0 =>
            rcases p0 with ⟨p_v, c_v, l_v⟩
            iintro ⟨%hh, Hrest⟩
            isplitr; · ipureintro; intro ptr cap len he; cases he; exact hh.2.2.2.2.2.2.2
            isplitr; · ipureintro; exact hh
            iexact Hrest
        icases hrel_hdr $$ Hrel with ⟨%halign, Hrel'⟩
        isplitr; · ipureintro; exact halign
        iunfold HiTyRel.ownHiPlace; isplitl [Hrel']; { iexact Hrel' }; iexact Hsem
      icases hown_hdr $$ Hown_vec with ⟨%hptr_al, Hown_vec⟩
      ihave Hdm := Hcore $$ %b.place %xs_hi %v_vec %idx_u %Ψ_mut
      ihave Hargs := live_frame_args_pts_congr hfloc_eq.symm rfl rfl $$ Hargs
      iapply Hdm $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([p0, p1])
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee)),
           (.Int idx_u.val, .Int (IntType.usizeTy T))])
        %callee_ret_ty [] [Hown_vec Hpool_u Hwp_mut Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · iunfold vecIndexMutSpec
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
          iframe Hpool_u Hown_vec Hinb_vec Hwp_mut
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold vecIndexMutSpec at Hpost
        icases Hpost with ⟨%ptr, %cap, %len, %v_i, %hix, %⟨hex, hrv, hpos_el, hinb_el⟩,
          Hpool_u', Hown_el, #Hinb_el, Hclose, Hψ⟩
        irevert Hψ; dsimp only [Ψ_mut]; rw [dite_eq_left hix.2]; iintro Hψ
        ihave Hψ_res := Hψ $$ []
        · ipureintro; rfl
        let p_elem := elemPlace ptr elemSz idx_u.toNat
        iapply threadWP_fupd
        imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : MutPlaceBind T GF Eff pc :=
          { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret }
        let retCur : CallBindCursor T GF Eff pc :=
          { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
        let res_val := cast h_pair_out
          (cast h_out_el (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hix.2)), bk_raw)
        iapply Hcont $$ %rv %cth [] [Hψ_res Hpool_u' Hown_el Hclose Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ_res]; · iexact Hψ_res
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [ownCallRetAndBacks_true_eq _ _ _ _ _ _ _ _ _ _ hmut_true]; dsimp only
            let res_pair : hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
              cast (by rw [hmut_true]; rfl) res_val
            have hp_id : res_pair =
                (cast h_out_el (pair_l1.1[idx_u.toNat]'(by rw [hlen_xs]; exact hix.2)), bk_raw) := by
              dsimp only [res_pair, res_val]; apply eq_of_heq; exact (cast_heq _ _).trans (cast_heq _ _)
            isplitl [Hown_el]
            · have hget_f2 := List.Forall₂.getElem? hrel_xs_f2 idx_u.toNat
              have hlt_l1 : idx_u.toNat < xs_l1_tv.length := by
                have hl := List.Forall₂.length_eq hrel_xs_f2; omega
              rw [List.getElem?_eq_getElem hlt_l1, List.getElem?_eq_getElem hix.2] at hget_f2
              have hcar_eq :
                  (cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut)
                    (cast (by rw [hsigOut]) res_pair.1)) =
                  xs_l1_tv[idx_u.toNat]'hlt_l1 := by
                rw [congrArg Prod.fst hp_id]; dsimp only [xs_l1_tv]; apply eq_of_heq
                have : ∀ {α β : Type} (h : α = β) (l : List β) (i : Nat) (h1 : i < l.length)
                    (h2 : i < (cast (congrArg List h.symm) l).length),
                    HEq (l[i]'h1) ((cast (congrArg List h.symm) l)[i]'h2) := by rintro _ _ rfl _ _ _ _; rfl
                exact (cast_heq _ _).trans ((cast_heq _ _).trans
                  ((cast_heq h_out_el _).trans (this hcar_tv pair_l1.1 idx_u.toNat _ _)))
              iapply (ownCallRet_ref_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                res_pair.1 rv b_ret H_T hres_T hsigOut rfl rfl v_i (xs_hi[idx_u.toNat]'hix.2)
                ⟨hrv, rfl, by rw [hcar_eq]; exact hget_f2⟩)
              isplitr; · iexact Haddr_ret
              isplitl [Hown_el]; · iexact Hown_el
              rw [placeInboundsFor_elem_sized hlay_el]
              isplitr; · ipureintro; exact elemPlace_sizedBounds_of_header H_T hlay_el (hptr_al ptr cap len hex) idx_u.toNat hpos_el hinb_el
              iexact Hinb_el
            isplitl [Hclose]
            · have hbk_cast :
                  res_pair.2 =
                  cast (by
                    dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                    exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl_mut := by
                rw [congrArg Prod.snd hp_id]
              iapply (backTupleSpec_singleton_free0 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost binds
                retCur {} γt hdag_eq hno_ni res_pair.2 cl_mut hbk_cast)
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in %Ψ_back Hpool_b Hmain_in Hwp_back
              have hret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
              have hret_nest : retCur.nestedMutBinds (.free 0) = [] := rfl
              let a_t : hvalid.ctx.carrier (.typeVar 0) := cast (by rw [hmi]; simp [rightProdType]) a_in
              have hu_in_helper : ∀ (mi : List SymTy) (hmi' : mi = [.typeVar 0])
                  (a : rightProdType (mi.map hvalid.ctx.carrier)),
                  OwnMainSlotTuple hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt (.free 0) 1 0 0 [] [] [b_ret] [] [] []
                    (fun _ _ _ => iprop(emp)) (unpackRightProd hvalid.ctx mi a) ⊢@{IProp GF}
                    OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_ret (.typeVar 0)
                      (cast (by rw [hmi']; simp [rightProdType]) a)
                      (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec := by
                rintro _ rfl a
                dsimp only [unpackRightProd, OwnMainSlotTuple, List.take, List.drop, OwnMutBindSlotsExact, cast_eq]
                iintro ⟨⟨Hp, _⟩, _⟩; iexact Hp
              have hmut_unpack :
                  OwnMainSlotTuple hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt (.free 0)
                    (info.sig.output.directMutSlotTysAt (.free 0)).length
                    (info.sig.output.projMutSlotTysAt (.free 0)).length
                    (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length
                    (info.sig.output.projMutOrigAdtTysAt (.free 0))
                    (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.output.nestedMutOrigInnerTysAt (.free 0) else [])
                    (retCur.mutBinds (.free 0)) (retCur.projMutBinds (.free 0))
                    (retCur.nestedMutBinds (.free 0)) (retCur.nestedProjMutBinds (.free 0))
                    (fun _ _ _ => iprop(emp))
                    (unpackRightProd hvalid.ctx (mainInSlotTysAt info (.free 0)) a_in) ⊢@{IProp GF}
                    OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_ret (.typeVar 0) a_t
                      (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec := by
                have hproj_orig : info.sig.output.projMutOrigAdtTysAt (.free 0) = [] := by
                  rw [hsigOut, SymTy.projMutOrigAdtTysAt.eq_def]
                rw [hdir_in, hproj_in, hno_ni, hret_mut, hret_nest, hproj_orig]
                have hrp : retCur.projMutBinds (.free 0) = [] := rfl
                have hrnp : retCur.nestedProjMutBinds (.free 0) = [] := rfl
                rw [hrp, hrnp]
                exact hu_in_helper (mainInSlotTysAt info (.free 0)) hmi a_in
              have h_own_unpack : OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_ret (.typeVar 0) a_t
                    (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec ⊢@{IProp GF}
                  ∃ (v_in' : LLBCVal) (a_hi' : H_T.HiTy),
                    ⌜hvalid.bridge.rel (.typeVar 0) H_T hres_T a_t a_hi'⌝ ∗ H_T.ownHiPlace γt b_ret.place a_hi' v_in' := by
                unfold OwnMutBindPlace; dsimp only; split
                · rename_i H_b hres_b
                  have hH_b : H_b = H_T := by rw [hres_T] at hres_b; cases hres_b; rfl
                  subst hH_b
                  have he_tv : (SymTy.typeVar 0).eraseSlotTy = b_ret.innerTy.eraseSlotTy := rfl
                  rw [dite_eq_left he_tv]
                  iintro ⟨%v_in', %a_hi', %⟨_, hrel'⟩, _, Hown', _⟩
                  iexists v_in', a_hi'; isplitr; · ipureintro; simpa using hrel'
                  iexact Hown'
                · rename_i hnone; rw [hres_T] at hnone; cases hnone
              icases hmut_unpack $$ Hmain_in with Hpl_t
              icases h_own_unpack $$ Hpl_t with ⟨%v_in', %a_hi', %hrel', Hown_t'⟩
              ihave Hvec_new := Hclose $$ %a_hi' %v_in' Hown_t'
              let a_t_raw : hvalid.ctx.tyCarriers ⟨0, hnt⟩ := cast hcar_tv a_t
              let next_l1_raw : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := pair_l1.1.set idx_u.toNat a_t_raw
              let next_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := pair_l1.1.map (cast hcar_tv.symm) |>.set idx_u.toNat a_t
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er])
                  next_l1_raw
              have h_AB : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
                  rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) := by
                rw [hmi]; dsimp only [List.map, rightProdType]; exact hcar_tv.symm
              have h_CD : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
                  rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) := by
                rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er]
              have hcl_eq : (cl_mut a_in) = pure a_out := by
                have hcast_fn :
                    ∀ {A B C D : Type} (hAB : A = B) (hCD : C = D)
                      (hfn : (A → _root_.ITree.ITree (termE ⊕ₑ Eff) C) =
                        (B → _root_.ITree.ITree (termE ⊕ₑ Eff) D))
                      (f : A → _root_.ITree.ITree (termE ⊕ₑ Eff) C) (b : B),
                      cast hfn f b =
                        cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hCD) (f (cast hAB.symm b)) := by
                  rintro _ _ _ _ rfl rfl _ f b; rfl
                dsimp only [cl_mut]
                rw [hcast_fn h_AB h_CD]
                rw [itree_cast_eq_pure h_CD]
                refine congrArg Pure.pure ?_; apply eq_of_heq
                have h_at : cast h_AB.symm a_in = a_t_raw := by
                  dsimp only [a_t_raw, a_t]
                  apply eq_of_heq
                  exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
                rw [h_at]
              irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
              imod Hwp_back with Hψ_back
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_back]
              · have hnext_eq : next_l1_tv = cast (congrArg List hcar_tv.symm) next_l1_raw := by
                  dsimp only [next_l1_tv, next_l1_raw, a_t_raw]
                  have : ∀ {α β : Type} (h : α = β) (l : List β) (i : Nat) (x : α),
                      (l.map (cast h.symm)).set i x = cast (congrArg List h.symm) (l.set i (cast h x)) := by
                    rintro α _ rfl l i x
                    have hci : (fun y : α => cast (Eq.symm (rfl : α = α)) y) = id := funext (fun _ => rfl)
                    have hci2 : (cast (congrArg List (Eq.symm (rfl : α = α)))) = id := funext (fun _ => rfl)
                    change (l.map (fun y => cast (Eq.symm (rfl : α = α)) y)).set i x = _
                    rw [hci, List.map_id, hci2]; rfl
                  exact this hcar_tv pair_l1.1 idx_u.toNat a_t
                have h_out_list : unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨vecTy.eraseSlotTy,
                      cast ((hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans
                        hcar_vec_tv).symm next_l1_tv⟩] := by
                  rw [hnext_eq]
                  have h_unp_out : ∀ (mo : List SymTy) (_ : mo = [vecTy.eraseSlotTy])
                      (v : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                      (hv : rightProdType (mo.map hvalid.ctx.carrier) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                      (hv2 : hvalid.ctx.carrier vecTy.eraseSlotTy = List (hvalid.ctx.carrier (.typeVar 0))),
                      unpackRightProd hvalid.ctx mo (cast hv.symm v) =
                        [⟨vecTy.eraseSlotTy, cast hv2.symm (cast (congrArg List hcar_tv.symm) v)⟩] := by
                    rintro _ rfl v hv hv2; simp [unpackRightProd]
                  exact h_unp_out (mainOutSlotTysAt info (.free 0)) hmo next_l1_raw
                    (by rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er])
                    ((hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_idem vecTy)).trans hcar_vec_tv)
                have hrel_next : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
                    next_l1_tv (xs_hi.set idx_u.toNat a_hi') := by
                  have hxs_eq_tv : xs_l1_tv = pair_l1.1.map (cast hcar_tv.symm) := by
                    dsimp only [xs_l1_tv]
                    have : ∀ {α β : Type} (h : α = β) (l : List β),
                        cast (congrArg List h.symm) l = l.map (cast h.symm) := by
                      rintro α _ rfl l
                      have hci : (fun y : α => cast (Eq.symm (rfl : α = α)) y) = id := funext (fun _ => rfl)
                      change cast (congrArg List (Eq.symm (rfl : α = α))) l = l.map (fun y => cast (Eq.symm (rfl : α = α)) y)
                      rw [hci, List.map_id, cast_eq]
                    exact this hcar_tv pair_l1.1
                  rw [hxs_eq_tv] at hrel_xs_f2
                  have hset := List.Forall₂.set hrel' hrel_xs_f2 idx_u.toNat
                  exact hset
                dsimp only [OwnMainSlotTuple]
                have hproj_orig_out : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] := by
                  simp only [hsigIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rw [SymTy.projMutOrigAdtTysAt.eq_def]; simp
                  rw [SymTy.projMutOrigAdtTysAt.eq_def]
                have hbp : binds.projMutBinds (.free 0) = [] := by
                  rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
                  rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
                  dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
                  rw [popCallValBindsVal.eq_def] at hrem; simp only [hb_us, Bool.not_false] at hrem
                  rw [popCallValListBindsVal.eq_def] at hrem
                  have hp := (hrem.2 (.free 0)).2.2.2.2.1
                  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                  cases hl : binds.mutBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hp
                have hbnp : binds.nestedProjMutBinds (.free 0) = [] := by
                  rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
                  rw [popCallValBindsVal_ref_mut_borrowFree hvalid.ctx opaqueSpec γt hne0 hvec_nobor, hpop] at hrem
                  dsimp only at hrem; rw [popCallValListBindsVal.eq_def] at hrem; simp only [↓reduceDIte, cast_eq] at hrem
                  rw [popCallValBindsVal.eq_def] at hrem; simp only [hb_us, Bool.not_false] at hrem
                  rw [popCallValListBindsVal.eq_def] at hrem
                  have hp := (hrem.2 (.free 0)).2.2.2.2.2
                  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                  cases hl : binds.mutBinds (.free 0) <;> rw [hl] at hpop <;> cases hpop; exact hp
                rw [hdir_out, hproj_out, hno_ni, hmut_eq, hnest_eq, h_out_list, hproj_orig_out, hbp, hbnp]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.take_zero,
                  List.take_succ_cons, List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact,
                  OwnNestedMutSlotsExact]
                isplitl [Hvec_new]
                · isplitl [Hvec_new]
                  · iapply (ownMutBindPlace_vec_typeVar_of_vecHiTyRel hvalid.env hvalid.ctx hvalid.bridge γt
                      vecTy H_T H_vec elemSz elemAl vecSem br hZst hH_vec hsized_vec
                      hres_T hres_vec hcar_vec_tv hHi_vec hbr_vec her_vec b her_b hb_nb hH_b hal_b
                      v_vec next_l1_tv (xs_hi.set idx_u.toNat a_hi') hrel_next
                      (fun r => binds.shrBinds r ++ retCur.shrBinds r) (fun _ _ _ _ => iprop(emp)) opaqueSpec)
                    isplitr; · iexact Haddr_b
                    isplitl [Hvec_new]; · iexact Hvec_new
                    have hinb_sz_eq : PlaceInboundsFor H_vec b.place =
                        iprop(⌜SizedPlaceAddrBounds T b.place ((Target.ptrSize T).mulNat 3) vecAl⌝ ∗
                          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3)) := by
                      rw [hH_vec]; exact PlaceInboundsFor_sized hlay_vec
                    have hsb : PlaceInboundsFor H_vec b.place ⊢@{IProp GF}
                        ⌜SizedPlaceAddrBounds T b.place ((Target.ptrSize T).mulNat 3) vecAl⌝ := by
                      rw [hinb_sz_eq]; iintro ⟨%hsb, _⟩; ipureintro; exact hsb
                    icases hsb $$ Hinb_b with %hsb_b
                    subst hH_vec; rw [PlaceInboundsFor_sized hlay_vec]
                    isplitr; · ipureintro; exact hsb_b
                    iexact Hinb_vec
                  · itrivial
                · isplitr; · itrivial
                  isplitr; · itrivial
                  itrivial
              · iexact Hψ_back
            · unfold ShrReturnWands; rw [hact_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hpool_s _
              have h_inp_emp : OwnOpaqueShrAdtInputs hvalid.ctx opaqueSpec binds γt (.free 0) = iprop(emp) := by
                unfold OwnOpaqueShrAdtInputs; rw [hcomp_eq]; rfl
              rw [hshr_eq, hcomp_eq, h_inp_emp]
              imodintro; isplitl [Hpool_s]; { iexact Hpool_s }
              isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
              isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
              itrivial
          · iexact Hpool'

/-- Package `<Vec<T, Global> as IndexMut<usize>>::index_mut(&'0 mut self, usize) -> &'0 mut T` as an `ExternFunCharon`
    with guarded `hCore` and `hResolved` parameterized by `VecIndexInstResolved`. -/
noncomputable def mkVecIndexMutExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))],
      output := .ref (.free 0) (.typeVar 0) .Mut, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig) (hvec_nobor : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecIndexInstResolved vecTy hnt hvec_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (v_vec : LLBCVal) (idx : Usize)
            (Ψ : (rw.H_T.HiTy × (rw.H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List rw.H_T.HiTy))) → IProp GF),
            lfn_wp pc TermPost mfn (vecIndexMutSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3) MSpecs TermPost p_v xs v_vec idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecIndexInstResolved vecTy hnt hvec_car hvalid hadt mfn) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; pureShrOk := true
  fModel := vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    have hsized_el : rw.H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
      have hpt : rw.H_T.semInterp.resolvedTy.pointee.layout = .Sized rw.elemSz rw.elemAl :=
        (Option.some.inj (rw.hlay_el.symm.trans rw.H_T.semInterp.tyWf.layout_eq)).symm
      rw [hpt]; simp [LayoutStrategy.isSized]
    iapply (vecIndexMut_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy
      hsig hinfo_eq hvec_nobor hnt hadt hvec_car rw.hres_T rw.hres_vec rw.elemSz rw.elemAl rw.hlay_ctx_sz hsized_el rw.hlay_el
      rw.vecSem rw.br rw.hZst rw.hH_vec rw.vecAl rw.hlay_vec rw.hbr_vec rw.her_vec binds mfn
      ⟨rw.a0, rw.a1, rw.hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end VecIndexSection

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {Eff : _root_.ITree.Effect.{0}}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (vecTy optTy : SymTy)
    (hsig : info.sig = { regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut], output := optTy, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig) (hvec_nobor : vecTy.hasBorrows = false) (hopt_nobor : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ c cv l (d : TraitDictTuple Eff krate fd c cv l), evalHiCarrier krate fd c cv d vecTy adtMap 64 = List (c ⟨0, hnt⟩))
    (hopt_car : ∀ c cv l (d : TraitDictTuple Eff krate fd c cv l), evalHiCarrier krate fd c cv d optTy adtMap 64 = Option (c ⟨0, hnt⟩)) :
    vecPopPolyITreeModel info hinf vecTy optTy hsig hinfo_eq hvec_nobor hopt_nobor hnt hvec_car hopt_car =
      vecPopPolyITreeModel info hinf vecTy optTy hsig hinfo_eq hvec_nobor hopt_nobor hnt hvec_car hopt_car := rfl

private example {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {Eff : _root_.ITree.Effect.{0}}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Shared, .scalar (.Integer (.Unsigned .Usize))])
    (hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ c cv l (d : TraitDictTuple Eff krate fd c cv l), evalHiCarrier krate fd c cv d vecTy adtMap 64 = List (c ⟨0, hnt⟩)) :
    vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car =
      vecIndexShrPolyITreeModel info hinf vecTy hsigIn hsigOut hnoMut hnt hvec_car := rfl

private example {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {Eff : _root_.ITree.Effect.{0}}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info) (vecTy : SymTy)
    (hsig : info.sig = {
      regions := [.free 0], inputs := [.ref (.free 0) vecTy .Mut, .scalar (.Integer (.Unsigned .Usize))],
      output := .ref (.free 0) (.typeVar 0) .Mut, outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig) (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ c cv l (d : TraitDictTuple Eff krate fd c cv l), evalHiCarrier krate fd c cv d vecTy adtMap 64 = List (c ⟨0, hnt⟩)) :
    vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car =
      vecIndexMutPolyITreeModel info hinf vecTy hsig hinfo_eq hvec_nobor hnt hvec_car := rfl

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    @mkVecPopExternFunCharon T _ GF hlc _ _ _ _ _ _ Eff pc = @mkVecPopExternFunCharon T _ GF hlc _ _ _ _ _ _ Eff pc ∧
    @mkVecIndexExternFunCharon T _ GF hlc _ _ _ _ _ _ Eff pc = @mkVecIndexExternFunCharon T _ GF hlc _ _ _ _ _ _ Eff pc ∧
    @mkVecIndexMutExternFunCharon T _ GF hlc _ _ _ _ _ _ Eff pc = @mkVecIndexMutExternFunCharon T _ GF hlc _ _ _ _ _ _ Eff pc :=
  ⟨rfl, rfl, rfl⟩

end SanityCanaries

end Aeneas.Stdlib

