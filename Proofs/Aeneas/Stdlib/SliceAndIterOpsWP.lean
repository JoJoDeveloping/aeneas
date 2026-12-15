/-
  Wave-6A Shared AoC Standard Library Specifications, Part 2 (`Aeneas.Stdlib.SliceAndIterOpsWP`, `M85a`).
  Companion to `CoreNumAndCmpWP`: `SymEraseCompat` + 1-`&mut` state engines, `Range::next` (`usize`, `i32`),
  `<[T]>::fill`, `<[T]>::sort_unstable` (`listSortBy`), `vec::from_elem_global`, `Vec::deref_mut`,
  and `<[T; N] as Destruct>::DropGlue`.
-/
import Proofs.Aeneas.Stdlib.CoreNumAndCmpWP
import Proofs.Aeneas.Stdlib.SliceOpsWP
import Proofs.Aeneas.Stdlib.VecGrowAndPushWP
import Proofs.Aeneas.Stdlib.VecDropWP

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

/-! ## Section 0: General `SymEraseCompat` & 1-Mutable-Borrow State-Transition Engines -/

private theorem sio_list_attach_map_idem {α : Type _} (xs : List α)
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
  private theorem sio_symTraitRef_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ =>
      subst htr; simpa [SymTraitRef.eraseSlotRegions] using sio_symTraitRef_eraseSlotRegions_idem b
    | itemClause b _ _ =>
      subst htr; simpa [SymTraitRef.eraseSlotRegions] using sio_symTraitRef_eraseSlotRegions_idem b
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.eraseSlotRegions]
      rw [show (List.map (fun _ => RegionVar.erased) (List.map (fun _ => RegionVar.erased) rs)) =
          List.map (fun _ => RegionVar.erased) rs by simp [Function.comp]]
      congr 1
      · refine sio_list_attach_map_idem ts SymTy.eraseSlotTy (fun t ht => ?_)
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact sio_symTy_eraseSlotTy_idem t
      · refine sio_list_attach_map_idem trs SymTraitRef.eraseSlotRegions (fun r hr => ?_)
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact sio_symTraitRef_eraseSlotRegions_idem r
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.eraseSlotRegions]
      refine congrArg (SymTraitRef.builtinOrAuto tid) ?_
      refine sio_list_attach_map_idem assocTys (fun p => (p.1, p.2.eraseSlotTy)) (fun ⟨aid, t⟩ ht => ?_)
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact Prod.ext rfl (sio_symTy_eraseSlotTy_idem t)
  termination_by sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [SymTraitRef.traitImpl.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec] at *
    all_goals omega

  theorem sio_symTy_eraseSlotTy_idem (τ : SymTy) :
      τ.eraseSlotTy.eraseSlotTy = τ.eraseSlotTy := by
    cases hτ : τ with
    | scalar _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | rawPtr inner _ | box inner | ref _ inner _ | array inner _ | slice inner | pattern inner _ =>
      subst hτ; simpa [SymTy.eraseSlotTy] using sio_symTy_eraseSlotTy_idem inner
    | fnDef _ _ => subst hτ; simp [SymTy.eraseSlotTy, Function.comp]
    | traitType tr _ =>
      subst hτ; simpa [SymTy.eraseSlotTy] using sio_symTraitRef_eraseSlotRegions_idem tr
    | tuple elems =>
      subst hτ; simp only [SymTy.eraseSlotTy]; refine congrArg SymTy.tuple ?_
      refine sio_list_attach_map_idem elems SymTy.eraseSlotTy (fun e he => ?_)
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact sio_symTy_eraseSlotTy_idem e
    | fnPtr inputs output =>
      subst hτ; simp only [SymTy.eraseSlotTy]; congr 1
      · refine sio_list_attach_map_idem inputs SymTy.eraseSlotTy (fun e he => ?_)
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact sio_symTy_eraseSlotTy_idem e
      · exact sio_symTy_eraseSlotTy_idem output
    | adt id rs ts cs trs =>
      subst hτ; simp only [SymTy.eraseSlotTy]
      rw [show (List.map (fun _ => RegionVar.erased) (List.map (fun _ => RegionVar.erased) rs)) =
          List.map (fun _ => RegionVar.erased) rs by simp [Function.comp]]
      congr 1
      · refine sio_list_attach_map_idem ts SymTy.eraseSlotTy (fun t ht => ?_)
        have : sizeOf t < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt ht
        exact sio_symTy_eraseSlotTy_idem t
      · refine sio_list_attach_map_idem trs SymTraitRef.eraseSlotRegions (fun r hr => ?_)
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact sio_symTraitRef_eraseSlotRegions_idem r
  termination_by sizeOf τ
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [SymTy.tuple.sizeOf_spec, SymTy.fnPtr.sizeOf_spec, SymTy.adt.sizeOf_spec] at *
    all_goals omega
end

section MutBorrowStateEngine

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- General `eraseSlotTy`-compatibility predicate between a borrow-free signature type `τ_st : SymTy`
    (such as `Range<T0>` with `Cl = 2`, `[T0]`, or `Vec<T0, T1>` with `Cl = 5`) and any caller
    `b.innerTy` sharing `b.innerTy.eraseSlotTy = τ_st.eraseSlotTy` and `b.innerTy.hasBorrows = false`.
    Defined as an `abbrev` for `VecEraseCompat` so existing `Vec` erase-compatibility proofs
    compose directly with zero glue! -/
abbrev SymEraseCompat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (τ_st : SymTy) (H_st : HiTyRel T GF Eff pc) : Prop :=
  VecEraseCompat env ctx bridge τ_st H_st

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Automatic `SymEraseCompat` whenever every borrow-free `b_inner` with
    `b_inner.eraseSlotTy = τ_st.eraseSlotTy` equals `τ_st` directly (e.g. `.slice (.typeVar 0)`,
    `.typeVar 0`, or concrete/clause-free ADTs). -/
theorem symEraseCompat_of_unique {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (τ_st : SymTy) (H_st : HiTyRel T GF Eff pc) (hres_st : env.resolve? τ_st = some H_st)
    (huniq : ∀ b_inner : SymTy, b_inner.eraseSlotTy = τ_st.eraseSlotTy → b_inner.hasBorrows = false → b_inner = τ_st) :
    SymEraseCompat env ctx bridge τ_st H_st := by
  intro b_inner hnb her
  have heq := huniq b_inner her hnb
  subst heq
  refine ⟨hres_st, ?_⟩
  intro x_st x_hi ⟨hr, hrel⟩
  have hhr : hr = hres_st := Subsingleton.elim _ _
  subst hhr
  simpa using hrel

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Automatic `SymEraseCompat` for `.slice (.typeVar vid)` (used by `<[T]>::fill` and `<[T]>::sort_unstable`). -/
theorem symEraseCompat_slice_typeVar {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (vid : TypeVarId) (H_sl : HiTyRel T GF Eff pc)
    (hres_sl : env.resolve? (.slice (.typeVar vid)) = some H_sl) :
    SymEraseCompat env ctx bridge (.slice (.typeVar vid)) H_sl :=
  symEraseCompat_of_unique env ctx bridge (.slice (.typeVar vid)) H_sl hres_sl
    (fun _ her hnb =>
      symTy_eq_slice_typeVar_of_eraseSlotTy_eq_hasBorrows_false hnb
        (by simpa [SymTy.eraseSlotTy] using her))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_evalHiCarrier_eq_of_eraseSlotTy_eq {krate : Crate} {fd : FunDecl}
    (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts τ₁ adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts τ₂ adtMap := by
  let ctx0 : PolyTyCtx Eff krate fd :=
    { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts,
      dicts := dicts, adtMap := adtMap, aliasFuel := 64 }
  exact ctx0.carrier_eq_of_eraseSlotTy_eq her

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Restore `OwnMutBindPlace` at slot `τ_st.eraseSlotTy` from `H_st.ownHiPlace` via `SymEraseCompat`. -/
theorem ownMutBindPlace_restore_eraseCompat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ_st : SymTy) (H_st : HiTyRel T GF Eff pc)
    (hres_st : env.resolve? τ_st = some H_st)
    (her_compat : SymEraseCompat env ctx bridge τ_st H_st)
    (b : MutPlaceBind T GF Eff pc)
    (her_b : b.innerTy.eraseSlotTy = τ_st.eraseSlotTy)
    (hb_nb : b.innerTy.hasBorrows = false)
    (hal_b : b.place.aligned = true)
    (v_st' : LLBCVal)
    (x_st' : ctx.carrier τ_st)
    (x_hi' : H_st.HiTy)
    (hrel' : bridge.rel τ_st H_st hres_st x_st' x_hi')
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    (b.loan ↦addr b.place) ∗
      H_st.ownHiPlace γt b.place x_hi' v_st' ∗
      PlaceInboundsFor H_st b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b τ_st.eraseSlotTy
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm x_st')
        shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty_mr⟩
  dsimp only at her_b hb_nb hal_b ⊢
  obtain ⟨hres_b_some, hrel_compat⟩ := her_compat b_inner hb_nb her_b
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_in hres_b
    have hHe : H_in = H_st := by rw [hres_b_some] at hres_b; exact (Option.some.inj hres_b).symm
    subst H_in
    have he : τ_st.eraseSlotTy.eraseSlotTy = b_inner.eraseSlotTy :=
      (sio_symTy_eraseSlotTy_idem τ_st).trans her_b.symm
    simp only [he, ↓reduceDIte]
    iintro ⟨Haddr, Hhi, #Hinb⟩
    have hrel_b : bridge.rel b_inner H_st hres_b
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq he)
          (cast (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm x_st'))
        x_hi' := by
      have hcast_eq :
          (cast (ctx.carrier_eq_of_eraseSlotTy_eq he)
            (cast (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm x_st')) =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq her_b.symm) x_st' := by
        apply eq_of_heq
        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      rw [hcast_eq]
      exact hrel_compat x_st' x_hi' ⟨hres_st, hrel'⟩
    iexists v_st', x_hi'
    isplitr; · ipureintro; exact ⟨hal_b, hrel_b⟩
    iframe Haddr Hhi Hinb
  · rename_i hnone; rw [hres_b_some] at hnone; cases hnone

/-! ### Signature Slot Lemmas for 1-Mutable-Borrow Borrow-Free-Output Functions -/

def oneMutBorrowSig (τ_st τ_out : SymTy) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) τ_st .Mut]
  output   := τ_out
  outlives := []

def oneMutBorrowAndByValSig (τ_st τ_arg τ_out : SymTy) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) τ_st .Mut, τ_arg]
  output   := τ_out
  outlives := []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowSig_hasNonStaticMut (τ_st τ_out : SymTy) :
    (oneMutBorrowSig τ_st τ_out).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature oneMutBorrowSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowAndByValSig_hasNonStaticMut (τ_st τ_arg τ_out : SymTy) :
    (oneMutBorrowAndByValSig τ_st τ_arg τ_out).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature oneMutBorrowAndByValSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sio_giveBackSlotTy?_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.giveBackSlotTy? R = none
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ => by simp [SymTy.giveBackSlotTy?]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    simp only [SymTy.giveBackSlotTy?]
    exact sio_giveBackSlotTy?_none_of_hasBorrows_false R inner (by simpa [SymTy.hasBorrows] using h)
  | .array elem _, h => by
    simp only [SymTy.giveBackSlotTy?]
    rw [sio_giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .slice elem, h => by
    simp only [SymTy.giveBackSlotTy?]
    rw [sio_giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (elems.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf elems := List.sizeOf_lt_of_mem he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf elems := List.sizeOf_lt_of_mem he
      exact sio_giveBackSlotTy?_none_of_hasBorrows_false R e (h ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, hem, combineTupleBackTys]
  | .adt _ rs ts _ _, h => by
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (ts.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf ts := List.sizeOf_lt_of_mem he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf ts := List.sizeOf_lt_of_mem he
      exact sio_giveBackSlotTy?_none_of_hasBorrows_false R e (h.1.2 ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, h.1.1, List.any_nil, hem, List.isEmpty_nil, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
termination_by τ => sizeOf τ
decreasing_by
  all_goals simp_wf
  all_goals try exact SymTy.mem_tuple_sizeOf_lt _
  all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_adt_types_sizeOf_lt _) (by omega)
  all_goals omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sio_slotLists_nil_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false →
      τ.directMutSlotTysAt ρ = [] ∧ τ.projMutSlotTysAt ρ = [] ∧ τ.nestedMutInnerSlotsAt ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ => by
    simp [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    simpa [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt] using
      sio_slotLists_nil_of_hasBorrows_false ρ inner (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt,
      List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
    refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩ <;>
    · have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      have ih := sio_slotLists_nil_of_hasBorrows_false ρ e (h ⟨e, he⟩)
      first | exact ih.1 | exact ih.2.1 | exact ih.2.2
  | .adt id rs ts cs trs, h => by
    have hgb := sio_giveBackSlotTy?_none_of_hasBorrows_false [ρ] (.adt id rs ts cs trs) h
    exact ⟨by rw [SymTy.directMutSlotTysAt.eq_def],
      by simp [SymTy.projMutSlotTysAt, hgb],
      by rw [SymTy.nestedMutInnerSlotsAt.eq_def]⟩
termination_by τ => sizeOf τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sio_collectNestedOuterRegions_nil_of_hasBorrows_false (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.collectNestedOuterRegions ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.collectNestedOuterRegions]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact sio_collectNestedOuterRegions_nil_of_hasBorrows_false ρ inner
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
      exact sio_collectNestedOuterRegions_nil_of_hasBorrows_false ρ e (h ⟨e, he⟩)
    simp [hem]
termination_by τ => sizeOf τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowSig_nestedInnerRegions {τ_st τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false) :
    (oneMutBorrowSig τ_st τ_out).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (oneMutBorrowSig τ_st τ_out).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, oneMutBorrowSig, List.flatMap_cons, List.flatMap_nil]
  have h0 : (SymTy.ref (.free 0) τ_st .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [sio_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) τ_st hnb_st, hnb_st]
  simp [h0, sio_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) τ_out hnb_out]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowAndByValSig_nestedInnerRegions {τ_st τ_arg τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb_arg : τ_arg.hasBorrows = false)
    (hnb_out : τ_out.hasBorrows = false) :
    (oneMutBorrowAndByValSig τ_st τ_arg τ_out).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (oneMutBorrowAndByValSig τ_st τ_arg τ_out).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, oneMutBorrowAndByValSig, List.flatMap_cons, List.flatMap_nil]
  have h0 : (SymTy.ref (.free 0) τ_st .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [sio_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) τ_st hnb_st, hnb_st]
  simp [h0, sio_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) τ_arg hnb_arg,
    sio_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) τ_out hnb_out]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowSig_outlivesDagOrder (τ_st τ_out : SymTy) :
    (inferSigSlots (oneMutBorrowSig τ_st τ_out)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (oneMutBorrowSig τ_st τ_out).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (oneMutBorrowSig τ_st τ_out) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor oneMutBorrowSig; rfl]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowAndByValSig_outlivesDagOrder (τ_st τ_arg τ_out : SymTy) :
    (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (oneMutBorrowAndByValSig τ_st τ_arg τ_out).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (oneMutBorrowAndByValSig τ_st τ_arg τ_out) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor oneMutBorrowAndByValSig; rfl]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowSig_mainInSlotTys {τ_st τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (oneMutBorrowSig τ_st τ_out)) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (oneMutBorrowSig τ_st τ_out)).sig = oneMutBorrowSig τ_st τ_out from rfl]
  rw [oneMutBorrowSig_nestedInnerRegions hnb_st hnb_out]
  obtain ⟨hd, hp, _⟩ := sio_slotLists_nil_of_hasBorrows_false (.free 0) τ_out hnb_out
  simp [oneMutBorrowSig, hd, hp]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowAndByValSig_mainInSlotTys {τ_st τ_arg τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb_arg : τ_arg.hasBorrows = false)
    (hnb_out : τ_out.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)).sig = oneMutBorrowAndByValSig τ_st τ_arg τ_out from rfl]
  rw [oneMutBorrowAndByValSig_nestedInnerRegions hnb_st hnb_arg hnb_out]
  obtain ⟨hd, hp, _⟩ := sio_slotLists_nil_of_hasBorrows_false (.free 0) τ_out hnb_out
  simp [oneMutBorrowAndByValSig, hd, hp]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowSig_mainOutSlotTys {τ_st τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (oneMutBorrowSig τ_st τ_out)) (.free 0) = [τ_st.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (oneMutBorrowSig τ_st τ_out)).sig = oneMutBorrowSig τ_st τ_out from rfl]
  rw [oneMutBorrowSig_nestedInnerRegions hnb_st hnb_out]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, oneMutBorrowSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte]
  rw [SymTy.projMutSlotTysAt.eq_def]
  simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem oneMutBorrowAndByValSig_mainOutSlotTys {τ_st τ_arg τ_out : SymTy}
    (hnb_st : τ_st.hasBorrows = false) (hnb_arg : τ_arg.hasBorrows = false)
    (hnb_out : τ_out.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)) (.free 0) = [τ_st.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)).sig = oneMutBorrowAndByValSig τ_st τ_arg τ_out from rfl]
  rw [oneMutBorrowAndByValSig_nestedInnerRegions hnb_st hnb_arg hnb_out]
  obtain ⟨hd_a, hp_a, _⟩ := sio_slotLists_nil_of_hasBorrows_false (.free 0) τ_arg hnb_arg
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, oneMutBorrowAndByValSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte]
  rw [SymTy.projMutSlotTysAt.eq_def]
  simp [hd_a, hp_a]

/-- Layer-2 `LFnSpec` for a 1-mutable-borrow state-transition method `fn<'r0>(&'r0 mut St) -> Out`
    (borrow-free `Out`, covering `<Range<A> as Iterator>::next` and `<[T]>::sort_unstable`). -/
noncomputable def oneMutBorrowStateLFnSpec {StL1 OutL1 : Type}
    (H_st H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (p_st : MrPlace) (st_hi : H_st.HiTy) (v_st : LLBCVal)
    (t_step : _root_.ITree.ITree (termE ⊕ₑ Eff) (OutL1 × StL1))
    (relSt : StL1 → H_st.HiTy → Prop)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : (OutL1 × StL1) → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_st.ptr, .Ptr (.Ref .Mutable H_st.semInterp.resolvedTy.pointee))] ∧
      p_st.aligned = true⌝ ∗
    H_st.ownHiPlace γt p_st st_hi v_st ∗
    PlaceInboundsFor H_st p_st ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost t_step Ψ)
  Post γt rv := iprop(
    ∃ (out_l1 : OutL1) (st'_l1 : StL1) (out_hi : H_out.HiTy) (st'_hi : H_st.HiTy) (v_st' : LLBCVal),
      ⌜relOut out_l1 out_hi ∧ relSt st'_l1 st'_hi⌝ ∗
      H_out.hiOwnVal γt out_hi rv ∗
      H_st.ownHiPlace γt p_st st'_hi v_st' ∗
      NaPool γt (↑unsyncN) ∗
      Ψ (out_l1, st'_l1))

/-- Layer-2 `LFnSpec` for a 1-mutable-borrow + 1-by-value method `fn<'r0>(&'r0 mut St, Arg) -> Out`
    (borrow-free `Arg` and `Out`, covering `<[T]>::fill`). -/
noncomputable def oneMutBorrowAndByValLFnSpec {StL1 OutL1 : Type}
    (H_st H_arg H_out : HiTyRel T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (p_st : MrPlace) (st_hi : H_st.HiTy) (v_st : LLBCVal) (arg_hi : H_arg.HiTy)
    (t_step : _root_.ITree.ITree (termE ⊕ₑ Eff) (OutL1 × StL1))
    (relSt : StL1 → H_st.HiTy → Prop)
    (relOut : OutL1 → H_out.HiTy → Prop)
    (Ψ : (OutL1 × StL1) → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ∃ mv_arg : MrValue,
      ⌜args = [(.Ptr p_st.ptr, .Ptr (.Ref .Mutable H_st.semInterp.resolvedTy.pointee)),
               (mv_arg, H_arg.semInterp.resolvedTy.ty)] ∧
        p_st.aligned = true⌝ ∗
      H_st.ownHiPlace γt p_st st_hi v_st ∗
      PlaceInboundsFor H_st p_st ∗
      H_arg.hiOwnVal γt arg_hi mv_arg ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost t_step Ψ)
  Post γt rv := iprop(
    ∃ (out_l1 : OutL1) (st'_l1 : StL1) (out_hi : H_out.HiTy) (st'_hi : H_st.HiTy) (v_st' : LLBCVal),
      ⌜relOut out_l1 out_hi ∧ relSt st'_l1 st'_hi⌝ ∗
      H_out.hiOwnVal γt out_hi rv ∗
      H_st.ownHiPlace γt p_st st'_hi v_st' ∗
      NaPool γt (↑unsyncN) ∗
      Ψ (out_l1, st'_l1))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def oneMutBorrowStatePolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_st τ_out : SymTy)
    (hsig : info.sig = oneMutBorrowSig τ_st τ_out)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_st : τ_st.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false)
    (StCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_st : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_st adtMap = StCar tyC cV d)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCar tyC cV d)
    (fStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      StCar tyCarriers constVals dicts →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCar tyCarriers constVals dicts × StCar tyCarriers constVals dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts a_args =>
    let st_in : StCar tyCarriers constVals dicts :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [oneMutBorrowSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hcar_st tyCarriers constVals dicts]) a_args
    let hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts τ_st.eraseSlotTy adtMap =
        StCar tyCarriers constVals dicts :=
      (sio_evalHiCarrier_eq_of_eraseSlotTy_eq tyCarriers constVals dicts adtMap
        (sio_symTy_eraseSlotTy_idem τ_st)).trans (hcar_st tyCarriers constVals dicts)
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (OutCar tyCarriers constVals dicts ×
         (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (StCar tyCarriers constVals dicts))) :=
      (fStep tyCarriers constVals layouts dicts st_in) >>= fun p =>
        Pure.pure (p.1, fun () => Pure.pure p.2)
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (oneMutBorrowSig τ_st τ_out).hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts (oneMutBorrowSig τ_st τ_out).output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots (oneMutBorrowSig τ_st τ_out)) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts (oneMutBorrowSig τ_st τ_out).output adtMap)
      rw [oneMutBorrowSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [oneMutBorrowSig_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (oneMutBorrowSig τ_st τ_out)).sig.nestedInnerRegions = [] from
        oneMutBorrowSig_nestedInnerRegions hnb_st hnb_out]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [oneMutBorrowSig_mainInSlotTys hnb_st hnb_out, oneMutBorrowSig_mainOutSlotTys hnb_st hnb_out]
      simp [oneMutBorrowSig, rightProdType, hcar_out tyCarriers constVals dicts, hcar_er]) it

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def oneMutBorrowAndByValPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_st τ_arg τ_out : SymTy)
    (hsig : info.sig = oneMutBorrowAndByValSig τ_st τ_arg τ_out)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_st : τ_st.hasBorrows = false) (hnb_arg : τ_arg.hasBorrows = false)
    (hnb_out : τ_out.hasBorrows = false)
    (StCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ArgCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_st : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_st adtMap = StCar tyC cV d)
    (hcar_arg : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_arg adtMap = ArgCar tyC cV d)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCar tyC cV d)
    (fStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      StCar tyCarriers constVals dicts → ArgCar tyCarriers constVals dicts →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCar tyCarriers constVals dicts × StCar tyCarriers constVals dicts)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts a_args =>
    let pair_in : StCar tyCarriers constVals dicts × ArgCar tyCarriers constVals dicts :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [oneMutBorrowAndByValSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hcar_st tyCarriers constVals dicts,
          hcar_arg tyCarriers constVals dicts]) a_args
    let hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts τ_st.eraseSlotTy adtMap =
        StCar tyCarriers constVals dicts :=
      (sio_evalHiCarrier_eq_of_eraseSlotTy_eq tyCarriers constVals dicts adtMap
        (sio_symTy_eraseSlotTy_idem τ_st)).trans (hcar_st tyCarriers constVals dicts)
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (OutCar tyCarriers constVals dicts ×
         (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (StCar tyCarriers constVals dicts))) :=
      (fStep tyCarriers constVals layouts dicts pair_in.1 pair_in.2) >>= fun p =>
        Pure.pure (p.1, fun () => Pure.pure p.2)
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (oneMutBorrowAndByValSig τ_st τ_arg τ_out).hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts (oneMutBorrowAndByValSig τ_st τ_arg τ_out).output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts
              (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts (oneMutBorrowAndByValSig τ_st τ_arg τ_out).output adtMap)
      rw [oneMutBorrowAndByValSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [oneMutBorrowAndByValSig_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)).sig.nestedInnerRegions = [] from
        oneMutBorrowAndByValSig_nestedInnerRegions hnb_st hnb_arg hnb_out]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [oneMutBorrowAndByValSig_mainInSlotTys hnb_st hnb_arg hnb_out,
        oneMutBorrowAndByValSig_mainOutSlotTys hnb_st hnb_arg hnb_out]
      simp [oneMutBorrowAndByValSig, rightProdType, hcar_out tyCarriers constVals dicts, hcar_er]) it

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sio_wpWith_cast_eq {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {α β : Type}
    (h1 : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h2 : α = β) (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h1 t) Ψ = wpWith MSpecs M TermPost t (fun a => Ψ (cast h2 a)) := by
  subst h2; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem sio_cast_prod_pair_eq {A₁ A₂ B₁ B₂ γ : Type}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hγ : (A₂ × B₂) = γ)
    (h1 : (A₁ × B₁) = γ) (x : A₁) (y : B₁) :
    cast h1 (x, y) = cast hγ (cast hA x, cast hB y) := by
  subst hA; subst hB; subst hγ; rfl

/-- Reusable call engine lifting `oneMutBorrowStateLFnSpec` (`fn<'r0>(&'r0 mut τ_st) -> τ_out`)
    cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem oneMutBorrowState_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_st τ_out : SymTy)
    (hsig : info.sig = oneMutBorrowSig τ_st τ_out)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_st : τ_st.hasBorrows = false) (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (StCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_st : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_st adtMap = StCar tyC cV d)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCar tyC cV d)
    (fStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      StCar tyCarriers constVals dicts →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCar tyCarriers constVals dicts × StCar tyCarriers constVals dicts))
    {H_st H_out : HiTyRel T GF Eff pc}
    (hres_st : hvalid.env.resolve? τ_st = some H_st)
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (her_st : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge τ_st H_st)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let h_st_eq : hvalid.ctx.carrier τ_st =
        StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_st _ _ _
    let h_out_eq : hvalid.ctx.carrier τ_out =
        OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _
    (∀ (p_st : MrPlace) (st_l1 : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
        (st_hi : H_st.HiTy) (v_st : LLBCVal)
        (_ : hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st_l1) st_hi)
        (Ψ : (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
              StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) → IProp GF),
      lfn_wp pc TermPost func
        (oneMutBorrowStateLFnSpec H_st H_out MSpecs TermPost p_st st_hi v_st
          (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts st_l1)
          (fun st'_l1 st'_hi => hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st'_l1) st'_hi)
          (fun out_l1 out_hi => hvalid.bridge.rel τ_out H_out hres_out (cast h_out_eq.symm out_l1) out_hi)
          Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (oneMutBorrowStatePolyITreeModel info hinf τ_st τ_out hsig hinfo_eq hnb_st hnb_out
            StCar OutCar hcar_st hcar_out fStep)
          binds hadt opaqueSpec) := by
  intro h_st_eq h_out_eq
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact oneMutBorrowSig_hasNonStaticMut τ_st τ_out
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact oneMutBorrowSig_outlivesDagOrder τ_st τ_out
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (oneMutBorrowSig τ_st τ_out).nestedInnerRegions.contains (.free 0) = false
    rw [oneMutBorrowSig_nestedInnerRegions hnb_st hnb_out]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) τ_st .Mut] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = τ_out := by rw [hsig]; rfl
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) τ_st .Mut) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, %hpop_ok, Hhd⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) τ_st _ mv0 ty0 binds.toCursor cur₁ hne0 hnb_st hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) τ_st _ mv0 ty0 binds.toCursor cur₁ b hne0 hnb_st hpop hres_st) $$ Hhd with
        ⟨%v_b, %st_hi, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH, hrel_st⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) τ_st .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args) binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_st, hpop]
      rw [hstep1] at hpop_ok
      obtain ⟨_, hrem⟩ := hpop_ok
      have hf_fields := popCallMutBind_false_fields hpop
      have hshr_eq : binds.shrBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.1; rw [hf_fields.2.1] at h1; exact h1
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.1; rw [hf_fields.2.2.1] at h1; exact h1
      have hmut_eq : binds.mutBinds (.free 0) = [b] := by
        have h1 := (hrem (.free 0)).1
        unfold popCallMutBind at hpop
        cases hlist : binds.toCursor.mutBinds (.free 0) with
        | nil => simp [hlist] at hpop
        | cons hd tl =>
          simp only [Bool.false_eq_true, ↓reduceIte, hlist] at hpop
          obtain ⟨h_hd, h_cur⟩ := Prod.mk.inj hpop
          have h_b : hd = b := Option.some.inj h_hd
          subst h_b; subst h_cur
          simp only [beq_self_eq_true, ↓reduceIte] at h1
          subst h1; exact hlist
      have hnest_eq : binds.nestedMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.1; rw [hf_fields.1] at h1; exact h1
      have hproj_eq : binds.projMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.2.1; rw [hf_fields.2.2.2.1] at h1; exact h1
      have hnest_proj_eq : binds.nestedProjMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.2.2; rw [hf_fields.2.2.2.2] at h1; exact h1
      let a_param := cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args
      let st_l1 : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts :=
        cast (by
          dsimp only [ParamTuple]; rw [hinf]; dsimp only
          rw [hsig]; dsimp only [oneMutBorrowSig, List.map, rightProdType]
          rw [mem_evalHiCarrier_ref_adt, hcar_st _ _ _]) a_param
      have hst_cast :
          cast h_st_eq.symm st_l1 =
          cast (hvalid.ctx.carrier_ref (.free 0) τ_st .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args) := by
        apply eq_of_heq
        dsimp only [st_l1, a_param]
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
          ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
      have hrel_st_l1 : hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st_l1) st_hi := by
        rw [hst_cast]; exact hrel_st
      have h_bk_eq :
          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff)
            (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = oneMutBorrowSig τ_st τ_out from hsig]
        dsimp only [BackClosureTuple]
        rw [oneMutBorrowSig_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (oneMutBorrowSig τ_st τ_out)).sig.nestedInnerRegions = [] from
          oneMutBorrowSig_nestedInnerRegions hnb_st hnb_out]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [oneMutBorrowSig_mainInSlotTys hnb_st hnb_out, oneMutBorrowSig_mainOutSlotTys hnb_st hnb_out, hadt]
        have heq_er := sio_evalHiCarrier_eq_of_eraseSlotTy_eq hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts adtMap (sio_symTy_eraseSlotTy_idem τ_st)
        simp [rightProdType, heq_er.trans (hcar_st _ _ _)]
      have h_out_sig_eq : OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
          hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut]; exact h_out_eq.symm
      let mkResVal :
          (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
           StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) →
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        fun p =>
          cast (by simp [hmut_true])
            (cast h_out_sig_eq p.1, cast h_bk_eq (fun () => Pure.pure p.2))
      let fPoly := oneMutBorrowStatePolyITreeModel info hinf τ_st τ_out hsig hinfo_eq hnb_st hnb_out
        StCar OutCar hcar_st hcar_out fStep
      have h_wp_step :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts a_param))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost
            (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts st_l1)
            (fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p))) := by
        unfold fPoly oneMutBorrowStatePolyITreeModel
        dsimp only
        rw [cast_cast]
        have h_ty2 :
            (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
             (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff)
               (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts))) =
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := by
          rw [h_out_sig_eq, h_bk_eq]; simp [hmut_true]
        rw [sio_wpWith_cast_eq _ h_ty2, wpWith_bind_eq]
        congr 1; funext p
        rw [wpWith_pure]
        rw [sio_cast_prod_pair_eq h_out_sig_eq h_bk_eq (by simp [hmut_true]) h_ty2 p.1 (fun () => Pure.pure p.2)]
      have Hwp_conv :
          wpWith (MSpecs γt) ⊤ TermPost
            ((fun a_args =>
              cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args)
            binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost
            (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts st_l1)
            (fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p))) := by
        dsimp only; rw [h_wp_step]
      icases Hwp_conv $$ Hwp with Hwp
      ihave Hfn := Hcore $$ %b.place %st_l1 %st_hi %v_b %hrel_st_l1
        %(fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p)))
      iapply Hfn $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_st.semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hown_b Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold oneMutBorrowStateLFnSpec
          isplitr; · ipureintro; exact ⟨rfl, hal_b⟩
          iframe Hown_b Hinb_b Hpool_u Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold oneMutBorrowStateLFnSpec at Hpost
        icases Hpost with ⟨%out_l1, %st'_l1, %out_hi, %st'_hi, %v_st', %⟨hrel_out, hrel_st'⟩,
          Hown_out, Hown_st', Hpool_u', Hψ_fupd⟩
        iapply threadWP_fupd
        imod Hψ_fupd with Hψ
        imodintro
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hown_st' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists (mkResVal (out_l1, st'_l1)), ({} : CallBindCursor T GF Eff pc),
              ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [mkResVal]
            rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hown_out]
            · have h_rel_ret :
                  hvalid.bridge.rel τ_out H_out hres_out
                    (cast (by rw [hsigOut]) (cast h_out_sig_eq out_l1)) out_hi := by
                have hc : cast (by rw [hsigOut]) (cast h_out_sig_eq out_l1) = cast h_out_eq.symm out_l1 := by
                  rw [cast_cast]
                rw [hc]; exact hrel_out
              iapply (cnc_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                γt info (cast h_out_sig_eq out_l1) rv τ_out hsigOut hnb_out hres_out out_hi h_rel_ret)
              iexact Hown_out
            isplitl [Hown_st']
            · unfold BackTupleSpec
              rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in' %Ψ_back Hpool_b _Hwire Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [] := by
                rw [hinfo_eq, hsig]; exact oneMutBorrowSig_mainInSlotTys hnb_st hnb_out
              have hmo : mainOutSlotTysAt info (.free 0) = [τ_st.eraseSlotTy] := by
                rw [hinfo_eq, hsig]; exact oneMutBorrowSig_mainOutSlotTys hnb_st hnb_out
              have h_er_car : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
                  hvalid.ctx.carrier τ_st.eraseSlotTy := by
                exact h_st_eq.symm.trans (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) (cast h_er_car st'_l1)
              have h_f2_ty :
                  BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap =
                  (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                    _root_.ITree.ITree (termE ⊕ₑ Eff)
                      (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                dsimp only [BackClosureTuple]
                rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
              have hcl_eq := mem_cast_closure1_app (Eff := Eff)
                (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (B_out := StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
                (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                  hvalid.ctx.dicts info hvalid.ctx.adtMap)
                h_bk_eq h_f2_ty
                (by rw [hmi]; rfl)
                (by rw [hmo]; simp [rightProdType]; exact h_er_car)
                st'_l1 a_in'
              have h_a_out_eq :
                  cast (by rw [hmo]; simp [rightProdType]; exact h_er_car) st'_l1 = a_out := by
                dsimp only [a_out]; rw [cast_cast]
              irevert Hwp_back
              rw [hcl_eq, h_a_out_eq, wpWith_pure]
              iintro Hψ_b
              imod Hψ_b with Hψ_b
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_b]
              · have h_unpack_out :
                    unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨τ_st.eraseSlotTy, cast h_er_car st'_l1⟩] :=
                  mem_unpackRightProd_singleton_cast hvalid.ctx hmo (cast h_er_car st'_l1)
                have h_dir1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  rw [hsigIn]; simp [SymTy.directMutSlotTysAt.eq_def]
                have h_proj0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]; simp
                have h_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have h_proj_orig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] :=
                  mem_projMutOrigAdtTysAt_flatMap_nil h_proj0
                have h_nest_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq, h_unpack_out]
                iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ h_dir1 h_proj0 h_nest0 h_proj_orig h_nest_orig b τ_st.eraseSlotTy
                  (cast h_er_car st'_l1))
                have h_er_cast_eq :
                    cast h_er_car st'_l1 =
                    cast (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm
                      (cast h_st_eq.symm st'_l1) := by
                  rw [cast_cast]
                rw [h_er_cast_eq]
                iapply (ownMutBindPlace_restore_eraseCompat hvalid.env hvalid.ctx hvalid.bridge γt τ_st H_st
                  hres_st her_st b her_b hb_nb hal_b v_st' (cast h_st_eq.symm st'_l1) st'_hi hrel_st')
                iframe Haddr_b Hown_st' Hinb_b
              · iexact Hψ_b
            · iapply (ShrReturnWands_of_noCompound binds ({} : CallBindCursor T GF Eff pc) γt (by
                intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              rw [hshr_eq]
              iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iexact Hpool'

/-- Reusable call engine lifting `oneMutBorrowAndByValLFnSpec` (`fn<'r0>(&'r0 mut τ_st, τ_arg) -> τ_out`)
    cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem oneMutBorrowAndByVal_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (τ_st τ_arg τ_out : SymTy)
    (hsig : info.sig = oneMutBorrowAndByValSig τ_st τ_arg τ_out)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_st : τ_st.hasBorrows = false) (hnb_arg : τ_arg.hasBorrows = false)
    (hnb_out : τ_out.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (StCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ArgCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (OutCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (hcar_st : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_st adtMap = StCar tyC cV d)
    (hcar_arg : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_arg adtMap = ArgCar tyC cV d)
    (hcar_out : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d τ_out adtMap = OutCar tyC cV d)
    (fStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      StCar tyCarriers constVals dicts → ArgCar tyCarriers constVals dicts →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (OutCar tyCarriers constVals dicts × StCar tyCarriers constVals dicts))
    {H_st H_arg H_out : HiTyRel T GF Eff pc}
    (hres_st : hvalid.env.resolve? τ_st = some H_st)
    (hres_arg : hvalid.env.resolve? τ_arg = some H_arg)
    (hres_out : hvalid.env.resolve? τ_out = some H_out)
    (her_st : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge τ_st H_st)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let h_st_eq : hvalid.ctx.carrier τ_st =
        StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_st _ _ _
    let h_arg_eq : hvalid.ctx.carrier τ_arg =
        ArgCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_arg _ _ _
    let h_out_eq : hvalid.ctx.carrier τ_out =
        OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
      unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_out _ _ _
    (∀ (p_st : MrPlace) (st_l1 : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
        (arg_l1 : ArgCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
        (st_hi : H_st.HiTy) (v_st : LLBCVal) (arg_hi : H_arg.HiTy)
        (_ : hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st_l1) st_hi)
        (_ : hvalid.bridge.rel τ_arg H_arg hres_arg (cast h_arg_eq.symm arg_l1) arg_hi)
        (Ψ : (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
              StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) → IProp GF),
      lfn_wp pc TermPost func
        (oneMutBorrowAndByValLFnSpec H_st H_arg H_out MSpecs TermPost p_st st_hi v_st arg_hi
          (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts st_l1 arg_l1)
          (fun st'_l1 st'_hi => hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm st'_l1) st'_hi)
          (fun out_l1 out_hi => hvalid.bridge.rel τ_out H_out hres_out (cast h_out_eq.symm out_l1) out_hi)
          Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (oneMutBorrowAndByValPolyITreeModel info hinf τ_st τ_arg τ_out hsig hinfo_eq
            hnb_st hnb_arg hnb_out StCar ArgCar OutCar hcar_st hcar_arg hcar_out fStep)
          binds hadt opaqueSpec) := by
  intro h_st_eq h_arg_eq h_out_eq
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact oneMutBorrowAndByValSig_hasNonStaticMut τ_st τ_arg τ_out
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact oneMutBorrowAndByValSig_outlivesDagOrder τ_st τ_arg τ_out
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]
    change (oneMutBorrowAndByValSig τ_st τ_arg τ_out).nestedInnerRegions.contains (.free 0) = false
    rw [oneMutBorrowAndByValSig_nestedInnerRegions hnb_st hnb_arg hnb_out]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) τ_st .Mut, τ_arg] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = τ_out := by rw [hsig]; rfl
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) τ_st .Mut) τ_arg hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) τ_st _ mv0 ty0 binds.toCursor cur₁ hne0 hnb_st hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) τ_st _ mv0 ty0 binds.toCursor cur₁ b hne0 hnb_st hpop hres_st) $$ Hhd with
        ⟨%v_b, %st_hi, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH, hrel_st⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) τ_st .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg).1
            binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_st, hpop]
      have hstep2 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false τ_arg
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg).2
            cur₁ = (true, cur₁) := by
        rw [popCallValBindsVal.eq_def]; simp [hnb_arg]
      rw [hstep1] at hpop_ok; rw [hstep2] at hpop_ok
      obtain ⟨_, _, hrem⟩ := hpop_ok
      have hf_fields := popCallMutBind_false_fields hpop
      have hshr_eq : binds.shrBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.1; rw [hf_fields.2.1] at h1; exact h1
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.1; rw [hf_fields.2.2.1] at h1; exact h1
      have hmut_eq : binds.mutBinds (.free 0) = [b] := by
        have h1 := (hrem (.free 0)).1
        unfold popCallMutBind at hpop
        cases hlist : binds.toCursor.mutBinds (.free 0) with
        | nil => simp [hlist] at hpop
        | cons hd tl =>
          simp only [Bool.false_eq_true, ↓reduceIte, hlist] at hpop
          obtain ⟨h_hd, h_cur⟩ := Prod.mk.inj hpop
          have h_b : hd = b := Option.some.inj h_hd
          subst h_b; subst h_cur
          simp only [beq_self_eq_true, ↓reduceIte] at h1
          subst h1; exact hlist
      have hnest_eq : binds.nestedMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.1; rw [hf_fields.1] at h1; exact h1
      have hproj_eq : binds.projMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.2.1; rw [hf_fields.2.2.2.1] at h1; exact h1
      have hnest_proj_eq : binds.nestedProjMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.2.2; rw [hf_fields.2.2.2.2] at h1; exact h1
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb_arg]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt τ_arg _ mv1 ty1 hres_arg) $$
        Htl with ⟨%arg_hi, %⟨hty1, hrel_arg⟩, Hown_arg⟩
      subst hty1
      let a_param := cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
           ArgCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [oneMutBorrowAndByValSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hcar_st _ _ _, hcar_arg _ _ _]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg) := by
        rw [hsigIn]; rfl
      have h_comp1 :
          StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
          hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) := by
        rw [hvalid.ctx.carrier_ref]; exact h_st_eq.symm
      let pair_l1 : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
          ArgCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts :=
        cast h_adt_pair a_param
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_arg_eq.symm a_param
      have hst_cast :
          cast h_st_eq.symm pair_l1.1 =
          cast (hvalid.ctx.carrier_ref (.free 0) τ_st .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg).1 := by
        have h1 := hc_pair.1
        have hp1 :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) a_param).1 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg).1 := by
          dsimp only [a_param]; rw [cast_cast]
        apply eq_of_heq
        exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans
          ((heq_of_eq h1).trans ((heq_of_eq hp1).trans (cast_heq _ _).symm)))
      have harg_cast :
          cast h_arg_eq.symm pair_l1.2 =
          (cast (by rw [hsigIn]; rfl) binds.a_args :
            hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg).2 := by
        have h2 := hc_pair.2
        have hp2 :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) a_param).2 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) τ_st .Mut) × hvalid.ctx.carrier τ_arg).2 := by
          dsimp only [a_param]; rw [cast_cast]
        exact h2.trans hp2
      have hrel_st_l1 : hvalid.bridge.rel τ_st H_st hres_st (cast h_st_eq.symm pair_l1.1) st_hi := by
        rw [hst_cast]; exact hrel_st
      have hrel_arg_l1 : hvalid.bridge.rel τ_arg H_arg hres_arg (cast h_arg_eq.symm pair_l1.2) arg_hi := by
        rw [harg_cast]; exact hrel_arg
      have h_bk_eq :
          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff)
            (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = oneMutBorrowAndByValSig τ_st τ_arg τ_out from hsig]
        dsimp only [BackClosureTuple]
        rw [oneMutBorrowAndByValSig_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (oneMutBorrowAndByValSig τ_st τ_arg τ_out)).sig.nestedInnerRegions = [] from
          oneMutBorrowAndByValSig_nestedInnerRegions hnb_st hnb_arg hnb_out]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [oneMutBorrowAndByValSig_mainInSlotTys hnb_st hnb_arg hnb_out,
          oneMutBorrowAndByValSig_mainOutSlotTys hnb_st hnb_arg hnb_out, hadt]
        have heq_er := sio_evalHiCarrier_eq_of_eraseSlotTy_eq hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts adtMap (sio_symTy_eraseSlotTy_idem τ_st)
        simp [rightProdType, heq_er.trans (hcar_st _ _ _)]
      have h_out_sig_eq : OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
          hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut]; exact h_out_eq.symm
      let mkResVal :
          (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
           StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) →
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        fun p =>
          cast (by simp [hmut_true])
            (cast h_out_sig_eq p.1, cast h_bk_eq (fun () => Pure.pure p.2))
      let fPoly := oneMutBorrowAndByValPolyITreeModel info hinf τ_st τ_arg τ_out hsig hinfo_eq
        hnb_st hnb_arg hnb_out StCar ArgCar OutCar hcar_st hcar_arg hcar_out fStep
      have h_wp_step :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts a_param))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost
            (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              pair_l1.1 pair_l1.2)
            (fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p))) := by
        unfold fPoly oneMutBorrowAndByValPolyITreeModel
        dsimp only
        rw [cast_cast]
        have h_ty2 :
            (OutCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
             (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff)
               (StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts))) =
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := by
          rw [h_out_sig_eq, h_bk_eq]; simp [hmut_true]
        rw [sio_wpWith_cast_eq _ h_ty2, wpWith_bind_eq]
        congr 1; funext p
        rw [wpWith_pure]
        rw [sio_cast_prod_pair_eq h_out_sig_eq h_bk_eq (by simp [hmut_true]) h_ty2 p.1 (fun () => Pure.pure p.2)]
      have Hwp_conv :
          wpWith (MSpecs γt) ⊤ TermPost
            ((fun a_args =>
              cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args)
            binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost
            (fStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              pair_l1.1 pair_l1.2)
            (fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p))) := by
        dsimp only; rw [h_wp_step]
      icases Hwp_conv $$ Hwp with Hwp
      ihave Hfn := Hcore $$ %b.place %pair_l1.1 %pair_l1.2 %st_hi %v_b %arg_hi %hrel_st_l1 %hrel_arg_l1
        %(fun p => iprop(|={⊤}=> binds.Ψ (mkResVal p)))
      iapply Hfn $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_st.semInterp.resolvedTy.pointee)),
           (mv1, H_arg.semInterp.resolvedTy.ty)])
        %callee_ret_ty [] [Hown_b Hown_arg Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold oneMutBorrowAndByValLFnSpec
          iexists mv1
          isplitr; · ipureintro; exact ⟨rfl, hal_b⟩
          iframe Hown_b Hinb_b Hown_arg Hpool_u Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold oneMutBorrowAndByValLFnSpec at Hpost
        icases Hpost with ⟨%out_l1, %st'_l1, %out_hi, %st'_hi, %v_st', %⟨hrel_out, hrel_st'⟩,
          Hown_out, Hown_st', Hpool_u', Hψ_fupd⟩
        iapply threadWP_fupd
        imod Hψ_fupd with Hψ
        imodintro
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_out Hown_st' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists (mkResVal (out_l1, st'_l1)), ({} : CallBindCursor T GF Eff pc),
              ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [mkResVal]
            rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hown_out]
            · have h_rel_ret :
                  hvalid.bridge.rel τ_out H_out hres_out
                    (cast (by rw [hsigOut]) (cast h_out_sig_eq out_l1)) out_hi := by
                have hc : cast (by rw [hsigOut]) (cast h_out_sig_eq out_l1) = cast h_out_eq.symm out_l1 := by
                  rw [cast_cast]
                rw [hc]; exact hrel_out
              iapply (cnc_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                γt info (cast h_out_sig_eq out_l1) rv τ_out hsigOut hnb_out hres_out out_hi h_rel_ret)
              iexact Hown_out
            isplitl [Hown_st']
            · unfold BackTupleSpec
              rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in' %Ψ_back Hpool_b _Hwire Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [] := by
                rw [hinfo_eq, hsig]; exact oneMutBorrowAndByValSig_mainInSlotTys hnb_st hnb_arg hnb_out
              have hmo : mainOutSlotTysAt info (.free 0) = [τ_st.eraseSlotTy] := by
                rw [hinfo_eq, hsig]; exact oneMutBorrowAndByValSig_mainOutSlotTys hnb_st hnb_arg hnb_out
              have h_er_car : StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
                  hvalid.ctx.carrier τ_st.eraseSlotTy := by
                exact h_st_eq.symm.trans (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) (cast h_er_car st'_l1)
              have h_f2_ty :
                  BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap =
                  (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                    _root_.ITree.ITree (termE ⊕ₑ Eff)
                      (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                dsimp only [BackClosureTuple]
                rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
              have hcl_eq := mem_cast_closure1_app (Eff := Eff)
                (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (B_out := StCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
                (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                  hvalid.ctx.dicts info hvalid.ctx.adtMap)
                h_bk_eq h_f2_ty
                (by rw [hmi]; rfl)
                (by rw [hmo]; simp [rightProdType]; exact h_er_car)
                st'_l1 a_in'
              have h_a_out_eq :
                  cast (by rw [hmo]; simp [rightProdType]; exact h_er_car) st'_l1 = a_out := by
                dsimp only [a_out]; rw [cast_cast]
              irevert Hwp_back
              rw [hcl_eq, h_a_out_eq, wpWith_pure]
              iintro Hψ_b
              imod Hψ_b with Hψ_b
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_b]
              · have h_unpack_out :
                    unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨τ_st.eraseSlotTy, cast h_er_car st'_l1⟩] :=
                  mem_unpackRightProd_singleton_cast hvalid.ctx hmo (cast h_er_car st'_l1)
                have h_dir1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rw [SymTy.directMutSlotTysAt.eq_def]
                  simp [(sio_slotLists_nil_of_hasBorrows_false (.free 0) τ_arg hnb_arg).1]
                have h_proj0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]
                  simp [(sio_slotLists_nil_of_hasBorrows_false (.free 0) τ_arg hnb_arg).2.1]
                have h_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have h_proj_orig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] :=
                  mem_projMutOrigAdtTysAt_flatMap_nil h_proj0
                have h_nest_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq, h_unpack_out]
                iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ h_dir1 h_proj0 h_nest0 h_proj_orig h_nest_orig b τ_st.eraseSlotTy
                  (cast h_er_car st'_l1))
                have h_er_cast_eq :
                    cast h_er_car st'_l1 =
                    cast (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem τ_st)).symm
                      (cast h_st_eq.symm st'_l1) := by
                  rw [cast_cast]
                rw [h_er_cast_eq]
                iapply (ownMutBindPlace_restore_eraseCompat hvalid.env hvalid.ctx hvalid.bridge γt τ_st H_st
                  hres_st her_st b her_b hb_nb hal_b v_st' (cast h_st_eq.symm st'_l1) st'_hi hrel_st')
                iframe Haddr_b Hown_st' Hinb_b
              · iexact Hψ_b
            · iapply (ShrReturnWands_of_noCompound binds ({} : CallBindCursor T GF Eff pc) γt (by
                intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              rw [hshr_eq]
              iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iexact Hpool'

end MutBorrowStateEngine

/-! ## Section 1: `CoreRange<A>` & `<Range<A> as Iterator>::next` (`RangeAndIterNextSection`) -/

section RangeAndIterNextSection

/-- Canonical Lean carrier for `core::ops::range::Range<A> = { start: A, end: A }`. -/
structure CoreRange (A : Type) : Type where
  start : A
  end_  : A
  deriving DecidableEq, Repr, Inhabited

namespace CoreRange

def toProd {A : Type} (r : CoreRange A) : A × A := (r.start, r.end_)
def ofProd {A : Type} (p : A × A) : CoreRange A := ⟨p.1, p.2⟩

@[simp] theorem ofProd_toProd {A : Type} (r : CoreRange A) : ofProd (toProd r) = r := by
  cases r; rfl

@[simp] theorem toProd_ofProd {A : Type} (p : A × A) : toProd (ofProd p) = p := by
  cases p; rfl

end CoreRange

/-- Layer-1 trait-dictionary method table for `core::iter::range::Step` / `Iterator for Range<A>`. -/
structure RangeStepMethods (Eff : _root_.ITree.Effect.{0}) (A : Type) : Type where
  nextItree : CoreRange A → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option A × CoreRange A)

/-- Build a pure `RangeStepMethods` dictionary from a total transition `step : CoreRange A → Option A × CoreRange A`. -/
def RangeStepMethods.ofPureStep {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (step : CoreRange A → Option A × CoreRange A) : RangeStepMethods Eff A where
  nextItree r := Pure.pure (step r)

@[simp] theorem RangeStepMethods.ofPureStep_nextItree {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (step : CoreRange A → Option A × CoreRange A) (r : CoreRange A) :
    (RangeStepMethods.ofPureStep (Eff := Eff) step).nextItree r = Pure.pure (step r) := rfl

/-! ### 1.1 Concrete `Range<usize>` & `Range<i32>` Iterators, List Unrollings, & `wpWith` Laws -/

theorem usize_succ_lt_of_lt {a b : Usize64} (h : a.toNat < b.toNat) :
    a.toNat + 1 < 2 ^ UIntTy.numBits 64 .Usize :=
  Nat.lt_of_le_of_lt h b.toNat_lt

/-- Pure transition for `<Range<usize> as Iterator>::next(&mut r)` (`2024/Day09`, `2024/Day18`, `2018/Day03`). -/
def usize_range_next_pure (r : CoreRange Usize64) : Option Usize64 × CoreRange Usize64 :=
  if h : r.start.toNat < r.end_.toNat then
    (some r.start, ⟨UScalar.ofNatCore (r.start.toNat + 1) (usize_succ_lt_of_lt h), r.end_⟩)
  else
    (none, r)

def usize_range_next_result (r : CoreRange Usize64) : Result (Option Usize64 × CoreRange Usize64) :=
  .ok (usize_range_next_pure r)

def usize_range_next_itree {Eff : _root_.ITree.Effect.{0}} (r : CoreRange Usize64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option Usize64 × CoreRange Usize64) :=
  Pure.pure (usize_range_next_pure r)

def usizeRangeStepMethods {Eff : _root_.ITree.Effect.{0}} : RangeStepMethods Eff Usize64 :=
  RangeStepMethods.ofPureStep usize_range_next_pure

/-- Mathematical list of elements remaining in `r : CoreRange Usize64`. -/
def usizeRangeToList (r : CoreRange Usize64) : List Usize64 :=
  if h : r.start.toNat < r.end_.toNat then
    r.start :: usizeRangeToList ⟨UScalar.ofNatCore (r.start.toNat + 1) (usize_succ_lt_of_lt h), r.end_⟩
  else
    []
termination_by r.end_.toNat - r.start.toNat
decreasing_by
  simp_wf
  have hval : (UScalar.ofNatCore (ptrBits := 64) (ty := .Usize) (r.start.toNat + 1)
      (usize_succ_lt_of_lt h)).toNat = r.start.toNat + 1 := rfl
  rw [hval]; omega

theorem usizeRangeToList_empty {r : CoreRange Usize64} (h : r.end_.toNat ≤ r.start.toNat) :
    usizeRangeToList r = [] := by
  rw [usizeRangeToList]; exact dite_eq_right (Nat.not_lt.mpr h)

theorem usizeRangeToList_step {r : CoreRange Usize64} (h : r.start.toNat < r.end_.toNat) :
    usizeRangeToList r =
      r.start :: usizeRangeToList ⟨UScalar.ofNatCore (r.start.toNat + 1) (usize_succ_lt_of_lt h), r.end_⟩ := by
  rw [usizeRangeToList]; exact dite_eq_left h

private theorem usizeRangeToList_length_aux :
    ∀ (k : Nat) (r : CoreRange Usize64), r.end_.toNat - r.start.toNat = k →
      (usizeRangeToList r).length = k
  | 0, r, hk => by
    have hge : r.end_.toNat ≤ r.start.toNat := by omega
    rw [usizeRangeToList_empty hge]; rfl
  | k + 1, r, hk => by
    have hlt : r.start.toNat < r.end_.toNat := by omega
    let r' : CoreRange Usize64 := ⟨UScalar.ofNatCore (r.start.toNat + 1) (usize_succ_lt_of_lt hlt), r.end_⟩
    have hr'_start : r'.start.toNat = r.start.toNat + 1 := rfl
    have hk' : r'.end_.toNat - r'.start.toNat = k := by
      change r.end_.toNat - r'.start.toNat = k; rw [hr'_start]; omega
    rw [usizeRangeToList_step hlt, List.length_cons, usizeRangeToList_length_aux k r' hk']

theorem usizeRangeToList_length (r : CoreRange Usize64) :
    (usizeRangeToList r).length = r.end_.toNat - r.start.toNat :=
  usizeRangeToList_length_aux (r.end_.toNat - r.start.toNat) r rfl

/-- Pure transition for `<Range<i32> as Iterator>::next(&mut r)` (`2018/Day09`). -/
def i32_range_next_pure (r : CoreRange I32) : Option I32 × CoreRange I32 :=
  if r.start.val < r.end_.val then
    (some r.start, ⟨⟨BitVec.ofInt 32 (r.start.val + 1)⟩, r.end_⟩)
  else
    (none, r)

def i32_range_next_result (r : CoreRange I32) : Result (Option I32 × CoreRange I32) :=
  .ok (i32_range_next_pure r)

def i32_range_next_itree {Eff : _root_.ITree.Effect.{0}} (r : CoreRange I32) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option I32 × CoreRange I32) :=
  Pure.pure (i32_range_next_pure r)

def i32RangeStepMethods {Eff : _root_.ITree.Effect.{0}} : RangeStepMethods Eff I32 :=
  RangeStepMethods.ofPureStep i32_range_next_pure

theorem i32_succ_val_of_lt {a b : I32} (h : a.val < b.val) :
    (⟨BitVec.ofInt 32 (a.val + 1)⟩ : I32).val = a.val + 1 := by
  have ha := a.hBounds
  have hb := b.hBounds
  change -((2 : Int) ^ 31) ≤ a.val ∧ a.val < (2 : Int) ^ 31 at ha
  change -((2 : Int) ^ 31) ≤ b.val ∧ b.val < (2 : Int) ^ 31 at hb
  change (BitVec.ofInt 32 (a.val + 1)).toInt = a.val + 1
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

/-- Mathematical list of elements remaining in `r : CoreRange I32`. -/
def i32RangeToList (r : CoreRange I32) : List I32 :=
  if h : r.start.val < r.end_.val then
    r.start :: i32RangeToList ⟨⟨BitVec.ofInt 32 (r.start.val + 1)⟩, r.end_⟩
  else
    []
termination_by (r.end_.val - r.start.val).toNat
decreasing_by
  simp_wf
  rw [i32_succ_val_of_lt h]; omega

theorem i32RangeToList_empty {r : CoreRange I32} (h : r.end_.val ≤ r.start.val) :
    i32RangeToList r = [] := by
  rw [i32RangeToList]; exact dite_eq_right (Int.not_lt.mpr h)

theorem i32RangeToList_step {r : CoreRange I32} (h : r.start.val < r.end_.val) :
    i32RangeToList r = r.start :: i32RangeToList ⟨⟨BitVec.ofInt 32 (r.start.val + 1)⟩, r.end_⟩ := by
  rw [i32RangeToList]; exact dite_eq_left h

section RangeWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_usize_range_next (r : CoreRange Usize64)
    (Φ : (Option Usize64 × CoreRange Usize64) → IProp GF) :
    Φ (usize_range_next_pure r) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (usize_range_next_itree (Eff := Eff) r) Φ := by
  unfold usize_range_next_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_usize_range_next (r : CoreRange Usize64)
    (Φ : (Option Usize64 × CoreRange Usize64) → IProp GF) :
    Φ (usize_range_next_pure r) ⊢@{IProp GF}
      wp MSpecs M (usize_range_next_itree (Eff := Eff) r) Φ :=
  wpWith_usize_range_next r Φ

theorem wpWith_i32_range_next (r : CoreRange I32)
    (Φ : (Option I32 × CoreRange I32) → IProp GF) :
    Φ (i32_range_next_pure r) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (i32_range_next_itree (Eff := Eff) r) Φ := by
  unfold i32_range_next_itree; rw [wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_i32_range_next (r : CoreRange I32)
    (Φ : (Option I32 × CoreRange I32) → IProp GF) :
    Φ (i32_range_next_pure r) ⊢@{IProp GF}
      wp MSpecs M (i32_range_next_itree (Eff := Eff) r) Φ :=
  wpWith_i32_range_next r Φ

end RangeWpLaws

/-! ### 1.2 Layer-2 `rangeHiTyRelWithSem` & `rangeHiTyRel` (`HiTy = CoreRange H_T.HiTy`) -/

section RangeHiTyRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

def rangeHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (rangeSem : SemTyInterp T GF pc)
    (br : TupleSemBridge pc (.cons H_T (.cons H_T .nil)) rangeSem) : HiTyRel T GF Eff pc :=
  (tupleHiTyRelWithSem (.cons H_T (.cons H_T .nil)) rangeSem br).iso
    (fun (p : H_T.HiTy × H_T.HiTy × Unit) => CoreRange.mk p.1 p.2.1)
    (fun (r : CoreRange H_T.HiTy) => (r.start, r.end_, ())) (fun ⟨_, _, ()⟩ => rfl) (fun ⟨_, _⟩ => rfl)

def rangeHiTyRel (H_T : HiTyRel T GF Eff pc) (sizedFields : List (Offset × _root_.MiniRust.Ty))
    (head : TupleHeadLayout) (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H_T.semInterp.resolvedTy.ty, H_T.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) : HiTyRel T GF Eff pc :=
  (structHiTyRel (.cons H_T (.cons H_T .nil)) sizedFields head hwf htys hnp).iso
    (fun (p : H_T.HiTy × H_T.HiTy × Unit) => CoreRange.mk p.1 p.2.1)
    (fun (r : CoreRange H_T.HiTy) => (r.start, r.end_, ())) (fun ⟨_, _, ()⟩ => rfl) (fun ⟨_, _⟩ => rfl)

@[simp] theorem rangeHiTyRel_HiTy (H_T : HiTyRel T GF Eff pc)
    (sizedFields : List (Offset × _root_.MiniRust.Ty)) (head : TupleHeadLayout)
    (hwf : (_root_.MiniRust.Ty.Tuple sizedFields head none).Wf T pc.env.prog)
    (htys : sizedFields.map (·.2) = [H_T.semInterp.resolvedTy.ty, H_T.semInterp.resolvedTy.ty])
    (hnp : NonPackedTy T (.Tuple sizedFields head none) = true) :
    (rangeHiTyRel H_T sizedFields head hwf htys hnp).HiTy = CoreRange H_T.HiTy := rfl

end RangeHiTyRel

/-! ### 1.3 Crate-Parametric `mkRangeNextExternFunCharon` (`fn<'r0>(&'r0 mut Range<A>) -> Option<A>`) -/

/-- Canonical `mkCrateAdtCarrierMap` carrier for `core::ops::range::Range<α>` (`start × end`). -/
abbrev CrateRangeCarrier (α : Type) : Type := α × α
def crateRangeToCoreRange {α : Type} (p : CrateRangeCarrier α) : CoreRange α := ⟨p.1, p.2⟩
def coreRangeToCrateRange {α : Type} (r : CoreRange α) : CrateRangeCarrier α := (r.start, r.end_)

@[simp] theorem crateRangeToCoreRange_coreRangeToCrateRange {α : Type} (r : CoreRange α) :
    crateRangeToCoreRange (coreRangeToCrateRange r) = r := by cases r; rfl

@[simp] theorem coreRangeToCrateRange_crateRangeToCoreRange {α : Type} (p : CrateRangeCarrier α) :
    coreRangeToCrateRange (crateRangeToCoreRange p) = p := by cases p; rfl

/-- Carrier-adapted `Range::next` `ITree` model (`RCar` = `α × α` or `CoreRange α`, `OCar` = `CrateOptionCarrier α` or `Option α`). -/
def range_next_carrier_itree {Eff : _root_.ITree.Effect.{0}} {A RCar OCar : Type}
    (step : RangeStepMethods Eff A)
    (toCoreRange : RCar → CoreRange A) (ofCoreRange : CoreRange A → RCar)
    (ofOption : Option A → OCar) (r : RCar) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OCar × RCar) :=
  step.nextItree (toCoreRange r) >>= fun p => Pure.pure (ofOption p.1, ofCoreRange p.2)

section RangeNextExtern

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

omit [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_range_next_carrier {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {A RCar OCar : Type}
    (step : RangeStepMethods Eff A)
    (toCoreRange : RCar → CoreRange A) (ofCoreRange : CoreRange A → RCar)
    (ofOption : Option A → OCar) (r : RCar) (Φ : (OCar × RCar) → IProp GF) :
    wpWith MSpecs M TermPost (step.nextItree (toCoreRange r))
      (fun p => Φ (ofOption p.1, ofCoreRange p.2)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (range_next_carrier_itree step toCoreRange ofCoreRange ofOption r) Φ := by
  unfold range_next_carrier_itree
  rw [wpWith_bind_eq]
  refine wpWith_mono (fun p => ?_)
  rw [wpWith_pure]; iintro HΦ; imodintro; iexact HΦ

/-- Resolution witness for `<Range<A> as Iterator>::next(&'r0 mut rangeTy) -> optTy`,
    carrier-parametric over `RangeCar` (`CrateRangeCarrier` or `CoreRange`) and `OptCar`
    (`CrateOptionCarrier` or `Option`) so `hrange_car` & `hopt_car` close by `rfl` on `mkCrateAdtCarrierMap`. -/
structure RangeNextInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (rangeTy optTy : SymTy)
    (RangeCar OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (_hrange_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d rangeTy adtMap = RangeCar tyC cV d)
    (_hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (_hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_range   : HiTyRel X86_64 GF Eff pc
  H_opt     : HiTyRel X86_64 GF Eff pc
  hres_rng  : hvalid.env.resolve? rangeTy = some H_range
  hres_opt  : hvalid.env.resolve? optTy = some H_opt
  her_rng   : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge rangeTy H_range

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem RangeNextInstResolved.h_rng_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel} {rangeTy optTy : SymTy}
    {RangeCar OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hrange_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d rangeTy adtMap = RangeCar tyC cV d}
    {hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : RangeNextInstResolved rangeTy optTy RangeCar OptCar hrange_car hopt_car hvalid hadt) :
    hvalid.ctx.carrier rangeTy =
      RangeCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hrange_car _ _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem RangeNextInstResolved.h_opt_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel} {rangeTy optTy : SymTy}
    {RangeCar OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type}
    {hrange_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d rangeTy adtMap = RangeCar tyC cV d}
    {hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : RangeNextInstResolved rangeTy optTy RangeCar OptCar hrange_car hopt_car hvalid hadt) :
    hvalid.ctx.carrier optTy =
      OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hopt_car _ _ _

/-- Package `<Range<A> as Iterator>::next(&'r0 mut Range<A>) -> Option<A>` as a carrier-parametric
    `ExternFunCharon` (`RangeCar := CrateRangeCarrier ∘ ACar`, `OptCar := CrateOptionCarrier ∘ ACar`
    closes `hrange_car` & `hopt_car` by `rfl` on `mkCrateAdtCarrierMap`, `[P1-B148-2]`). -/
noncomputable def mkRangeNextExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (rangeTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig rangeTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_rng : rangeTy.hasBorrows = false) (hnb_opt : optTy.hasBorrows = false)
    (ACar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (RangeCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type :=
      fun tyC cV {_lay} d => CrateRangeCarrier (ACar tyC cV d))
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type :=
      fun tyC cV {_lay} d => CrateOptionCarrier (ACar tyC cV d))
    (toCoreRange : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      RangeCar tyC cV d → CoreRange (ACar tyC cV d))
    (ofCoreRange : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      CoreRange (ACar tyC cV d) → RangeCar tyC cV d)
    (ofOption : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (ACar tyC cV d) → OptCar tyC cV d)
    (hrange_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d rangeTy adtMap = RangeCar tyC cV d)
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (extractStep : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      RangeStepMethods Eff (ACar tyCarriers constVals dicts))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : RangeNextInstResolved rangeTy optTy RangeCar OptCar hrange_car hopt_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace)
            (r_l1 : RangeCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
            (r_hi : rw.H_range.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel rangeTy rw.H_range rw.hres_rng (cast rw.h_rng_eq.symm r_l1) r_hi)
            (Ψ : (OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
                  RangeCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_range rw.H_opt MSpecs TermPost p_st r_hi v_st
                (range_next_carrier_itree
                  (extractStep hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                  (toCoreRange hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
                  (ofCoreRange hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
                  (ofOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) r_l1)
                (fun r'_l1 r'_hi => hvalid.bridge.rel rangeTy rw.H_range rw.hres_rng (cast rw.h_rng_eq.symm r'_l1) r'_hi)
                (fun o_l1 o_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt (cast rw.h_opt_eq.symm o_l1) o_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        RangeNextInstResolved rangeTy optTy RangeCar OptCar hrange_car hopt_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowStatePolyITreeModel info hinf rangeTy optTy hsig hinfo_eq hnb_rng hnb_opt
    RangeCar OptCar hrange_car hopt_car
    (fun tyC cV lay d r => range_next_carrier_itree (extractStep tyC cV lay d)
      (toCoreRange tyC cV d) (ofCoreRange tyC cV d) (ofOption tyC cV d) r)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowState_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      rangeTy optTy hsig hinfo_eq hnb_rng hnb_opt hadt RangeCar OptCar hrange_car hopt_car
      (fun tyC cV lay d r => range_next_carrier_itree (extractStep tyC cV lay d)
        (toCoreRange tyC cV d) (ofCoreRange tyC cV d) (ofOption tyC cV d) r)
      rw.hres_rng rw.hres_opt rw.her_rng binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end RangeNextExtern

end RangeAndIterNextSection

/-! ## Section 2: `<[T]>::fill` & `<[T]>::sort_unstable` (`SliceFillAndSortSection`) -/

section SliceFillAndSortSection

/-! ### 2.1 `CoreCloneMethods` & `<[T]>::fill` (`Aoc2024Day18`) -/

/-- Layer-1 trait-dictionary method table for `core::clone::Clone` (`clone(&self) -> Self`). -/
structure CoreCloneMethods (Eff : _root_.ITree.Effect.{0}) (T : Type) : Type where
  cloneItree : T → _root_.ITree.ITree (termE ⊕ₑ Eff) T

/-- Pure `Copy`-backed `CoreCloneMethods` dictionary (`clone x = pure x`). -/
def CoreCloneMethods.ofCopy {Eff : _root_.ITree.Effect.{0}} {T : Type} : CoreCloneMethods Eff T where
  cloneItree x := Pure.pure x

@[simp] theorem CoreCloneMethods.ofCopy_cloneItree {Eff : _root_.ITree.Effect.{0}} {T : Type} (x : T) :
    (CoreCloneMethods.ofCopy (Eff := Eff)).cloneItree x = Pure.pure x := rfl

def boolCloneMethods {Eff : _root_.ITree.Effect.{0}} : CoreCloneMethods Eff Bool :=
  CoreCloneMethods.ofCopy

def uScalarCloneMethods {Eff : _root_.ITree.Effect.{0}} (uty : MiniRust.LLBC.UIntTy) :
    CoreCloneMethods Eff (UScalar 64 uty) :=
  CoreCloneMethods.ofCopy

def iScalarCloneMethods {Eff : _root_.ITree.Effect.{0}} (ity : MiniRust.LLBC.IntTy) :
    CoreCloneMethods Eff (IScalar 64 ity) :=
  CoreCloneMethods.ofCopy

/-- Element-cloning loop producing `n` copies of `v : T` (used by both `<[T]>::fill` and
    `alloc::vec::from_elem_global`). -/
def cloneReplicateItree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cl : CoreCloneMethods Eff T) : Nat → T → _root_.ITree.ITree (termE ⊕ₑ Eff) (List T)
  | 0, _ => Pure.pure []
  | n + 1, v =>
    cl.cloneItree v >>= fun v_hd =>
      cloneReplicateItree cl n v >>= fun vs_tl =>
        Pure.pure (v_hd :: vs_tl)

@[simp] theorem cloneReplicateItree_ofCopy {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (n : Nat) (v : T) :
    cloneReplicateItree (CoreCloneMethods.ofCopy (Eff := Eff)) n v =
      Pure.pure (List.replicate n v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cloneReplicateItree, CoreCloneMethods.ofCopy_cloneItree, List.replicate_succ]
    rw [pure_bind, ih, pure_bind]

/-- Layer-1 `ITree` model for `core::slice::<impl [T]>::fill(&'r0 mut [T], value: T) -> ()` (`2024/Day18`). -/
def slice_fill_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cl : CoreCloneMethods Eff T) (xs : List T) (v : T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List T) :=
  cloneReplicateItree cl xs.length v >>= fun xs' => Pure.pure ((), xs')

@[simp] theorem slice_fill_itree_ofCopy {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (xs : List T) (v : T) :
    slice_fill_itree (CoreCloneMethods.ofCopy (Eff := Eff)) xs v =
      Pure.pure ((), List.replicate xs.length v) := by
  unfold slice_fill_itree
  rw [cloneReplicateItree_ofCopy, pure_bind]

section SliceFillWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_slice_fill_ofCopy {T : Type} (xs : List T) (v : T)
    (Φ : (Unit × List T) → IProp GF) :
    Φ ((), List.replicate xs.length v) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (slice_fill_itree (CoreCloneMethods.ofCopy (Eff := Eff)) xs v) Φ := by
  rw [slice_fill_itree_ofCopy, wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_slice_fill_ofCopy {T : Type} (xs : List T) (v : T)
    (Φ : (Unit × List T) → IProp GF) :
    Φ ((), List.replicate xs.length v) ⊢@{IProp GF}
      wp MSpecs M (slice_fill_itree (CoreCloneMethods.ofCopy (Eff := Eff)) xs v) Φ :=
  wpWith_slice_fill_ofCopy xs v Φ

end SliceFillWpLaws

/-! ### 2.2 Total `listSortBy` (`.Perm`, `.length`, `List.Pairwise`) & `<[T]>::sort_unstable` (`Aoc2018Day03`) -/

theorem LawfulTotalOrd.not_gt_of_gt {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) {x y : A} (hxy : cmp x y = .gt) : cmp y x ≠ .gt := by
  rw [h.flip_eq x y, hxy]; decide

theorem LawfulTotalOrd.not_gt_trans {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) {a b c : A}
    (hab : cmp a b ≠ .gt) (hbc : cmp b c ≠ .gt) : cmp a c ≠ .gt := by
  cases h1 : cmp a b with
  | gt => exact False.elim (hab h1)
  | eq =>
    have heq := (h.eq_iff a b).mp h1
    subst heq; exact hbc
  | lt =>
    cases h2 : cmp b c with
    | gt => exact False.elim (hbc h2)
    | eq =>
      have heq := (h.eq_iff b c).mp h2
      subst heq; rw [h1]; decide
    | lt =>
      rw [h.trans_lt a b c h1 h2]; decide

/-- Deterministic insertion into a sorted list under `cmp : T → T → Ordering`. -/
def listInsertBy {T : Type} (cmp : T → T → Ordering) (x : T) : List T → List T
  | [] => [x]
  | y :: ys =>
    match cmp x y with
    | .gt => y :: listInsertBy cmp x ys
    | _   => x :: y :: ys

/-- Canonical total sort on `List T` under `cmp : T → T → Ordering`. -/
def listSortBy {T : Type} (cmp : T → T → Ordering) : List T → List T
  | [] => []
  | x :: xs => listInsertBy cmp x (listSortBy cmp xs)

theorem mem_listInsertBy {T : Type} (cmp : T → T → Ordering) (x z : T) :
    ∀ (ys : List T), z ∈ listInsertBy cmp x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [listInsertBy]
  | y :: ys => by
    unfold listInsertBy
    cases cmp x y
    · simp
    · simp
    · simp only [List.mem_cons, mem_listInsertBy cmp x z ys]
      exact ⟨by rintro (rfl | rfl | h) <;> simp [*], by rintro (rfl | rfl | h) <;> simp [*]⟩

theorem listInsertBy_perm {T : Type} (cmp : T → T → Ordering) (x : T) :
    ∀ (ys : List T), (listInsertBy cmp x ys).Perm (x :: ys)
  | [] => List.Perm.refl [x]
  | y :: ys => by
    unfold listInsertBy
    cases cmp x y
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · exact ((listInsertBy_perm cmp x ys).cons y).trans (List.Perm.swap x y ys)

/-- `(listSortBy cmp xs)` is a permutation of `xs`. -/
theorem listSortBy_perm {T : Type} (cmp : T → T → Ordering) :
    ∀ (xs : List T), (listSortBy cmp xs).Perm xs
  | [] => List.Perm.refl []
  | x :: xs => (listInsertBy_perm cmp x (listSortBy cmp xs)).trans ((listSortBy_perm cmp xs).cons x)

@[simp] theorem listSortBy_length {T : Type} (cmp : T → T → Ordering) (xs : List T) :
    (listSortBy cmp xs).length = xs.length :=
  (listSortBy_perm cmp xs).length_eq

theorem mem_listSortBy_iff {T : Type} (cmp : T → T → Ordering) (z : T) (xs : List T) :
    z ∈ listSortBy cmp xs ↔ z ∈ xs :=
  (listSortBy_perm cmp xs).mem_iff

theorem listInsertBy_pairwise {T : Type} {cmp : T → T → Ordering}
    (hlaw : LawfulTotalOrd cmp) (x : T) :
    ∀ {ys : List T}, List.Pairwise (fun a b => cmp a b ≠ .gt) ys →
      List.Pairwise (fun a b => cmp a b ≠ .gt) (listInsertBy cmp x ys)
  | [], _ => List.pairwise_singleton _ x
  | y :: ys, List.Pairwise.cons hy_all hpw_ys => by
    unfold listInsertBy
    cases hxy : cmp x y
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons hy_all hpw_ys)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · rw [hxy]; decide
      · exact hlaw.not_gt_trans (by rw [hxy]; decide) (hy_all z hzy)
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons hy_all hpw_ys)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · rw [hxy]; decide
      · exact hlaw.not_gt_trans (by rw [hxy]; decide) (hy_all z hzy)
    · refine List.Pairwise.cons ?_ (listInsertBy_pairwise hlaw x hpw_ys)
      intro z hz
      rcases (mem_listInsertBy cmp x z ys).mp hz with rfl | hzy
      · exact hlaw.not_gt_of_gt hxy
      · exact hy_all z hzy

/-- `(listSortBy cmp xs)` is pairwise non-decreasing (`cmp a b ≠ .gt`) whenever `LawfulTotalOrd cmp`. -/
theorem listSortBy_pairwise {T : Type} {cmp : T → T → Ordering}
    (hlaw : LawfulTotalOrd cmp) :
    ∀ (xs : List T), List.Pairwise (fun a b => cmp a b ≠ .gt) (listSortBy cmp xs)
  | [] => List.Pairwise.nil
  | x :: xs => listInsertBy_pairwise hlaw x (listSortBy_pairwise hlaw xs)

/-- Effectful `ITree` insertion helper over `ord : CoreOrdMethods Eff T`. -/
def listInsertByM {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (ord : CoreOrdMethods Eff T) (x : T) : List T → _root_.ITree.ITree (termE ⊕ₑ Eff) (List T)
  | [] => Pure.pure [x]
  | y :: ys =>
    ord.cmpItree x y >>= fun o =>
      match o with
      | .gt => listInsertByM ord x ys >>= fun zs => Pure.pure (y :: zs)
      | _   => Pure.pure (x :: y :: ys)

/-- Effectful `ITree` sort helper over `ord : CoreOrdMethods Eff T`, reducing to `Pure.pure (listSortBy cmp xs)`
    for any pure `CoreOrdMethods.ofTotalCmp cmp`. -/
def listSortByM {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (ord : CoreOrdMethods Eff T) : List T → _root_.ITree.ITree (termE ⊕ₑ Eff) (List T)
  | [] => Pure.pure []
  | x :: xs => listSortByM ord xs >>= fun ys => listInsertByM ord x ys

@[simp] theorem listInsertByM_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cmp : T → T → Ordering) (x : T) (ys : List T) :
    listInsertByM (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) x ys =
      Pure.pure (listInsertBy cmp x ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [listInsertByM, listInsertBy]
    dsimp only [CoreOrdMethods.ofTotalCmp] at ih ⊢
    rw [pure_bind]
    cases cmp x y
    · rfl
    · rfl
    · dsimp only; rw [ih, pure_bind]

@[simp] theorem listSortByM_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cmp : T → T → Ordering) (xs : List T) :
    listSortByM (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs =
      Pure.pure (listSortBy cmp xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSortByM, listSortBy]
    rw [ih, pure_bind, listInsertByM_ofTotalCmp]

/-- Layer-1 `ITree` model for `core::slice::<impl [T]>::sort_unstable(&'r0 mut [T]) -> ()` (`2018/Day03`). -/
def slice_sort_unstable_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (ord : CoreOrdMethods Eff T) (xs : List T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List T) :=
  listSortByM ord xs >>= fun xs' => Pure.pure ((), xs')

@[simp] theorem slice_sort_unstable_itree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (cmp : T → T → Ordering) (xs : List T) :
    slice_sort_unstable_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs =
      Pure.pure ((), listSortBy cmp xs) := by
  unfold slice_sort_unstable_itree
  rw [listSortByM_ofTotalCmp, pure_bind]

section SliceSortWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

/-- High-level `wpWith` specification for `slice_sort_unstable_itree` under `LawfulTotalOrd cmp`:
    hands callers the sorted output `xs' = listSortBy cmp xs` together with its permutation,
    length-preservation, and `List.Pairwise` non-decreasing proofs! -/
theorem wpWith_slice_sort_unstable_ofTotalCmp {T : Type}
    {cmp : T → T → Ordering} (hlaw : LawfulTotalOrd cmp) (xs : List T)
    (Φ : (Unit × List T) → IProp GF) :
    (∀ xs' : List T,
      ⌜xs' = listSortBy cmp xs ∧ xs'.Perm xs ∧ xs'.length = xs.length ∧
        List.Pairwise (fun a b => cmp a b ≠ .gt) xs'⌝ -∗ Φ ((), xs')) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (slice_sort_unstable_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs) Φ := by
  rw [slice_sort_unstable_itree_ofTotalCmp, wpWith_pure]
  iintro H; imodintro
  iapply H $$ %(listSortBy cmp xs) []
  ipureintro
  exact ⟨rfl, listSortBy_perm cmp xs, listSortBy_length cmp xs, listSortBy_pairwise hlaw xs⟩

theorem wp_slice_sort_unstable_ofTotalCmp {T : Type}
    {cmp : T → T → Ordering} (hlaw : LawfulTotalOrd cmp) (xs : List T)
    (Φ : (Unit × List T) → IProp GF) :
    (∀ xs' : List T,
      ⌜xs' = listSortBy cmp xs ∧ xs'.Perm xs ∧ xs'.length = xs.length ∧
        List.Pairwise (fun a b => cmp a b ≠ .gt) xs'⌝ -∗ Φ ((), xs')) ⊢@{IProp GF}
      wp MSpecs M
        (slice_sort_unstable_itree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) xs) Φ :=
  wpWith_slice_sort_unstable_ofTotalCmp hlaw xs Φ

end SliceSortWpLaws

/-! ### 2.3 Crate-Parametric `ExternFunCharon` Builders for `<[T]>::fill` & `<[T]>::sort_unstable` -/

section SliceFillAndSortExtern

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_hb_tv0 : (SymTy.typeVar 0).hasBorrows = false := by
  rw [SymTy.hasBorrows.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_hb_slice_tv0 : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
  rw [SymTy.hasBorrows.eq_def]; exact sio_hb_tv0

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_hb_unit : SymTy.unit.hasBorrows = false := by
  unfold SymTy.unit; rw [SymTy.hasBorrows.eq_def]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_hb_usize : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by
  rw [SymTy.hasBorrows.eq_def]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem x86_resolve_unit (env : HiTypeEnv X86_64 GF Eff pc) :
    env.resolve? .unit = some (unitHiTyRel pc) := by
  dsimp only [HiTypeEnv.resolve?, SymTy.unit]
  rw [resolveSymHiTyRel?.eq_def]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_evalHiCarrier_slice_typeVar0 {krate : Crate} {fd : FunDecl}
    (hnt : 0 < fd.generics.numTypes) (adtMap : AdtCarrierMap)
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (d : TraitDictTuple Eff krate fd tyC cV lay) :
    evalHiCarrier krate fd tyC cV d (.slice (.typeVar 0)) adtMap = List (tyC ⟨0, hnt⟩) := by
  rw [slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem sio_evalHiCarrier_unit {krate : Crate} {fd : FunDecl} (adtMap : AdtCarrierMap)
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (d : TraitDictTuple Eff krate fd tyC cV lay) :
    evalHiCarrier krate fd tyC cV d .unit adtMap = Unit := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; rfl

/-- Resolution witness for `<[T]>::fill` and `<[T]>::sort_unstable` at `T = .typeVar 0`. -/
structure SliceElemInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) : Type 1 where
  H_T    : HiTyRel X86_64 GF Eff pc
  hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true
  hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T

noncomputable def SliceElemInstResolved.H_sl
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    (rw : SliceElemInstResolved hvalid) : HiTyRel X86_64 GF Eff pc :=
  sliceHiTyRel rw.H_T rw.hsized

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem SliceElemInstResolved.hres_sl
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    (rw : SliceElemInstResolved hvalid) :
    hvalid.env.resolve? (.slice (.typeVar 0)) = some rw.H_sl :=
  resolveSymHiTyRel?_slice_typeVar0 hvalid.env rw.hres_T rw.hsized

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sio_carrier_slice_tv0_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hnt : 0 < fd.generics.numTypes)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    hvalid.ctx.carrier (.slice (.typeVar 0)) = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact sio_evalHiCarrier_slice_typeVar0 hnt adtMap _ _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sio_carrier_tv0_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hnt : 0 < fd.generics.numTypes)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact mem_evalHiCarrier_typeVar_adt _ _ _ adtMap hnt

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sio_carrier_unit_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    hvalid.ctx.carrier .unit = Unit := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact sio_evalHiCarrier_unit adtMap _ _ _

/-- Package `core::slice::<impl [T]>::fill(&'r0 mut [T0], T0) -> ()` as a crate-parametric
    `ExternFunCharon` (`Aoc2024Day18`). -/
noncomputable def mkSliceFillExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = oneMutBorrowAndByValSig (.slice (.typeVar 0)) (.typeVar 0) .unit)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (extractClone : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      CoreCloneMethods Eff (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : SliceElemInstResolved hvalid),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (v_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩)
            (xs_hi : rw.H_sl.HiTy) (v_st : LLBCVal) (v_hi : rw.H_T.HiTy)
            (_ : hvalid.bridge.rel (.slice (.typeVar 0)) rw.H_sl rw.hres_sl (cast (sio_carrier_slice_tv0_eq hnt hvalid hadt).symm xs_l1) xs_hi)
            (_ : hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T (cast (sio_carrier_tv0_eq hnt hvalid hadt).symm v_l1) v_hi)
            (Ψ : (Unit × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowAndByValLFnSpec rw.H_sl rw.H_T (unitHiTyRel pc) MSpecs TermPost p_st xs_hi v_st v_hi
                (slice_fill_itree
                  (extractClone hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                  xs_l1 v_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel (.slice (.typeVar 0)) rw.H_sl rw.hres_sl
                  (cast (sio_carrier_slice_tv0_eq hnt hvalid hadt).symm xs'_l1) xs'_hi)
                (fun u_l1 u_hi => hvalid.bridge.rel .unit (unitHiTyRel pc) (x86_resolve_unit hvalid.env)
                  (cast (sio_carrier_unit_eq hvalid hadt).symm u_l1) u_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        SliceElemInstResolved hvalid) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowAndByValPolyITreeModel info hinf (.slice (.typeVar 0)) (.typeVar 0) .unit
    hsig hinfo_eq sio_hb_slice_tv0 sio_hb_tv0 sio_hb_unit
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
    (fun _ _ {_lay} _ => Unit)
    (sio_evalHiCarrier_slice_typeVar0 hnt adtMap)
    (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
    (sio_evalHiCarrier_unit adtMap)
    (fun tyC cV lay d xs v => slice_fill_itree (extractClone tyC cV lay d) xs v)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowAndByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.slice (.typeVar 0)) (.typeVar 0) .unit hsig hinfo_eq sio_hb_slice_tv0 sio_hb_tv0 sio_hb_unit hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
      (fun _ _ {_lay} _ => Unit)
      (sio_evalHiCarrier_slice_typeVar0 hnt adtMap)
      (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
      (sio_evalHiCarrier_unit adtMap)
      (fun tyC cV lay d xs v => slice_fill_itree (extractClone tyC cV lay d) xs v)
      rw.hres_sl rw.hres_T (x86_resolve_unit hvalid.env)
      (symEraseCompat_slice_typeVar hvalid.env hvalid.ctx hvalid.bridge 0 _ rw.hres_sl)
      binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Package `core::slice::<impl [T]>::sort_unstable(&'r0 mut [T0]) -> ()` as a crate-parametric
    `ExternFunCharon` (`Aoc2018Day03`). -/
noncomputable def mkSliceSortUnstableExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = oneMutBorrowSig (.slice (.typeVar 0)) .unit)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (extractOrd : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      CoreOrdMethods Eff (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : SliceElemInstResolved hvalid),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_st : MrPlace) (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
            (xs_hi : rw.H_sl.HiTy) (v_st : LLBCVal)
            (_ : hvalid.bridge.rel (.slice (.typeVar 0)) rw.H_sl rw.hres_sl (cast (sio_carrier_slice_tv0_eq hnt hvalid hadt).symm xs_l1) xs_hi)
            (Ψ : (Unit × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF),
            lfn_wp pc TermPost mfn
              (oneMutBorrowStateLFnSpec rw.H_sl (unitHiTyRel pc) MSpecs TermPost p_st xs_hi v_st
                (slice_sort_unstable_itree
                  (extractOrd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                  xs_l1)
                (fun xs'_l1 xs'_hi => hvalid.bridge.rel (.slice (.typeVar 0)) rw.H_sl rw.hres_sl
                  (cast (sio_carrier_slice_tv0_eq hnt hvalid hadt).symm xs'_l1) xs'_hi)
                (fun u_l1 u_hi => hvalid.bridge.rel .unit (unitHiTyRel pc) (x86_resolve_unit hvalid.env)
                  (cast (sio_carrier_unit_eq hvalid hadt).symm u_l1) u_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        SliceElemInstResolved hvalid) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := oneMutBorrowStatePolyITreeModel info hinf (.slice (.typeVar 0)) .unit
    hsig hinfo_eq sio_hb_slice_tv0 sio_hb_unit
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    (fun _ _ {_lay} _ => Unit)
    (sio_evalHiCarrier_slice_typeVar0 hnt adtMap)
    (sio_evalHiCarrier_unit adtMap)
    (fun tyC cV lay d xs => slice_sort_unstable_itree (extractOrd tyC cV lay d) xs)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowState_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.slice (.typeVar 0)) .unit hsig hinfo_eq sio_hb_slice_tv0 sio_hb_unit hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      (fun _ _ {_lay} _ => Unit)
      (sio_evalHiCarrier_slice_typeVar0 hnt adtMap)
      (sio_evalHiCarrier_unit adtMap)
      (fun tyC cV lay d xs => slice_sort_unstable_itree (extractOrd tyC cV lay d) xs)
      rw.hres_sl (x86_resolve_unit hvalid.env)
      (symEraseCompat_slice_typeVar hvalid.env hvalid.ctx hvalid.bridge 0 _ rw.hres_sl)
      binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end SliceFillAndSortExtern

end SliceFillAndSortSection

/-! ## Section 3: `alloc::vec::from_elem_global` & `<Vec<T, A> as DerefMut>::deref_mut` (`VecFromElemAndDerefMutSection`) -/

section VecFromElemAndDerefMutSection

/-! ### 3.1 `alloc::vec::from_elem_global(elem: T0, n: usize) -> Vec<T0, Global>` (`Aoc2024Day18`) -/

/-- Layer-1 `ITree` model for `alloc::vec::from_elem_global(elem: T, n: usize) -> Vec<T, Global>` (`vec![elem; n]`),
    enforcing Rust `RawVec` capacity bound `n.toNat * lay.size ≤ vecIsizeMax.toNat` (`9223372036854775807`). -/
def vec_from_elem_itree {Eff : _root_.ITree.Effect.{0}} {T : Type}
    (lay : RustLayout) (cl : CoreCloneMethods Eff T) (elem : T) (n : Usize64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List T) :=
  if n.toNat * lay.size ≤ vecIsizeMax.toNat then
    cloneReplicateItree cl n.toNat elem
  else
    _root_.Aeneas.ITree.panic

theorem vec_from_elem_itree_ofCopy_ok {Eff : _root_.ITree.Effect.{0}} {T : Type}
    {lay : RustLayout} {elem : T} {n : Usize64}
    (hok : n.toNat * lay.size ≤ vecIsizeMax.toNat) :
    vec_from_elem_itree lay (CoreCloneMethods.ofCopy (Eff := Eff)) elem n =
      Pure.pure (List.replicate n.toNat elem) := by
  unfold vec_from_elem_itree
  rw [ite_eq_left hok, cloneReplicateItree_ofCopy]

theorem vec_from_elem_itree_overflow {Eff : _root_.ITree.Effect.{0}} {T : Type}
    {lay : RustLayout} (cl : CoreCloneMethods Eff T) (elem : T) {n : Usize64}
    (hov : ¬ (n.toNat * lay.size ≤ vecIsizeMax.toNat)) :
    vec_from_elem_itree lay cl elem n = _root_.Aeneas.ITree.panic := by
  unfold vec_from_elem_itree
  exact ite_eq_right hov

section VecFromElemWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}}
  {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_vec_from_elem_ofCopy {T : Type} {lay : RustLayout} {elem : T} {n : Usize64}
    (hok : n.toNat * lay.size ≤ vecIsizeMax.toNat)
    (Φ : List T → IProp GF) :
    Φ (List.replicate n.toNat elem) ⊢@{IProp GF}
      wpWith MSpecs M TermPost
        (vec_from_elem_itree lay (CoreCloneMethods.ofCopy (Eff := Eff)) elem n) Φ := by
  rw [vec_from_elem_itree_ofCopy_ok hok, wpWith_pure]; iintro H; imodintro; iexact H

theorem wp_vec_from_elem_ofCopy {T : Type} {lay : RustLayout} {elem : T} {n : Usize64}
    (hok : n.toNat * lay.size ≤ vecIsizeMax.toNat)
    (Φ : List T → IProp GF) :
    Φ (List.replicate n.toNat elem) ⊢@{IProp GF}
      wp MSpecs M (vec_from_elem_itree lay (CoreCloneMethods.ofCopy (Eff := Eff)) elem n) Φ :=
  wpWith_vec_from_elem_ofCopy hok Φ

theorem wpWith_vec_from_elem_overflow {T : Type} {lay : RustLayout}
    (cl : CoreCloneMethods Eff T) (elem : T) {n : Usize64}
    (hov : ¬ (n.toNat * lay.size ≤ vecIsizeMax.toNat))
    (Φ : List T → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_from_elem_itree lay cl elem n) Φ := by
  rw [vec_from_elem_itree_overflow cl elem hov]
  unfold _root_.Aeneas.ITree.panic
  rw [wpWith_term_eq]; iintro H; imodintro; iexact H

end VecFromElemWpLaws

section VecFromElemExtern

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Resolution witness for `alloc::vec::from_elem_global :: fn(T0, usize) -> vecTy`
    (supporting Charon `0.1.341` `Vec<T0, Global>` with `Cl = 5`). -/
structure VecFromElemInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 1 where
  H_T      : HiTyRel X86_64 GF Eff pc
  H_vec    : HiTyRel X86_64 GF Eff pc
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec : hvalid.env.resolve? vecTy = some H_vec

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem VecFromElemInstResolved.h_vec_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {vecTy : SymTy} {hnt : 0 < fd.generics.numTypes}
    {hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩)}
    {hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env}
    {hadt : hvalid.ctx.adtMap = adtMap}
    (_rw : VecFromElemInstResolved vecTy hnt hvec_car hvalid hadt) :
    hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact hvec_car _ _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sio_carrier_usize_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) = Usize64 := by
  unfold PolyTyCtx.carrier; rw [hadt]; exact slice_evalHiCarrier_usize_adt _ _ _ adtMap

/-- Package `alloc::vec::from_elem_global :: fn(T0, usize) -> Vec<T0, Global>` as a crate-parametric
    `ExternFunCharon` (`Aoc2024Day18`), delegating call packaging directly to
    `CoreNumAndCmpWP.binaryByVal_aeneasPolyFnSpec_of_core`. -/
noncomputable def mkVecFromElemGlobalExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.typeVar 0, .scalar (.Integer (.Unsigned .Usize))])
    (hsigOut : info.sig.output = vecTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (hnb_vec : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (extractClone : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      (layouts : Fin fd.generics.numTypes → RustLayout) →
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) →
      CoreCloneMethods Eff (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecFromElemInstResolved vecTy hnt hvec_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (elem_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩) (n_l1 : Usize64)
            (elem_hi : rw.H_T.HiTy) (n_hi : (x86UScalarHiTyRel (GF := GF) (Eff := Eff) pc .Usize).HiTy)
            (_ : hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T
              (cast (sio_carrier_tv0_eq hnt hvalid hadt).symm elem_l1) elem_hi)
            (_ : hvalid.bridge.rel (.scalar (.Integer (.Unsigned .Usize)))
              (x86UScalarHiTyRel pc .Usize) (x86_resolve_uint hvalid.env .Usize)
              (cast (sio_carrier_usize_eq hvalid hadt).symm n_l1) n_hi)
            (Ψ : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) → IProp GF),
            lfn_wp pc TermPost mfn
              (binaryByValLFnSpec rw.H_T (x86UScalarHiTyRel pc .Usize) rw.H_vec MSpecs TermPost elem_hi n_hi
                (vec_from_elem_itree (hvalid.ctx.layouts ⟨0, hnt⟩)
                  (extractClone hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                  elem_l1 n_l1)
                (fun ys_l1 ys_hi => hvalid.bridge.rel vecTy rw.H_vec rw.hres_vec
                  (cast rw.h_vec_eq.symm ys_l1) ys_hi)
                Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecFromElemInstResolved vecTy hnt hvec_car hvalid hadt) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := binaryByValPolyITreeModel info hinf
    (.typeVar 0) (.scalar (.Integer (.Unsigned .Usize))) vecTy hsigIn hsigOut hnoMut
    (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
    (fun _ _ {_lay} _ => Usize64)
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
    (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
    (fun tyC cV {_lay} d => slice_evalHiCarrier_usize_adt tyC cV d adtMap)
    hvec_car
    (fun tyC cV lay d elem n => vec_from_elem_itree (lay ⟨0, hnt⟩) (extractClone tyC cV lay d) elem n)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (binaryByVal_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      (.typeVar 0) (.scalar (.Integer (.Unsigned .Usize))) vecTy hsigIn hsigOut hnoMut hact
      sio_hb_tv0 sio_hb_usize hnb_vec hadt
      (fun tyC _ {_lay} _ => tyC ⟨0, hnt⟩)
      (fun _ _ {_lay} _ => Usize64)
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩))
      (fun tyC cV {_lay} d => mem_evalHiCarrier_typeVar_adt tyC cV d adtMap hnt)
      (fun tyC cV {_lay} d => slice_evalHiCarrier_usize_adt tyC cV d adtMap)
      hvec_car
      (fun tyC cV lay d elem n => vec_from_elem_itree (lay ⟨0, hnt⟩) (extractClone tyC cV lay d) elem n)
      rw.hres_T (x86_resolve_uint hvalid.env .Usize) rw.hres_vec binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end VecFromElemExtern

/-! ### 3.2 `<Vec<T, A> as DerefMut>::deref_mut(&'r0 mut Vec<T0, T1>) -> &'r0 mut [T0]` (`2024/Day18`, `2018/Day03`) -/

/-- Layer-1 `ITree` model for `<Vec<T, A> as DerefMut>::deref_mut(&'r0 mut Vec<T, A>) -> &'r0 mut [T]`. -/
def vec_deref_mut_itree {Eff : _root_.ITree.Effect.{0}} {T : Type} (xs : List T) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (List T × (List T → _root_.ITree.ITree (termE ⊕ₑ Eff) (List T))) :=
  Pure.pure (xs, fun xs' => Pure.pure xs')

@[simp] theorem vec_deref_mut_itree_eq {Eff : _root_.ITree.Effect.{0}} {T : Type} (xs : List T) :
    vec_deref_mut_itree (Eff := Eff) xs = Pure.pure (xs, fun xs' => Pure.pure xs') := rfl

/-- Symbolic signature for `<Vec<T, A> as DerefMut>::deref_mut<'r0>(&'r0 mut vecTy) -> &'r0 mut [T0]`. -/
def vecDerefMutSig (vecTy : SymTy) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) vecTy .Mut]
  output   := .ref (.free 0) (.slice (.typeVar 0)) .Mut
  outlives := []

theorem vecDerefMutSig_hasNonStaticMut (vecTy : SymTy) :
    (vecDerefMutSig vecTy).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature vecDerefMutSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

theorem vecDerefMutSig_nestedInnerRegions {vecTy : SymTy} (hnb_vec : vecTy.hasBorrows = false) :
    (vecDerefMutSig vecTy).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (vecDerefMutSig vecTy).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, vecDerefMutSig, List.flatMap_cons, List.flatMap_nil]
  have h0 : (SymTy.ref (.free 0) vecTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [sio_collectNestedOuterRegions_nil_of_hasBorrows_false (.free 0) vecTy hnb_vec, hnb_vec]
  have h1 : (SymTy.ref (.free 0) (.slice (.typeVar 0)) .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [SymTy.collectNestedOuterRegions.eq_def, SymTy.hasBorrows.eq_def]
  simp [h0, h1]

theorem vecDerefMutSig_outlivesDagOrder (vecTy : SymTy) :
    (inferSigSlots (vecDerefMutSig vecTy)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (vecDerefMutSig vecTy).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (vecDerefMutSig vecTy) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor vecDerefMutSig; rfl]
  rfl

theorem vecDerefMutSig_mainInSlotTys {vecTy : SymTy} (hnb_vec : vecTy.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (vecDerefMutSig vecTy)) (.free 0) = [.slice (.typeVar 0)] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (vecDerefMutSig vecTy)).sig = vecDerefMutSig vecTy from rfl]
  rw [vecDerefMutSig_nestedInnerRegions hnb_vec]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, vecDerefMutSig]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp

theorem vecDerefMutSig_mainOutSlotTys {vecTy : SymTy} (hnb_vec : vecTy.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (vecDerefMutSig vecTy)) (.free 0) = [vecTy.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (vecDerefMutSig vecTy)).sig = vecDerefMutSig vecTy from rfl]
  rw [vecDerefMutSig_nestedInnerRegions hnb_vec]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, vecDerefMutSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp

section VecDerefMutBridge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem sio_ownMutBindPlace_elim_exact {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (τ_in : SymTy)
    {H_in : HiTyRel T GF Eff pc} (hres_in : env.resolve? τ_in = some H_in)
    (hb_in : b.innerTy = τ_in) (a_slot : ctx.carrier τ_in)
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    OwnMutBindPlace env ctx bridge γt b τ_in a_slot shrPool mutNestedTicket opaqueSpec ⊢@{IProp GF}
      ∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜b.place.aligned = true ∧ bridge.rel τ_in H_in hres_in a_slot a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗
        H_in.ownHiPlace γt b.place a_hi v_in ∗
        PlaceInboundsFor H_in b.place := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_in ⊢; subst b_inner
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = H_in := by rw [hres_in] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : τ_in.eraseSlotTy = τ_in.eraseSlotTy := rfl
    rw [dite_eq_left he]
    iintro ⟨%v_in, %a_hi, %⟨hal, hrel⟩, Haddr, Hown, #Hinb⟩
    iexists v_in, a_hi
    isplitr; · ipureintro; exact ⟨hal, by simpa using hrel⟩
    iframe Haddr Hown Hinb
  · rename_i hnone; rw [hres_in] at hnone; cases hnone

/-- Layer-2 `LFnSpec` for `<Vec<T, A> as DerefMut>::deref_mut(&'r0 mut Vec<T, A>) -> &'r0 mut [T]`,
    yielding `&mut [T]` ownership (`sliceHiTyRel H_T hsized`) plus a restoration wand back to `H_vec.ownHiPlace`. -/
noncomputable def vecDerefMutLFnSpec
    (H_T H_vec : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hHi_vec : H_vec.HiTy = List H_T.HiTy)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (Ψ : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_vec.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee))] ∧
      p_vec.aligned = true⌝ ∗
    H_vec.ownHiPlace γt p_vec (cast hHi_vec.symm xs) v_vec ∗
    PlaceInboundsFor H_vec p_vec ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (vec_deref_mut_itree (Eff := Eff) xs) Ψ)
  Post γt rv := iprop(
    ∃ (p_slice : MrPlace) (vs : List LLBCVal),
      ⌜rv = .Ptr p_slice.ptr ∧ p_slice.aligned = true⌝ ∗
      (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
      PlaceInboundsFor (sliceHiTyRel H_T hsized) p_slice ∗
      (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
        (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs' (.slice vs') -∗
        ∃ v_vec' : LLBCVal, H_vec.ownHiPlace γt p_vec (cast hHi_vec.symm xs') v_vec') ∗
      NaPool γt (↑unsyncN) ∗
      Ψ (xs, fun xs' => Pure.pure xs'))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def vecDerefMutPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = vecDerefMutSig vecTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let xs_in : List (tyCarriers ⟨0, hnt⟩) :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [vecDerefMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hvec_car tyCarriers constVals dicts]) a_args
    let hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts vecTy.eraseSlotTy adtMap =
        List (tyCarriers ⟨0, hnt⟩) :=
      (sio_evalHiCarrier_eq_of_eraseSlotTy_eq tyCarriers constVals dicts adtMap
        (sio_symTy_eraseSlotTy_idem vecTy)).trans (hvec_car tyCarriers constVals dicts)
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (vecDerefMutSig vecTy).hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts (vecDerefMutSig vecTy).output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots (vecDerefMutSig vecTy)) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts (vecDerefMutSig vecTy).output adtMap)
      rw [vecDerefMutSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [vecDerefMutSig_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (vecDerefMutSig vecTy)).sig.nestedInnerRegions = [] from
        vecDerefMutSig_nestedInnerRegions hnb_vec]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [vecDerefMutSig_mainInSlotTys hnb_vec, vecDerefMutSig_mainOutSlotTys hnb_vec]
      simp [vecDerefMutSig, rightProdType, mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt, hcar_er])
      (vec_deref_mut_itree (Eff := Eff) xs_in)

/-- Lift `vecDerefMutLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem vecDerefMut_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = vecDerefMutSig vecTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel T GF Eff pc}
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (hHi_vec : H_vec.HiTy = List H_T.HiTy)
    (hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)))
    (hbr_vec : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec hcar_vec hHi_vec)
    (her_vec : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_vec : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
        (Ψ : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost func (vecDerefMutLFnSpec H_T H_vec hsized hHi_vec MSpecs TermPost p_vec xs v_vec Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecDerefMutPolyITreeModel info hinf vecTy hsig hinfo_eq hnb_vec hnt hvec_car)
          binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact vecDerefMutSig_hasNonStaticMut vecTy
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact vecDerefMutSig_outlivesDagOrder vecTy
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (vecDerefMutSig vecTy).nestedInnerRegions.contains (.free 0) = false
    rw [vecDerefMutSig_nestedInnerRegions hnb_vec]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Mut] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.slice (.typeVar 0)) .Mut := by rw [hsig]; rfl
  have hres_sl : hvalid.env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) :=
    resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) vecTy .Mut) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, %hpop_ok, Hhd⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) vecTy _ mv0 ty0 binds.toCursor cur₁ hne0 hnb_vec hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) vecTy _ mv0 ty0 binds.toCursor cur₁ b hne0 hnb_vec hpop hres_vec) $$ Hhd with
        ⟨%v_b, %a_hi_vec, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH, hrel_vec⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) vecTy .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args) binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_vec, hpop]
      rw [hstep1] at hpop_ok
      obtain ⟨_, hrem⟩ := hpop_ok
      have hf_fields := popCallMutBind_false_fields hpop
      have hshr_eq : binds.shrBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.1; rw [hf_fields.2.1] at h1; exact h1
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.1; rw [hf_fields.2.2.1] at h1; exact h1
      have hmut_eq : binds.mutBinds (.free 0) = [b] := by
        have h1 := (hrem (.free 0)).1
        unfold popCallMutBind at hpop
        cases hlist : binds.toCursor.mutBinds (.free 0) with
        | nil => simp [hlist] at hpop
        | cons hd tl =>
          simp only [Bool.false_eq_true, ↓reduceIte, hlist] at hpop
          obtain ⟨h_hd, h_cur⟩ := Prod.mk.inj hpop
          have h_b : hd = b := Option.some.inj h_hd
          subst h_b; subst h_cur
          simp only [beq_self_eq_true, ↓reduceIte] at h1
          subst h1; exact hlist
      have hnest_eq : binds.nestedMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.1; rw [hf_fields.1] at h1; exact h1
      have hproj_eq : binds.projMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.2.1; rw [hf_fields.2.2.2.1] at h1; exact h1
      have hnest_proj_eq : binds.nestedProjMutBinds (.free 0) = [] := by
        have h1 := (hrem (.free 0)).2.2.2.2.2; rw [hf_fields.2.2.2.2] at h1; exact h1
      let xs_hi : List H_T.HiTy := cast hHi_vec a_hi_vec
      have hown_b_cast : cast hHi_vec.symm xs_hi = a_hi_vec := by
        dsimp only [xs_hi]; rw [cast_cast, cast_eq]
      let a_param := cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args
      let xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
        cast (by
          dsimp only [ParamTuple]; rw [hinf]; dsimp only
          rw [hsig]; dsimp only [vecDerefMutSig, List.map, rightProdType]
          rw [mem_evalHiCarrier_ref_adt, hvec_car _ _ _]) a_param
      have hxs_cast :
          cast hcar_vec (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args)) =
          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) xs_l1 := by
        apply eq_of_heq
        dsimp only [xs_l1, a_param]
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
          ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) xs_l1) xs_hi := by
        rw [← hxs_cast]
        exact (hbr_vec _ a_hi_vec).mp hrel_vec
      have h_out_eq : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
      have h_bk_eq :
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) →
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = vecDerefMutSig vecTy from hsig]
        dsimp only [BackClosureTuple]
        rw [vecDerefMutSig_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (vecDerefMutSig vecTy)).sig.nestedInnerRegions = [] from
          vecDerefMutSig_nestedInnerRegions hnb_vec]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [vecDerefMutSig_mainInSlotTys hnb_vec, vecDerefMutSig_mainOutSlotTys hnb_vec, hadt]
        have heq_er := sio_evalHiCarrier_eq_of_eraseSlotTy_eq hvalid.ctx.tyCarriers hvalid.ctx.constVals
          hvalid.ctx.dicts adtMap (sio_symTy_eraseSlotTy_idem vecTy)
        simp [rightProdType, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt _ _ _ adtMap hnt, heq_er.trans (hvec_car _ _ _)]
      let a_out0 : hvalid.ctx.carrier info.sig.output := cast h_out_eq xs_l1
      let bk_fn : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) →
          _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) :=
        fun xs' => Pure.pure xs'
      let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
        cast h_bk_eq bk_fn
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by simp [hmut_true]) (a_out0, bk_raw)
      let fPoly := vecDerefMutPolyITreeModel info hinf vecTy hsig hinfo_eq hnb_vec hnt hvec_car
      have hit_eq :
          cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts a_param) =
          Pure.pure res_val := by
        unfold fPoly vecDerefMutPolyITreeModel vec_deref_mut_itree
        dsimp only; rw [cast_cast]
        exact mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) xs_l1 bk_fn a_out0 bk_raw rfl rfl
      have Hwp_conv :
          wpWith (MSpecs γt) ⊤ TermPost
            ((fun a_args =>
              cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (fPoly hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args)
            binds.Ψ ⊢@{IProp GF}
          iprop(|={⊤}=> binds.Ψ res_val) := by
        dsimp only; rw [hit_eq, wpWith_pure]
      icases Hwp_conv $$ Hwp with Hwp
      iapply threadWP_fupd
      imod Hwp with Hψ
      imodintro
      ihave Hdm_wp := Hcore $$ %b.place %xs_hi %v_b %(fun _ => binds.Ψ res_val)
      iapply Hdm_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_vec.semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hown_b Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold vecDerefMutLFnSpec
          isplitr; · ipureintro; exact ⟨rfl, hal_b⟩
          rw [hown_b_cast]
          isplitl [Hown_b]; · iexact Hown_b
          isplitr; · iexact Hinb_b
          isplitl [Hpool_u]; · iexact Hpool_u
          rw [vec_deref_mut_itree_eq, wpWith_pure]; imodintro; iexact Hψ
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold vecDerefMutLFnSpec at Hpost
        icases Hpost with ⟨%p_slice, %vs_sl, %⟨hrv, hal_sl⟩, Hown_sl, #Hinb_sl, Hwand, Hpool_u', Hψ⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc p_slice) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : MutPlaceBind T GF Eff pc :=
          { innerTy := .slice (.typeVar 0), H_in := sliceHiTyRel H_T hsized,
            place := p_slice, loan := ℓ_ret }
        let retCur : CallBindCursor T GF Eff pc :=
          { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_sl Hwand Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [res_val]
            rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hown_sl]
            · have h_rel_sl : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                  (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut) a_out0)
                  xs_hi := by
                refine (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ xs_hi).mpr ?_
                have hc :
                    cast (hvalid.ctx.carrier_slice (.typeVar 0))
                      (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut) a_out0) =
                    cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) xs_l1 := by
                  apply eq_of_heq; dsimp only [a_out0]
                  exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                rw [hc]; exact hrel_f2
              iapply (slice_ownCallRet_ref_inner_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                γt info a_out0 rv b_ret (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hb_sl hres_sl
                hsigOut rfl rfl (.slice vs_sl) xs_hi ⟨hrv, hal_sl, h_rel_sl⟩)
              iframe Haddr_ret Hown_sl Hinb_sl
            isplitl [Hwand]
            · unfold BackTupleSpec
              rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hwire Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [.slice (.typeVar 0)] := by
                rw [hinfo_eq, hsig]; exact vecDerefMutSig_mainInSlotTys hnb_vec
              have hmo : mainOutSlotTysAt info (.free 0) = [vecTy.eraseSlotTy] := by
                rw [hinfo_eq, hsig]; exact vecDerefMutSig_mainOutSlotTys hnb_vec
              have h_ret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
              have h_in_dir1 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
                rw [hsigOut]; simp [SymTy.directMutSlotTysAt.eq_def]
              have h_in_proj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                rw [hsigOut]; simp [SymTy.projMutSlotTysAt.eq_def]
              have h_in_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                  info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                rw [hno_ni]; rfl
              let a_in_sl : hvalid.ctx.carrier (.slice (.typeVar 0)) :=
                cast (by rw [hmi]; rfl) a_in'
              have h_unpack_in :
                  unpackRightProd hvalid.ctx (mainInSlotTysAt info (.free 0)) a_in' =
                  [⟨.slice (.typeVar 0), a_in_sl⟩] := by
                rw [mem_unpackRightProd_singleton hvalid.ctx hmi a_in']
              irevert Hwire; rw [h_ret_mut, h_unpack_in]; iintro Hwire
              icases (ownMainSlotTuple_direct_singleton_mp hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                γt (.free 0) _ _ _ h_in_dir1 h_in_proj0 h_in_nest0 b_ret (.slice (.typeVar 0)) a_in_sl) $$
                Hwire with Hmut_ret
              icases (sio_ownMutBindPlace_elim_exact hvalid.env hvalid.ctx hvalid.bridge γt b_ret
                (.slice (.typeVar 0)) hres_sl rfl a_in_sl) $$
                Hmut_ret with ⟨%v_sl', %xs'_hi, %⟨_, hrel_sl'⟩, _, Hown_ret, _⟩
              icases (sliceOwnHiPlace_val_eq_slice H_T hsized γt p_slice xs'_hi v_sl') $$
                Hown_ret with ⟨%vs'_sl, %_, Hown_ret'⟩
              icases Hwand $$ %xs'_hi %vs'_sl Hown_ret' with ⟨%v_vec', Hown_vec'⟩
              let xs'_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
                cast (by rw [hmi]; simp [rightProdType, hvalid.ctx.carrier_slice,
                  mem_carrier_typeVar hvalid.ctx hnt]) a_in'
              have h_vec_l1_eq : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
                unfold PolyTyCtx.carrier; rw [hadt]; exact hvec_car _ _ _
              have h_er_car : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
                  hvalid.ctx.carrier vecTy.eraseSlotTy :=
                h_vec_l1_eq.symm.trans (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem vecTy)).symm
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) (cast h_er_car xs'_l1)
              have h_f2_ty :
                  BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap =
                  (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                    _root_.ITree.ITree (termE ⊕ₑ Eff)
                      (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                dsimp only [BackClosureTuple]
                rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
              have hcl_eq := slice_cast_closure1_app (Eff := Eff)
                (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (B_in := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                (B_out := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                  hvalid.ctx.dicts info hvalid.ctx.adtMap)
                h_bk_eq h_f2_ty
                (by rw [hmi]; simp [rightProdType, hvalid.ctx.carrier_slice,
                  mem_carrier_typeVar hvalid.ctx hnt])
                (by rw [hmo]; simp [rightProdType]; exact h_er_car)
                bk_fn a_in'
              have hcl_eq' : (cast h_f2_ty bk_raw) a_in' = Pure.pure a_out := by
                dsimp only [bk_raw]
                rw [hcl_eq]
                dsimp only [bk_fn]
                have h_p_c : ∀ {A B : Type} (h : A = B) (x : A) (y : B),
                    HEq x y →
                    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) (Pure.pure x) = Pure.pure y := by
                  rintro _ _ rfl _ _ he; cases he; rfl
                refine h_p_c (by rw [hmo]; simp [rightProdType]; exact h_er_car) _ a_out ?_
                dsimp only [a_out, xs'_l1]
                exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
              irevert Hwp_back; rw [hcl_eq', wpWith_pure]; iintro Hψ_b
              imod Hψ_b with Hψ_b
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_b]
              · have h_unpack_out :
                    unpackRightProd hvalid.ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨vecTy.eraseSlotTy, cast h_er_car xs'_l1⟩] :=
                  mem_unpackRightProd_singleton_cast hvalid.ctx hmo (cast h_er_car xs'_l1)
                have h_dir1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  rw [hsigIn]; simp [SymTy.directMutSlotTysAt.eq_def]
                have h_proj0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]; simp
                have h_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have h_proj_orig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] :=
                  mem_projMutOrigAdtTysAt_flatMap_nil h_proj0
                have h_nest_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq, h_unpack_out]
                iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ h_dir1 h_proj0 h_nest0 h_proj_orig h_nest_orig b vecTy.eraseSlotTy
                  (cast h_er_car xs'_l1))
                have h_er_cast_eq :
                    cast h_er_car xs'_l1 =
                    cast (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem vecTy)).symm
                      (cast h_vec_l1_eq.symm xs'_l1) := by
                  apply eq_of_heq
                  exact (cast_heq _ xs'_l1).trans ((cast_heq _ xs'_l1).symm.trans (cast_heq _ _).symm)
                rw [h_er_cast_eq]
                let xs'_list : List H_T.HiTy := xs'_hi
                have hrel_vec' : hvalid.bridge.rel vecTy H_vec hres_vec
                    (cast h_vec_l1_eq.symm xs'_l1) (cast hHi_vec.symm xs'_list) := by
                  refine (hbr_vec _ _).mpr ?_
                  have h_f2' : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
                      (cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_sl) xs'_list :=
                    (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl a_in_sl xs'_hi).mp hrel_sl'
                  have hc1 : cast hcar_vec (cast h_vec_l1_eq.symm xs'_l1) =
                      cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_sl := by
                    apply eq_of_heq; dsimp only [xs'_l1, a_in_sl]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ a_in').trans
                      ((cast_heq _ a_in').symm.trans (cast_heq _ _).symm)))
                  have hc2 : cast hHi_vec (cast hHi_vec.symm xs'_list) = xs'_list := by
                    rw [cast_cast, cast_eq]
                  rw [hc1, hc2]; exact h_f2'
                iapply (ownMutBindPlace_restore_eraseCompat hvalid.env hvalid.ctx hvalid.bridge γt vecTy H_vec
                  hres_vec her_vec b her_b hb_nb hal_b v_vec' (cast h_vec_l1_eq.symm xs'_l1)
                  (cast hHi_vec.symm xs'_list) hrel_vec')
                iframe Haddr_b Hown_vec' Hinb_b
              · iexact Hψ_b
            · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              have hret_shr : retCur.shrBinds (.free 0) = [] := rfl
              rw [hret_shr, hshr_eq]
              iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iexact Hpool'

end VecDerefMutBridge

section VecDerefMutExtern

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Resolution witness for `<Vec<T, A> as DerefMut>::deref_mut(&'r0 mut vecTy) -> &'r0 mut [T0]`. -/
structure VecDerefMutInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy : SymTy)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) : Type 1 where
  H_T      : HiTyRel X86_64 GF Eff pc
  H_vec    : HiTyRel X86_64 GF Eff pc
  hsized   : H_T.semInterp.resolvedTy.pointee.layout.isSized = true
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec : hvalid.env.resolve? vecTy = some H_vec
  hHi_vec  : H_vec.HiTy = List H_T.HiTy
  hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0))
  hbr_vec  : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec hcar_vec hHi_vec
  her_vec  : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec

/-- Package `<Vec<T, A> as DerefMut>::deref_mut(&'r0 mut Vec<T0, T1>) -> &'r0 mut [T0]` as a
    crate-parametric `ExternFunCharon` (`Aoc2024Day18`, `Aoc2018Day03`). -/
noncomputable def mkVecDerefMutExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy)
    (hsig : info.sig = vecDerefMutSig vecTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecDerefMutInstResolved vecTy hvalid),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_vec : MrPlace) (xs : List rw.H_T.HiTy) (v_vec : LLBCVal)
            (Ψ : (List rw.H_T.HiTy × (List rw.H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List rw.H_T.HiTy))) → IProp GF),
            lfn_wp pc TermPost mfn
              (vecDerefMutLFnSpec rw.H_T rw.H_vec rw.hsized rw.hHi_vec MSpecs TermPost p_vec xs v_vec Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_ : fnEnv.instValid hvalid) (_ : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecDerefMutInstResolved vecTy hvalid) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := vecDerefMutPolyITreeModel info hinf vecTy hsig hinfo_eq hnb_vec hnt hvec_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (vecDerefMut_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      vecTy hsig hinfo_eq hnb_vec hnt hadt hvec_car rw.hsized rw.hres_T rw.hres_vec
      rw.hHi_vec rw.hcar_vec rw.hbr_vec rw.her_vec binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end VecDerefMutExtern

end VecFromElemAndDerefMutSection

/-! ## Section 4: Fixed-Size Array `<[T; N] as Destruct>::DropGlue` (`ArrayDropGlueSection`) -/

section ArrayDropGlueSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem arrayDropItreeList_pureDrop (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] :
    ∀ (xs : List H_T.HiTy), arrayDropItreeList H_T xs = Pure.pure ()
  | [] => rfl
  | a :: xs => by
    dsimp only [arrayDropItreeList]
    rw [hd.dropItree_eq a, arrayDropItreeList_pureDrop H_T xs, pure_bind]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
@[simp] theorem arrayDropItree_pureDrop (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (N : Nat) (xs : { xs : List H_T.HiTy // xs.length = N }) :
    arrayDropItree H_T N xs = Pure.pure () :=
  arrayDropItreeList_pureDrop H_T xs.1

/-- Concrete Layer-2 `LFnSpec` for monomorphized fixed-size array drop glue
    `<[T; N] as Destruct>::DropGlue(&'0 mut [T; N])` (`Aoc2024Day09` `FD[129]`:
    `[BinaryHeap<Reverse<usize>>; 10]`, `[CORNER-5]`). -/
noncomputable def arrayDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N }) (v_arr : LLBCVal)
    (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_arr.ptr, .Ptr (.Raw .None))] ∧
      p_arr.ptr.metadata = none ∧
      p_arr.aligned = true ∧
      p_arr.ptr.thin_pointer.addr ≠ 0⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).ownHiPlace γt p_arr xs v_arr ∗
    live_place_inbounds T p_arr ⟨N * elemSz.raw⟩ ∗
    ITREE_WP[MSpecs γt; TermPost] (arrayDropItree H_T N xs) {{ Ψ }})
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).deinitPlace p_arr ∗
    Ψ ())

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem placeInboundsFor_arrayHiTyRel_live
    (H_T : HiTyRel T GF Eff pc) (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (p_arr : MrPlace) :
    PlaceInboundsFor (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) p_arr ⊢@{IProp GF}
      live_place_inbounds T p_arr ⟨N * elemSz.raw⟩ := by
  rw [array_placeInboundsFor_eq H_T N elemSz elemAl helay hwf_arr p_arr]
  iintro ⟨_, #Hinb⟩; iexact Hinb

/-- Lift `arrayDropGlueSpec` directly into `OwnStateSpecs.dropGlueFnSpec` for
    `arrayHiTyRel H_T N elemSz elemAl helay hwf_arr` (matching `VecDropWP.dropGlueFnSpec_lfn_wp_of_vecDropGlueSpec`). -/
theorem dropGlueFnSpec_lfn_wp_of_arrayDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_arr : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (Ψ : Unit → IProp GF) :
    (∀ v_arr : LLBCVal,
      lfn_wp pc TermPost func
        (arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost p_arr xs v_arr Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) .None p_arr xs Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v_arr, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p_arr.ptr.metadata = none := (placeMetaOkFor_none_iff p_arr).mp hmeta
  icases (placeInboundsFor_arrayHiTyRel_live H_T N elemSz elemAl helay hwf_arr p_arr) $$ Hinb with #Hinb'
  have h_drop_ent :
      ITREE_WP[MSpecs γt; TermPost] ((arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).dropItree xs) {{ Ψ }} ⊢@{IProp GF}
        ITREE_WP[MSpecs γt; TermPost] (arrayDropItree H_T N xs) {{ Ψ }} := by
    rw [show (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).dropItree xs = arrayDropItree H_T N xs from rfl]
  icases h_drop_ent $$ Hwp_it with Hwp_it
  iapply Hwp $$ %v_arr %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold arrayDropGlueSpec
      isplitr; · ipureintro; exact ⟨ha, hmeta', hal, hnz⟩
      iframe Hpool_u Hown Hinb' Hwp_it
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold arrayDropGlueSpec at Hpost
    icases Hpost with ⟨%hrv, Hpool_u', Hde, Hψ⟩
    iapply Hcont $$ %rv %cth [] [Hpool_u' Hde Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold dropGlueFnSpec; isplitr; · ipureintro; exact hrv
        iframe Hde Hpool_u' Hψ
      · iexact Hpool'

theorem dropGlueFnSpec_of_arrayDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_arr : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (Ψ : Unit → IProp GF) :
    (∀ v_arr : LLBCVal,
      lfn_spec pc TermPost func
        (arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost p_arr xs v_arr Ψ)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (dropGlueFnSpec pc MSpecs TermPost (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) .None p_arr xs Ψ) := by
  unfold lfn_spec
  iintro #Hspec; imodintro
  iapply (dropGlueFnSpec_lfn_wp_of_arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost func p_arr xs Ψ)
  iintro %v_arr; iapply Hspec

/-- Pure-drop `[HiPureDrop H_T]` fixed-size array `<[T; N] as Destruct>::DropGlue` `CrateDropGlueEntry`
    `lfn_wp` bridge inside `CrateFnSpecsCharon_loeb` (covering e.g. `[BinaryHeap<Reverse<usize>>; 10]`
    whenever `[HiPureDrop H_elem]`, or any `[usize; N]`). -/
theorem arrayDropGlue_pureDrop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (hBody :
      ∀ (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N })
        (v_arr : LLBCVal) (Ψ : Unit → IProp GF),
        □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
          lfn_wp pc TermPost func
            (arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost p_arr xs v_arr Ψ)) :
    ∀ (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N }) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) .None p_arr xs Ψ) := by
  intro p_arr xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost func p_arr xs Ψ)
  iintro %v_arr
  iapply (hBody p_arr xs v_arr Ψ)
  iexact Hspecs

/-- Recursive element-destructor `<[T; N] as Destruct>::DropGlue` `CrateDropGlueEntry` `lfn_wp` bridge
    inside `CrateFnSpecsCharon_loeb`: looks up `e_elem ∈ fnEnv.dropGlues` (`e_elem.H = H_T`) under
    `□ ▷ CrateFnSpecsCharon` (e.g. `BinaryHeap<Reverse<usize>>::DropGlue` in `Aoc2024Day09` `FD[129]`),
    feeds `▷ lfn_spec pc TermPost elemDropFn (dropGlueFnSpec ... H_T ...)` into `hBody`, and lifts
    cleanly into `dropGlueFnSpec` for `arrayHiTyRel H_T N elemSz elemAl helay hwf_arr`. -/
theorem arrayDropGlue_elemLoop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc)
    (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func elemDropFn : Function)
    {e_elem : CrateDropGlueEntry T GF Eff pc} (he_elem : e_elem ∈ fnEnv.dropGlues)
    (hH_elem : e_elem.H = H_T) (hmk_elem : e_elem.metaKind = .None)
    (hfn_elem : pc.env.prog.functions.get e_elem.fnName = some elemDropFn)
    (hBody :
      ∀ (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N })
        (v_arr : LLBCVal) (Ψ : Unit → IProp GF),
        (∀ p_el x_el Φ_el,
          ▷ lfn_spec pc TermPost elemDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_el x_el Φ_el)) -∗
        lfn_wp pc TermPost func
          (arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost p_arr xs v_arr Ψ)) :
    ∀ (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N }) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func
          (dropGlueFnSpec pc MSpecs TermPost (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) .None p_arr xs Ψ) := by
  intro p_arr xs Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_arrayDropGlueSpec H_T N elemSz elemAl helay hwf_arr MSpecs TermPost func p_arr xs Ψ)
  iintro %v_arr
  iapply (hBody p_arr xs v_arr Ψ)
  iintro %p_el %x_el %Φ_el; inext
  have hlook := CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv
    he_elem p_el (hH_elem ▸ x_el) Φ_el hfn_elem
  rcases e_elem with ⟨_fn_e, H_e, mk_e⟩
  dsimp only at hH_elem hmk_elem hlook
  subst hH_elem; subst hmk_elem
  iapply hlook; iexact Hspecs

end ArrayDropGlueSection

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SliceAndIterCanaries

private example :
    let xs : List Int := [3, 1, 2, 1]
    (listSortBy intTotalCmp xs).Perm xs ∧
    (listSortBy intTotalCmp xs).length = 4 ∧
    List.Pairwise (fun a b => intTotalCmp a b ≠ .gt) (listSortBy intTotalCmp xs) :=
  ⟨listSortBy_perm intTotalCmp [3, 1, 2, 1],
   listSortBy_length intTotalCmp [3, 1, 2, 1],
   listSortBy_pairwise intTotalCmp_lawful [3, 1, 2, 1]⟩

private example :
    coreRangeToCrateRange (crateRangeToCoreRange (0, 5)) = (0, 5) ∧
    crateOptionToOption (optionToCrateOption (some 4)) = some 4 := by
  decide

end SliceAndIterCanaries

end Aeneas.Stdlib
