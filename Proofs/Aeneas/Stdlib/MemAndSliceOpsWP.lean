/-
  High-Level `aeneasPolyFnSpec` & `ExternFunCharon` Bridges for Core Memory Operations
  (`core::mem::replace`, `core::mem::take`, & Mode-1 `core::mem::swap`) plus Shared Helpers
  for `MemSwapMode2WP` and `SliceOpsWP` (`Aeneas.Stdlib.MemAndSliceOpsWP`).

  Wave-4A module (`M68a_top`):
  - Shared `MemLocalHelpers` (`ParamTuple` / `ReturnAndBackTuple`, `BackTupleSpecAux`,
    `OwnCallArgs` / `OwnCallRet` / `OwnMutBindPlace` eliminators & restorers).
  - **Section 1**: `core::mem::replace<T>` & `core::mem::take<T>` (`aeneasPolyFnSpec` +
    `mkMemReplaceExternFunCharon` / `mkMemTakeExternFunCharon`).
  - **Section 2A**: Mode-1 `core::mem::swap<T>` (`aeneasPolyFnSpec` + `mkMemSwapExternFunCharon`
    for region-free `T`).
  - Companion modules: `MemSwapMode2WP` (Mode-2 `mem::swap<&'2 U>` / `mem::swap<&'2 mut U>`)
    and `SliceOpsWP` (`<[T]>::len`, `is_empty`, `index`, `index_mut`, `from_raw_parts{,_mut}`).
-/
import Proofs.Aeneas.Stdlib.MemAndSliceOpsWPCore
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Local `ParamTuple` / `ReturnAndBackTuple` & `OwnMutBindPlace` Helpers -/

section MemLocalHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem mem_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x
  unfold PolyTyCtx.carrier
  rw [hadt]

theorem mem_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple
  rw [hinf]
  dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (mem_carrier_adtMap_eq hvalid hadt)

theorem mem_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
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
  unfold ReturnAndBackTuple
  rw [hinf]
  dsimp only
  have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢
  rw [hadt]

theorem placeInboundsFor_sized_eq {H : HiTyRel T GF Eff pc}
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) (p : MrPlace) :
    PlaceInboundsFor H p =
      iprop(⌜SizedPlaceAddrBounds T p (sliceElemSz H hsized) (sliceElemAl H hsized)⌝ ∗
        live_place_inbounds T p (sliceElemSz H hsized)) :=
  PlaceInboundsFor_sized (sliceElem_layout H hsized)

theorem placeInboundsFor_sized_live {H : HiTyRel T GF Eff pc}
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) (p : MrPlace) :
    PlaceInboundsFor H p ⊢@{IProp GF} live_place_inbounds T p (sliceElemSz H hsized) :=
  PlaceInboundsFor_sized_live (sliceElem_layout H hsized)

theorem placeInboundsFor_sliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) (p_slice : MrPlace) :
    PlaceInboundsFor (sliceHiTyRel H_T hsized) p_slice =
      iprop(⌜(sliceElemAl H_T hsized).isAligned p_slice.ptr.thin_pointer.addr = true⌝ ∗
        SlicePlaceInbounds T p_slice (sliceElemSz H_T hsized)) := by
  have helay := sliceElem_layout H_T hsized
  have hlay : (sliceHiTyRel H_T hsized).semInterp.resolvedTy.ty.layout? T =
      some (.Slice (sliceElemSz H_T hsized) (sliceElemAl H_T hsized)) := by
    rw [sliceHiTyRel_ty_eq]
    simp [_root_.MiniRust.Ty.layout?, helay]
  exact PlaceInboundsFor_slice (H := sliceHiTyRel H_T hsized) hlay

theorem symTy_eq_typeVar_of_eraseSlotTy_eq_resolve_some
    {env : HiTypeEnv T GF Eff pc} {t : SymTy} {vid : TypeVarId} {H_b : HiTyRel T GF Eff pc}
    (her : t.eraseSlotTy = .typeVar vid) (hres : env.resolve? t = some H_b) :
    t = .typeVar vid := by
  cases t with
  | typeVar v => simp [SymTy.eraseSlotTy] at her; subst her; rfl
  | ref _ _ _ => simp [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def] at hres
  | _ => simp [SymTy.eraseSlotTy] at her

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_itree_pure_bind {α β : Type} (x : α)
    (f : α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) :
    ((Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) α).bind f) = f x :=
  _root_.ITree.itree_ret_bind x f

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_itree_pair_eq {B₁ B₂ C₁ C₂ γ : Type}
    (h1 : _root_.ITree.ITree (termE ⊕ₑ Eff) (B₁ × B₂) = _root_.ITree.ITree (termE ⊕ₑ Eff) γ)
    (hB1 : B₁ = C₁) (hB2 : B₂ = C₂) (hγ : (C₁ × C₂) = γ)
    (a : B₁) (b : B₂) (a' : C₁) (b' : C₂)
    (ha : cast hB1 a = a') (hb : cast hB2 b = b') :
    cast h1 (Pure.pure (a, b)) = (Pure.pure (cast hγ (a', b')) : _root_.ITree.ITree (termE ⊕ₑ Eff) γ) := by
  subst hB1; subst hB2; subst hγ; subst ha; subst hb; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_prod_compat {A B C D E : Type}
    (h1 : A = (B × C)) (h2 : A = (D × E)) (hB : B = D) (hC : C = E) (x : A) :
    cast hB (cast h1 x).1 = (cast h2 x).1 ∧ cast hC (cast h1 x).2 = (cast h2 x).2 := by
  subst hB; subst hC; cases h1; simp [cast_eq]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_bk1_eq {A B C : Type}
    (hFn1 : (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A) = C)
    (hFn2 : (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A) = C)
    (hAB : A = B) (x : A) (y : B) (hy : cast hAB x = y) :
    cast hFn1 (fun (_ : Unit) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) A)) =
      cast hFn2 (fun (_ : Unit) => (Pure.pure (cast hAB.symm y) : _root_.ITree.ITree (termE ⊕ₑ Eff) A)) := by
  subst hAB; subst hy; simp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_bk2_eq {A B C : Type}
    (hFn1 : ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A)) = C)
    (hFn2 : ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A)) = C)
    (hAB : A = B) (x₁ x₂ : A) (y₁ y₂ : B) (hy₁ : cast hAB x₁ = y₁) (hy₂ : cast hAB x₂ = y₂) :
    cast hFn1 (fun (_ : Unit) => (Pure.pure x₂ : _root_.ITree.ITree (termE ⊕ₑ Eff) A),
               fun (_ : Unit) => (Pure.pure x₁ : _root_.ITree.ITree (termE ⊕ₑ Eff) A)) =
      cast hFn2 (fun (_ : Unit) => (Pure.pure (cast hAB.symm y₂) : _root_.ITree.ITree (termE ⊕ₑ Eff) A),
                 fun (_ : Unit) => (Pure.pure (cast hAB.symm y₁) : _root_.ITree.ITree (termE ⊕ₑ Eff) A)) := by
  subst hAB; subst hy₁; subst hy₂; simp

theorem ownCallRetAndBacks_true {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hmut : info.sig.hasNonStaticMutSignature = true)
    (pair : ctx.carrier info.sig.output ×
      BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (by simp [hmut]) pair) rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt pair.1 rv ∗
        BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt pair.2 ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks
  split
  · simp [cast_cast]
  · rename_i hf; rw [hmut] at hf; cases hf

theorem backTupleSpecAux_single {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) {ρ : RegionVar} (regs : List RegionVar) (hdag : regs = [ρ])
    (hni : info.sig.nestedInnerRegions.contains ρ = false)
    (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))) :
    BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs backs =
      MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by
          rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
          simp only [hni, Bool.false_eq_true, ↓reduceIte]) backs) := by
  subst hdag; rw [BackTupleSpecAux.eq_def]; dsimp only
  rw [dite_eq_right (by rw [hni]; decide)]

theorem backTupleSpecAux_pair {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) {ρ₀ ρ₁ : RegionVar} (regs : List RegionVar) (hdag : regs = [ρ₀, ρ₁])
    (hni0 : info.sig.nestedInnerRegions.contains ρ₀ = false)
    (hni1 : info.sig.nestedInnerRegions.contains ρ₁ = false)
    (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))) :
    let p :
        BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) ctx.adtMap ×
        BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) ctx.adtMap :=
      cast (by
        rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
        simp only [hni0, hni1, Bool.false_eq_true, ↓reduceIte]) backs
    BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs backs =
      iprop(MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ₀ p.1 ∗
        MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ₁ p.2) := by
  subst hdag
  rcases backs with ⟨b₀, b₁⟩
  rw [BackTupleSpecAux.eq_def]; dsimp only
  rw [BackTupleSpecAux.eq_def, BackTupleSpecAux.eq_def]; dsimp only
  rw [dite_eq_right (by rw [hni0]; decide), dite_eq_right (by rw [hni1]; decide)]
  have hcp : ∀ {A₁ A₂ B₁ B₂ : Type} (hP : (A₁ × B₁) = (A₂ × B₂)) (hA : A₁ = A₂) (hB : B₁ = B₂)
      (a : A₁) (b : B₁), cast hP (a, b) = (cast hA a, cast hB b) := fun _ hA hB _ _ => by
    subst hA; subst hB; rfl
  rw [hcp _
    (by dsimp only [BackRegionClosure]; simp only [hni0, Bool.false_eq_true, ↓reduceIte])
    (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni1, Bool.false_eq_true, ↓reduceIte])]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_closure1_app {A_in A_out B_out F_back : Type}
    (h1 : (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) = F_back)
    (h2 : F_back = (A_in → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out))
    (hIn : Unit = A_in) (hOut : B_out = A_out)
    (x : B_out) (a : A_in) :
    (cast h2 (cast h1 (fun (_ : Unit) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) B_out)))) a =
      Pure.pure (cast hOut x) := by
  subst hIn; subst hOut; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_closure2_app_1 {A_in0 A_out0 A_in1 A_out1 B_out F_back : Type}
    (h1 : ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) ×
           (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out)) = F_back)
    (h2 : F_back =
      ((A_in0 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out0) ×
       (A_in1 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out1)))
    (hIn0 : Unit = A_in0) (hOut0 : B_out = A_out0)
    (hIn1 : Unit = A_in1) (hOut1 : B_out = A_out1)
    (x₀ x₁ : B_out) (a : A_in0) :
    (cast h2 (cast h1 (fun (_ : Unit) => (Pure.pure x₀ : _root_.ITree.ITree (termE ⊕ₑ Eff) B_out),
                       fun (_ : Unit) => (Pure.pure x₁ : _root_.ITree.ITree (termE ⊕ₑ Eff) B_out)))).1 a =
      Pure.pure (cast hOut0 x₀) := by
  subst hIn0; subst hOut0; subst hIn1; subst hOut1; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_cast_closure2_app_2 {A_in0 A_out0 A_in1 A_out1 B_out F_back : Type}
    (h1 : ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) ×
           (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out)) = F_back)
    (h2 : F_back =
      ((A_in0 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out0) ×
       (A_in1 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out1)))
    (hIn0 : Unit = A_in0) (hOut0 : B_out = A_out0)
    (hIn1 : Unit = A_in1) (hOut1 : B_out = A_out1)
    (x₀ x₁ : B_out) (a : A_in1) :
    (cast h2 (cast h1 (fun (_ : Unit) => (Pure.pure x₀ : _root_.ITree.ITree (termE ⊕ₑ Eff) B_out),
                       fun (_ : Unit) => (Pure.pure x₁ : _root_.ITree.ITree (termE ⊕ₑ Eff) B_out)))).2 a =
      Pure.pure (cast hOut1 x₁) := by
  subst hIn0; subst hOut0; subst hIn1; subst hOut1; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_unpackRightProd_singleton_cast {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {ms : List SymTy} {τ : SymTy} (h : ms = [τ])
    (x : ctx.carrier τ) :
    unpackRightProd ctx ms (cast (by rw [h]; simp [rightProdType]) x) = [⟨τ, x⟩] := by
  subst h; simp [unpackRightProd]

theorem popCallMutBind_false_fields {cur cur' : CallBindCursor T GF Eff pc}
    {ρ : RegionVar} {b : MutPlaceBind T GF Eff pc}
    (h : popCallMutBind false cur ρ = (some b, cur')) :
    cur'.nestedMutBinds = cur.nestedMutBinds ∧
    cur'.shrBinds = cur.shrBinds ∧
    cur'.compoundShrBinds = cur.compoundShrBinds ∧
    cur'.projMutBinds = cur.projMutBinds ∧
    cur'.nestedProjMutBinds = cur.nestedProjMutBinds := by
  unfold popCallMutBind at h
  cases hlist : cur.mutBinds ρ <;> rw [hlist] at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem popCallMutBind_false_nested {cur cur' : CallBindCursor T GF Eff pc}
    {ρ : RegionVar} {b : MutPlaceBind T GF Eff pc}
    (h : popCallMutBind false cur ρ = (some b, cur')) :
    cur'.nestedMutBinds = cur.nestedMutBinds :=
  (popCallMutBind_false_fields h).1

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_projMutOrigAdtTysAt_flatMap_nil {inputs : List SymTy} {ρ : RegionVar}
    (hp0 : (inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0) :
    inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ) = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [List.length_flatMap] at hp0 ⊢
  simpa [SymTy.projMutOrigAdtTysAt_length] using hp0

theorem ownMainSlotTuple_direct_singleton_mpr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar)
    (dirLen projLen nestLen : Nat) (projOrigAdtTys nestOrigTys : List SymTy)
    (hd1 : dirLen = 1) (hp0 : projLen = 0) (hn0 : nestLen = 0)
    (hpo : projOrigAdtTys = []) (hno : nestOrigTys = [])
    (b : MutPlaceBind T GF Eff pc) (τ : SymTy) (x : ctx.carrier τ)
    (wirePred : Nat → (τ' : SymTy) → ctx.carrier τ' → IProp GF)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    OwnMutBindPlace env ctx bridge γt b τ x shrPool mutNestedTicket opaqueSpec ⊢@{IProp GF}
      OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ dirLen projLen nestLen
        projOrigAdtTys nestOrigTys [b] [] [] [] wirePred [⟨τ, x⟩] shrPool mutNestedTicket := by
  subst hd1; subst hp0; subst hn0; subst hpo; subst hno
  simp only [OwnMainSlotTuple, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
  iintro H
  isplitl [H]
  · isplitl [H]; · iexact H
    itrivial
  · isplitr; · itrivial
    isplitr; · itrivial
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

omit [LLBCBaseGS GF] in
theorem mem_ptr_addr_ne_zero_of_val_valid_ref (env : GlobalEnv (BasicMem T))
    (rk : Mutability) (pi : PointeeInfo) (ptr : MrPtr) :
    val_valid T env (.Ptr ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜ptr.thin_pointer.addr ≠ 0⌝ := by
  unfold val_valid ptr_valid PtrType.safePointee
  iintro ⟨_, _, %sz, %al, %⟨_, _, _, hnz, _, _⟩⟩
  ipureintro; exact hnz

omit [LLBCBaseGS GF] in
theorem extract_ptr_meta_nz_of_frame_args1
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 : LocalName)
    (ap0 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [a0] [ap0]
        [(.Ptr p0.ptr, .Ptr (.Ref rk pi))] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0] [ap0]
        [(.Ptr p0.ptr, .Ptr (.Ref rk pi))] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩
  iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr)
      (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  icases (mem_ptr_addr_ne_zero_of_val_valid_ref pc.env rk pi p0.ptr) $$ Hv with %hnz
  have h_meta_only :
      val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜p0.ptr.metadata = none⌝ := by
    unfold val_valid ptr_valid
    dsimp only [PtrType.metaKind]
    rw [hmk]
    iintro ⟨_, %hnone, _⟩
    rcases hme : p0.ptr.metadata with _ | _
    · ipureintro; rfl
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_only $$ Hv with %hmeta_b
  isplitr
  · ipureintro; exact ⟨hmeta_b, hnz⟩
  · isplitl [Htok Hpts']
    · iunfold live_frame_arg_pts; iexists id, sz, al, cty
      isplitr; · ipureintro; exact hp
      iframe Htok Hpts'
    · iexact Hnil

omit [LLBCBaseGS GF] in
theorem extract_ptr_meta_nz_of_frame_args2_fst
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
  icases (mem_ptr_addr_ne_zero_of_val_valid_ref pc.env rk pi p0.ptr) $$ Hv0 with %hnz0
  have hm0 : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜p0.ptr.metadata = none⌝ := by
    unfold val_valid ptr_valid; dsimp only [PtrType.metaKind]; rw [hmk]
    iintro ⟨_, %hn, _⟩
    rcases hme : p0.ptr.metadata with _ | _
    · ipureintro; rfl
    · rw [hme] at hn; exact False.elim hn
  icases hm0 $$ Hv0 with %hmeta0
  isplitr
  · ipureintro; exact ⟨hmeta0, hnz0⟩
  · isplitl [Htok0 Hpts0']
    · iunfold live_frame_arg_pts; iexists id0, sz0, al0, cty0
      isplitr; · ipureintro; exact hp0
      iframe Htok0 Hpts0'
    · iexact Hrest

omit [LLBCBaseGS GF] in
theorem extract_ptr_meta_nz_of_frame_args2
    (rk0 rk1 : Mutability) (pi0 pi1 : PointeeInfo)
    (hmk0 : pi0.layout.metaKind = .None) (hmk1 : pi1.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 a1 : LocalName)
    (ap0 ap1 : ThinPointer (BasicProvenance Unit)) (p0 p1 : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1]
        [(.Ptr p0.ptr, .Ptr (.Ref rk0 pi0)), (.Ptr p1.ptr, .Ptr (.Ref rk1 pi1))] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0 ∧
        p1.ptr.metadata = none ∧ p1.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1]
        [(.Ptr p0.ptr, .Ptr (.Ref rk0 pi0)), (.Ptr p1.ptr, .Ptr (.Ref rk1 pi1))] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg0, Harg1, Hnil⟩
  iunfold live_frame_arg_pts at Harg0 Harg1
  icases Harg0 with ⟨%id0, %sz0, %al0, %cty0, %hp0, Htok0, Hpts0⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr)
      (.Ptr (.Ref rk0 pi0)) $$ Hpts0 with ⟨Hpts0', #Hv0⟩
  icases (mem_ptr_addr_ne_zero_of_val_valid_ref pc.env rk0 pi0 p0.ptr) $$ Hv0 with %hnz0
  have hm0 : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk0 pi0)) ⊢@{IProp GF} ⌜p0.ptr.metadata = none⌝ := by
    unfold val_valid ptr_valid; dsimp only [PtrType.metaKind]; rw [hmk0]
    iintro ⟨_, %hn, _⟩
    rcases hme : p0.ptr.metadata with _ | _
    · ipureintro; rfl
    · rw [hme] at hn; exact False.elim hn
  icases hm0 $$ Hv0 with %hmeta0
  icases Harg1 with ⟨%id1, %sz1, %al1, %cty1, %hp1, Htok1, Hpts1⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p1.ptr)
      (.Ptr (.Ref rk1 pi1)) $$ Hpts1 with ⟨Hpts1', #Hv1⟩
  icases (mem_ptr_addr_ne_zero_of_val_valid_ref pc.env rk1 pi1 p1.ptr) $$ Hv1 with %hnz1
  have hm1 : val_valid T pc.env (.Ptr p1.ptr) (.Ptr (.Ref rk1 pi1)) ⊢@{IProp GF} ⌜p1.ptr.metadata = none⌝ := by
    unfold val_valid ptr_valid; dsimp only [PtrType.metaKind]; rw [hmk1]
    iintro ⟨_, %hn, _⟩
    rcases hme : p1.ptr.metadata with _ | _
    · ipureintro; rfl
    · rw [hme] at hn; exact False.elim hn
  icases hm1 $$ Hv1 with %hmeta1
  isplitr
  · ipureintro; exact ⟨hmeta0, hnz0, hmeta1, hnz1⟩
  · isplitl [Htok0 Hpts0']
    · iunfold live_frame_arg_pts; iexists id0, sz0, al0, cty0
      isplitr; · ipureintro; exact hp0
      iframe Htok0 Hpts0'
    · isplitl [Htok1 Hpts1']
      · iunfold live_frame_arg_pts; iexists id1, sz1, al1, cty1
        isplitr; · ipureintro; exact hp1
        iframe Htok1 Hpts1'
      · iexact Hnil

theorem ownMutBindPlace_restore_typeVar {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (vid : TypeVarId)
    {H_T : HiTyRel T GF Eff pc}
    (hres_T : env.resolve? (.typeVar vid) = some H_T)
    (hb_nb : b.innerTy.hasBorrows = false)
    (hb_er : b.innerTy.eraseSlotTy = (SymTy.typeVar vid).eraseSlotTy)
    (a_slot : ctx.carrier (.typeVar vid)) (a_hi : H_T.HiTy) (v_in : LLBCVal)
    (hal : b.place.aligned = true)
    (hrel : bridge.rel (.typeVar vid) H_T hres_T a_slot a_hi)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (b.loan ↦addr b.place) ∗ H_T.ownHiPlace γt b.place a_hi v_in ∗
      PlaceInboundsFor H_T b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.typeVar vid) a_slot shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_nb hb_er hal ⊢
  have hb_eq : b_inner = .typeVar vid :=
    symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false hb_nb
      (by simpa [SymTy.eraseSlotTy] using hb_er)
  subst hb_eq
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    rw [hres_T] at hres_b; cases hres_b
    rw [dite_eq_left rfl]
    iintro ⟨Haddr, Hown, #Hinb⟩
    iexists v_in, a_hi
    isplitr
    · ipureintro; exact ⟨hal, by simpa using hrel⟩
    · isplitl [Haddr]; · iexact Haddr
      isplitl [Hown]; · iexact Hown
      iexact Hinb
  · rename_i hnone; rw [hres_T] at hnone; cases hnone

theorem mem_unpackRightProd_singleton {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (a : rightProdType (xs.map ctx.carrier)) :
    unpackRightProd ctx xs a = [⟨τ₀, cast (by rw [h_in]; rfl) a⟩] := by
  subst h_in; rfl

theorem mem_unpackRightProd_pair {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {τ₀ τ₁ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (a : rightProdType (xs.map ctx.carrier)) :
    let p : ctx.carrier τ₀ × ctx.carrier τ₁ := cast (by rw [h_in]; rfl) a
    unpackRightProd ctx xs a = [⟨τ₀, p.1⟩, ⟨τ₁, p.2⟩] := by
  subst h_in; rfl

theorem mem_popCallValListBindsVal_singleton_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (a : rightProdType (xs.map ctx.carrier)) (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt false xs (unpackRightProd ctx xs a) cur₀ =
      popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rw [h_in]; rfl) a) cur₀ := by
  rw [mem_unpackRightProd_singleton ctx h_in a]
  subst h_in
  simp only [popCallValListBindsVal_cons, popCallValListBindsVal_nil]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rfl) a) cur₀; simp

theorem mem_popCallValListBindsVal_pair_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {τ₀ τ₁ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (a : rightProdType (xs.map ctx.carrier)) (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt false xs (unpackRightProd ctx xs a) cur₀ =
      (let p : ctx.carrier τ₀ × ctx.carrier τ₁ := cast (by rw [h_in]; rfl) a
       let (ok₁, cur₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ p.1 cur₀
       let (ok₂, cur₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ p.2 cur₁
       (ok₁ && ok₂, cur₂)) := by
  rw [mem_unpackRightProd_pair ctx h_in a]
  subst h_in
  simp only [popCallValListBindsVal_cons, popCallValListBindsVal_nil]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁).1 cur₀ with
  | mk ok₁ cur₁ =>
    cases popCallValBindsVal ctx opaqueSpec γt false τ₁ (cast (by rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁).2 cur₁ with
    | mk ok₂ cur₂ => simp

theorem mem_popCallValListBinds_singleton_eq {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBinds false xs cur₀ = popCallValBinds false τ₀ cur₀ := by
  subst h_in
  rw [popCallValListBinds.eq_def]; dsimp only
  rw [popCallValListBinds.eq_def]
  cases popCallValBinds false τ₀ cur₀; simp

theorem mem_popCallValListBinds_pair_eq {τ₀ τ₁ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBinds false xs cur₀ =
      let (ok₁, cur₁) := popCallValBinds false τ₀ cur₀
      let (ok₂, cur₂) := popCallValBinds false τ₁ cur₁
      (ok₁ && ok₂, cur₂) := by
  subst h_in
  rw [popCallValListBinds.eq_def]; dsimp only
  rw [popCallValListBinds.eq_def]; dsimp only
  rw [popCallValListBinds.eq_def]
  cases popCallValBinds false τ₀ cur₀ with
  | mk ok₁ cur₁ =>
    dsimp only
    cases popCallValBinds false τ₁ cur₁; simp

theorem mem_ownCallValListCore_singleton_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (τ₀ : SymTy) {xs : List SymTy} (h_in : xs = [τ₀])
    (a₀ : ctx.carrier τ₀) (args : SpecList (MrValue × _root_.MiniRust.Ty)) (cur₀ : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false false xs [⟨τ₀, a₀⟩] args cur₀ =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false false [τ₀] [⟨τ₀, a₀⟩] args cur₀ := by
  subst h_in; rfl

theorem mem_ownCallValListCore_pair_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (τ₀ τ₁ : SymTy) {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (a₀ : ctx.carrier τ₀) (a₁ : ctx.carrier τ₁)
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) (cur₀ : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false false xs [⟨τ₀, a₀⟩, ⟨τ₁, a₁⟩] args cur₀ =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false false [τ₀, τ₁] [⟨τ₀, a₀⟩, ⟨τ₁, a₁⟩] args cur₀ := by
  subst h_in; rfl

theorem mem_ownCallValCore_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut inProjAdt : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut inProjAdt τ a_l1 mv ty_mr cur =
      OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr := by
  rw [ownCallValCore.eq_def]; simp [hnb]

theorem mem_ownBorrowFreeArg_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) :
    OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr ⊢@{IProp GF}
      iprop(∃ a_hi : H.HiTy,
        ⌜ty_mr = H.semInterp.resolvedTy.ty ∧ bridge.rel τ H hres a_l1 a_hi⌝ ∗
        H.hiOwnVal γt a_hi mv) := by
  unfold OwnBorrowFreeArg
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

theorem mem_ownCallValCore_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut false (.ref ρ inner .Mut) a_l1 mv ty_mr cur =
      let (ob, _) := popCallMutBind underMut cur ρ
      match ob with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
            ⌜mv = .Ptr b.place.ptr ∧
              ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧
              b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧
              b.H_in = H_in ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
            (b.loan ↦addr b.place) ∗
            H_in.ownHiPlace γt b.place a_hi v_in ∗
            PlaceInboundsFor H_in b.place) := by
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [ownCallValCore.eq_def]; simp [h_mut, hne_er, hnb]
  cases popCallMutBind underMut cur ρ; rfl

theorem mem_ownCallValCore_ref_mut_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur cur₁ : CallBindCursor T GF Eff pc)
    (b : MutPlaceBind T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜mv = .Ptr b.place.ptr ∧
          ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧
          b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧
          b.H_in = H_in ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗
        H_in.ownHiPlace γt b.place a_hi v_in ∗
        PlaceInboundsFor H_in b.place) := by
  rw [mem_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]
  dsimp only
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

theorem mem_ownCallValCore_ref_mut_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur cur₁ : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(⌜False⌝) := by
  rw [mem_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]

theorem mem_popCallValBinds_ref_mut_borrowFree {underMut : Bool} {ρ : RegionVar} {inner : SymTy}
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    popCallValBinds underMut (.ref ρ inner .Mut) cur =
      let (ob, cur₁) := popCallMutBind underMut cur ρ
      match ob with
      | none => (false, cur₁)
      | some _ => (true, cur₁) := by
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  rw [popCallValBinds.eq_def]; simp [h_mut, hne_er, hnb]
  cases popCallMutBind underMut cur ρ; rfl

theorem mem_ownCallArgs_1 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀]) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv0 : MrValue) (ty0 : _root_.MiniRust.Ty),
        ⌜args = [(mv0, ty0)]⌝ ∗
        (let a₀ : ctx.carrier τ₀ := cast (by rw [h_in]; rfl) binds.a_args
         let (ok, cur_rem) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
         iprop(⌜ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
             cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
             cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []⌝ ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₀ a₀ mv0 ty0 binds.toCursor)) := by
  unfold OwnCallArgs; dsimp only
  rw [mem_popCallValListBindsVal_singleton_eq ctx opaqueSpec γt h_in binds.a_args binds.toCursor,
      mem_unpackRightProd_singleton ctx h_in binds.a_args,
      mem_ownCallValListCore_singleton_eq env ctx bridge opaqueSpec γt τ₀ h_in]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rw [h_in]; rfl) binds.a_args) binds.toCursor with
  | mk ok cur_rem =>
    dsimp only; iintro ⟨%hrem, Hcore⟩
    cases args with
    | nil => irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
    | cons p0 rest =>
      cases rest with
      | cons _ _ =>
        rcases p0 with ⟨mv, ty_mr⟩; irevert Hcore
        rw [ownCallValListCore.eq_def]; dsimp only
        split
        · rw [ownCallValListCore.eq_def]; dsimp only; iintro ⟨_, %hf⟩; exact False.elim hf
        · iintro %hf; exact False.elim hf
      | nil =>
        rcases p0 with ⟨mv, ty_mr⟩; irevert Hcore
        rw [ownCallValListCore.eq_def]; dsimp only
        split
        · rw [ownCallValListCore.eq_def]; dsimp only; rw [cast_eq]
          iintro ⟨Hc, _⟩; iexists mv, ty_mr
          isplitr; · ipureintro; rfl
          isplitr; · ipureintro; exact hrem
          iexact Hc
        · iintro %hf; exact False.elim hf

theorem mem_ownCallArgs_2 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ τ₁ : SymTy) (h_in : info.sig.inputs = [τ₀, τ₁]) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv0 : MrValue) (ty0 : _root_.MiniRust.Ty) (mv1 : MrValue) (ty1 : _root_.MiniRust.Ty),
        ⌜args = [(mv0, ty0), (mv1, ty1)]⌝ ∗
        (let a_p : ctx.carrier τ₀ × ctx.carrier τ₁ := cast (by rw [h_in]; rfl) binds.a_args
         let (ok₁, cur₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a_p.1 binds.toCursor
         let (ok₂, cur₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ a_p.2 cur₁
         iprop(⌜ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, cur₂.mutBinds ρ = [] ∧ cur₂.nestedMutBinds ρ = [] ∧
             cur₂.shrBinds ρ = [] ∧ cur₂.compoundShrBinds ρ = [] ∧
             cur₂.projMutBinds ρ = [] ∧ cur₂.nestedProjMutBinds ρ = []⌝ ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₀ a_p.1 mv0 ty0 binds.toCursor ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false false τ₁ a_p.2 mv1 ty1 cur₁)) := by
  unfold OwnCallArgs; dsimp only
  have hunp := mem_unpackRightProd_pair ctx h_in binds.a_args
  have hpop := mem_popCallValListBindsVal_pair_eq ctx opaqueSpec γt h_in binds.a_args binds.toCursor
  have hlist := mem_ownCallValListCore_pair_eq env ctx bridge opaqueSpec γt τ₀ τ₁ h_in
    (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).1
    (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).2
    args binds.toCursor
  rw [hpop, hunp, hlist]
  dsimp only
  cases h1 : popCallValBindsVal ctx opaqueSpec γt false τ₀
      (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).1
      binds.toCursor with
  | mk ok1 cur1 =>
    cases h2 : popCallValBindsVal ctx opaqueSpec γt false τ₁
        (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).2
        cur1 with
    | mk ok2 cur_rem =>
      dsimp only; iintro ⟨%⟨hband, hrem⟩, Hcore⟩
      have hand := Bool.and_eq_true_iff.mp hband
      cases args with
      | nil => irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
      | cons p0 rest0 =>
        cases rest0 with
        | nil =>
          rcases p0 with ⟨mv0, ty0⟩; irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only
          split
          · iintro ⟨_, Hrest⟩; irevert Hrest; rw [ownCallValListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
          · iintro %hf; exact False.elim hf
        | cons p1 rest1 =>
          cases rest1 with
          | cons _ _ =>
            rcases p0 with ⟨mv0, ty0⟩; rcases p1 with ⟨mv1, ty1⟩; irevert Hcore
            rw [ownCallValListCore.eq_def]; dsimp only
            split
            · simp only [Bool.false_eq_true, ↓reduceIte, cast_eq, h1]
              iintro ⟨_, Hrest⟩; irevert Hrest; rw [ownCallValListCore.eq_def]; dsimp only
              split
              · simp only [Bool.false_eq_true, ↓reduceIte, cast_eq, h2]
                iintro ⟨_, Hrest2⟩; irevert Hrest2; rw [ownCallValListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
              · iintro %hf; exact False.elim hf
            · iintro %hf; exact False.elim hf
          | nil =>
            rcases p0 with ⟨mv0, ty0⟩; rcases p1 with ⟨mv1, ty1⟩; irevert Hcore
            rw [ownCallValListCore.eq_def]; dsimp only
            split
            · simp only [cast_eq, Bool.false_eq_true, ↓reduceIte, h1]
              rw [ownCallValListCore.eq_def]; dsimp only
              split
              · simp only [cast_eq, Bool.false_eq_true, ↓reduceIte, h2]
                rw [ownCallValListCore.eq_def]; dsimp only
                iintro ⟨H0, H1, _⟩
                iexists mv0, ty0, mv1, ty1
                isplitr; · ipureintro; rfl
                isplitr; · ipureintro; exact ⟨hand.1, hand.2, hrem⟩
                iframe H0 H1
              · iintro ⟨_, %hf⟩; exact False.elim hf
            · iintro %hf; exact False.elim hf

theorem mem_ownCallRet_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (retCur : CallBindCursor T GF Eff pc)
    (γt : LLBCThreadId) (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (τ_out : SymTy) (h_out : info.sig.output = τ_out) (hnb : τ_out.hasBorrows = false)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ_out = some H)
    (hrem : ∀ ρ, retCur.mutBinds ρ = [] ∧ retCur.nestedMutBinds ρ = [] ∧
      retCur.shrBinds ρ = [] ∧ retCur.compoundShrBinds ρ = [] ∧
      retCur.projMutBinds ρ = [] ∧ retCur.nestedProjMutBinds ρ = [])
    (a_hi : H.HiTy) (hrel : bridge.rel τ_out H hres (cast (by rw [h_out]) a_ret) a_hi) :
    H.hiOwnVal γt a_hi rv ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv := by
  unfold OwnCallRet
  have hpop_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have hpop : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur = (true, retCur) := by
    rw [hpop_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_borrowFree ctx opaqueSpec γt false τ_out _ retCur hnb]
  rw [hpop]
  iintro Hval
  iexists H.semInterp.resolvedTy.ty
  isplitr; · ipureintro; exact ⟨rfl, hrem⟩
  generalize ho : info.sig.output = τ' at a_ret h_out
  subst h_out
  rw [ownCallValCore.eq_def]; simp [hnb]
  unfold OwnBorrowFreeArg
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'
    iexists a_hi
    isplitr; · ipureintro; exact ⟨rfl, by simpa using hrel⟩
    iexact Hval

theorem mem_evalHiCarrier_ref_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap)
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    evalHiCarrier krate fd tyC cV dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyC cV dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem mem_evalHiCarrier_typeVar_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap)
    {vid : TypeVarId} (h : vid < fd.generics.numTypes) :
    evalHiCarrier krate fd tyC cV dicts (.typeVar vid) adtMap = tyC ⟨vid, h⟩ := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h]

theorem mem_evalHiCarrier_unit_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyC cV dicts .unit adtMap = Unit := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; rfl

theorem mem_carrier_typeVar {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {vid : TypeVarId} (h : vid < fd.generics.numTypes) :
    ctx.carrier (.typeVar vid) = ctx.tyCarriers ⟨vid, h⟩ :=
  mem_evalHiCarrier_typeVar_adt ctx.tyCarriers ctx.constVals ctx.dicts ctx.adtMap h

end MemLocalHelpers

/-! ## Section 1: `core::mem::replace<T>` & `core::mem::take<T>` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section MemReplaceAndTakeSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def memReplaceSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.typeVar 0) .Mut, .typeVar 0]
  output   := .typeVar 0
  outlives := []

private theorem memReplaceSig_hasNonStaticMut :
    memReplaceSig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature memReplaceSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

private theorem mem_collectNestedOuterRegions_ref_tv (ρ ρ' : RegionVar) (vid : TypeVarId) (k : RefKind) :
    SymTy.collectNestedOuterRegions ρ (.ref ρ' (.typeVar vid) k) = [] := by
  rw [SymTy.collectNestedOuterRegions.eq_def]
  cases k <;> (dsimp only; rw [SymTy.collectNestedOuterRegions.eq_def]; try simp [SymTy.hasBorrows])

private theorem mem_collectNestedOuterRegions_tv (ρ : RegionVar) (vid : TypeVarId) :
    SymTy.collectNestedOuterRegions ρ (.typeVar vid) = [] := by
  rw [SymTy.collectNestedOuterRegions.eq_def]

private theorem mem_collectNestedOuterRegions_unit (ρ : RegionVar) :
    SymTy.collectNestedOuterRegions ρ .unit = [] := by
  rw [SymTy.collectNestedOuterRegions.eq_def]; rfl

private theorem memReplaceSig_nestedInnerRegions :
    memReplaceSig.nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show memReplaceSig.activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, memReplaceSig, List.flatMap_cons, List.flatMap_nil,
    mem_collectNestedOuterRegions_ref_tv, mem_collectNestedOuterRegions_tv]
  simp

private theorem memReplace_outlivesDagOrder :
    (inferSigSlots memReplaceSig).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show memReplaceSig.activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor memReplaceSig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor memReplaceSig; rfl]
  rfl

private theorem memReplace_mainInSlotTys :
    mainInSlotTysAt (inferSigSlots memReplaceSig) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memReplaceSig).sig = memReplaceSig from rfl]
  rw [show memReplaceSig.nestedInnerRegions = [] from memReplaceSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, memReplaceSig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem memReplace_mainOutSlotTys :
    mainOutSlotTysAt (inferSigSlots memReplaceSig) (.free 0) = [.typeVar 0] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memReplaceSig).sig = memReplaceSig from rfl]
  rw [show memReplaceSig.nestedInnerRegions = [] from memReplaceSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, memReplaceSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.directMutSlotTysAt.eq_def]; dsimp only
  rw [SymTy.projMutSlotTysAt.eq_def]; rw [SymTy.projMutSlotTysAt.eq_def]
  simp

/-- Polymorphic Layer-1 `ITree` model for `core::mem::replace<T>(&'0 mut T, T) -> T`. -/
noncomputable def memReplacePolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.typeVar 0) .Mut, .typeVar 0],
      output := .typeVar 0,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers _constVals _layouts _dicts param =>
    let pair : tyCarriers ⟨0, hnt⟩ × tyCarriers ⟨0, hnt⟩ :=
      cast (by
        simp [ParamTuple, hinf, hsig, rightProdType, mem_evalHiCarrier_ref_adt,
          mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]) param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (tyCarriers ⟨0, hnt⟩ × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩))) :=
      (mem_replace_itree pair.1 pair.2).bind fun (old, new) => pure (old, fun () => pure new)
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if memReplaceSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers _constVals _dicts memReplaceSig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers _constVals _dicts (inferSigSlots memReplaceSig) adtMap
          else evalHiCarrier krate fd tyCarriers _constVals _dicts memReplaceSig.output adtMap)
      rw [memReplaceSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [memReplace_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots memReplaceSig).sig.nestedInnerRegions = [] from memReplaceSig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [memReplace_mainInSlotTys, memReplace_mainOutSlotTys]
      simp [memReplaceSig, rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]) it

/-- Lift `memReplaceLFnSpec` directly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem memReplace_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.typeVar 0) .Mut, .typeVar 0],
      output := .typeVar 0,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_dest : MrPlace) (a_dest a_src : H_T.HiTy) (v_dest : LLBCVal) (mv_src : MrValue)
        (Ψ : H_T.HiTy × H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (memReplaceLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_src v_dest mv_src Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (memReplacePolyITreeModel info hinf hsig hinfo_eq hnt) binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact memReplaceSig_hasNonStaticMut
  have hact_eq : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact memReplace_outlivesDagOrder
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change memReplaceSig.nestedInnerRegions.contains (.free 0) = false
    rw [memReplaceSig_nestedInnerRegions]; rfl
  have hsig_in : info.sig.inputs = [.ref (.free 0) (.typeVar 0) .Mut, .typeVar 0] := by
    rw [hsig]
  have hsig_out : info.sig.output = .typeVar 0 := by rw [hsig]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.typeVar 0) .Mut) (.typeVar 0) hsig_in) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hrem_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur1 =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.typeVar 0) _ mv0 ty0 binds.toCursor cur1 hne0 hb_tv hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.typeVar 0) _ mv0 ty0 binds.toCursor cur1 b hne0 hb_tv hpop hres_T) $$ Hhd with
        ⟨%v_dest, %a_dest, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH_b, hrel_dest⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hpop1 : (popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.typeVar 0) .Mut)
          (cast (by rw [hsig_in]; rfl : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
            (hvalid.ctx.carrier (.ref (.free 0) (.typeVar 0) .Mut) × hvalid.ctx.carrier (.typeVar 0))) binds.a_args).1
          binds.toCursor).2 = cur1 := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_tv, hpop]
      irevert Htl
      rw [hpop1]
      rw [mem_ownCallValCore_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt false false (.typeVar 0) _ mv1 ty1 cur1 hb_tv]
      iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt (.typeVar 0) _ mv1 ty1 hres_T) $$ Htl with
        ⟨%a_src, %⟨hty1, hrel_src⟩, Hval_src⟩
      subst hty1
      have hrem' : ∀ r, cur1.mutBinds r = [] ∧ cur1.nestedMutBinds r = [] ∧
          cur1.shrBinds r = [] ∧ cur1.compoundShrBinds r = [] ∧
          cur1.projMutBinds r = [] ∧ cur1.nestedProjMutBinds r = [] := by
        have h2 := hrem_ok.2.2
        rw [hpop1, popCallValBindsVal_borrowFree _ _ _ _ _ _ _ hb_tv] at h2
        exact h2
      have hf1 := popCallMutBind_false_fields hpop
      have hmut_eq : binds.mutBinds (.free 0) = [b] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds (.free 0) with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb'_s hcur1
          injection hb'_s with hb'
          have htl_nil : tl = [] := by
            have h0 := (hrem' (.free 0)).1; rw [← hcur1] at h0; exact h0
          subst hb'; subst htl_nil; rfl
      have hnest_eq : binds.nestedMutBinds (.free 0) = [] := (congrFun hf1.1 (.free 0)).symm.trans (hrem' (.free 0)).2.1
      have hshr_eq : binds.shrBinds (.free 0) = [] := (congrFun hf1.2.1 (.free 0)).symm.trans (hrem' (.free 0)).2.2.1
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := (congrFun hf1.2.2.1 (.free 0)).symm.trans (hrem' (.free 0)).2.2.2.1
      have hproj_eq : binds.projMutBinds (.free 0) = [] := (congrFun hf1.2.2.2.1 (.free 0)).symm.trans (hrem' (.free 0)).2.2.2.2.1
      have hnest_proj_eq : binds.nestedProjMutBinds (.free 0) = [] := (congrFun hf1.2.2.2.2 (.free 0)).symm.trans (hrem' (.free 0)).2.2.2.2.2
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      obtain ⟨sz_el, al_el, hlay_el, hpt_lay, _⟩ := hiTyRel_sized_layout H_T hsized
      have hmk_el : H_T.semInterp.resolvedTy.pointee.layout.metaKind = .None := by rw [hpt_lay]; rfl
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_ptr_meta_nz_of_frame_args2_fst .Mutable H_T.semInterp.resolvedTy.pointee hmk_el
          callee_fr a0 a1 p0 p1 b.place (mv1, H_T.semInterp.resolvedTy.ty)) $$ Hargs with
        ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      icases (placeInboundsFor_sized_live hsized b.place) $$ Hinb_b with #Hinb_b_live
      let a_in_pair : hvalid.ctx.carrier (.typeVar 0) × hvalid.ctx.carrier (.typeVar 0) :=
        cast (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]) binds.a_args
      let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
        cast (by
          rw [hinfo_eq, show info.sig = memReplaceSig from hsig]
          dsimp only [BackClosureTuple]
          rw [memReplace_outlivesDagOrder]
          dsimp only [List.map, rightProdType, BackRegionClosure]
          rw [show (inferSigSlots memReplaceSig).sig.nestedInnerRegions = [] from memReplaceSig_nestedInnerRegions]
          simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
          rw [memReplace_mainInSlotTys, memReplace_mainOutSlotTys]
          simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
          (fun (_ : Unit) => (pure (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2) :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by simp [hmut_true])
          ((cast (by rw [hsig_out]) a_in_pair.1 : hvalid.ctx.carrier info.sig.output), bk_raw)
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (memReplacePolyITreeModel info hinf hsig hinfo_eq hnt
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (mem_replace_itree (Eff := Eff) a_dest a_src)
            (fun _ => binds.Ψ res_val) := by
        rw [mem_replace_itree, wpWith_pure]
        have he_it :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (memReplacePolyITreeModel info hinf hsig hinfo_eq hnt
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
            pure res_val := by
          unfold memReplacePolyITreeModel mem_replace_itree
          dsimp only
          rw [mem_itree_pure_bind, cast_cast]
          have h_bk_eq :
              (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
            rw [hinfo_eq, show info.sig = memReplaceSig from hsig]
            dsimp only [BackClosureTuple]
            rw [memReplace_outlivesDagOrder]
            dsimp only [List.map, rightProdType, BackRegionClosure]
            rw [show (inferSigSlots memReplaceSig).sig.nestedInnerRegions = [] from memReplaceSig_nestedInnerRegions]
            simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
            rw [memReplace_mainInSlotTys, memReplace_mainOutSlotTys]
            simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
          have h_out_eq : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
            rw [hsig_out]; exact (mem_carrier_typeVar hvalid.ctx hnt).symm
          have h_pair_c := mem_cast_prod_compat
            (B := hvalid.ctx.tyCarriers ⟨0, hnt⟩) (C := hvalid.ctx.tyCarriers ⟨0, hnt⟩)
            (D := hvalid.ctx.carrier (.typeVar 0)) (E := hvalid.ctx.carrier (.typeVar 0))
            (by rw [(mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm]
                simp [ParamTuple, hinf, hsig, rightProdType, mem_evalHiCarrier_ref_adt,
                  mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
            (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
            (mem_carrier_typeVar hvalid.ctx hnt).symm (mem_carrier_typeVar hvalid.ctx hnt).symm binds.a_args
          refine mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) _ _ _ _ ?_ ?_
          · have h := h_pair_c.1; dsimp only [a_in_pair]
            rw [← cast_cast (mem_carrier_typeVar hvalid.ctx hnt).symm (by rw [hsig_out])]
            congr 1; rw [cast_cast]; exact h
          · exact mem_cast_bk1_eq h_bk_eq _ (mem_carrier_typeVar hvalid.ctx hnt).symm _ a_in_pair.2
              (by have h := h_pair_c.2; dsimp only [a_in_pair]; rw [cast_cast]; exact h)
        rw [he_it, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imodintro
      ihave Hmr := Hcore $$ %b.place %a_dest %a_src %v_dest %mv1 %(fun _ => binds.Ψ res_val)
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      iapply Hmr $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([p0, p1])
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)), (mv1, H_T.semInterp.resolvedTy.ty)])
        %callee_ret_ty [] [Hown_b Hval_src Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold memReplaceLFnSpec
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b⟩
          iframe Hpool_u Hown_b Hinb_b_live Hval_src Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold memReplaceLFnSpec at Hpost
        icases Hpost with ⟨Hpool_u', ⟨%v_new, Hown_new⟩, _, Hval_ret, Hψ⟩
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hval_ret Hown_new Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, {}, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [show res_val = cast (by simp [hmut_true])
                ((cast (by rw [hsig_out]) a_in_pair.1 : hvalid.ctx.carrier info.sig.output), bk_raw) from rfl,
              ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hval_ret]
            · iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec _ γt _ rv
                (.typeVar 0) hsig_out hb_tv hres_T (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) a_dest ?_)
              · have hc := mem_cast_prod_compat
                  (B := hvalid.ctx.carrier (.ref (.free 0) (.typeVar 0) .Mut))
                  (C := hvalid.ctx.carrier (.typeVar 0))
                  (D := hvalid.ctx.carrier (.typeVar 0))
                  (E := hvalid.ctx.carrier (.typeVar 0))
                  (by rw [hsig_in]; rfl) (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
                  (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) rfl binds.a_args
                have h_a1 :
                    cast (by rw [hsig_out]) (cast (by rw [hsig_out]) a_in_pair.1 : hvalid.ctx.carrier info.sig.output) =
                      cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut)
                        (cast (by rw [hsig_in]; rfl) binds.a_args :
                          hvalid.ctx.carrier (.ref (.free 0) (.typeVar 0) .Mut) × hvalid.ctx.carrier (.typeVar 0)).1 := by
                  dsimp only [a_in_pair]; rw [cast_cast, cast_eq]; exact hc.1.symm
                rw [h_a1]; exact hrel_dest
              iexact Hval_ret
            isplitl [Hown_new]
            · unfold BackTupleSpec
              rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [] := by
                rw [hinfo_eq, show info.sig = memReplaceSig from hsig]; exact memReplace_mainInSlotTys
              have hmo : mainOutSlotTysAt info (.free 0) = [.typeVar 0] := by
                rw [hinfo_eq, show info.sig = memReplaceSig from hsig]; exact memReplace_mainOutSlotTys
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) a_in_pair.2
              have hcl_eq := mem_cast_closure1_app (Eff := Eff)
                (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                  hvalid.ctx.dicts info hvalid.ctx.adtMap)
                (by
                  rw [hinfo_eq, show info.sig = memReplaceSig from hsig]
                  dsimp only [BackClosureTuple]
                  rw [memReplace_outlivesDagOrder]
                  dsimp only [List.map, rightProdType, BackRegionClosure]
                  rw [show (inferSigSlots memReplaceSig).sig.nestedInnerRegions = [] from memReplaceSig_nestedInnerRegions]
                  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                  rw [memReplace_mainInSlotTys, memReplace_mainOutSlotTys]
                  simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                (by
                  dsimp only [BackClosureTuple]
                  rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                  simp only [hno_ni, Bool.false_eq_true, ↓reduceIte])
                (by rw [hmi]; rfl)
                (by rw [hmo]; simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2) a_in
              change _ = _ at hcl_eq
              have hcl_eq' := hcl_eq.trans (congrArg Pure.pure
                (by dsimp only [a_out]; rw [cast_cast] :
                  cast _ (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2) = a_out))
              irevert Hwp_back; dsimp only [bk_raw] at hcl_eq' ⊢
              rw [hcl_eq', wpWith_pure]; iintro Hwp_back
              imod Hwp_back with Hψ_back; imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_back]
              · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq,
                    mem_unpackRightProd_singleton_cast hvalid.ctx hmo a_in_pair.2]
                have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def]
                have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  rw [hsig_in]; rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have hno_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno_orig
                  b (.typeVar 0) a_in_pair.2
                  (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                  (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                  ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                iapply (ownMutBindPlace_restore_typeVar hvalid.bridge γt b 0 hres_T hb_nb her_b
                  a_in_pair.2 a_src v_new hal_b (by
                    have hc := mem_cast_prod_compat
                      (B := hvalid.ctx.carrier (.ref (.free 0) (.typeVar 0) .Mut))
                      (C := hvalid.ctx.carrier (.typeVar 0))
                      (D := hvalid.ctx.carrier (.typeVar 0))
                      (E := hvalid.ctx.carrier (.typeVar 0))
                      (by rw [hsig_in]; rfl)
                      (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
                      (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) rfl binds.a_args
                    dsimp only [a_in_pair]; rw [← hc.2, cast_eq]; exact hrel_src)
                  (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                  ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket opaqueSpec)
                isplitr; · iexact Haddr_b
                isplitl [Hown_new]; · iexact Hown_new
                iexact Hinb_b
              · iexact Hψ_back
            · iapply (ShrReturnWands_of_noCompound binds {} γt (by
                intro r hr; simp only [hact_eq, List.mem_singleton] at hr; subst hr; exact hcomp_eq))
              rw [hact_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _
              rw [hshr_eq]
              iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
              itrivial
          · iexact Hpool'

/-- Package `core::mem::replace<T>` as an `ExternFunCharon`. -/
noncomputable def mkMemReplaceExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.typeVar 0) .Mut, .typeVar 0],
      output := .typeVar 0,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            ∃ a0 a1, mfn.args = [a0, a1]⌝ -∗
          ∀ (p_dest : MrPlace) (a_dest a_src : H_T.HiTy) (v_dest : LLBCVal) (mv_src : MrValue)
            (Ψ : H_T.HiTy × H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (memReplaceLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_src v_dest mv_src Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a0 a1 : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [a0, a1]) :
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
  fModel    := memReplacePolyITreeModel info hinf hsig hinfo_eq hnt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hadt fnName mfn hkey hfn
    iapply (memReplace_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hsig hinfo_eq
      hnt hadt hres_T hsized binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %fnName %mfn %H_T %hsized []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, hres_T, a0, a1, hargs_fn⟩

private def memTakeSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.typeVar 0) .Mut]
  output   := .typeVar 0
  outlives := []

private theorem memTakeSig_hasNonStaticMut :
    memTakeSig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature memTakeSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

private theorem memTakeSig_nestedInnerRegions :
    memTakeSig.nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show memTakeSig.activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, memTakeSig, List.flatMap_cons, List.flatMap_nil,
    mem_collectNestedOuterRegions_ref_tv, mem_collectNestedOuterRegions_tv]
  simp

private theorem memTake_outlivesDagOrder :
    (inferSigSlots memTakeSig).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show memTakeSig.activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor memTakeSig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor memTakeSig; rfl]
  rfl

private theorem memTake_mainInSlotTys :
    mainInSlotTysAt (inferSigSlots memTakeSig) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memTakeSig).sig = memTakeSig from rfl]
  rw [show memTakeSig.nestedInnerRegions = [] from memTakeSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, memTakeSig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem memTake_mainOutSlotTys :
    mainOutSlotTysAt (inferSigSlots memTakeSig) (.free 0) = [.typeVar 0] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memTakeSig).sig = memTakeSig from rfl]
  rw [show memTakeSig.nestedInnerRegions = [] from memTakeSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, memTakeSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def]
  simp

/-- Polymorphic Layer-1 `ITree` model for `core::mem::take<T>(&'0 mut T) -> T` parameterized
    over a pure default element provider `dfltModel`. -/
noncomputable def memTakePolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.typeVar 0) .Mut],
      output := .typeVar 0,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (dfltModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (_dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      Option (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let a_dest : tyCarriers ⟨0, hnt⟩ :=
      cast (by
        simp [ParamTuple, hinf, hsig, rightProdType, mem_evalHiCarrier_ref_adt,
          mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]) param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (tyCarriers ⟨0, hnt⟩ × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩))) :=
      match dfltModel tyCarriers constVals layouts dicts with
      | some dflt =>
        (mem_take_itree dflt a_dest).bind fun (old, new) =>
          pure (old, fun () => pure new)
      | none => _root_.Aeneas.ITree.ub "missing Default::default dict"
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if memTakeSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts memTakeSig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots memTakeSig) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts memTakeSig.output adtMap)
      rw [memTakeSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [memTake_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots memTakeSig).sig.nestedInnerRegions = [] from memTakeSig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [memTake_mainInSlotTys, memTake_mainOutSlotTys]
      simp [memTakeSig, rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]) it

/-- Unary Layer-2 specification matching `core::mem::take<T>(&mut T) -> T` (`1` argument). -/
noncomputable def memTakeUnaryLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_dest : MrPlace) (a_dest a_dflt : H_T.HiTy) (v_dest : LLBCVal)
    (Ψ : H_T.HiTy × H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_dest.ptr, .Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))] ∧
      p_dest.ptr.metadata = none ∧ p_dest.aligned = true⌝ ∗
    NaPool γt (↑unsyncN) ∗
    H_T.ownHiPlace γt p_dest a_dest v_dest ∗
    PlaceInboundsFor H_T p_dest ∗
    wpWith (MSpecs γt) ⊤ TermPost (mem_take_itree a_dflt a_dest) Ψ)
  Post γt rv := iprop(
    NaPool γt (↑unsyncN) ∗
    (∃ v_new : LLBCVal, H_T.ownHiPlace γt p_dest a_dflt v_new) ∗
    PlaceInboundsFor H_T p_dest ∗
    H_T.hiOwnVal γt a_dest rv ∗
    Ψ (a_dest, a_dflt))

/-- Lift `memTakeUnaryLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem memTake_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.typeVar 0) .Mut],
      output := .typeVar 0,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (dfltModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (_dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      Option (tyCarriers ⟨0, hnt⟩))
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (dflt_raw : hvalid.ctx.tyCarriers ⟨0, hnt⟩)
    (hdflt : dfltModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts = some dflt_raw)
    (a_dflt : H_T.HiTy)
    (hrel_dflt : hvalid.bridge.rel (.typeVar 0) H_T hres_T
      (cast (mem_carrier_typeVar hvalid.ctx hnt).symm dflt_raw) a_dflt)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ a0, func.args = [a0])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_dest : MrPlace) (a_dest : H_T.HiTy) (v_dest : LLBCVal)
        (Ψ : H_T.HiTy × H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (memTakeUnaryLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_dflt v_dest Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (memTakePolyITreeModel info hinf hsig hinfo_eq hnt dfltModel) binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact memTakeSig_hasNonStaticMut
  have hact_eq : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact memTake_outlivesDagOrder
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change memTakeSig.nestedInnerRegions.contains (.free 0) = false
    rw [memTakeSig_nestedInnerRegions]; rfl
  have hsig_in : info.sig.inputs = [.ref (.free 0) (.typeVar 0) .Mut] := by rw [hsig]
  have hsig_out : info.sig.output = .typeVar 0 := by rw [hsig]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.typeVar 0) .Mut) hsig_in) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, %hrem_ok, Harg_hd⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur1 =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.typeVar 0) _ mv0 ty0 binds.toCursor cur1 hne0 hb_tv hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.typeVar 0) _ mv0 ty0 binds.toCursor cur1 b hne0 hb_tv hpop hres_T) $$ Harg_hd with
        ⟨%v_dest, %a_dest, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH_b, hrel_dest⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hrem' : ∀ r, cur1.mutBinds r = [] ∧ cur1.nestedMutBinds r = [] ∧
          cur1.shrBinds r = [] ∧ cur1.compoundShrBinds r = [] ∧
          cur1.projMutBinds r = [] ∧ cur1.nestedProjMutBinds r = [] := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_tv, hpop] at hrem_ok
        exact hrem_ok.2
      have hf1 := popCallMutBind_false_fields hpop
      have hmut_eq : binds.mutBinds (.free 0) = [b] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds (.free 0) with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb'_s hcur1
          injection hb'_s with hb'
          have htl_nil : tl = [] := by
            have h0 := (hrem' (.free 0)).1; rw [← hcur1] at h0; exact h0
          subst hb'; subst htl_nil; rfl
      have hnest_eq : binds.nestedMutBinds (.free 0) = [] := (congrFun hf1.1 (.free 0)).symm.trans (hrem' (.free 0)).2.1
      have hshr_eq : binds.shrBinds (.free 0) = [] := (congrFun hf1.2.1 (.free 0)).symm.trans (hrem' (.free 0)).2.2.1
      have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := (congrFun hf1.2.2.1 (.free 0)).symm.trans (hrem' (.free 0)).2.2.2.1
      have hproj_eq : binds.projMutBinds (.free 0) = [] := (congrFun hf1.2.2.2.1 (.free 0)).symm.trans (hrem' (.free 0)).2.2.2.2.1
      have hnest_proj_eq : binds.nestedProjMutBinds (.free 0) = [] := (congrFun hf1.2.2.2.2 (.free 0)).symm.trans (hrem' (.free 0)).2.2.2.2.2
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      obtain ⟨sz_el, al_el, hlay_el, hpt_lay, _⟩ := hiTyRel_sized_layout H_T hsized
      have hmk_el : H_T.semInterp.resolvedTy.pointee.layout.metaKind = .None := by rw [hpt_lay]; rfl
      rcases hargs_fn with ⟨a0, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨p0, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_ptr_meta_nz_of_frame_args1 .Mutable H_T.semInterp.resolvedTy.pointee hmk_el
          callee_fr a0 p0 b.place) $$ Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      let a_in : hvalid.ctx.carrier (.typeVar 0) :=
        cast (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]) binds.a_args
      let dflt_l1 : hvalid.ctx.carrier (.typeVar 0) :=
        cast (mem_carrier_typeVar hvalid.ctx hnt).symm dflt_raw
      let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
        cast (by
          rw [hinfo_eq, show info.sig = memTakeSig from hsig]
          dsimp only [BackClosureTuple]
          rw [memTake_outlivesDagOrder]
          dsimp only [List.map, rightProdType, BackRegionClosure]
          rw [show (inferSigSlots memTakeSig).sig.nestedInnerRegions = [] from memTakeSig_nestedInnerRegions]
          simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
          rw [memTake_mainInSlotTys, memTake_mainOutSlotTys]
          simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
          (fun (_ : Unit) => (pure dflt_raw :
            _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by simp [hmut_true])
          ((cast (by rw [hsig_out]) a_in : hvalid.ctx.carrier info.sig.output), bk_raw)
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (memTakePolyITreeModel info hinf hsig hinfo_eq hnt dfltModel
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (mem_take_itree (Eff := Eff) a_dflt a_dest)
            (fun _ => binds.Ψ res_val) := by
        rw [mem_take_itree_eq, wpWith_pure]
        have he_it :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (memTakePolyITreeModel info hinf hsig hinfo_eq hnt dfltModel
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
            pure res_val := by
          unfold memTakePolyITreeModel mem_take_itree mem_replace_itree
          dsimp only
          rw [hdflt]
          dsimp only
          rw [mem_itree_pure_bind, cast_cast]
          have h_bk_eq :
              (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
            rw [hinfo_eq, show info.sig = memTakeSig from hsig]
            dsimp only [BackClosureTuple]
            rw [memTake_outlivesDagOrder]
            dsimp only [List.map, rightProdType, BackRegionClosure]
            rw [show (inferSigSlots memTakeSig).sig.nestedInnerRegions = [] from memTakeSig_nestedInnerRegions]
            simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
            rw [memTake_mainInSlotTys, memTake_mainOutSlotTys]
            simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
          have h_out_eq : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
            rw [hsig_out]; exact (mem_carrier_typeVar hvalid.ctx hnt).symm
          refine mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) _ _ _ _ ?_ rfl
          dsimp only [a_in]; rw [cast_cast, cast_cast, cast_cast]
        rw [he_it, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imodintro
      ihave Hmt := Hcore $$ %b.place %a_dest %v_dest %(fun _ => binds.Ψ res_val)
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      iapply Hmt $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([p0])
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hown_b Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold memTakeUnaryLFnSpec
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b⟩
          iframe Hpool_u Hown_b Hinb_b Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold memTakeUnaryLFnSpec at Hpost
        icases Hpost with ⟨Hpool_u', ⟨%v_new, Hown_new⟩, _, Hval_ret, Hψ⟩
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hval_ret Hown_new Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, {}, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [show res_val = cast (by simp [hmut_true])
                ((cast (by rw [hsig_out]) a_in : hvalid.ctx.carrier info.sig.output), bk_raw) from rfl,
              ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hval_ret]
            · iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec _ γt _ rv
                (.typeVar 0) hsig_out hb_tv hres_T (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) a_dest
                (by simpa [a_in] using hrel_dest))
              iexact Hval_ret
            isplitl [Hown_new]
            · unfold BackTupleSpec
              rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in' %Ψ_back Hpool_b _ Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [] := by
                rw [hinfo_eq, show info.sig = memTakeSig from hsig]; exact memTake_mainInSlotTys
              have hmo : mainOutSlotTysAt info (.free 0) = [.typeVar 0] := by
                rw [hinfo_eq, show info.sig = memTakeSig from hsig]; exact memTake_mainOutSlotTys
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) dflt_l1
              have hcl_eq := mem_cast_closure1_app (Eff := Eff)
                (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                  hvalid.ctx.dicts info hvalid.ctx.adtMap)
                (by
                  rw [hinfo_eq, show info.sig = memTakeSig from hsig]
                  dsimp only [BackClosureTuple]
                  rw [memTake_outlivesDagOrder]
                  dsimp only [List.map, rightProdType, BackRegionClosure]
                  rw [show (inferSigSlots memTakeSig).sig.nestedInnerRegions = [] from memTakeSig_nestedInnerRegions]
                  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                  rw [memTake_mainInSlotTys, memTake_mainOutSlotTys]
                  simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                (by
                  dsimp only [BackClosureTuple]
                  rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                  simp only [hno_ni, Bool.false_eq_true, ↓reduceIte])
                (by rw [hmi]; rfl)
                (by rw [hmo]; simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                dflt_raw a_in'
              have hcl_eq' := hcl_eq.trans (congrArg Pure.pure
                (by dsimp only [a_out, dflt_l1]; rw [cast_cast] :
                  cast _ dflt_raw = a_out))
              irevert Hwp_back; dsimp only [bk_raw] at hcl_eq' ⊢
              rw [hcl_eq', wpWith_pure]; iintro Hwp_back
              imod Hwp_back with Hψ_back; imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_back]
              · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq,
                    mem_unpackRightProd_singleton_cast hvalid.ctx hmo dflt_l1]
                have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def]
                have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  rw [hsig_in]; rw [List.flatMap_cons, List.flatMap_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]; simp
                have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have hno_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno_orig
                  b (.typeVar 0) dflt_l1
                  (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                  (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                  ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                iapply (ownMutBindPlace_restore_typeVar hvalid.bridge γt b 0 hres_T hb_nb her_b
                  dflt_l1 a_dflt v_new hal_b hrel_dflt
                  (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                  ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket opaqueSpec)
                isplitr; · iexact Haddr_b
                isplitl [Hown_new]; · iexact Hown_new
                iexact Hinb_b
              · iexact Hψ_back
            · iapply (ShrReturnWands_of_noCompound binds {} γt (by
                intro r hr; simp only [hact_eq, List.mem_singleton] at hr; subst hr; exact hcomp_eq))
              rw [hact_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _
              rw [hshr_eq]
              iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
              itrivial
          · iexact Hpool'

/-- Package `core::mem::take<T>` as an `ExternFunCharon`. -/
noncomputable def mkMemTakeExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.typeVar 0) .Mut],
      output := .typeVar 0,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (dfltModel : ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (_dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      Option (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a_dflt : H_T.HiTy),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            (∃ (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
               (dflt_raw : hvalid.ctx.tyCarriers ⟨0, hnt⟩),
              dfltModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts = some dflt_raw ∧
              hvalid.bridge.rel (.typeVar 0) H_T hres_T
                (cast (mem_carrier_typeVar hvalid.ctx hnt).symm dflt_raw) a_dflt) ∧
            ∃ a0, mfn.args = [a0]⌝ -∗
          ∀ (p_dest : MrPlace) (a_dest : H_T.HiTy) (v_dest : LLBCVal)
            (Ψ : H_T.HiTy × H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (memTakeUnaryLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_dflt v_dest Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
          (dflt_raw : hvalid.ctx.tyCarriers ⟨0, hnt⟩)
          (a_dflt : H_T.HiTy) (a0 : LocalName),
          dfltModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts = some dflt_raw ∧
          hvalid.bridge.rel (.typeVar 0) H_T hres_T
            (cast (mem_carrier_typeVar hvalid.ctx hnt).symm dflt_raw) a_dflt ∧
          mfn.args = [a0]) :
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
  fModel    := memTakePolyITreeModel info hinf hsig hinfo_eq hnt dfltModel
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, hres_T, dflt_raw, a_dflt, a0, hdflt, hrel_dflt, hargs_fn⟩ :=
      hResolved hvalid hadt fnName mfn hkey hfn
    iapply (memTake_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hsig hinfo_eq
      hnt dfltModel hadt hres_T hsized dflt_raw hdflt a_dflt hrel_dflt binds mfn ⟨a0, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %fnName %mfn %H_T %hsized %a_dflt []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, hres_T, ⟨hres_T, dflt_raw, hdflt, hrel_dflt⟩, a0, hargs_fn⟩

end MemReplaceAndTakeSection

/-! ## Section 2: `core::mem::swap<T>` Dual-Mode (Mode-1 `aeneasPolyFnSpec` & Mode-2 Borrow-Generalized) -/

section MemSwapSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Canonical polymorphic symbolic signature for `core::mem::swap<T>(&'0 mut T, &'1 mut T) -> ()`. -/
def memSwapPolySig : SymFunSig where
  regions  := [.free 0, .free 1]
  inputs   := [.ref (.free 0) (.typeVar 0) .Mut, .ref (.free 1) (.typeVar 0) .Mut]
  output   := .unit
  outlives := []

private theorem memSwapPolySig_hasNonStaticMut :
    memSwapPolySig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature memSwapPolySig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

private theorem memSwapPolySig_nestedInnerRegions :
    memSwapPolySig.nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show memSwapPolySig.activeRegions = [.free 0, .free 1] from rfl]
  simp only [List.filter_cons, List.filter_nil, memSwapPolySig, List.flatMap_cons, List.flatMap_nil]
  rw [mem_collectNestedOuterRegions_ref_tv, mem_collectNestedOuterRegions_ref_tv,
    mem_collectNestedOuterRegions_unit]
  rw [mem_collectNestedOuterRegions_ref_tv, mem_collectNestedOuterRegions_ref_tv,
    mem_collectNestedOuterRegions_unit]
  simp

private theorem memSwapPoly_outlivesDagOrder :
    (inferSigSlots memSwapPolySig).outlivesDagOrder = [.free 0, .free 1] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show memSwapPolySig.activeRegions = [.free 0, .free 1] from rfl]
  rw [show outlivesChildrenFor memSwapPolySig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor memSwapPolySig; rfl]
  rfl

private theorem memSwapPoly_mainInSlotTys0 :
    mainInSlotTysAt (inferSigSlots memSwapPolySig) (.free 0) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memSwapPolySig).sig = memSwapPolySig from rfl]
  rw [show memSwapPolySig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, memSwapPolySig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem memSwapPoly_mainInSlotTys1 :
    mainInSlotTysAt (inferSigSlots memSwapPolySig) (.free 1) = [] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memSwapPolySig).sig = memSwapPolySig from rfl]
  rw [show memSwapPolySig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, memSwapPolySig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem memSwapPoly_mainOutSlotTys0 :
    mainOutSlotTysAt (inferSigSlots memSwapPolySig) (.free 0) = [.typeVar 0] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memSwapPolySig).sig = memSwapPolySig from rfl]
  rw [show memSwapPolySig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, memSwapPolySig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [show (RegionVar.free 1 == RegionVar.free 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [SymTy.projMutSlotTysAt.eq_def]; rw [SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem memSwapPoly_mainOutSlotTys1 :
    mainOutSlotTysAt (inferSigSlots memSwapPolySig) (.free 1) = [.typeVar 0] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots memSwapPolySig).sig = memSwapPolySig from rfl]
  rw [show memSwapPolySig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, memSwapPolySig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [show (RegionVar.free 0 == RegionVar.free 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def]; rw [SymTy.projMutSlotTysAt.eq_def]
  simp

/-- Polymorphic Layer-1 `ITree` model for `core::mem::swap<T>(&'0 mut T, &'1 mut T) -> ()`. -/
noncomputable def memSwapPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = memSwapPolySig)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers _constVals _layouts _dicts param =>
    let pair : tyCarriers ⟨0, hnt⟩ × tyCarriers ⟨0, hnt⟩ :=
      cast (by
        simp [ParamTuple, hinf, hsig, memSwapPolySig, rightProdType, mem_evalHiCarrier_ref_adt,
          mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]) param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (Unit × ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩)) ×
          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩)))) :=
      (mem_swap_itree pair.1 pair.2).bind fun (u, x', y') => pure (u, (fun () => pure x', fun () => pure y'))
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if memSwapPolySig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers _constVals _dicts memSwapPolySig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers _constVals _dicts (inferSigSlots memSwapPolySig) adtMap
          else evalHiCarrier krate fd tyCarriers _constVals _dicts memSwapPolySig.output adtMap)
      rw [memSwapPolySig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [memSwapPoly_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots memSwapPolySig).sig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [memSwapPoly_mainInSlotTys0, memSwapPoly_mainOutSlotTys0,
        memSwapPoly_mainInSlotTys1, memSwapPoly_mainOutSlotTys1]
      simp [memSwapPolySig, rightProdType, mem_evalHiCarrier_unit_adt,
        mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]) it

/-- Mode-1 lift of `memSwapLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem memSwap_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = memSwapPolySig)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
        (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (memSwapPolyITreeModel info hinf hsig hinfo_eq hnt) binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact memSwapPolySig_hasNonStaticMut
  have hact_eq : info.sig.activeRegions = [.free 0, .free 1] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0, .free 1] := by
    rw [hinfo_eq, hsig]; exact memSwapPoly_outlivesDagOrder
  have hno_ni0 : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change memSwapPolySig.nestedInnerRegions.contains (.free 0) = false
    rw [memSwapPolySig_nestedInnerRegions]; rfl
  have hno_ni1 : info.sig.nestedInnerRegions.contains (.free 1) = false := by
    rw [hsig]; change memSwapPolySig.nestedInnerRegions.contains (.free 1) = false
    rw [memSwapPolySig_nestedInnerRegions]; rfl
  have hsig_in : info.sig.inputs = [.ref (.free 0) (.typeVar 0) .Mut, .ref (.free 1) (.typeVar 0) .Mut] := by
    rw [hsig]; rfl
  have hsig_out : info.sig.output = .unit := by rw [hsig]; rfl
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_unit : (SymTy.unit).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]; rfl
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hne1 : RegionVar.free 1 ≠ .erased := by decide
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.typeVar 0) .Mut) (.ref (.free 1) (.typeVar 0) .Mut) hsig_in) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hrem_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop0 : popCallMutBind false binds.toCursor (.free 0) with
  | mk obx cur1 =>
    cases obx with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.typeVar 0) _ mv0 ty0 binds.toCursor cur1 hne0 hb_tv hpop0) $$ Hhd with %hf
      exact False.elim hf
    | some b_x =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.typeVar 0) _ mv0 ty0 binds.toCursor cur1 b_x hne0 hb_tv hpop0 hres_T) $$ Hhd with
        ⟨%v_x, %a_x, %⟨hmv0, hty0, hal_x, her_x, hb_x_nb, _hHx, hrel_x⟩, #Haddr_x, Hown_x, #Hinb_x⟩
      subst hmv0; subst hty0
      have hpop1_step : (popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.typeVar 0) .Mut)
          (cast (by rw [hsig_in]; rfl : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
            (hvalid.ctx.carrier (.ref (.free 0) (.typeVar 0) .Mut) × hvalid.ctx.carrier (.ref (.free 1) (.typeVar 0) .Mut))) binds.a_args).1
          binds.toCursor).2 = cur1 := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_tv, hpop0]
      irevert Htl
      rw [hpop1_step]
      iintro Htl
      cases hpop1 : popCallMutBind false cur1 (.free 1) with
      | mk oby cur2 =>
        cases oby with
        | none =>
          icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt (.free 1) (.typeVar 0) _ mv1 ty1 cur1 cur2 hne1 hb_tv hpop1) $$ Htl with %hf
          exact False.elim hf
        | some b_y =>
          icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt (.free 1) (.typeVar 0) _ mv1 ty1 cur1 cur2 b_y hne1 hb_tv hpop1 hres_T) $$ Htl with
            ⟨%v_y, %a_y, %⟨hmv1, hty1, hal_y, her_y, hb_y_nb, _hHy, hrel_y⟩, #Haddr_y, Hown_y, #Hinb_y⟩
          subst hmv1; subst hty1
          have hrem' : ∀ r, cur2.mutBinds r = [] ∧ cur2.nestedMutBinds r = [] ∧
              cur2.shrBinds r = [] ∧ cur2.compoundShrBinds r = [] ∧
              cur2.projMutBinds r = [] ∧ cur2.nestedProjMutBinds r = [] := by
            have h2 := hrem_ok.2.2
            rw [hpop1_step, popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne1 hb_tv, hpop1] at h2
            exact h2
          have hf0 := popCallMutBind_false_fields hpop0
          have hf1 := popCallMutBind_false_fields hpop1
          have hmut0_eq : binds.mutBinds (.free 0) = [b_x] := by
            unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
            cases h0 : binds.mutBinds (.free 0) with
            | nil => rw [h0] at hpop0; cases hpop0
            | cons bx' tl0 =>
              rw [h0] at hpop0; dsimp only at hpop0; injection hpop0 with hbx'_s hcur1
              injection hbx'_s with hbx'
              have htl0 : tl0 = [] := by
                have hcur2_0 : cur2.mutBinds (.free 0) = tl0 := by
                  unfold popCallMutBind at hpop1
                  cases h1 : cur1.mutBinds (.free 1) <;> rw [h1] at hpop1 <;> cases hpop1
                  rw [← hcur1]; rfl
                have hr0 := (hrem' (.free 0)).1
                rw [hcur2_0] at hr0; exact hr0
              subst hbx'; subst htl0; rfl
          have hmut1_eq : binds.mutBinds (.free 1) = [b_y] := by
            have hcur1_1 : cur1.mutBinds (.free 1) = binds.mutBinds (.free 1) := by
              unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
              cases h0 : binds.mutBinds (.free 0) <;> rw [h0] at hpop0 <;> cases hpop0; rfl
            unfold popCallMutBind at hpop1
            rw [hcur1_1] at hpop1
            cases h1 : binds.mutBinds (.free 1) with
            | nil => rw [h1] at hpop1; cases hpop1
            | cons by' tl1 =>
              rw [h1] at hpop1; dsimp only at hpop1; injection hpop1 with hby'_s hcur2
              injection hby'_s with hby'
              have htl1 : tl1 = [] := by
                have hr1 := (hrem' (.free 1)).1; rw [← hcur2] at hr1; exact hr1
              subst hby'; subst htl1; rfl
          have hnest0_eq : binds.nestedMutBinds (.free 0) = [] := ((congrFun hf1.1 (.free 0)).trans (congrFun hf0.1 (.free 0))).symm.trans (hrem' (.free 0)).2.1
          have hnest1_eq : binds.nestedMutBinds (.free 1) = [] := ((congrFun hf1.1 (.free 1)).trans (congrFun hf0.1 (.free 1))).symm.trans (hrem' (.free 1)).2.1
          have hshr0_eq : binds.shrBinds (.free 0) = [] := ((congrFun hf1.2.1 (.free 0)).trans (congrFun hf0.2.1 (.free 0))).symm.trans (hrem' (.free 0)).2.2.1
          have hshr1_eq : binds.shrBinds (.free 1) = [] := ((congrFun hf1.2.1 (.free 1)).trans (congrFun hf0.2.1 (.free 1))).symm.trans (hrem' (.free 1)).2.2.1
          have hcomp0_eq : binds.compoundShrBinds (.free 0) = [] := ((congrFun hf1.2.2.1 (.free 0)).trans (congrFun hf0.2.2.1 (.free 0))).symm.trans (hrem' (.free 0)).2.2.2.1
          have hcomp1_eq : binds.compoundShrBinds (.free 1) = [] := ((congrFun hf1.2.2.1 (.free 1)).trans (congrFun hf0.2.2.1 (.free 1))).symm.trans (hrem' (.free 1)).2.2.2.1
          have hproj0_eq : binds.projMutBinds (.free 0) = [] := ((congrFun hf1.2.2.2.1 (.free 0)).trans (congrFun hf0.2.2.2.1 (.free 0))).symm.trans (hrem' (.free 0)).2.2.2.2.1
          have hproj1_eq : binds.projMutBinds (.free 1) = [] := ((congrFun hf1.2.2.2.1 (.free 1)).trans (congrFun hf0.2.2.2.1 (.free 1))).symm.trans (hrem' (.free 1)).2.2.2.2.1
          have hnest_proj0_eq : binds.nestedProjMutBinds (.free 0) = [] := ((congrFun hf1.2.2.2.2 (.free 0)).trans (congrFun hf0.2.2.2.2 (.free 0))).symm.trans (hrem' (.free 0)).2.2.2.2.2
          have hnest_proj1_eq : binds.nestedProjMutBinds (.free 1) = [] := ((congrFun hf1.2.2.2.2 (.free 1)).trans (congrFun hf0.2.2.2.2 (.free 1))).symm.trans (hrem' (.free 1)).2.2.2.2.2
          have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
          obtain ⟨sz_el, al_el, hlay_el, hpt_lay, _⟩ := hiTyRel_sized_layout H_T hsized
          have hmk_el : H_T.semInterp.resolvedTy.pointee.layout.metaKind = .None := by rw [hpt_lay]; rfl
          rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
          irevert Hargs; rw [hfloc_eq]; iintro Hargs
          rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
          iapply threadWP_fupd
          icases (extract_ptr_meta_nz_of_frame_args2 .Mutable .Mutable
              H_T.semInterp.resolvedTy.pointee H_T.semInterp.resolvedTy.pointee hmk_el hmk_el
              callee_fr a0 a1 p0 p1 b_x.place b_y.place) $$ Hargs with
            ⟨%⟨hmeta_x, hnz_x, hmeta_y, hnz_y⟩, Hargs⟩
          icases (placeInboundsFor_sized_live hsized b_x.place) $$ Hinb_x with #Hinb_x_live
          icases (placeInboundsFor_sized_live hsized b_y.place) $$ Hinb_y with #Hinb_y_live
          let a_in_pair : hvalid.ctx.carrier (.typeVar 0) × hvalid.ctx.carrier (.typeVar 0) :=
            cast (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]) binds.a_args
          let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
            cast (by
              rw [hinfo_eq, show info.sig = memSwapPolySig from hsig]
              dsimp only [BackClosureTuple]
              rw [memSwapPoly_outlivesDagOrder]
              dsimp only [List.map, rightProdType, BackRegionClosure]
              rw [show (inferSigSlots memSwapPolySig).sig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
              simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
              rw [memSwapPoly_mainInSlotTys0, memSwapPoly_mainOutSlotTys0,
                memSwapPoly_mainInSlotTys1, memSwapPoly_mainOutSlotTys1]
              simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
              ((fun (_ : Unit) => (pure (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2) :
                  _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩))),
               (fun (_ : Unit) => (pure (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.1) :
                  _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩))))
          let res_val :
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) :=
            cast (by simp [hmut_true])
              ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw)
          have hwp_eq :
              wpWith (MSpecs γt) ⊤ TermPost
                (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                  (memSwapPolyITreeModel info hinf hsig hinfo_eq hnt
                    hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                    (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
                binds.Ψ =
              wpWith (MSpecs γt) ⊤ TermPost (mem_swap_itree (Eff := Eff) a_x a_y)
                (fun _ => binds.Ψ res_val) := by
            rw [mem_swap_itree, wpWith_pure]
            have he_it :
                (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                  (memSwapPolyITreeModel info hinf hsig hinfo_eq hnt
                    hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                    (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
                pure res_val := by
              unfold memSwapPolyITreeModel mem_swap_itree
              dsimp only
              rw [mem_itree_pure_bind, cast_cast]
              have h_bk_eq :
                  ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) ×
                   (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
                  BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                rw [hinfo_eq, show info.sig = memSwapPolySig from hsig]
                dsimp only [BackClosureTuple]
                rw [memSwapPoly_outlivesDagOrder]
                dsimp only [List.map, rightProdType, BackRegionClosure]
                rw [show (inferSigSlots memSwapPolySig).sig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
                simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                rw [memSwapPoly_mainInSlotTys0, memSwapPoly_mainOutSlotTys0,
                  memSwapPoly_mainInSlotTys1, memSwapPoly_mainOutSlotTys1]
                simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
              have h_out_eq : Unit = hvalid.ctx.carrier info.sig.output := by
                rw [hsig_out, PolyTyCtx.carrier_unit]
              have h_pair_c := mem_cast_prod_compat
                (B := hvalid.ctx.tyCarriers ⟨0, hnt⟩) (C := hvalid.ctx.tyCarriers ⟨0, hnt⟩)
                (D := hvalid.ctx.carrier (.typeVar 0)) (E := hvalid.ctx.carrier (.typeVar 0))
                (by rw [(mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm]
                    simp [ParamTuple, hinf, hsig, memSwapPolySig, rightProdType, mem_evalHiCarrier_ref_adt,
                      mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
                (mem_carrier_typeVar hvalid.ctx hnt).symm (mem_carrier_typeVar hvalid.ctx hnt).symm binds.a_args
              refine mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) _ _ _ _ rfl ?_
              exact mem_cast_bk2_eq h_bk_eq _ (mem_carrier_typeVar hvalid.ctx hnt).symm _ _
                a_in_pair.1 a_in_pair.2
                (by have h := h_pair_c.1; dsimp only [a_in_pair]; rw [cast_cast]; exact h)
                (by have h := h_pair_c.2; dsimp only [a_in_pair]; rw [cast_cast]; exact h)
            rw [he_it, wpWith_pure]
          irevert Hwp; rw [hwp_eq]; iintro Hwp
          imodintro
          ihave Hms := Hcore $$ %b_x.place %b_y.place %a_x %a_y %v_x %v_y %(fun _ => binds.Ψ res_val)
          irevert Hargs; rw [← hfloc_eq]; iintro Hargs
          iapply Hms $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
            %callee_fr %ret_ptr %([p0, p1])
            %([(.Ptr b_x.place.ptr, .Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)),
               (.Ptr b_y.place.ptr, .Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))])
            %callee_ret_ty [] [Hown_x Hown_y Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
          · ipureintro; exact hp
          · isplitr [Hpool]
            · unfold memSwapLFnSpec
              isplitr; · ipureintro; exact ⟨rfl, hmeta_x, hal_x, hmeta_y, hal_y⟩
              iframe Hpool_u Hown_x Hinb_x_live Hown_y Hinb_y_live Hwp
            · iexact Hpool
          · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
            iunfold memSwapLFnSpec at Hpost
            icases Hpost with ⟨%hrv, Hpool_u', ⟨%v_x', %v_y', Hown_x', Hown_y'⟩, _, _, Hψ⟩
            iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_x' Hown_y' Hpool'] Hpts
            · ipureintro; exact hjmp
            · isplitr [Hpool']
              · iunfold aeneasPolyFnSpec
                iunfold aeneasSigFnSpec
                iexists res_val, {}, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
                isplitl [Hψ]; · iexact Hψ
                isplitl [Hpool_u']; · iexact Hpool_u'
                rw [show res_val = cast (by simp [hmut_true])
                    ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw) from rfl,
                  ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
                isplitr [Hown_x' Hown_y']
                · have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by
                    dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_unit hvalid.env
                  iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec _ γt _ rv
                    .unit hsig_out hb_unit hres_u (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ()
                    ((hvalid.bridge.rel_unit hres_u _ ()).mpr trivial))
                  iapply (unitHiTyRel_hiOwnVal_iff pc γt () rv).mpr
                  ipureintro; exact hrv
                isplitl [Hown_x' Hown_y']
                · unfold BackTupleSpec
                  rw [backTupleSpecAux_pair _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni0 hno_ni1]
                  have hmi0 : mainInSlotTysAt info (.free 0) = [] := by
                    rw [hinfo_eq, hsig]; exact memSwapPoly_mainInSlotTys0
                  have hmo0 : mainOutSlotTysAt info (.free 0) = [.typeVar 0] := by
                    rw [hinfo_eq, hsig]; exact memSwapPoly_mainOutSlotTys0
                  have hmi1 : mainInSlotTysAt info (.free 1) = [] := by
                    rw [hinfo_eq, hsig]; exact memSwapPoly_mainInSlotTys1
                  have hmo1 : mainOutSlotTysAt info (.free 1) = [.typeVar 0] := by
                    rw [hinfo_eq, hsig]; exact memSwapPoly_mainOutSlotTys1
                  have hc_swap := mem_cast_prod_compat
                    (B := hvalid.ctx.carrier (.ref (.free 0) (.typeVar 0) .Mut))
                    (C := hvalid.ctx.carrier (.ref (.free 1) (.typeVar 0) .Mut))
                    (D := hvalid.ctx.carrier (.typeVar 0))
                    (E := hvalid.ctx.carrier (.typeVar 0))
                    (by rw [hsig_in]; rfl) (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
                    (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut)
                    (hvalid.ctx.carrier_ref (.free 1) (.typeVar 0) .Mut) binds.a_args
                  isplitl [Hown_x']
                  · unfold MainBackClosureSpec
                    iintro %_TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                    let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                      cast (by rw [hmo0]; simp [rightProdType]) a_in_pair.2
                    have hcl_eq := mem_cast_closure2_app_1 (Eff := Eff)
                      (A_in0 := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                      (A_out0 := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                      (A_in1 := rightProdType ((mainInSlotTysAt info (.free 1)).map hvalid.ctx.carrier))
                      (A_out1 := rightProdType ((mainOutSlotTysAt info (.free 1)).map hvalid.ctx.carrier))
                      (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.dicts info hvalid.ctx.adtMap)
                      (by
                        rw [hinfo_eq, hsig]
                        dsimp only [BackClosureTuple]
                        rw [memSwapPoly_outlivesDagOrder]
                        dsimp only [List.map, rightProdType, BackRegionClosure]
                        rw [show (inferSigSlots memSwapPolySig).sig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
                        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                        rw [memSwapPoly_mainInSlotTys0, memSwapPoly_mainOutSlotTys0,
                          memSwapPoly_mainInSlotTys1, memSwapPoly_mainOutSlotTys1]
                        simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                      (by
                        dsimp only [BackClosureTuple]
                        rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                        simp only [hno_ni0, hno_ni1, Bool.false_eq_true, ↓reduceIte])
                      (by rw [hmi0]; rfl)
                      (by rw [hmo0]; simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                      (by rw [hmi1]; rfl)
                      (by rw [hmo1]; simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                      (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2)
                      (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.1) a_in
                    have hcl_eq' := hcl_eq.trans (congrArg Pure.pure
                      (by dsimp only [a_out]; rw [cast_cast] :
                        cast _ (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2) = a_out))
                    irevert Hwp_back; dsimp only [bk_raw] at hcl_eq' ⊢
                    rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                    imod Hwp_back with Hψ_back; imodintro
                    iexists a_out
                    isplitl [Hpool_b]; · iexact Hpool_b
                    isplitr [Hψ_back]
                    · rw [hmut0_eq, hproj0_eq, hnest0_eq, hnest_proj0_eq,
                          mem_unpackRightProd_singleton_cast hvalid.ctx hmo0 a_in_pair.2]
                      have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                        rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def]
                      have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                        rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                        rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                      have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                          info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                        rw [hno_ni0]; rfl
                      have hno0_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                          info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                        rw [hno_ni0]; rfl
                      iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                        γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno0_orig
                        b_x (.typeVar 0) a_in_pair.2
                        (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                        (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                        ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                      iapply (ownMutBindPlace_restore_typeVar hvalid.bridge γt b_x 0 hres_T hb_x_nb her_x
                          a_in_pair.2 a_y v_x' hal_x (by
                            dsimp only [a_in_pair]; rw [← hc_swap.2]; exact hrel_y)
                          (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                          ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket opaqueSpec)
                      isplitr; · iexact Haddr_x
                      isplitl [Hown_x']; · iexact Hown_x'
                      iexact Hinb_x
                    · iexact Hψ_back
                  · unfold MainBackClosureSpec
                    iintro %_TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                    let a_out : rightProdType ((mainOutSlotTysAt info (.free 1)).map hvalid.ctx.carrier) :=
                      cast (by rw [hmo1]; simp [rightProdType]) a_in_pair.1
                    have hcl_eq := mem_cast_closure2_app_2 (Eff := Eff)
                      (A_in0 := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                      (A_out0 := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                      (A_in1 := rightProdType ((mainInSlotTysAt info (.free 1)).map hvalid.ctx.carrier))
                      (A_out1 := rightProdType ((mainOutSlotTysAt info (.free 1)).map hvalid.ctx.carrier))
                      (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.dicts info hvalid.ctx.adtMap)
                      (by
                        rw [hinfo_eq, hsig]
                        dsimp only [BackClosureTuple]
                        rw [memSwapPoly_outlivesDagOrder]
                        dsimp only [List.map, rightProdType, BackRegionClosure]
                        rw [show (inferSigSlots memSwapPolySig).sig.nestedInnerRegions = [] from memSwapPolySig_nestedInnerRegions]
                        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                        rw [memSwapPoly_mainInSlotTys0, memSwapPoly_mainOutSlotTys0,
                          memSwapPoly_mainInSlotTys1, memSwapPoly_mainOutSlotTys1]
                        simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                      (by
                        dsimp only [BackClosureTuple]
                        rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                        simp only [hno_ni0, hno_ni1, Bool.false_eq_true, ↓reduceIte])
                      (by rw [hmi0]; rfl)
                      (by rw [hmo0]; simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                      (by rw [hmi1]; rfl)
                      (by rw [hmo1]; simp [rightProdType, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt])
                      (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.2)
                      (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.1) a_in
                    have hcl_eq' := hcl_eq.trans (congrArg Pure.pure
                      (by dsimp only [a_out]; rw [cast_cast] :
                        cast _ (cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_pair.1) = a_out))
                    irevert Hwp_back; dsimp only [bk_raw] at hcl_eq' ⊢
                    rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                    imod Hwp_back with Hψ_back; imodintro
                    iexists a_out
                    isplitl [Hpool_b]; · iexact Hpool_b
                    isplitr [Hψ_back]
                    · rw [hmut1_eq, hproj1_eq, hnest1_eq, hnest_proj1_eq,
                          mem_unpackRightProd_singleton_cast hvalid.ctx hmo1 a_in_pair.1]
                      have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 1))).length = 1 := by
                        rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def]
                      have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 1))).length = 0 := by
                        rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                        rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                      have hn0 : (if info.sig.nestedInnerRegions.contains (.free 1) then
                          info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 1)) else []).length = 0 := by
                        rw [hno_ni1]; rfl
                      have hno1_orig : (if info.sig.nestedInnerRegions.contains (.free 1) then
                          info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 1)) else []) = [] := by
                        rw [hno_ni1]; rfl
                      iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                        γt (.free 1) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno1_orig
                        b_y (.typeVar 0) a_in_pair.1
                        (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 1))
                        (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                        ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                      iapply (ownMutBindPlace_restore_typeVar hvalid.bridge γt b_y 0 hres_T hb_y_nb her_y
                          a_in_pair.1 a_x v_y' hal_y (by
                            dsimp only [a_in_pair]; rw [← hc_swap.1]; exact hrel_x)
                          (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                          ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket opaqueSpec)
                      isplitr; · iexact Haddr_y
                      isplitl [Hown_y']; · iexact Hown_y'
                      iexact Hinb_y
                    · iexact Hψ_back
                · iapply (ShrReturnWands_of_noCompound binds {} γt (by
                    intro r hr; simp only [hact_eq, List.mem_cons, List.not_mem_nil] at hr
                    rcases hr with rfl | rfl | hnil
                    · exact hcomp0_eq
                    · exact hcomp1_eq
                    · exact False.elim hnil))
                  rw [hact_eq]
                  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                  isplitr
                  · iintro _; rw [hshr0_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                  · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                    iintro _; rw [hshr1_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
              · iexact Hpool'

/-- Package Mode-1 `core::mem::swap<T>` as an `ExternFunCharon`. -/
noncomputable def mkMemSwapExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = memSwapPolySig)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            ∃ a0 a1, mfn.args = [a0, a1]⌝ -∗
          ∀ (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
            (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a0 a1 : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [a0, a1]) :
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
  fModel    := memSwapPolyITreeModel info hinf hsig hinfo_eq hnt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hadt fnName mfn hkey hfn
    iapply (memSwap_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hsig hinfo_eq
      hnt hadt hres_T hsized binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %fnName %mfn %H_T %hsized []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, hres_T, a0, a1, hargs_fn⟩

end MemSwapSection

end Aeneas.Stdlib
