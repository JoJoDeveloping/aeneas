/-
  High-Level `aeneasPolyFnSpec`, `dropGlueFnSpec`, & `ExternFunCharon` Bridges for `alloc::sync::Arc<T>`
  (`Aeneas.Stdlib.CellAndArcOpsWP`, Milestone `M72`).

  Wave-4A Part B companion module importing `CellOpsWP` (Part A `Cell<T>` bridges), `ArcOpsWPCore`
  (`M72a2`), `ArcDropWPCore` (`M72a3`), and `OwnStateSpecs` (`M47`):
  - **Section 1**: Pure-erased `Arc<T> ↦ T` (`D6`, Option 2) `PlaceInboundsFor`, `OwnCallRet`
      `&'ρ T` introduction, and `ArcInstResolved` (strictly projection-only on `ValidHiInst`).
  - **Section 2**: `alloc::sync::Arc<T>::new(data) -> Arc<T>` (`arcNewPolyITreeModel`,
      `arcNew_aeneasPolyFnSpec_of_core`, `mkArcNewExternFunCharon` with valid & `.Abort` branches).
  - **Section 3**: `<Arc<T> as Clone>::clone(&self) -> Arc<T>` (`arcClonePolyITreeModel`,
      `arcClone_aeneasPolyFnSpec_of_core` with `allowAbort`, `mkArcCloneExternFunCharon`).
  - **Section 4**: `<Arc<T> as Deref>::deref(&self) -> &T` (lock-free, no `[HiSend]`/`[HiSync]`,
      `arcDerefPolyITreeModel`, `arcDeref_aeneasPolyFnSpec_of_core`, `mkArcDerefExternFunCharon`).
  - **Section 5**: `Arc<T>` `drop_glue` (`arcDropGlue_dropGlueFnSpec_of_core` &
      `arcDropGlue_dropGlueFnSpec_of_arcHiTyRel` over `OwnStateSpecs.dropGlueFnSpec`).
  - **Section 6**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.CellOpsWP
import Proofs.Aeneas.Stdlib.ArcOpsWPCore
import Proofs.Aeneas.Stdlib.ArcDropWPCore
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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Lib _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym
open _root_.Aeneas.ITree hiding NoErrPost

/-! ## Section 1: Pure-Erased `Arc<T>` (`D6` Option 2) `OwnStateSpecs` Helpers & `ArcInstResolved` -/

section ArcOpsWPHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem placeInboundsFor_arcHiTyRelWithSem {H_T : HiTyRel T GF Eff pc}
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (p : MrPlace) :
    PlaceInboundsFor (arcHiTyRelWithSem H_T L arcSem br) p =
      iprop(⌜SizedPlaceAddrBounds T p (Target.ptrSize T) (Target.ptrAlign T)⌝ ∗
        live_place_inbounds T p (Target.ptrSize T)) :=
  PlaceInboundsFor_sized (H := arcHiTyRelWithSem H_T L arcSem br) harc_lay

theorem placeInboundsFor_arcHiTyRelWithSem_live {H_T : HiTyRel T GF Eff pc}
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (p : MrPlace) :
    PlaceInboundsFor (arcHiTyRelWithSem H_T L arcSem br) p ⊢@{IProp GF}
      live_place_inbounds T p (Target.ptrSize T) :=
  PlaceInboundsFor_sized_live (H := arcHiTyRelWithSem H_T L arcSem br) harc_lay

omit [ArcLibGS GF] in
theorem arcSem_metaKind_none (arcSem : SemTyInterp T GF pc)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) :
    arcSem.resolvedTy.pointee.layout.metaKind = .None := by
  have h := arcSem.tyWf.layout_eq
  rw [harc_lay] at h
  rw [← Option.some.inj h]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem arc_evalHiCarrier_ref_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem arc_cast_itree_eq_pure {α β : Type} (a : α)
    (h : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β) (h' : α = β) :
    cast h (pure a : _root_.ITree.ITree (termE ⊕ₑ Eff) α) =
      pure (cast h' a) := by
  subst h'; rfl

omit [ArcLibGS GF] in
private theorem arc_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (res :
      if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
    (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt (cast (by rw [hnoMut]; rfl) res : ctx.carrier info.sig.output) rv ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · rename_i ht; rw [hnoMut] at ht; contradiction
  · rfl

omit [ArcLibGS GF] in
theorem arc_ownCallRet_ref_shr_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots) (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (b_ret : ShrPlaceBind T GF Eff pc) (elemTy : SymTy) (helem_nb : elemTy.hasBorrows = false)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? elemTy = some H_T)
    (ρ : RegionVar) (h_out : info.sig.output = .ref ρ elemTy .Shared)
    (h_b_in : b_ret.innerTy = elemTy) (h_b_H : b_ret.H_in = H_T)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel elemTy H_T hres_T (cast (by rw [h_out]; exact ctx.carrier_ref ρ elemTy .Shared) a_ret) (h_b_H ▸ b_ret.a_hi)) :
    (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u ∗
      PlaceInboundsFor b_ret.H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec { shrBinds := fun r => if r == ρ then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet; iintro ⟨#Haddr, Hshr, #Hinb⟩; iexists (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))
  have hpop_ret : popCallShrBind retCur ρ = (some b_ret, { shrBinds := fun _ => [] }) := by
    unfold popCallShrBind retCur; simp only [beq_self_eq_true, ↓reduceIte]
    congr 2; funext r; split <;> simp_all
  have hpop_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_pop_eq : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
      (true, ({ shrBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [hpop_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false ρ elemTy _ retCur helem_nb, hpop_ret]
    rfl
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have hb_nb : b_ret.innerTy.hasBorrows = false := by rw [h_b_in]; exact helem_nb
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      cell_ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ elemTy _ rv _ retCur helem_nb, hpop_ret]
  dsimp only; split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'; rw [hres_T] at h'; cases h'
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists h_b_H
    isplitr; · ipureintro; refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], hb_nb, by simpa using hp.2.2⟩
    isplitr; · iexact Haddr
    isplitl [Hshr]; · iexact Hshr
    iexact Hinb

/-- Per-instantiation resolution witness bundle for `alloc::sync::Arc<T>` operations
    (projection-only on `ValidHiInst`, Option-2 pure erasure `Arc<T> ↦ T`). -/
structure ArcInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (elemTy arcTy : SymTy)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  H_T      : HiTyRel T GF Eff pc
  L        : ArcInnerLayout T
  H_arc    : HiTyRel T GF Eff pc
  arcSem   : SemTyInterp T GF pc
  br       : ArcPtrBridge pc arcSem
  hres_T   : hvalid.env.resolve? elemTy = some H_T
  hres_arc : hvalid.env.resolve? arcTy = some H_arc
  hH_arc   : H_arc = arcHiTyRelWithSem H_T L arcSem br
  hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty
  harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))
  hbr_arc  : ∀ (a_l1 : hvalid.ctx.carrier arcTy) (a_hi : H_arc.HiTy),
    hvalid.bridge.rel arcTy H_arc hres_arc a_l1 a_hi ↔
      hvalid.bridge.rel elemTy H_T hres_T
        (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact harc_elem_car _ _ _ _) a_l1)
        (cast (by rw [hH_arc]; rfl) a_hi)

end ArcOpsWPHelpers

/-! ## Section 2: `Arc<T>::new(data : T) -> Arc<T>` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section ArcNewSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Polymorphic Layer-1 `ITree` model for `alloc::sync::Arc<T>::new(data) -> Arc<T>`
    (`D6` pure erasure parameterized by layout guard `validLay`). -/
noncomputable def arcNewPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (validLay : (Fin fd.generics.numTypes → RustLayout) → Bool) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x : evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64 :=
      cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param
    let res := cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
      exact (harc_elem_car tyCarriers constVals layouts dicts).symm) x
    if validLay layouts then pure res else MiniRust.Iris.TermE.term .Abort

/-- Lift `arcNewWpSpec` (when `arcLayoutValid T L = true` and `validLay hvalid.ctx.layouts = true`)
    into `OwnStateSpecs.aeneasPolyFnSpec` for `arcNewPolyITreeModel`. -/
theorem arcNew_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (validLay : (Fin fd.generics.numTypes → RustLayout) → Bool)
    {H_T H_arc : HiTyRel T GF Eff pc} (L : ArcInnerLayout T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_arc : hvalid.env.resolve? arcTy = some H_arc)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hH_arc : H_arc = arcHiTyRelWithSem H_T L arcSem br)
    (hL_valid : arcLayoutValid T L = true) (hv_lay : validLay hvalid.ctx.layouts = true)
    (hbr_arc : ∀ (a_l1 : hvalid.ctx.carrier arcTy) (a_hi : H_arc.HiTy),
      hvalid.bridge.rel arcTy H_arc hres_arc a_l1 a_hi ↔
        hvalid.bridge.rel elemTy H_T hres_T
          (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact harc_elem_car _ _ _ _) a_l1)
          (cast (by rw [hH_arc]; rfl) a_hi))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (x : H_T.HiTy) (mv_in : MrValue)
        (Φ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (arcNewWpSpec H_T L arcSem br (MSpecs γt_call) TermPost Φ x mv_in)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (arcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car validLay)
          binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args elemTy hsigIn) $$ HownArgs with
    ⟨%mv_in, %ty_in, %hargs_eq, %_hrem_pop, Harg_hd⟩; subst hargs_eq
  irevert Harg_hd
  rw [cell_ownCallValCore_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt false elemTy _ mv_in ty_in binds.toCursor helem_nb]
  iintro Harg_hd
  icases (cell_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt elemTy _ mv_in ty_in hres_T) $$ Harg_hd with
    ⟨%a_hi, %⟨hty_in, hrel_x⟩, Hval_x⟩; subst hty_in
  let res_val :
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) :=
    cast (by
      have hc : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts arcTy adtMap 64 =
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 :=
        harc_elem_car _ _ _ _
      simp only [hnoMut, hsigIn, hsigOut, Bool.false_eq_true, ↓reduceIte]
      unfold PolyTyCtx.carrier; rw [hadt]; exact hc.symm) binds.a_args
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (arcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car validLay
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
        binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost (arc_new_itree (Eff := Eff) L a_hi) (fun _ => binds.Ψ res_val) := by
    have h_it :
        cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (arcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car validLay
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
          pure res_val := by
      unfold arcNewPolyITreeModel; dsimp only; rw [hv_lay]; simp only [↓reduceIte]
      rw [arc_cast_itree_eq_pure _ (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
        (by
          simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
          unfold PolyTyCtx.carrier; rw [hadt])]
      refine congrArg _root_.Pure.pure ?_
      apply eq_of_heq; dsimp only [res_val]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
    rw [h_it, wpWith_pure, wpWith_arc_new_itree_valid_eq a_hi hL_valid]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hnew := Hcore $$ %γt %a_hi %mv_in %(fun _ => binds.Ψ res_val)
  iapply Hnew $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv_in, H_T.semInterp.resolvedTy.ty)]) %callee_ret_ty []
    [Hval_x Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold arcNewWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
      · isplitr; · ipureintro; rfl
        isplitl [Hval_x]; · iexact Hval_x
        iexact Hwp
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold arcNewWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨Hhi_arc, HΦ⟩, Hpool_u'⟩
    iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_arc Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
        iexists res_val, {}, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
        isplitl [HΦ]; · iexact HΦ
        isplitl [Hpool_u']; · iexact Hpool_u'
        rw [arc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hhi_arc]
        · subst hH_arc
          have hrel_a : hvalid.bridge.rel arcTy (arcHiTyRelWithSem H_T L arcSem br) hres_arc
              (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) a_hi := by
            apply (hbr_arc _ a_hi).mpr
            have ha_eq :
                cast (show hvalid.ctx.carrier arcTy = hvalid.ctx.carrier elemTy from by
                  unfold PolyTyCtx.carrier; rw [hadt]; exact harc_elem_car _ _ _ _)
                (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) =
                cast (by rw [hsigIn]; rfl) binds.a_args := by
              apply eq_of_heq; dsimp only [res_val]
              exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
            rw [ha_eq]; exact hrel_x
          iapply (cell_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info _ rv arcTy hsigOut harc_nb hres_arc a_hi hrel_a)
          iexact Hhi_arc
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Package `alloc::sync::Arc<T>::new(data) -> Arc<T>` as an `ExternFunCharon` with guarded `hResolved`,
    supporting both valid `ArcInner<T>` layout (`hCoreValid`) and invalid-layout `.Abort` (`hAbortBranch`). -/
noncomputable def mkArcNewExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (validLay : (Fin fd.generics.numTypes → RustLayout) → Bool)
    (hCoreValid :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            arcLayoutValid T rw.L = true⌝ -∗
          ∀ (γt_call : LLBCThreadId) (x : rw.H_T.HiTy) (mv_in : MrValue) (Φ : rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn (arcNewWpSpec rw.H_T rw.L rw.arcSem rw.br (MSpecs γt_call) TermPost Φ x mv_in))
    (hAbortBranch :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
          (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            arcLayoutValid T rw.L = false⌝ -∗
          lfn_wp pc TermPost mfn
            (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
              (arcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car validLay)
              binds hadt fnEnv.opaqueSpec))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        { rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt //
          arcLayoutValid T rw.L = validLay hvalid.ctx.layouts }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := arcNewPolyITreeModel info hinf elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car validLay
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, hlay_eq⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    cases hvl : arcLayoutValid T rw.L
    · iapply hAbortBranch $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %binds %rw []
      · isplitr; · iexact Hsglob
        iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn, hvl⟩
    · have hv_lay : validLay hvalid.ctx.layouts = true := hlay_eq.symm.trans hvl
      iapply (arcNew_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
        elemTy arcTy hsigIn hsigOut hnoMut hact helem_nb harc_nb hadt harc_elem_car validLay
        rw.L rw.hres_T rw.hres_arc rw.arcSem rw.br rw.hH_arc hvl hv_lay rw.hbr_arc binds mfn fnEnv.opaqueSpec)
      iapply hCoreValid $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
      · isplitr; · iexact Hsglob
        iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn, hvl⟩

end ArcNewSection

/-! ## Section 3: `<Arc<T> as Clone>::clone(&self) -> Arc<T>` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section ArcCloneSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Polymorphic Layer-1 `ITree` model for `<Arc<T> as Clone>::clone(&self) -> Arc<T>` (`D6` pure erasure). -/
noncomputable def arcClonePolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x : evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 :=
      cast (by
        simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]
        rw [arc_evalHiCarrier_ref_adt]) param
    cast (by simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut]) (arc_clone_itree (Eff := Eff) x)

/-- Lift `arcCloneWpSpec` (at `arcSem.resolvedTy.pointee`, with `hallow : TermPost .Abort = ⌜True⌝`
    for `MAX_REFCOUNT` overflow) into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem arcClone_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hallow : TermPost .Abort = iprop(⌜True⌝))
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (harc_nb : arcTy.hasBorrows = false) (hadt : hvalid.ctx.adtMap = adtMap)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    {H_T H_arc : HiTyRel T GF Eff pc} (L : ArcInnerLayout T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_arc : hvalid.env.resolve? arcTy = some H_arc)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hH_arc : H_arc = arcHiTyRelWithSem H_T L arcSem br)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal),
      lfn_wp pc TermPost func
        (arcCloneWpSpec H_T L arcSem br arcSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q x w u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (arcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut)
          binds hadt opaqueSpec) := by
  let _ := harc_elem_car; let _ := hres_T
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args (.ref ρ arcTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩; subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ harc_nb hpop) $$ Harg_hd with %hf; exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ b harc_nb hpop hres_arc) $$ Harg_hd with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, _her_b, _hb_nb, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        rw [popCallValBindsVal_ref_shr_borrowFree hvalid.ctx opaqueSpec γt false ρ arcTy _ binds.toCursor harc_nb, hpop] at hrem_pop
        exact hrem_pop.2
      have hcomp_nil : binds.compoundShrBinds ρ = [] := by
        have := (hrem ρ).2.2.2.1
        have hcb : cur₁.compoundShrBinds ρ = binds.compoundShrBinds ρ := by
          unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
          cases hlist : binds.shrBinds ρ <;> rw [hlist] at hpop <;> cases hpop; rfl
        rw [← hcb]; exact this
      have hshr_eq : binds.shrBinds ρ = [b] := by
        unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.shrBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem ρ).2.2.1; rw [← hcur₁] at this; have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_arc : H_arc.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_arc]; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; exact arcSem_metaKind_none arcSem harc_lay
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩; irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args1 .Immutable H_arc.semInterp.resolvedTy.pointee hmk_arc
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, _hnz_b⟩, Hargs⟩
      imodintro; irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let x_c : H_T.HiTy := cast (by rw [hH_arc]; rfl) (hH ▸ b.a_hi)
      let w_c : ArcShrWit H_T.ShrWit := cast (by rw [hH_arc]; rfl) (hH ▸ b.w)
      have hshr_conv :
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
            (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by subst hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hshr_back :
          (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u ⊢@{IProp GF}
            b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by subst hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place (Target.ptrSize T) := by
        rw [hH, hH_arc]; exact placeInboundsFor_arcHiTyRelWithSem_live L arcSem br harc_lay b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'
      icases hinb_conv $$ Hinb_b with #Hinb_b'
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by
          simp only [hnoMut, hsigIn, hsigOut, List.map, rightProdType, Bool.false_eq_true, ↓reduceIte]
          exact hvalid.ctx.carrier_ref ρ arcTy .Shared) binds.a_args
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (arc_clone_itree (Eff := Eff) x_c) (fun _ => binds.Ψ res_val) := by
        have h_it :
            cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
              pure res_val := by
          unfold arcClonePolyITreeModel arc_clone_itree; dsimp only
          rw [arc_cast_itree_eq_pure _ (by simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut])
                (by simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut]),
              arc_cast_itree_eq_pure _ (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (by simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]; unfold PolyTyCtx.carrier; rw [hadt])]
          refine congrArg _root_.Pure.pure ?_
          apply eq_of_heq; dsimp only [res_val]
          exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
        rw [h_it, wpWith_pure, arc_clone_itree, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      ihave Hwp_ab := (wpWith_arc_clone_itree_allowAbort x_c (fun _ => binds.Ψ res_val) hallow) $$ Hwp
      icases Hwp_ab with ⟨Hwp', Hterm_ab⟩
      ihave Hcl := Hcore $$ %γt %(fun _ => binds.Ψ res_val) %b.place %b.q %x_c %w_c %b.u
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_arc.semInterp.resolvedTy.pointee) =
          .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee) := by
        rw [hH_arc]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hcl $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee))])
        %callee_ret_ty [] [Hshr_b' Hwp' Hterm_ab Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold arcCloneWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_b'
            isplitl [Hwp']; · iexact Hwp'
            iexact Hterm_ab
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold arcCloneWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%hrv, Hhi_arc, Hshr', _, HΦ⟩, Hpool_u'⟩
        iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_arc Hshr' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, {}, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [arc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hhi_arc]
            · subst hH_arc
              have h_x_eq : x_c = ((hH ▸ b.a_hi) : (arcHiTyRelWithSem H_T L arcSem br).HiTy) := by
                apply eq_of_heq; dsimp only [x_c]; exact cast_heq _ _
              have hrel_out : hvalid.bridge.rel arcTy (arcHiTyRelWithSem H_T L arcSem br) hres_arc
                  (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) x_c := by
                have h_a_eq : cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output) =
                    cast (hvalid.ctx.carrier_ref ρ arcTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args) := by
                  apply eq_of_heq; dsimp only [res_val]
                  exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
                    ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                rw [h_a_eq, h_x_eq]
                exact hrel_b
              iapply (cell_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info _ rv arcTy hsigOut harc_nb hres_arc x_c hrel_out)
              iexact Hhi_arc
            · iapply (ShrReturnWands_of_noCompound binds _ γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              iapply hshr_back; iexact Hshr'
          · iexact Hpool'

/-- Package `<Arc<T> as Clone>::clone(&self) -> Arc<T>` as an `ExternFunCharon` with guarded `hResolved`. -/
noncomputable def mkArcCloneExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hallow : TermPost .Abort = iprop(⌜True⌝))
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = arcTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : rw.H_T.HiTy → IProp GF)
              (p : MrPlace) (q : Qp) (x : rw.H_T.HiTy) (w : ArcShrWit rw.H_T.ShrWit) (u : LLBCVal),
            lfn_wp pc TermPost mfn
              (arcCloneWpSpec rw.H_T rw.L rw.arcSem rw.br rw.arcSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q x w u))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt × { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := arcClonePolyITreeModel info hinf ρ arcTy hsigIn hsigOut hnoMut
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨argLoc, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (arcClone_aeneasPolyFnSpec_of_core MSpecs TermPost hallow hvalid info hinf ρ
      elemTy arcTy hsigIn hsigOut hnoMut hact harc_nb hadt harc_elem_car
      rw.L rw.hres_T rw.hres_arc rw.arcSem rw.br rw.hH_arc rw.harc_lay binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end ArcCloneSection

/-! ## Section 4: `<Arc<T> as Deref>::deref(&self) -> &T` (Lock-Free, Arbitrary `H_T`) -/

section ArcDerefSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Polymorphic Layer-1 `ITree` model for `<Arc<T> as Deref>::deref(&'ρ Arc<T>) -> &'ρ T` (`D6` pure erasure). -/
noncomputable def arcDerefPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = .ref ρ elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x : evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 :=
      cast (by
        simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]
        rw [arc_evalHiCarrier_ref_adt]) param
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
      rw [arc_evalHiCarrier_ref_adt]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (harc_elem_car tyCarriers constVals layouts dicts))
      (arc_deref_itree (Eff := Eff) x)

/-- Lift `arcDerefWpSpec` (lock-free, no `[HiSend]` / `[HiSync]` needed on `H_T`)
    into `OwnStateSpecs.aeneasPolyFnSpec` for `arcDerefPolyITreeModel`. -/
theorem arcDeref_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = .ref ρ elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    {H_T H_arc : HiTyRel T GF Eff pc} (L : ArcInnerLayout T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_arc : hvalid.env.resolve? arcTy = some H_arc)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hH_arc : H_arc = arcHiTyRelWithSem H_T L arcSem br)
    (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (dSz : Size) (dAl : Align) (hlay_d : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl))
    (hbr_arc : ∀ (a_l1 : hvalid.ctx.carrier arcTy) (a_hi : H_arc.HiTy),
      hvalid.bridge.rel arcTy H_arc hres_arc a_l1 a_hi ↔
        hvalid.bridge.rel elemTy H_T hres_T
          (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact harc_elem_car _ _ _ _) a_l1)
          (cast (by rw [hH_arc]; rfl) a_hi))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal),
      lfn_wp pc TermPost func
        (arcDerefWpSpec H_T L arcSem br arcSem.resolvedTy.pointee dSz (MSpecs γt_call) TermPost Φ p q x w u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car)
          binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args (.ref ρ arcTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩; subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ harc_nb hpop) $$ Harg_hd with %hf; exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ arcTy _ mv_arg ty_arg
          binds.toCursor cur₁ b harc_nb hpop hres_arc) $$ Harg_hd with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, _her_b, _hb_nb, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        rw [popCallValBindsVal_ref_shr_borrowFree hvalid.ctx opaqueSpec γt false ρ arcTy _ binds.toCursor harc_nb, hpop] at hrem_pop
        exact hrem_pop.2
      have hcomp_nil : binds.compoundShrBinds ρ = [] := by
        have := (hrem ρ).2.2.2.1
        have hcb : cur₁.compoundShrBinds ρ = binds.compoundShrBinds ρ := by
          unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
          cases hlist : binds.shrBinds ρ <;> rw [hlist] at hpop <;> cases hpop; rfl
        rw [← hcb]; exact this
      have hshr_eq : binds.shrBinds ρ = [b] := by
        unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.shrBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem ρ).2.2.1; rw [← hcur₁] at this; have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_arc : H_arc.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_arc]; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; exact arcSem_metaKind_none arcSem harc_lay
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩; irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args1 .Immutable H_arc.semInterp.resolvedTy.pointee hmk_arc
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, _hnz_b⟩, Hargs⟩
      imodintro; irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let x_c : H_T.HiTy := cast (by rw [hH_arc]; rfl) (hH ▸ b.a_hi)
      let w_c : ArcShrWit H_T.ShrWit := cast (by rw [hH_arc]; rfl) (hH ▸ b.w)
      have hshr_conv :
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
            (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by subst hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hshr_back :
          (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u ⊢@{IProp GF}
            b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [x_c, w_c]
        have heq1 : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u =
            H_arc.shrHiPlace γt b.q b.place (hH ▸ b.a_hi) (hH ▸ b.w) b.u := by subst hH; rfl
        rw [heq1]; subst hH_arc; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place (Target.ptrSize T) := by
        rw [hH, hH_arc]; exact placeInboundsFor_arcHiTyRelWithSem_live L arcSem br harc_lay b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'
      have h_shr_meta :
          (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u ⊢@{IProp GF}
            ⌜dAl.isAligned (L.dataPlace w_c.ptr).ptr.thin_pointer.addr = true⌝ ∗
            (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u := by
        have hshr_unfold :
            (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt b.q b.place x_c w_c b.u =
              iprop(arcShrRel H_T L arcSem br γt b.q x_c w_c b.u ∗ arcSem.shrPlace γt b.q b.place b.u) := rfl
        rw [hshr_unfold]
        iintro ⟨Hsr, Hsp⟩
        icases arc_shrRel_extract_meta H_T L arcSem br γt b.q x_c w_c b.u $$ Hsr with
          ⟨%⟨_, _, _, _, _, _, _, hfs_al⟩, Hsr'⟩
        have hd_mem : (L.dataOff, L.dataTy) ∈ L.sizedFields := by
          rcases L.fields_cases with ⟨_, _, hsf⟩ | ⟨_, _, hsf⟩ <;> simp [hsf]
        have hd_al : dAl.isAligned (L.dataPlace w_c.ptr).ptr.thin_pointer.addr = true :=
          hfs_al (L.dataOff, L.dataTy) hd_mem dSz dAl (hdata_eq ▸ hlay_d)
        isplitr; · ipureintro; exact hd_al
        isplitl [Hsr']; · iexact Hsr'
        iexact Hsp
      icases h_shr_meta $$ Hshr_b' with ⟨%hd_al_d, Hshr_b'⟩
      icases hinb_conv $$ Hinb_b with #Hinb_b'
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by
          have hc : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts arcTy adtMap 64 =
              evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 :=
            harc_elem_car _ _ _ _
          simp only [hnoMut, hsigIn, hsigOut, List.map, rightProdType, Bool.false_eq_true, ↓reduceIte]
          rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_ref]; unfold PolyTyCtx.carrier; rw [hadt]; exact hc) binds.a_args
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (arc_deref_itree (Eff := Eff) x_c) (fun _ => binds.Ψ res_val) := by
        have h_it :
            cast (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
              pure res_val := by
          unfold arcDerefPolyITreeModel arc_deref_itree; dsimp only
          have hT0 :
              evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 =
                ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
            simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
            rw [arc_evalHiCarrier_ref_adt]
          rw [arc_cast_itree_eq_pure _
                (by
                  simp only [ReturnAndBackTuple, hinf, hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
                  rw [arc_evalHiCarrier_ref_adt]
                  exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (harc_elem_car _ _ _ _))
                (by rw [← hT0]; exact harc_elem_car _ _ _ _),
              arc_cast_itree_eq_pure _ (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (by
                  rw [← hT0]; simp only [hnoMut, hsigOut, Bool.false_eq_true, ↓reduceIte]
                  exact (congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans
                    (hvalid.ctx.carrier_ref ρ elemTy .Shared).symm)]
          refine congrArg _root_.Pure.pure ?_
          apply eq_of_heq; dsimp only [res_val]
          exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
        rw [h_it, wpWith_pure, arc_deref_itree, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      ihave Hdr := Hcore $$ %γt %(fun _ => binds.Ψ res_val) %b.place %b.q %x_c %w_c %b.u
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_arc.semInterp.resolvedTy.pointee) =
          .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee) := by
        rw [hH_arc]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hdr $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable arcSem.resolvedTy.pointee))])
        %callee_ret_ty [] [Hshr_b' Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold arcDerefWpSpec arcUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_b'
            iexact Hwp
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold arcDerefWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%⟨hrv, hd_pos, hd_end_inb⟩, Hshr_in, #Hinb_d, Hspl, _, Hwand, HΦ⟩, Hpool_u'⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc (L.dataPlace w_c.ptr)) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : ShrPlaceBind T GF Eff pc :=
          { innerTy := elemTy, H_in := H_T, place := L.dataPlace w_c.ptr, loan := ℓ_ret,
            q := b.q * w_c.q_arc, a_hi := x_c, w := w_c.w_in, u := w_c.u_in }
        let retCur : CallBindCursor T GF Eff pc :=
          { shrBinds := fun r => if r == ρ then [b_ret] else [] }
        iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hshr_in Hspl Hwand Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [arc_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hshr_in]
            · have hrel_out : hvalid.bridge.rel elemTy H_T hres_T
                  (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref ρ elemTy .Shared)
                    (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output))
                  x_c := by
                have h_x_eq : x_c = cast (by rw [hH_arc]; rfl) (hH ▸ b.a_hi) := rfl
                have h_a_eq :
                    cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref ρ elemTy .Shared)
                      (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output) =
                    cast (show hvalid.ctx.carrier arcTy = hvalid.ctx.carrier elemTy from by
                      unfold PolyTyCtx.carrier; rw [hadt]; exact harc_elem_car _ _ _ _)
                      (cast (hvalid.ctx.carrier_ref ρ arcTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)) := by
                  apply eq_of_heq; dsimp only [res_val]
                  exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
                    ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
                rw [h_a_eq, h_x_eq]
                exact (hbr_arc _ (hH ▸ b.a_hi)).mp hrel_b
              have hd_al : (L.dataPlace w_c.ptr).aligned = true := rfl
              iapply (arc_ownCallRet_ref_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                _ rv b_ret elemTy helem_nb H_T hres_T ρ hsigOut rfl rfl ⟨hrv, hd_al, hrel_out⟩)
              isplitr; · iexact Haddr_ret
              isplitl [Hshr_in]; · iexact Hshr_in
              rw [PlaceInboundsFor_sized hlay_d]
              isplitr; · ipureintro; exact ⟨hd_pos, hd_al_d, hd_end_inb⟩
              iexact Hinb_d
            · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hlist
              have hlist_ret : retCur.shrBinds ρ = [b_ret] := by simp [retCur]
              rw [hlist_ret, hshr_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
              isplitr; · iexact Haddr_b
              iapply hshr_back
              iapply Hwand $$ Hshr_ret Hspl
          · iexact Hpool'

/-- Package `<Arc<T> as Deref>::deref(&self) -> &T` as an `ExternFunCharon` with guarded `hResolved`. -/
noncomputable def mkArcDerefExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = .ref ρ elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt)
          (dSz : Size) (dAl : Align),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            rw.H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl)⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : rw.H_T.HiTy → IProp GF)
              (p : MrPlace) (q : Qp) (x : rw.H_T.HiTy) (w : ArcShrWit rw.H_T.ShrWit) (u : LLBCVal),
            lfn_wp pc TermPost mfn
              (arcDerefWpSpec rw.H_T rw.L rw.arcSem rw.br rw.arcSem.resolvedTy.pointee dSz (MSpecs γt_call) TermPost Φ p q x w u))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        Σ (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt)
          (dSz : Size) (dAl : Align),
          PLift (rw.H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl)) ×
          { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := arcDerefPolyITreeModel info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut harc_elem_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, dSz, dAl, ⟨hlay_d⟩, ⟨argLoc, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (arcDeref_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf ρ
      elemTy arcTy hsigIn hsigOut hnoMut hact helem_nb harc_nb hadt harc_elem_car
      rw.L rw.hres_T rw.hres_arc rw.arcSem rw.br rw.hH_arc rw.hdata_eq rw.harc_lay dSz dAl hlay_d
      rw.hbr_arc binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw %dSz %dAl []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, hlay_d⟩

end ArcDerefSection

/-! ## Section 5: `Arc<T>` `drop_glue` (`arcDropGlueWpSpec` → `OwnStateSpecs.dropGlueFnSpec`) -/

section ArcDropGlueSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `arcDropGlueWpSpec` (at `callerPtrTy := .Raw .None`) directly into `OwnStateSpecs.dropGlueFnSpec`
    for `(arcHiTyRelWithSem H_T L arcSem br)` (requires `[HiSend H_T] [HiSync H_T] [HiPureDrop H_T]`
    only in `ArcDropWPCore.arcDrop_lfn_wp` when instantiating the core theorem). -/
theorem arcDropGlue_dropGlueFnSpec_of_core
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p : MrPlace) (a : H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ (γt_call : LLBCThreadId),
      lfn_wp pc TermPost func (arcDropGlueWpSpec H_T L arcSem br (.Raw .None) (MSpecs γt_call) TermPost Ψ p a)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (arcHiTyRelWithSem H_T L arcSem br) .None p a Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p.ptr.metadata = none := (placeMetaOkFor_none_iff p).mp hmeta
  have hinb_conv :
      PlaceInboundsFor (arcHiTyRelWithSem H_T L arcSem br) p ⊢@{IProp GF}
        live_place_inbounds T p (Target.ptrSize T) :=
    placeInboundsFor_arcHiTyRelWithSem_live L arcSem br harc_lay p
  icases hinb_conv $$ Hinb with #Hinb'
  ihave Hcore' := Hcore $$ %γt
  iapply Hcore' $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold arcDropGlueWpSpec arcUnsyncLFnSpec
      isplitr [Hpool_u]
      · iexists v
        isplitr; · ipureintro; exact ⟨ha, hmeta', hal, hnz⟩
        iframe Hown Hinb' Hwp_it
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold arcDropGlueWpSpec at Hpost; iunfold arcUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨%hrv, Hde, Hψ⟩, Hpool_u'⟩
    iapply Hcont $$ %rv %cth [] [Hde Hpool_u' Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold dropGlueFnSpec
        isplitr; · ipureintro; exact hrv
        iframe Hde Hpool_u' Hψ
      · iexact Hpool'

/-- Specialization of `arcDropGlue_dropGlueFnSpec_of_core` directly to canonical `arcHiTyRel H_T L`. -/
theorem arcDropGlue_dropGlueFnSpec_of_arcHiTyRel
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p : MrPlace) (a : H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ (γt_call : LLBCThreadId),
      lfn_wp pc TermPost func
        (arcDropGlueWpSpec H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc) (.Raw .None)
          (MSpecs γt_call) TermPost Ψ p a)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (arcHiTyRel H_T L) .None p a Ψ) := by
  have harc_lay : (arcTupleSemTyInterp (GF := GF) pc).resolvedTy.ty.layout? T =
      some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    (arcTupleResolvedTy_wf (T := T) pc).layout_eq
  exact arcDropGlue_dropGlueFnSpec_of_core H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc)
    harc_lay MSpecs TermPost func p a Ψ

end ArcDropGlueSection

/-! ## Section 6: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section ArcSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p : MrPlace) (a : H_T.HiTy) (Ψ : Unit → IProp GF) :
    (∀ (γt_call : LLBCThreadId),
      lfn_wp pc TermPost func
        (arcDropGlueWpSpec H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc) (.Raw .None)
          (MSpecs γt_call) TermPost Ψ p a)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (arcHiTyRel H_T L) .None p a Ψ) :=
  arcDropGlue_dropGlueFnSpec_of_arcHiTyRel H_T L MSpecs TermPost func p a Ψ

private noncomputable def arcDerefCharonSanity {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (info : InferredSigSlots) (hinf : inferSigSlots? krate 64 fd = some info)
    (ρ : RegionVar) (elemTy arcTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ arcTy .Shared]) (hsigOut : info.sig.output = .ref ρ elemTy .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (harc_nb : arcTy.hasBorrows = false)
    (harc_elem_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts arcTy (fun _ _ _ => none) 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts elemTy (fun _ _ _ => none) 64)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt)
          (dSz : Size) (dAl : Align),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            rw.H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl)⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : rw.H_T.HiTy → IProp GF)
              (p : MrPlace) (q : Qp) (x : rw.H_T.HiTy) (w : ArcShrWit rw.H_T.ShrWit) (u : LLBCVal),
            lfn_wp pc TermPost mfn
              (arcDerefWpSpec rw.H_T rw.L rw.arcSem rw.br rw.arcSem.resolvedTy.pointee dSz (MSpecs γt_call) TermPost Φ p q x w u))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        Σ (rw : ArcInstResolved elemTy arcTy harc_elem_car hvalid hadt)
          (dSz : Size) (dAl : Align),
          PLift (rw.H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl)) ×
          { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkArcDerefExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind (fun _ _ _ => none) 64 {}
    info hinf ρ elemTy arcTy hsigIn hsigOut hnoMut hact helem_nb harc_nb harc_elem_car hCore hResolved

private example {Eff : _root_.ITree.Effect.{0}}
    (krate : Crate) (fd : FunDecl) (arcId : TypeDeclId) (td : TypeDecl)
    (hnt : 0 < fd.generics.numTypes)
    (htd : (krate.typeDecls[arcId]?).join = some td)
    (hnv : isVecTypeDecl krate td = false)
    (hna : isArcTypeDecl krate td = true)
    (cv : Fin fd.generics.numConsts → Int) (l : Fin fd.generics.numTypes → RustLayout)
    (d1 : TraitDictTuple Eff krate fd (fun _ => UInt32) cv l)
    (d2 : TraitDictTuple Eff krate fd (fun _ => Bool) cv l) :
    evalHiCarrier krate fd (fun _ => UInt32) cv d1 (.adt arcId [] [.typeVar 0] [] []) (fun _ _ _ => none) 64 = UInt32 ∧
    evalHiCarrier krate fd (fun _ => UInt32) cv d1 (.typeVar 0) (fun _ _ _ => none) 64 = UInt32 ∧
    evalHiCarrier krate fd (fun _ => Bool) cv d2 (.adt arcId [] [.typeVar 0] [] []) (fun _ _ _ => none) 64 = Bool ∧
    evalHiCarrier krate fd (fun _ => Bool) cv d2 (.typeVar 0) (fun _ _ _ => none) 64 = Bool := by
  have harc : ∀ (tc : Fin fd.generics.numTypes → Type)
      (d : TraitDictTuple Eff krate fd tc cv l),
      evalHiCarrier krate fd tc cv d (.adt arcId [] [.typeVar 0] [] []) (fun _ _ _ => none) 64 =
        tc ⟨0, hnt⟩ := by
    intro tc d
    unfold evalHiCarrier
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    simp only [htd, hnv, hna, Bool.false_eq_true, ↓reduceIte, List.attach_cons, List.attach_nil,
      List.map_cons, List.map_nil, List.headD_cons]
    rw [evalHiCarrierCore.eq_def]; simp [hnt]
  have htv : ∀ (tc : Fin fd.generics.numTypes → Type)
      (d : TraitDictTuple Eff krate fd tc cv l),
      evalHiCarrier krate fd tc cv d (.typeVar 0) (fun _ _ _ => none) 64 = tc ⟨0, hnt⟩ := by
    intro tc d; simp [evalHiCarrier_typeVar hnt]
  exact ⟨harc _ d1, htv _ d1, harc _ d2, htv _ d2⟩

end ArcSanityCanaries

end Aeneas.Stdlib
